import CkbTxFormal.Capacity
import CkbTxFormal.Since
import CkbTxFormal.Transaction

/-!
# Nervos DAO structural rules + AR helpers (RFC 0023)

Structural deposit / withdraw phase-1 / phase-2 shape checks, plus the header
`dao` field layout and the maximum-withdraw formula used by the official
`ckb-system-scripts` `dao.c` type script:

```
max_withdraw = (c_t - c_o) * AR_n / AR_m + c_o
```

`AR` is read from bytes 8–15 of the 32-byte header `dao` field
(`C_i ‖ AR_i ‖ S_i ‖ U_i`, each u64 LE; `AR` stored × `10^16`).

Capacity units follow the framework (`Capacity.lean`): `c_t` is
`cell.capacity.toNat`, `c_o` is `cell.occupiedBytes` (byte-cost units,
proportional to on-chain shannons × `10^8`).

Phase-2 `since` must be absolute epoch (`metric = 01`, absolute) per DAO script
(`input_since >> 56 == 0x20`).
-/

namespace CkbTxFormal

/-- Identifies the Nervos DAO type script (genesis code_hash + hash_type). -/
structure DaoScriptId where
  codeHash : Hash32
  hashType : HashType := .type
  deriving Repr, BEq

def Script.isDao (s : Script) (dao : DaoScriptId) : Bool :=
  s.codeHash.bytes == dao.codeHash.bytes && s.hashType == dao.hashType && s.args == []

def Cell.isDaoTyped (c : Cell) (dao : DaoScriptId) : Bool :=
  match c.typeScript with
  | some t => t.isDao dao
  | none => false

/-- Deposit cell: DAO type, 8 zero data bytes. -/
def Cell.isDaoDeposit (c : Cell) (dao : DaoScriptId) : Bool :=
  c.isDaoTyped dao && c.data == List.replicate 8 (0 : UInt8)

/-- Withdrawing cell: DAO type, 8-byte LE block number (non-all-zero typical). -/
def Cell.isDaoWithdrawing (c : Cell) (dao : DaoScriptId) : Bool :=
  c.isDaoTyped dao && c.data.length = 8

/-- Decode u64 LE from 8 bytes. -/
def bytesToU64LE (bs : Bytes) : Option Nat :=
  if bs.length != 8 then none
  else
    some <| List.enum bs |>.foldl (fun acc (i, b) => acc + b.toNat * (256 ^ i)) 0

/-- Encode `n` (mod 2^64) as 8 little-endian bytes. -/
def u64ToBytesLE (n : Nat) : Bytes :=
  List.range 8 |>.map fun i => UInt8.ofNat ((n / (256 ^ i)) % 256)

def Cell.daoDepositBlockNumber? (c : Cell) : Option Nat :=
  bytesToU64LE c.data

/-- Absolute epoch since flag byte pattern: metric epoch, absolute → high bits `0x20……`. -/
def sinceIsAbsoluteEpoch (since : UInt64) : Bool :=
  sinceFlagsValid since && sinceIsAbsolute since &&
    (since &&& METRIC_TYPE_FLAG_MASK) == ((1 : UInt64) <<< 61)

/-- Absolute-epoch since packing matching DAO script (`>> 56 == 0x20`). -/
def sinceAbsoluteEpoch (e : Epoch) : UInt64 :=
  ((1 : UInt64) <<< 61) ||| UInt64.ofNat (e.pack &&& ((1 <<< 56) - 1))

/-- Parsed 32-byte header `dao` field (RFC 0023 / 0027). -/
structure DaoField where
  /-- Total issuance `C_i`. -/
  c  : Nat
  /-- Accumulated rate `AR_i` (× `10^16`). -/
  ar : Nat
  /-- Unissued secondary issuance `S_i`. -/
  s  : Nat
  /-- Total occupied capacity `U_i`. -/
  u  : Nat
  deriving Repr, DecidableEq

/-- Genesis `AR_0 = 10^16`. -/
def daoAR0 : Nat := 10 ^ 16

/-- Extract `C ‖ AR ‖ S ‖ U` from a 32-byte `dao` blob. -/
def extractDaoField (bs : Bytes) : Option DaoField :=
  if bs.length != 32 then none
  else
    match bytesToU64LE (bs.take 8),
          bytesToU64LE ((bs.drop 8).take 8),
          bytesToU64LE ((bs.drop 16).take 8),
          bytesToU64LE (bs.drop 24) with
    | some c, some ar, some s, some u => some { c := c, ar := ar, s := s, u := u }
    | _, _, _, _ => none

/-- Pack a `DaoField` into 32 bytes. -/
def packDaoField (f : DaoField) : Bytes :=
  u64ToBytesLE f.c ++ u64ToBytesLE f.ar ++ u64ToBytesLE f.s ++ u64ToBytesLE f.u

def Header.daoField? (h : Header) : Option DaoField :=
  extractDaoField h.dao

def Header.ar? (h : Header) : Option Nat :=
  match h.daoField? with
  | some f => some f.ar
  | none => none

/-- u64 max (exclusive upper bound for capacity results). -/
def u64Max : Nat := (1 <<< 64) - 1

/-- Maximum withdraw capacity from RFC 0023 / `dao.c`:
    `(c_t - c_o) * AR_n / AR_m + c_o`.
    `none` on zero `AR_m`, `c_t < c_o`, or result not fitting in u64. -/
def maximumWithdrawCapacity? (c_t c_o ar_n ar_m : Nat) : Option Nat :=
  if ar_m = 0 then none
  else if c_t < c_o then none
  else
    let counted := c_t - c_o
    let withdrawCounted := counted * ar_n / ar_m
    let total := withdrawCounted + c_o
    if total > u64Max then none else some total

/-- Convenience: max withdraw for a cell given deposit/withdraw AR. -/
def Cell.maximumWithdraw? (c : Cell) (ar_n ar_m : Nat) : Option Nat :=
  maximumWithdrawCapacity? c.capacity.toNat c.occupiedBytes ar_n ar_m

structure DaoContext where
  script : DaoScriptId
  /-- Total secondary-issuance compensation claimed by phase-2 withdrawals
      in this tx. Prefer deriving via `Transaction.daoCompensation?` rather
      than supplying freely. -/
  compensation : Nat := 0
  deriving Repr

/-- Capacity conservation allowing DAO compensation on phase-2. -/
def Transaction.capacityOkWithDao (tx : Transaction) (dao : DaoContext) : Prop :=
  tx.outputsCapacityNat ≤ tx.inputsCapacityNat + dao.compensation

/-- Phase-1 shape: each DAO deposit input `i` has a withdrawing output at the
    same index with equal capacity and DAO type. -/
def Transaction.daoPhase1Shape (tx : Transaction) (dao : DaoScriptId) : Bool :=
  List.and <|
    (List.zip tx.inputCells tx.outputs).map fun (cin, cout) =>
      if cin.isDaoDeposit dao then
        cout.isDaoWithdrawing dao && decide (cin.capacity = cout.capacity)
      else true

/-- Phase-2: withdrawing inputs require absolute-epoch since. -/
def Transaction.daoPhase2SinceOk (tx : Transaction) (dao : DaoScriptId) : Bool :=
  List.and <|
    (List.zip tx.inputs tx.inputCells).map fun (inp, cell) =>
      if cell.isDaoWithdrawing dao then sinceIsAbsoluteEpoch inp.since else true

/-- Header deps must be present for DAO withdraw flows (count ≥ 1 when any
    withdrawing/deposit input exists). Exact index pairing with witnesses is
    enforced by `Contracts.NervosDao`. -/
def Transaction.daoHeaderDepsPresent (tx : Transaction) (dao : DaoScriptId) : Bool :=
  let needs :=
    tx.inputCells.any fun c => c.isDaoDeposit dao || c.isDaoWithdrawing dao
  if needs then decide (tx.headerDeps.length ≥ 1) else true

theorem deposit_data_zeros (dao : DaoScriptId) :
    let c : Cell :=
      { capacity := 1000
        lock := { codeHash := Hash32.zero, hashType := .type, args := [] }
        typeScript := some { codeHash := dao.codeHash, hashType := dao.hashType, args := [] }
        data := List.replicate 8 0 }
    c.isDaoDeposit dao = true := by
  simp [Cell.isDaoDeposit, Cell.isDaoTyped, Script.isDao]

theorem absolute_epoch_since_flags :
    sinceIsAbsoluteEpoch (((1 : UInt64) <<< 61) ||| (5 : UInt64)) = true := by
  native_decide

theorem extract_dao_field_roundtrip :
    let f : DaoField := { c := 100, ar := daoAR0, s := 3, u := 50 }
    extractDaoField (packDaoField f) = some f := by
  native_decide

theorem maximum_withdraw_identity_ar :
    maximumWithdrawCapacity? 200 61 daoAR0 daoAR0 = some 200 := by
  native_decide

theorem maximum_withdraw_rejects_zero_ar_m :
    maximumWithdrawCapacity? 200 61 100 0 = none := by
  native_decide

theorem maximum_withdraw_rejects_underflow :
    maximumWithdrawCapacity? 50 61 daoAR0 daoAR0 = none := by
  native_decide

/-- RFC example-shaped numbers: counted * AR_n / AR_m + occupied. -/
theorem maximum_withdraw_rfc_shape :
    maximumWithdrawCapacity?
      200000000000 10200000000
      10008616347796555 10000435847357921
    = some 200155259131 := by
  native_decide

end CkbTxFormal
