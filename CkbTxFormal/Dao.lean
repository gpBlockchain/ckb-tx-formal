import CkbTxFormal.Capacity
import CkbTxFormal.Since
import CkbTxFormal.Transaction

/-!
# Nervos DAO structural rules (RFC 0023)

Models deposit / withdraw phase-1 / phase-2 **shape** checks used alongside the
base tx model. The absolute interest formula
`(c_t - c_o) * AR_n / AR_m + c_o` is **axiomatized** as a compensation Nat
supplied in `DaoContext` (requires header DAO field / AR tables).

Phase-2 `since` must be absolute epoch (`metric = 01`, absolute) per DAO script
and CKB wiki guidance.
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

def Cell.daoDepositBlockNumber? (c : Cell) : Option Nat :=
  bytesToU64LE c.data

/-- Absolute epoch since flag byte pattern: metric epoch, absolute → high bits `0x20……`. -/
def sinceIsAbsoluteEpoch (since : UInt64) : Bool :=
  sinceFlagsValid since && sinceIsAbsolute since &&
    (since &&& METRIC_TYPE_FLAG_MASK) == ((1 : UInt64) <<< 61)

structure DaoContext where
  script : DaoScriptId
  /-- Total secondary-issuance compensation claimed by phase-2 withdrawals
      in this tx (computed off-model from AR_m / AR_n). -/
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
    script-level and left to a DAO contract instance. -/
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

end CkbTxFormal
