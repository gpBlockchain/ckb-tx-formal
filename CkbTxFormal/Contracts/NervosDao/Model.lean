import CkbTxFormal.Dao
import CkbTxFormal.Contracts.NervosDao.Error

/-!
# Nervos DAO model helpers

Faithful to `ckb-system-scripts` `c/dao.c` (LOCK_PERIOD_EPOCHS = 180) and
RFC 0023 for the interest formula / `dao` field layout.

**Script vs RFC notes** (script wins):

* Phase-1 does **not** require `header_deps` in the type script: deposit block
  number comes from the input cell's committing header (`CKB_SOURCE_INPUT`).
* Phase-1 does **not** check that the withdrawing cell lock equals the deposit
  lock (RFC asks for same lock; script leaves that to the lock script).
* Witness `input_type` is 8 bytes; RFC packs a u64 LE header_deps index. The C
  source currently assigns `*index = *type_bytes_seg.ptr` (first byte only),
  which equals the low byte of a LE u64 for indices `< 256`. We decode the full
  u64 LE (RFC / comment intent).
-/

namespace CkbTxFormal.Contracts.NervosDao

open CkbTxFormal

/-- One lock period = 180 epochs (`dao.c`). -/
def LOCK_PERIOD_EPOCHS : Nat := 180

/-- Script args must be empty so all DAO cells share one type group. -/
def argsOk (s : Script) : Bool :=
  decide (s.args = [])

/-- Read deposit-header index from witness `input_type` (8-byte u64 LE). -/
def depositHeaderIndex? (inputType : Option Bytes) : Option Nat :=
  match inputType with
  | none => none
  | some bs =>
    if bs.length != 8 then none
    else bytesToU64LE bs

/-- Epoch compare used by `dao.c` fraction checks. -/
def epochAfter (deposit withdraw : Epoch) : Bool :=
  let wFrac := withdraw.index * deposit.length
  let dFrac := deposit.index * withdraw.length
  decide (withdraw.number > deposit.number ∨
    (withdraw.number = deposit.number ∧ wFrac > dFrac))

/-- Full deposited epochs with round-up, matching `dao.c`. -/
def depositedEpochs (deposit withdraw : Epoch) : Nat :=
  let wFrac := withdraw.index * deposit.length
  let dFrac := deposit.index * withdraw.length
  let base := withdraw.number - deposit.number
  if wFrac > dFrac then base + 1 else base

/-- Round up to a multiple of `LOCK_PERIOD_EPOCHS`. -/
def lockEpochs (deposited : Nat) : Nat :=
  (deposited + (LOCK_PERIOD_EPOCHS - 1)) / LOCK_PERIOD_EPOCHS * LOCK_PERIOD_EPOCHS

/-- Minimal absolute-epoch since target: deposit epoch number + lock_epochs,
    same index/length as the deposit header (`dao.c`). -/
def minimalSinceEpoch (deposit : Epoch) (lockEps : Nat) : Epoch :=
  { number := deposit.number + lockEps
    index := deposit.index
    length := deposit.length }

/-- Epoch ≤ comparison used for since lock-period check (`dao.c` fractions). -/
def epochMeetsMinimal (sinceEp minimal : Epoch) : Bool :=
  let minFrac := minimal.index * sinceEp.length
  let sinceFrac := sinceEp.index * minimal.length
  decide (sinceEp.number > minimal.number ∨
    (sinceEp.number = minimal.number ∧ sinceFrac ≥ minFrac))

/-- Decode absolute-epoch since value; `allow_zero_length` like script for since. -/
def decodeAbsoluteEpochSince (since : UInt64) : Option Epoch :=
  if (since >>> 56) != (0x20 : UInt64) then none
  else
    let e := Epoch.unpack (sinceValue since)
    let e := if e.length = 0 then { number := e.number, index := 0, length := 1 } else e
    if e.index ≥ e.length then none else some e

/-- Check phase-2 since against deposit/withdraw headers (lock period). -/
def sinceLockPeriodOk (since : UInt64) (deposit withdraw : Epoch) : Option ErrorCode :=
  if !epochAfter deposit withdraw then some .invalidWithdrawBlock
  else
    let dep := depositedEpochs deposit withdraw
    let locks := lockEpochs dep
    if locks < LOCK_PERIOD_EPOCHS then some .invalidWithdrawBlock
    else
      match decodeAbsoluteEpochSince since with
      | none => some .incorrectSince
      | some sinceEp =>
        let minimal := minimalSinceEpoch deposit locks
        if epochMeetsMinimal sinceEp minimal then none
        else some .incorrectSince

/-- Compute max withdraw capacity from deposit/withdraw headers + cell. -/
def maxWithdrawFromHeaders (cell : Cell) (depositHdr withdrawHdr : Header) :
    Option Nat :=
  match depositHdr.ar?, withdrawHdr.ar? with
  | some ar_m, some ar_n =>
    if ar_m = 0 then none
    else cell.maximumWithdraw? ar_n ar_m
  | _, _ => none

/-- Phase-1: withdrawing output at the same index. -/
def validateWithdrawingCell
    (dao : DaoScriptId) (inputCap : Capacity) (depositBlockNumber : Nat)
    (out? : Option Cell) : Option ErrorCode :=
  match out? with
  | none => some .invalidWithdrawingCell
  | some out =>
    if !(out.isDaoTyped dao) then some .invalidWithdrawingCell
    else if out.capacity != inputCap then some .invalidWithdrawingCell
    else if out.data.length != 8 then some .syscall
    else
      match bytesToU64LE out.data with
      | none => some .syscall
      | some n =>
        if n != depositBlockNumber then some .invalidWithdrawingCell
        else none

/-- New deposit output: 8 zero data bytes. -/
def validateNewDepositOutput (cell : Cell) : Option ErrorCode :=
  if cell.data.length != 8 then some .syscall
  else
    match bytesToU64LE cell.data with
    | some 0 => none
    | some _ => some .newlyCreatedCell
    | none => some .syscall

/-- Resolved environment for type-script execution. -/
structure DaoEnv where
  /-- DAO script identity (code_hash + hash_type; args empty). -/
  dao : DaoScriptId
  /-- Headers for `tx.headerDeps` (same order / length). -/
  headerDeps : List Header
  /-- Committing header for each input cell (same length as `tx.inputCells`). -/
  inputHeaders : List Header
  deriving Repr

/-- Witness `input_type` bytes at input index `i`. -/
def witnessInputType? (tx : Transaction) (i : Nat) : Option Bytes :=
  match tx.witnesses[i]? with
  | some w => w.args.inputType
  | none => none

end CkbTxFormal.Contracts.NervosDao
