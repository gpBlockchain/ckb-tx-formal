import CkbTxFormal.Basic

/-!
# CKB cell and script model

Faithful to the cell fields a lock such as `sphincs_lock` observes:
`lock` (code_hash, hash_type, args), optional `type`, `data`, and `capacity`.
-/

namespace CkbTxFormal

/-- A CKB script: `code_hash ‖ hash_type ‖ args`. -/
structure Script where
  codeHash : Hash32
  hashType : HashType
  args     : Bytes
  deriving Repr, BEq

/-- Cell as seen by the CKB VM / lock scripts. -/
structure Cell where
  capacity : Capacity
  lock     : Script
  typeScript : Option Script := none
  data     : Bytes := []
  deriving Repr

/-- OutPoint identifying a live cell. -/
structure OutPoint where
  txHash : Hash32
  index  : Nat
  deriving Repr, BEq

/-- A cell input: previous out-point plus `since`. -/
structure CellInput where
  previousOutput : OutPoint
  since          : UInt64 := 0
  deriving Repr

/-- A cell output (creates a new cell). -/
abbrev CellOutput := Cell

/-- Whether two scripts are the same for script-group grouping
    (same code_hash, hash_type, and args). -/
def Script.sameGroup (a b : Script) : Bool :=
  a.codeHash.bytes == b.codeHash.bytes &&
  a.hashType == b.hashType &&
  a.args == b.args

end CkbTxFormal
