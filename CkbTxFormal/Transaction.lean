import CkbTxFormal.Cell

/-!
# CKB transaction and script-group model

Models the parts of a CKB transaction that `sphincs_lock` relies on:

* inputs / outputs / cell_deps / header_deps / witnesses
* lock script groups: all inputs whose lock script is equal form a group;
  the first witness of that group (same index as the first grouped input)
  must carry `WitnessArgs.lock` for the unlock path.

References:
* community-scripts `sphincs_lock.md` — “first group witness is WitnessArgs with non-empty lock”
* docs/advanced.md — WitnessArgs.lock layout
-/

namespace CkbTxFormal

/-- Molecule `WitnessArgs` fields of interest to a lock. -/
structure WitnessArgs where
  lock       : Option Bytes := none
  inputType  : Option Bytes := none
  outputType : Option Bytes := none
  deriving Repr

/-- A transaction witness entry. -/
structure Witness where
  args : WitnessArgs
  deriving Repr

/-- Cell dependency (code / dep_group). -/
inductive DepType where
  | code
  | depGroup
  deriving DecidableEq, Repr

structure CellDep where
  outPoint : OutPoint
  depType  : DepType := .code
  deriving Repr

/-- Abstract CKB transaction sufficient for lock-script reasoning. -/
structure Transaction where
  inputs      : List CellInput
  outputs     : List CellOutput
  /-- Resolved input cells (same length as `inputs`), as loaded by the VM. -/
  inputCells  : List Cell
  witnesses   : List Witness
  cellDeps    : List CellDep := []
  headerDeps  : List Hash32 := []
  outputsData : List Bytes := []
  deriving Repr

/-- Well-formedness of a tx for lock verification: each input has a resolved cell. -/
def Transaction.inputsResolved (tx : Transaction) : Prop :=
  tx.inputs.length = tx.inputCells.length

/-- Enumerate input cells with indices. -/
def Transaction.indexedInputs (tx : Transaction) : List (Nat × Cell) :=
  List.enum tx.inputCells

/-- Indices of inputs whose lock belongs to the same script group as `script`. -/
def Transaction.lockGroupIndices (tx : Transaction) (script : Script) : List Nat :=
  (tx.indexedInputs.filter (fun (_, c) => c.lock.sameGroup script)).map (·.1)

/-- The first input index in the lock script group. -/
def Transaction.firstGroupIndex? (tx : Transaction) (script : Script) : Option Nat :=
  (tx.lockGroupIndices script).head?

/-- Witness used by a lock group: witness at the same index as the first grouped input. -/
def Transaction.groupWitness? (tx : Transaction) (script : Script) : Option Witness :=
  match tx.firstGroupIndex? script with
  | none => none
  | some i => tx.witnesses[i]?

/-- Extract `WitnessArgs.lock` for the current lock script group. -/
def Transaction.groupLockBytes? (tx : Transaction) (script : Script) : Option Bytes :=
  match tx.groupWitness? script with
  | none => none
  | some w => w.args.lock

end CkbTxFormal
