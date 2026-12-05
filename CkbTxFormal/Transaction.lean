import CkbTxFormal.Cell

/-!
# CKB transaction and script-group model (framework)

Contract-agnostic model of a CKB transaction:

* inputs / outputs / cell_deps / header_deps / witnesses
* **lock** script groups and **type** script groups
* first-index group witness / `WitnessArgs` helpers
* capacity aggregates (fee = inputs − outputs; not enforced by every lock)
-/

namespace CkbTxFormal

/-- Molecule `WitnessArgs` fields of interest to lock/type scripts. -/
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

/-- Abstract CKB transaction sufficient for script reasoning. -/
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

/-- Well-formedness: each input has a resolved cell. -/
def Transaction.inputsResolved (tx : Transaction) : Prop :=
  tx.inputs.length = tx.inputCells.length

/-- Enumerate input cells with indices. -/
def Transaction.indexedInputs (tx : Transaction) : List (Nat × Cell) :=
  List.enum tx.inputCells

/-- Indices of inputs whose **lock** belongs to the same script group. -/
def Transaction.lockGroupIndices (tx : Transaction) (script : Script) : List Nat :=
  (tx.indexedInputs.filter (fun (_, c) => c.lock.sameGroup script)).map (·.1)

/-- Indices of inputs whose **type** belongs to the same script group. -/
def Transaction.typeGroupIndices (tx : Transaction) (script : Script) : List Nat :=
  (tx.indexedInputs.filter fun (_, c) =>
    match c.typeScript with
    | some t => t.sameGroup script
    | none => false).map (·.1)

/-- First input index in a lock script group. -/
def Transaction.firstGroupIndex? (tx : Transaction) (script : Script) : Option Nat :=
  (tx.lockGroupIndices script).head?

/-- First input index in a type script group. -/
def Transaction.firstTypeGroupIndex? (tx : Transaction) (script : Script) : Option Nat :=
  (tx.typeGroupIndices script).head?

/-- Witness used by a lock group: witness at the first grouped input index. -/
def Transaction.groupWitness? (tx : Transaction) (script : Script) : Option Witness :=
  match tx.firstGroupIndex? script with
  | none => none
  | some i => tx.witnesses[i]?

/-- Witness used by a type group (same first-index convention). -/
def Transaction.typeGroupWitness? (tx : Transaction) (script : Script) : Option Witness :=
  match tx.firstTypeGroupIndex? script with
  | none => none
  | some i => tx.witnesses[i]?

/-- Extract `WitnessArgs.lock` for the current lock script group. -/
def Transaction.groupLockBytes? (tx : Transaction) (script : Script) : Option Bytes :=
  match tx.groupWitness? script with
  | none => none
  | some w => w.args.lock

/-- Extract `WitnessArgs.inputType` for a type script group. -/
def Transaction.groupInputTypeBytes? (tx : Transaction) (script : Script) : Option Bytes :=
  match tx.typeGroupWitness? script with
  | none => none
  | some w => w.args.inputType

/-- Sum of input cell capacities as `Nat`. -/
def Transaction.inputsCapacityNat (tx : Transaction) : Nat :=
  tx.inputCells.foldl (fun acc c => acc + c.capacity.toNat) 0

/-- Sum of output cell capacities as `Nat`. -/
def Transaction.outputsCapacityNat (tx : Transaction) : Nat :=
  tx.outputs.foldl (fun acc c => acc + c.capacity.toNat) 0

/-- CKB fee non-negativity: outputs capacity ≤ inputs capacity. -/
def Transaction.capacityConserved (tx : Transaction) : Prop :=
  tx.outputsCapacityNat ≤ tx.inputsCapacityNat

end CkbTxFormal
