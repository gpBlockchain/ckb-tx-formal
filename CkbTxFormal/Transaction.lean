import CkbTxFormal.Cell
import CkbTxFormal.Header
import CkbTxFormal.Since
import CkbTxFormal.Capacity

/-!
# CKB transaction structure (framework)

Raw fields follow RFC 0022. `since` via `CkbTxFormal.Since`. Occupied capacity
via `CkbTxFormal.Capacity`. Dep-group expansion via `CkbTxFormal.DepGroup`
(fills / checks `expandedCellDeps`).
-/

namespace CkbTxFormal

structure WitnessArgs where
  lock       : Option Bytes := none
  inputType  : Option Bytes := none
  outputType : Option Bytes := none
  deriving Repr

structure Witness where
  args : WitnessArgs
  deriving Repr

inductive DepType where
  | code
  | depGroup
  deriving DecidableEq, Repr

structure CellDep where
  outPoint : OutPoint
  depType  : DepType := .code
  deriving Repr

structure Transaction where
  version     : UInt32 := 0
  cellDeps    : List CellDep := []
  headerDeps  : List Hash32 := []
  inputs      : List CellInput
  outputs     : List CellOutput
  outputsData : List Bytes := []
  witnesses   : List Witness
  inputCells  : List Cell
  expandedCellDeps : List CellDep := []
  deriving Repr

def Transaction.effectiveCellDeps (tx : Transaction) : List CellDep :=
  if tx.expandedCellDeps.isEmpty then tx.cellDeps else tx.expandedCellDeps

def Transaction.inputsResolved (tx : Transaction) : Prop :=
  tx.inputs.length = tx.inputCells.length

def Transaction.outputsDataLenOk (tx : Transaction) : Prop :=
  tx.outputs.length = tx.outputsData.length

def Transaction.indexedInputs (tx : Transaction) : List (Nat × Cell) :=
  tx.inputCells.zipIdx.map fun (c, i) => (i, c)

def Transaction.lockGroupIndices (tx : Transaction) (script : Script) : List Nat :=
  (tx.indexedInputs.filter (fun (_, c) => c.lock.sameGroup script)).map (·.1)

def Transaction.typeGroupIndices (tx : Transaction) (script : Script) : List Nat :=
  (tx.indexedInputs.filter fun (_, c) =>
    match c.typeScript with
    | some t => t.sameGroup script
    | none => false).map (·.1)

def Transaction.firstGroupIndex? (tx : Transaction) (script : Script) : Option Nat :=
  (tx.lockGroupIndices script).head?

def Transaction.firstTypeGroupIndex? (tx : Transaction) (script : Script) : Option Nat :=
  (tx.typeGroupIndices script).head?

def Transaction.groupWitness? (tx : Transaction) (script : Script) : Option Witness :=
  match tx.firstGroupIndex? script with
  | none => none
  | some i => tx.witnesses[i]?

def Transaction.typeGroupWitness? (tx : Transaction) (script : Script) : Option Witness :=
  match tx.firstTypeGroupIndex? script with
  | none => none
  | some i => tx.witnesses[i]?

def Transaction.groupLockBytes? (tx : Transaction) (script : Script) : Option Bytes :=
  match tx.groupWitness? script with
  | none => none
  | some w => w.args.lock

def Transaction.groupInputTypeBytes? (tx : Transaction) (script : Script) : Option Bytes :=
  match tx.typeGroupWitness? script with
  | none => none
  | some w => w.args.inputType

def Transaction.inputsCapacityNat (tx : Transaction) : Nat :=
  tx.inputCells.foldl (fun acc c => acc + c.capacity.toNat) 0

def Transaction.outputsCapacityNat (tx : Transaction) : Nat :=
  tx.outputs.foldl (fun acc c => acc + c.capacity.toNat) 0

def Transaction.capacityConserved (tx : Transaction) : Prop :=
  tx.outputsCapacityNat ≤ tx.inputsCapacityNat

def Transaction.sinceValid (tx : Transaction) (ctx : ChainContext) : Bool :=
  txSinceValid tx.inputs ctx

def Transaction.outputsOccupiedOk (tx : Transaction) : Bool :=
  outputsCapacitySufficient tx.outputs

/-- Base well-formedness (no lock/type script execution).
    Optional DAO compensation: use `capacityOkWithDao` from `Dao.lean` when
    phase-2 withdrawals claim secondary issuance. -/
structure Transaction.WellFormed (tx : Transaction) (ctx : ChainContext) : Prop where
  inputs_resolved : tx.inputsResolved
  outputs_data_len : tx.outputsDataLenOk
  capacity_ok : tx.capacityConserved
  occupied_ok : tx.outputsOccupiedOk = true
  since_ok : tx.sinceValid ctx = true

end CkbTxFormal
