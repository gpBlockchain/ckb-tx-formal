import CkbTxFormal.Cell
import CkbTxFormal.Header
import CkbTxFormal.Since

/-!
# CKB transaction structure (framework)

Raw fields follow RFC 0022: `version`, `cell_deps`, `header_deps`, `inputs`,
`outputs`, `outputs_data`, `witnesses`. Resolved `inputCells` are the VM view
of inputs (not on the wire).

`since` on each input is verified via `CkbTxFormal.Since` against a
`ChainContext` (consensus, not lock-script).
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

/-- Abstract CKB transaction.
    `expandedCellDeps` is a statement-level hook for post–dep-group expansion;
    if empty, `effectiveCellDeps` falls back to `cellDeps` (see LIMITATIONS). -/
structure Transaction where
  version     : UInt32 := 0
  cellDeps    : List CellDep := []
  headerDeps  : List Hash32 := []
  inputs      : List CellInput
  outputs     : List CellOutput
  outputsData : List Bytes := []
  witnesses   : List Witness
  /-- Resolved input cells (same length as `inputs`). -/
  inputCells  : List Cell
  /-- Optional post-expansion deps (dep_group members inlined). -/
  expandedCellDeps : List CellDep := []
  deriving Repr

def Transaction.effectiveCellDeps (tx : Transaction) : List CellDep :=
  if tx.expandedCellDeps.isEmpty then tx.cellDeps else tx.expandedCellDeps

def Transaction.inputsResolved (tx : Transaction) : Prop :=
  tx.inputs.length = tx.inputCells.length

/-- RFC 0022: `outputs_data` is parallel to `outputs`. -/
def Transaction.outputsDataLenOk (tx : Transaction) : Prop :=
  tx.outputs.length = tx.outputsData.length

def Transaction.indexedInputs (tx : Transaction) : List (Nat × Cell) :=
  List.enum tx.inputCells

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

/-- Consensus since check for all inputs. -/
def Transaction.sinceValid (tx : Transaction) (ctx : ChainContext) : Bool :=
  txSinceValid tx.inputs ctx

/-- Base well-formedness used as a foundation for contract instances.
    Does **not** run lock/type scripts. -/
structure Transaction.WellFormed (tx : Transaction) (ctx : ChainContext) : Prop where
  inputs_resolved : tx.inputsResolved
  outputs_data_len : tx.outputsDataLenOk
  capacity_ok : tx.capacityConserved
  since_ok : tx.sinceValid ctx = true

end CkbTxFormal
