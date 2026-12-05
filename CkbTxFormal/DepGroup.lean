import CkbTxFormal.Transaction

/-!
# Cell dep_group expansion

After molecule `OutPointVec` decode, members expand to `code` deps.
-/

namespace CkbTxFormal

inductive DepGroupError where
  | missingCell
  | emptyGroup
  deriving DecidableEq, Repr

abbrev DepGroupLookup := OutPoint → Option (List OutPoint)

def expandCellDep (dep : CellDep) (lookup : DepGroupLookup) :
    Except DepGroupError (List CellDep) :=
  match dep.depType with
  | .code => .ok [dep]
  | .depGroup =>
    match lookup dep.outPoint with
    | none => .error .missingCell
    | some members =>
      if members.isEmpty then .error .emptyGroup
      else
        .ok (members.map fun op => { outPoint := op, depType := .code })

def expandCellDeps (deps : List CellDep) (lookup : DepGroupLookup) :
    Except DepGroupError (List CellDep) :=
  deps.foldlM (fun acc dep =>
    match expandCellDep dep lookup with
    | .error e => .error e
    | .ok xs => .ok (acc ++ xs)) []

def Transaction.depsExpansionOk (tx : Transaction) (lookup : DepGroupLookup) : Prop :=
  match expandCellDeps tx.cellDeps lookup with
  | .error _ => False
  | .ok xs => tx.expandedCellDeps = xs

def op0 : OutPoint := ⟨Hash32.zero, 0⟩
def op1 : OutPoint := ⟨Hash32.zero, 1⟩
def op2 : OutPoint := ⟨Hash32.zero, 2⟩

theorem expand_code_idemp :
    expandCellDep { outPoint := op0, depType := .code } (fun _ => none) =
      .ok [{ outPoint := op0, depType := .code }] := rfl

theorem expand_depGroup_missing_fails :
    expandCellDep { outPoint := op0, depType := .depGroup }
      (fun _ => none) = .error .missingCell := rfl

theorem expand_depGroup_empty_fails :
    expandCellDep { outPoint := op0, depType := .depGroup }
      (fun _ => some ([] : List OutPoint)) = .error .emptyGroup := by
  simp [expandCellDep]

theorem expand_depGroup_members :
    expandCellDep { outPoint := op0, depType := .depGroup }
      (fun _ => some [op1, op2]) =
      .ok [{ outPoint := op1, depType := .code },
           { outPoint := op2, depType := .code }] := by
  simp [expandCellDep]

end CkbTxFormal
