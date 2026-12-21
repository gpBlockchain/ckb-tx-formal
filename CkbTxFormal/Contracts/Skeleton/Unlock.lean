import CkbTxFormal.Contract

/-!
# Toy lock skeletons (framework demos)

Minimal second instances showing the framework is not sphincs-shaped:

* `AlwaysSuccess` — always `Verdict.accept`
* `AlwaysFail` — always `Verdict.reject .failed`

Not models of production on-chain scripts; only API illustrations.
-/

namespace CkbTxFormal.Contracts.Skeleton

/-- Toy error for AlwaysFail. -/
inductive FailError where
  | failed
  deriving DecidableEq, Repr, Inhabited

/-- Always-accept lock. -/
def alwaysSuccess : LockContract Empty where
  verify := fun _ => .accept

/-- Always-reject lock. -/
def alwaysFail : LockContract FailError where
  verify := fun _ => .reject .failed

/-- Empty dummy context for theorems (no cells). -/
def emptyCtx : ScriptContext where
  script := {
    codeHash := Hash32.zero
    hashType := .data1
    args := []
  }
  tx := {
    inputs := []
    outputs := []
    inputCells := []
    witnesses := []
  }

theorem alwaysSuccess_accepts (ctx : ScriptContext) :
    alwaysSuccess.verify ctx = Verdict.accept := rfl

theorem alwaysFail_rejects (ctx : ScriptContext) :
    alwaysFail.verify ctx = Verdict.reject FailError.failed := rfl

theorem alwaysSuccess_run_empty :
    alwaysSuccess.run emptyCtx.script emptyCtx.tx = .accept := rfl

theorem alwaysFail_run_empty :
    alwaysFail.run emptyCtx.script emptyCtx.tx = .reject .failed := rfl

/-! ## pstack-ready template theorems

Copy these patterns into a new contract instance:
* a universal (`∀`) safety theorem closed by `rfl` / `simp`, and
* a concrete fixture closed by pure-kernel `decide`.
Never use `sorry`, `admit`, or non-kernel evaluation tactics. -/

/-- Universal: for any script and any transaction, `AlwaysSuccess` accepts. -/
theorem alwaysSuccess_run_forall (script : Script) (tx : Transaction) :
    alwaysSuccess.run script tx = Verdict.accept := rfl

/-- Universal: for any script and any transaction, `AlwaysFail` rejects with `.failed`. -/
theorem alwaysFail_run_forall (script : Script) (tx : Transaction) :
    alwaysFail.run script tx = Verdict.reject FailError.failed := rfl

/-- Universal: `AlwaysSuccess` never rejects. -/
theorem alwaysSuccess_never_rejects (ctx : ScriptContext) :
    (alwaysSuccess.verify ctx).isAccept = true := rfl

/-- Universal: `AlwaysFail` never accepts. -/
theorem alwaysFail_never_accepts (ctx : ScriptContext) :
    (alwaysFail.verify ctx).isAccept = false := rfl

/-- Concrete fixture: empty context is accepted (kernel `decide`). -/
theorem alwaysSuccess_run_empty_decide :
    decide (alwaysSuccess.run emptyCtx.script emptyCtx.tx = Verdict.accept) = true := by
  decide

/-- Concrete fixture: empty context is rejected (kernel `decide`). -/
theorem alwaysFail_run_empty_decide :
    decide (alwaysFail.run emptyCtx.script emptyCtx.tx = Verdict.reject FailError.failed) = true := by
  decide

end CkbTxFormal.Contracts.Skeleton
