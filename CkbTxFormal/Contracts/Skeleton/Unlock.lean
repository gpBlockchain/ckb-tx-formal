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

end CkbTxFormal.Contracts.Skeleton
