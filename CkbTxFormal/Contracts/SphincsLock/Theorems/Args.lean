import CkbTxFormal.Contracts.SphincsLock.Unlock

/-!
# Script args theorems (error 104 / 105)
-/

namespace CkbTxFormal.Contracts.SphincsLock

theorem reject_args_len (i : UnlockInput)
    (h : argsLenOk i.script.args = false) :
    unlock i = .reject .args := by
  unfold unlock
  simp [h]

theorem argsLenOk_iff (args : Bytes) :
    argsLenOk args = true ↔ args.length = 32 := by
  simp [argsLenOk, decide_eq_true_eq]

theorem reject_multisig_hash
    (i : UnlockInput) (w : WitnessLock)
    (hw : i.witnessLock = some w)
    (hargs : argsLenOk i.script.args = true)
    (hh : MultisigHeader.check w.header = none)
    (hlen : w.entries.length = w.header.n)
    (hsig : w.sigCount = w.header.m)
    (hfirst : firstRSigned w = true)
    (hparam : paramsAndLensOk w = true)
    (hmismatch : argsHashOk i.script.args w = false) :
    unlock i = .reject .multisigHash := by
  unfold unlock
  have hne : ¬ (w.entries.length ≠ w.header.n) := by simp [hlen]
  have hns : ¬ (w.sigCount ≠ w.header.m) := by simp [hsig]
  simp [hargs, hw, hh, hne, hns, hfirst, hparam, hmismatch]

end CkbTxFormal.Contracts.SphincsLock
