import CkbTxFormal.Contracts.SphincsLock.Unlock

/-!
# Witness / PWOS theorems (error 106)
-/

namespace CkbTxFormal.Contracts.SphincsLock

theorem reject_missing_witness (i : UnlockInput)
    (hargs : argsLenOk i.script.args = true)
    (hw : i.witnessLock = none) :
    unlock i = .reject .witness := by
  unfold unlock
  simp [hargs, hw]

theorem reject_entry_count_ne_N
    (i : UnlockInput) (w : WitnessLock)
    (hw : i.witnessLock = some w)
    (hargs : argsLenOk i.script.args = true)
    (hh : MultisigHeader.check w.header = none)
    (hlen : w.entries.length ≠ w.header.n) :
    unlock i = .reject .witness := by
  unfold unlock
  simp [hargs, hw, hh, hlen]

theorem reject_sig_count_ne_M
    (i : UnlockInput) (w : WitnessLock)
    (hw : i.witnessLock = some w)
    (hargs : argsLenOk i.script.args = true)
    (hh : MultisigHeader.check w.header = none)
    (hlen : w.entries.length = w.header.n)
    (hsig : w.sigCount ≠ w.header.m) :
    unlock i = .reject .witness := by
  unfold unlock
  have hne : ¬ (w.entries.length ≠ w.header.n) := by simp [hlen]
  simp [hargs, hw, hh, hne, hsig]

theorem reject_first_R_unsigned
    (i : UnlockInput) (w : WitnessLock)
    (hw : i.witnessLock = some w)
    (hargs : argsLenOk i.script.args = true)
    (hh : MultisigHeader.check w.header = none)
    (hlen : w.entries.length = w.header.n)
    (hsig : w.sigCount = w.header.m)
    (hfirst : firstRSigned w = false) :
    unlock i = .reject .witness := by
  unfold unlock
  have hne : ¬ (w.entries.length ≠ w.header.n) := by simp [hlen]
  have hns : ¬ (w.sigCount ≠ w.header.m) := by simp [hsig]
  simp [hargs, hw, hh, hne, hns, hfirst]

theorem reject_bad_params_or_lens
    (i : UnlockInput) (w : WitnessLock)
    (hw : i.witnessLock = some w)
    (hargs : argsLenOk i.script.args = true)
    (hh : MultisigHeader.check w.header = none)
    (hlen : w.entries.length = w.header.n)
    (hsig : w.sigCount = w.header.m)
    (hfirst : firstRSigned w = true)
    (hparam : paramsAndLensOk w = false) :
    unlock i = .reject .witness := by
  unfold unlock
  have hne : ¬ (w.entries.length ≠ w.header.n) := by simp [hlen]
  have hns : ¬ (w.sigCount ≠ w.header.m) := by simp [hsig]
  simp [hargs, hw, hh, hne, hns, hfirst, hparam]

end CkbTxFormal.Contracts.SphincsLock
