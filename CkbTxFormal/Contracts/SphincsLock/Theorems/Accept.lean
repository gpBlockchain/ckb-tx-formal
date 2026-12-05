import CkbTxFormal.Contracts.SphincsLock.Unlock

/-!
# Acceptance theorem

A well-formed spend with valid (axiomatized) signatures is accepted.
SPHINCS+ correctness itself is assumed via `UnlockInput.allSigsValid`.
-/

namespace CkbTxFormal.Contracts.SphincsLock

structure WellFormedSpend (i : UnlockInput) where
  args_ok : argsLenOk i.script.args = true
  witness : WitnessLock
  has_witness : i.witnessLock = some witness
  header_ok : MultisigHeader.check witness.header = none
  entries_len : witness.entries.length = witness.header.n
  sig_count : witness.sigCount = witness.header.m
  first_r : firstRSigned witness = true
  params : paramsAndLensOk witness = true
  args_hash : argsHashOk i.script.args witness = true
  message_ok : i.messageOk = true
  sigs_ok : i.allSigsValid = true

/-- End theorem: well-formed spend with valid signatures is accepted. Fully proved. -/
theorem unlock_accepts_well_formed (i : UnlockInput) (w : WellFormedSpend i) :
    unlock i = .accept := by
  unfold unlock
  have hne : ¬ (w.witness.entries.length ≠ w.witness.header.n) := by simp [w.entries_len]
  have hns : ¬ (w.witness.sigCount ≠ w.witness.header.m) := by simp [w.sig_count]
  simp [w.args_ok, w.has_witness, w.header_ok, hne, hns,
        w.first_r, w.params, w.args_hash, w.message_ok, w.sigs_ok]

theorem reject_message
    (i : UnlockInput) (w : WitnessLock)
    (hw : i.witnessLock = some w)
    (hargs : argsLenOk i.script.args = true)
    (hh : MultisigHeader.check w.header = none)
    (hlen : w.entries.length = w.header.n)
    (hsig : w.sigCount = w.header.m)
    (hfirst : firstRSigned w = true)
    (hparam : paramsAndLensOk w = true)
    (hhash : argsHashOk i.script.args w = true)
    (hmsg : i.messageOk = false) :
    unlock i = .reject .message := by
  unfold unlock
  have hne : ¬ (w.entries.length ≠ w.header.n) := by simp [hlen]
  have hns : ¬ (w.sigCount ≠ w.header.m) := by simp [hsig]
  simp [hargs, hw, hh, hne, hns, hfirst, hparam, hhash, hmsg]

theorem reject_leaf_verify
    (i : UnlockInput) (w : WitnessLock)
    (hw : i.witnessLock = some w)
    (hargs : argsLenOk i.script.args = true)
    (hh : MultisigHeader.check w.header = none)
    (hlen : w.entries.length = w.header.n)
    (hsig : w.sigCount = w.header.m)
    (hfirst : firstRSigned w = true)
    (hparam : paramsAndLensOk w = true)
    (hhash : argsHashOk i.script.args w = true)
    (hmsg : i.messageOk = true)
    (hbad : i.allSigsValid = false) :
    unlock i = .reject .leafVerify := by
  unfold unlock
  have hne : ¬ (w.entries.length ≠ w.header.n) := by simp [hlen]
  have hns : ¬ (w.sigCount ≠ w.header.m) := by simp [hsig]
  simp [hargs, hw, hh, hne, hns, hfirst, hparam, hhash, hmsg, hbad]

end CkbTxFormal.Contracts.SphincsLock
