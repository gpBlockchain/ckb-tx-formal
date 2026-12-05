import CkbTxFormal.Contracts.SphincsLock.Unlock

/-!
# Header encoding theorems (error **103 ENCODING**)
-/

namespace CkbTxFormal.Contracts.SphincsLock

theorem reject_S_ne_reserved (i : UnlockInput) (w : WitnessLock)
    (hw : i.witnessLock = some w)
    (hargs : argsLenOk i.script.args = true)
    (hs : w.header.s ≠ reservedS) :
    unlock i = .reject .encoding := by
  unfold unlock
  simp [hargs, hw, MultisigHeader.check, hs]

theorem reject_N_zero (i : UnlockInput) (w : WitnessLock)
    (hw : i.witnessLock = some w)
    (hargs : argsLenOk i.script.args = true)
    (hs : w.header.s = reservedS)
    (hn : w.header.n = 0) :
    unlock i = .reject .encoding := by
  unfold unlock
  simp [hargs, hw, MultisigHeader.check, hs, hn]

theorem reject_M_zero (i : UnlockInput) (w : WitnessLock)
    (hw : i.witnessLock = some w)
    (hargs : argsLenOk i.script.args = true)
    (hs : w.header.s = reservedS)
    (hn : w.header.n ≠ 0)
    (hm : w.header.m = 0) :
    unlock i = .reject .encoding := by
  unfold unlock
  simp [hargs, hw, MultisigHeader.check, hs, hn, hm]

theorem reject_M_gt_N (i : UnlockInput) (w : WitnessLock)
    (hw : i.witnessLock = some w)
    (hargs : argsLenOk i.script.args = true)
    (hs : w.header.s = reservedS)
    (hn : w.header.n ≠ 0)
    (hm0 : w.header.m ≠ 0)
    (hm : w.header.m > w.header.n) :
    unlock i = .reject .encoding := by
  unfold unlock
  simp [hargs, hw, MultisigHeader.check, hs, hn, hm0, hm]

theorem reject_R_gt_M (i : UnlockInput) (w : WitnessLock)
    (hw : i.witnessLock = some w)
    (hargs : argsLenOk i.script.args = true)
    (hs : w.header.s = reservedS)
    (hn : w.header.n ≠ 0)
    (hm0 : w.header.m ≠ 0)
    (hmn : ¬ (w.header.m > w.header.n))
    (hr : w.header.r > w.header.m) :
    unlock i = .reject .encoding := by
  unfold unlock
  simp [hargs, hw, MultisigHeader.check, hs, hn, hm0, hmn, hr]

theorem check_none_of_valid (h : MultisigHeader) (v : MultisigHeader.Valid h) :
    MultisigHeader.check h = none := by
  unfold MultisigHeader.check
  have hs : ¬ (h.s ≠ reservedS) := fun hne => hne v.s_ok
  have hn : ¬ (h.n = 0) := Nat.ne_of_gt v.n_pos
  have hm0 : ¬ (h.m = 0) := Nat.ne_of_gt v.m_pos
  have hmn : ¬ (h.m > h.n) := Nat.not_lt.mpr v.m_le_n
  have hr : ¬ (h.r > h.m) := Nat.not_lt.mpr v.r_le_m
  simp [hs, hn, hm0, hmn, hr]

theorem valid_of_check_none (h : MultisigHeader)
    (hc : MultisigHeader.check h = none) : MultisigHeader.Valid h := by
  unfold MultisigHeader.check at hc
  by_cases hseq : h.s = reservedS
  · by_cases hn0 : h.n = 0
    · simp [show ¬ (h.s ≠ reservedS) from fun hne => hne hseq, hn0] at hc
    · by_cases hmz : h.m = 0
      · simp [show ¬ (h.s ≠ reservedS) from fun hne => hne hseq, hn0, hmz] at hc
      · by_cases hgt : h.m > h.n
        · simp [show ¬ (h.s ≠ reservedS) from fun hne => hne hseq, hn0, hmz, hgt] at hc
        · by_cases hrgt : h.r > h.m
          · simp [show ¬ (h.s ≠ reservedS) from fun hne => hne hseq, hn0, hmz, hgt, hrgt] at hc
          · exact {
              s_ok := hseq
              n_pos := Nat.pos_of_ne_zero hn0
              m_pos := Nat.pos_of_ne_zero hmz
              m_le_n := Nat.le_of_not_gt hgt
              r_le_m := Nat.le_of_not_gt hrgt
            }
  · simp [hseq] at hc

theorem check_none_iff_valid (h : MultisigHeader) :
    MultisigHeader.check h = none ↔ Nonempty (MultisigHeader.Valid h) := by
  constructor
  · intro hc; exact ⟨valid_of_check_none h hc⟩
  · intro ⟨v⟩; exact check_none_of_valid h v

end CkbTxFormal.Contracts.SphincsLock
