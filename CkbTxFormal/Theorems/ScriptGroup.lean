import CkbTxFormal.Transaction

/-!
# Script-group theorems for the CKB transaction model

Facts the lock relies on: grouping by equal lock script, and that
unlock reads the witness at the first group input index
(community-scripts / docs/advanced.md).
-/

namespace CkbTxFormal

theorem Script.sameGroup_refl (s : Script) : s.sameGroup s = true := by
  simp [Script.sameGroup]

theorem Script.sameGroup_symm (a b : Script)
    (h : a.sameGroup b = true) : b.sameGroup a = true := by
  simp [Script.sameGroup, Bool.and_eq_true, beq_iff_eq] at h ⊢
  exact ⟨⟨h.1.1.symm, h.1.2.symm⟩, h.2.symm⟩

theorem Script.sameGroup_trans (a b c : Script)
    (hab : a.sameGroup b = true) (hbc : b.sameGroup c = true) :
    a.sameGroup c = true := by
  simp [Script.sameGroup, Bool.and_eq_true, beq_iff_eq] at hab hbc ⊢
  exact ⟨⟨hab.1.1.trans hbc.1.1, hab.1.2.trans hbc.1.2⟩, hab.2.trans hbc.2⟩

theorem groupWitness_none_of_empty_group (tx : Transaction) (script : Script)
    (h : tx.lockGroupIndices script = []) :
    tx.groupWitness? script = none := by
  simp [Transaction.groupWitness?, Transaction.firstGroupIndex?, h]

theorem groupWitness_at_first_index
    (tx : Transaction) (script : Script) (i : Nat)
    (hf : tx.firstGroupIndex? script = some i) :
    tx.groupWitness? script = tx.witnesses[i]? := by
  simp [Transaction.groupWitness?, hf]

theorem groupLockBytes_at_first_index
    (tx : Transaction) (script : Script) (i : Nat) (w : Witness)
    (hf : tx.firstGroupIndex? script = some i)
    (hw : tx.witnesses[i]? = some w) :
    tx.groupLockBytes? script = w.args.lock := by
  simp [Transaction.groupLockBytes?, Transaction.groupWitness?, hf, hw]

theorem firstGroupIndex_mem_of_nonempty
    (tx : Transaction) (script : Script) (x : Nat) (xs : List Nat)
    (h : tx.lockGroupIndices script = x :: xs) :
    tx.firstGroupIndex? script = some x ∧ x ∈ tx.lockGroupIndices script := by
  simp [Transaction.firstGroupIndex?, h]

end CkbTxFormal
