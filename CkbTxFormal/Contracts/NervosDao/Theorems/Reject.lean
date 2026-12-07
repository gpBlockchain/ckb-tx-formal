import CkbTxFormal.Contracts.NervosDao.Theorems.Fixtures

/-!
# Rejection theorems for Nervos DAO type script
-/

namespace CkbTxFormal.Contracts.NervosDao

open CkbTxFormal

theorem reject_nonempty_args :
    let s : Script := { codeHash := daoCode, hashType := .type, args := [1] }
    verify (mkInput s depositOnlyTx depositOnlyEnv) =
      .reject .wrongNumberOfArguments := by
  native_decide

theorem reject_phase1_capacity_mismatch :
    let badOut : Cell := { withdrawingCell with capacity := daoCellCap + 1 }
    let tx : Transaction := { phase1Tx with outputs := [badOut], outputsData := [badOut.data] }
    verify (mkInput daoScript tx phase1Env) =
      .reject .invalidWithdrawingCell := by
  native_decide

theorem reject_phase1_wrong_block_number :
    let badOut : Cell := { withdrawingCell with data := u64ToBytesLE 99 }
    let tx : Transaction := { phase1Tx with outputs := [badOut], outputsData := [badOut.data] }
    verify (mkInput daoScript tx phase1Env) =
      .reject .invalidWithdrawingCell := by
  native_decide

theorem reject_phase2_missing_witness_index :
    let tx : Transaction :=
      { phase2Tx with witnesses := [{ args := { inputType := none } }] }
    verify (mkInput daoScript tx phase2Env) = .reject .encoding := by
  native_decide

theorem reject_phase2_bad_witness_length :
    let tx : Transaction :=
      { phase2Tx with witnesses := [{ args := { inputType := some [0, 1] } }] }
    verify (mkInput daoScript tx phase2Env) = .reject .encoding := by
  native_decide

theorem reject_phase2_wrong_deposit_block :
    let badCell : Cell := { withdrawingCell with data := u64ToBytesLE 99 }
    let tx : Transaction := { phase2Tx with inputCells := [badCell] }
    verify (mkInput daoScript tx phase2Env) =
      .reject .invalidWithdrawBlock := by
  native_decide

theorem reject_phase2_non_absolute_since :
    let tx : Transaction :=
      { phase2Tx with
          inputs := [{ previousOutput := ⟨Hash32.zero, 0⟩, since := badSinceRelative }] }
    verify (mkInput daoScript tx phase2Env) = .reject .incorrectSince := by
  native_decide

/-- Withdraw header epoch not strictly after deposit → `ERROR_INVALID_WITHDRAW_BLOCK`.
    (Once withdraw is after deposit, `dao.c` always rounds lock_epochs up to ≥ 180.) -/
theorem reject_phase2_withdraw_not_after_deposit :
    let earlyWithdraw : Header :=
      mkHeader hdrHash2 500 { number := 2, index := 50, length := 1000 } (daoAR0 + 1000)
    let env : DaoEnv := { phase2Env with inputHeaders := [earlyWithdraw] }
    verify (mkInput daoScript phase2Tx env) = .reject .invalidWithdrawBlock := by
  native_decide

theorem reject_phase2_since_before_minimal :
    let earlySince : UInt64 :=
      sinceAbsoluteEpoch { number := 100, index := 0, length := 1000 }
    let tx : Transaction :=
      { phase2Tx with
          inputs := [{ previousOutput := ⟨Hash32.zero, 0⟩, since := earlySince }] }
    verify (mkInput daoScript tx phase2Env) = .reject .incorrectSince := by
  native_decide

theorem reject_new_deposit_nonzero_data :
    let badDep : Cell := { depositCell with data := u64ToBytesLE 1 }
    let tx : Transaction :=
      { depositOnlyTx with outputs := [badDep], outputsData := [badDep.data] }
    verify (mkInput daoScript tx depositOnlyEnv) =
      .reject .newlyCreatedCell := by
  native_decide

theorem reject_output_capacity_exceeds_max :
    let fat : Cell := { capacity := 10000, lock := lockScript, data := [] }
    let tx : Transaction :=
      { phase2Tx with outputs := [fat], outputsData := [[]] }
    verify (mkInput daoScript tx phase2Env) =
      .reject .incorrectCapacity := by
  native_decide

theorem reject_header_deps_hash_mismatch :
    let env : DaoEnv :=
      { phase2Env with
          headerDeps := [mkHeader hdrHash9 10 depositEpoch daoAR0] }
    verify (mkInput daoScript phase2Tx env) = .reject .syscall := by
  native_decide

theorem reject_zero_deposit_ar :
    let badDep : Header :=
      { mkHeader hdrHash1 10 depositEpoch 0 with hash := depositHdr.hash }
    let env : DaoEnv := { phase2Env with headerDeps := [badDep] }
    verify (mkInput daoScript phase2Tx env) = .reject .overflow := by
  native_decide

end CkbTxFormal.Contracts.NervosDao
