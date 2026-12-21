import CkbTxFormal.Contracts.NervosDao.Theorems.Fixtures

/-!
# Acceptance theorems for Nervos DAO type script
-/

namespace CkbTxFormal.Contracts.NervosDao

open CkbTxFormal

theorem accept_deposit_only :
    verify (mkInput daoScript depositOnlyTx depositOnlyEnv) = .accept := by
  decide

theorem accept_phase1 :
    verify (mkInput daoScript phase1Tx phase1Env) = .accept := by
  decide

theorem accept_phase2 :
    verify (mkInput daoScript phase2Tx phase2Env) = .accept := by
  decide

theorem typeContract_accept_phase1 :
    (typeContract phase1Env).run daoScript phase1Tx = .accept := by
  decide

theorem maximum_withdraw_phase2_cell :
    maxWithdrawFromHeaders withdrawingCell depositHdr withdrawHdr =
      maximumWithdrawCapacity? daoCellCap.toNat withdrawingCell.occupiedBytes
        (daoAR0 + 1000) daoAR0 := by
  decide

theorem compensation_phase2_some :
    (daoCompensation? phase2Tx phase2Env).isSome = true := by
  decide

end CkbTxFormal.Contracts.NervosDao
