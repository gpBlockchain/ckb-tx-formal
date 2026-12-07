import CkbTxFormal.Contracts.NervosDao.Theorems.Fixtures

/-!
# Interest formula / lock-period helper theorems
-/

namespace CkbTxFormal.Contracts.NervosDao

open CkbTxFormal

theorem deposited_epochs_exact_boundary :
    depositedEpochs depositEpoch withdrawEpoch = 180 := by
  native_decide

theorem lock_epochs_one_period :
    lockEpochs 180 = 180 := by
  native_decide

theorem lock_epochs_rounds_up :
    lockEpochs 181 = 360 := by
  native_decide

theorem since_lock_ok_at_boundary :
    sinceLockPeriodOk goodSince depositEpoch withdrawEpoch = none := by
  native_decide

theorem since_lock_rejects_relative :
    sinceLockPeriodOk badSinceRelative depositEpoch withdrawEpoch =
      some .incorrectSince := by
  native_decide

theorem extract_ar_from_header :
    depositHdr.ar? = some daoAR0 := by
  native_decide

theorem args_ok_empty :
    argsOk daoScript = true := by
  native_decide

theorem args_reject_nonempty :
    argsOk { daoScript with args := [0] } = false := by
  native_decide

theorem epoch_after_requires_progress :
    epochAfter depositEpoch depositEpoch = false := by
  native_decide

theorem epoch_after_withdraw :
    epochAfter depositEpoch withdrawEpoch = true := by
  native_decide

end CkbTxFormal.Contracts.NervosDao
