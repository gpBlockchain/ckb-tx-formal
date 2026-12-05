import CkbTxFormal.Since

/-!
# Median-time theorems
-/

namespace CkbTxFormal

theorem median_time_block_count : MEDIAN_TIME_BLOCK_COUNT = 37 := rfl

theorem median_empty : medianTimestamp [] = none := rfl

theorem median_singleton : medianTimestamp [10] = some 10 := by native_decide

theorem median_three : medianTimestamp [3, 1, 2] = some 2 := by native_decide

theorem median_window_takes_last_37 :
    medianTimeFromHeaderTimestamps (List.range 40) =
      medianTimestamp (List.range 40 |>.drop 3) := by
  native_decide

theorem chainContext_from_timestamps :
    (ChainContext.fromTipAndCommits 100 epoch0 [5, 9, 7] []).isSome = true := by
  native_decide

theorem chainContext_median_value :
    (ChainContext.fromTipAndCommits 100 epoch0 [5, 9, 7] []).map
      (·.targetMedianTime) = some 7 := by
  native_decide

end CkbTxFormal
