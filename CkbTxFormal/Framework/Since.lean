import CkbTxFormal.Since
import CkbTxFormal.Transaction

/-!
# Since theorems (RFC 0017)

Proved facts about decoding and absolute/relative block-number since.
-/

namespace CkbTxFormal

def epoch0 : Epoch := { number := 0, index := 0, length := 1 }

def commit0 : InputCommitInfo :=
  { blockNumber := 0, epoch := epoch0, timestamp := 0 }

def ctxBlock (n : Nat) : ChainContext :=
  { targetBlockNumber := n
    targetEpoch := epoch0
    targetMedianTime := 0
    inputCommits := [] }

theorem decode_zero_disabled :
    decodeSince 0 = SinceDecode.disabled := rfl

theorem sinceSatisfied_zero (ctx : ChainContext) (c : InputCommitInfo) :
    sinceSatisfied 0 ctx c = true := by
  simp [sinceSatisfied, decodeSince]

theorem txSinceValid_nil :
    txSinceValid [] (ctxBlock 0) = true := rfl

theorem decode_reserved_bits_invalid :
    decodeSince REMAIN_FLAGS_BITS = SinceDecode.invalid := by
  native_decide

theorem decode_metric_11_invalid :
    decodeSince METRIC_TYPE_FLAG_MASK = SinceDecode.invalid := by
  native_decide

theorem absolute_block_gt_target_rejected :
    sinceSatisfied (sinceAbsoluteBlock 10) (ctxBlock 5) commit0 = false := by
  native_decide

theorem absolute_block_le_target_accepted :
    sinceSatisfied (sinceAbsoluteBlock 5) (ctxBlock 5) commit0 = true := by
  native_decide

theorem relative_block_immature_rejected :
    let commit : InputCommitInfo :=
      { blockNumber := 10, epoch := epoch0, timestamp := 0 }
    sinceSatisfied (sinceRelativeBlock 10) (ctxBlock 15) commit = false := by
  native_decide

theorem relative_block_mature_accepted :
    let commit : InputCommitInfo :=
      { blockNumber := 10, epoch := epoch0, timestamp := 0 }
    sinceSatisfied (sinceRelativeBlock 10) (ctxBlock 20) commit = true := by
  native_decide

theorem flags_valid_zero : sinceFlagsValid 0 = true := by native_decide

theorem epoch_unpack_pack_roundtrip_small :
    Epoch.unpack (Epoch.pack { number := 3, index := 1, length := 4 }) =
      { number := 3, index := 1, length := 4 } := by
  native_decide

theorem epoch_le_refl_norm :
    Epoch.le { number := 5, index := 0, length := 1 }
             { number := 5, index := 0, length := 1 } = true := by
  native_decide

end CkbTxFormal
