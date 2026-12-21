// Plain-English statechart view for CkbTxFormal NervosDao theorems.
// Strictly preserves soundness: never hides targets, native_decide nodes, sorry, or axioms.

export const title = {
  lemmas: "CKB Nervos DAO - Lemma Dependency and Trust Audit",
  proof: "CKB Nervos DAO - Proof Tree",
};

const LEMMA_LABELS = {
  // Upgraded concrete theorems (Accept / Reject)
  "CkbTxFormal.Contracts.NervosDao.accept_phase2":
    "accept_phase2: Valid Phase-2 withdraw transaction is accepted (kernel decide)",
  "CkbTxFormal.Contracts.NervosDao.reject_phase2_since_before_minimal":
    "reject_phase2_since_before_minimal: Since before 180-epoch lock returns incorrectSince (kernel decide)",
  "CkbTxFormal.Contracts.NervosDao.reject_output_capacity_exceeds_max":
    "reject_output_capacity_exceeds_max: Output over AR max withdraw returns incorrectCapacity (kernel decide)",
  "CkbTxFormal.deposit_data_zeros":
    "deposit_data_zeros: 8-byte all-zero DAO cell satisfies isDaoDeposit",

  // Universal (forall) theorems & helper lemmas
  "CkbTxFormal.Contracts.NervosDao.argsOk_eq_false_of_ne_nil":
    "argsOk_eq_false_of_ne_nil: Non-empty script args make argsOk false",
  "CkbTxFormal.Contracts.NervosDao.verify_reject_nonempty_args":
    "verify_reject_nonempty_args: Any tx with non-empty DAO args is rejected",
  "CkbTxFormal.Contracts.NervosDao.verify_reject_non_dao_script":
    "verify_reject_non_dao_script: Any tx with non-DAO script is rejected",
  "CkbTxFormal.Contracts.NervosDao.validateNewDepositOutput_reject_bad_len":
    "validateNewDepositOutput_reject_bad_len: Non-8-byte deposit output rejected",
  "CkbTxFormal.Contracts.NervosDao.validateNewDepositOutput_reject_nonzero":
    "validateNewDepositOutput_reject_nonzero: Non-zero deposit output data rejected",
  "CkbTxFormal.Contracts.NervosDao.validateNewDepositOutput_eq_none_iff":
    "validateNewDepositOutput_eq_none_iff: New deposit accepted iff 8-byte zero data",
  "CkbTxFormal.Contracts.NervosDao.validateOutput_reject_forged_deposit":
    "validateOutput_reject_forged_deposit: Non-phase-1 DAO output with nonzero data rejected",
  "CkbTxFormal.Contracts.NervosDao.validateWithdrawingCell_eq_none_iff":
    "validateWithdrawingCell_eq_none_iff: Phase-1 output iff DAO type, equal cap, deposit block",
  "CkbTxFormal.Contracts.NervosDao.validateInput_phase1_implies_output_binding":
    "validateInput_phase1_implies_output_binding: Phase-1 input enforces zero interest and output binding",
  "CkbTxFormal.Contracts.NervosDao.depositedEpochs_pos_of_epochAfter":
    "depositedEpochs_pos_of_epochAfter: epochAfter implies depositedEpochs >= 1",
  "CkbTxFormal.Contracts.NervosDao.lockEpochs_dvd_180":
    "lockEpochs_dvd_180: lockEpochs is always a multiple of 180",
  "CkbTxFormal.Contracts.NervosDao.lockEpochs_ge_180_of_pos":
    "lockEpochs_ge_180_of_pos: Positive depositedEpochs implies lockEpochs >= 180",
  "CkbTxFormal.Contracts.NervosDao.lockEpochs_ge_deposited":
    "lockEpochs_ge_deposited: lockEpochs never rounds below depositedEpochs",
  "CkbTxFormal.Contracts.NervosDao.lockEpochs_positive_multiple_of_180":
    "lockEpochs_positive_multiple_of_180: Valid epochs enforce >= 180 multiple lock period",
  "CkbTxFormal.Contracts.NervosDao.sinceLockPeriodOk_reject_non_absolute_epoch":
    "sinceLockPeriodOk_reject_non_absolute_epoch: Non-absolute-epoch since rejected",
  "CkbTxFormal.Contracts.NervosDao.sinceLockPeriodOk_reject_before_minimal":
    "sinceLockPeriodOk_reject_before_minimal: Since before minimalSinceEpoch rejected",
  "CkbTxFormal.Contracts.NervosDao.phase2Capacity_reject_header_dep_mismatch":
    "phase2Capacity_reject_header_dep_mismatch: Header-dep block mismatch rejected",
  "CkbTxFormal.Contracts.NervosDao.phase2Capacity_reject_since_before_minimal":
    "phase2Capacity_reject_since_before_minimal: Phase-2 early since returns incorrectSince",
  "CkbTxFormal.Contracts.NervosDao.loopFuel_accept_implies_capacity_bound":
    "loopFuel_accept_implies_capacity_bound: Loop invariant bounding remaining outputs <= inputs",
  "CkbTxFormal.Contracts.NervosDao.verify_accept_implies_no_over_issuance":
    "verify_accept_implies_no_over_issuance: Accepted tx satisfies outputsCap <= validatedInputsCap",
  "CkbTxFormal.Contracts.NervosDao.loopFuel_accept_implies_new_dao_output_valid":
    "loopFuel_accept_implies_new_dao_output_valid: Loop invariant enforcing new DAO outputs are zero",
  "CkbTxFormal.Contracts.NervosDao.verify_accept_implies_new_dao_output_zero_data":
    "verify_accept_implies_new_dao_output_zero_data: Accepted tx forces non-phase-1 DAO outputs to 8-byte zero",
};

export function lemma(info) {
  if (info.name in LEMMA_LABELS) {
    return LEMMA_LABELS[info.name];
  }
  if (info.name.includes("native_decide")) {
    return "native_decide native evaluation axiom";
  }
  return undefined;
}

export function group(info) {
  if (info.name === "CkbTxFormal.Contracts.NervosDao.Theorems.Universal") {
    return "NervosDao Universal (forall) Theorems";
  }
  if (info.name === "CkbTxFormal.Contracts.NervosDao.Theorems.Accept") {
    return "NervosDao Accept Theorems";
  }
  if (info.name === "CkbTxFormal.Contracts.NervosDao.Theorems.Reject") {
    return "NervosDao Reject Theorems";
  }
  if (info.name === "CkbTxFormal.Dao") {
    return "CKB DAO Core Model";
  }
  return undefined;
}

export function branch(info) {
  if (info.isRoot && info.tactics && info.tactics.some((t) => t.includes("native_decide"))) {
    return {
      label: "Decide goal via native_decide",
      detail: "Evaluated by native compiler (outside Lean kernel)",
    };
  }
  if (info.isRoot && info.tactics && info.tactics.some((t) => t === "decide")) {
    return {
      label: "Decide goal in Lean kernel (decide)",
      detail: "Kernel-checked reduction (standard axioms only)",
    };
  }
  if (info.isRoot && info.tactics && info.tactics.some((t) => t.includes("simp"))) {
    return {
      label: "Unfold definitions and close via simp",
      detail: "Kernel-checked proof (standard axioms only)",
    };
  }
  return undefined;
}
