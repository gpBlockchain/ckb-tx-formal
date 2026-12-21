// Plain-English statechart view for CkbTxFormal NervosDao theorems.
// Strictly preserves soundness: never hides targets, native_decide nodes, sorry, or axioms.

export const title = {
  lemmas: "CKB Nervos DAO - Lemma Dependency and Trust Audit",
  proof: "CKB Nervos DAO - Proof Tree",
};

const LEMMA_LABELS = {
  "CkbTxFormal.Contracts.NervosDao.accept_phase2":
    "accept_phase2: Valid Phase-2 withdraw transaction is accepted by Nervos DAO",
  "CkbTxFormal.Contracts.NervosDao.reject_phase2_since_before_minimal":
    "reject_phase2_since_before_minimal: Since before 180-epoch lock returns incorrectSince",
  "CkbTxFormal.Contracts.NervosDao.reject_output_capacity_exceeds_max":
    "reject_output_capacity_exceeds_max: Output over AR max withdraw returns incorrectCapacity",
  "CkbTxFormal.deposit_data_zeros":
    "deposit_data_zeros: 8-byte all-zero DAO cell satisfies isDaoDeposit",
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
  if (info.isRoot && info.tactics && info.tactics.some((t) => t.includes("simp"))) {
    return {
      label: "Unfold definitions and close via simp",
      detail: "Kernel-checked proof (standard axioms only)",
    };
  }
  return undefined;
}
