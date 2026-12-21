// Plain-English statechart view for the CkbTxFormal Skeleton template.
// Strictly preserves soundness: never hides targets, native computation nodes, sorry, or axioms.
// ASCII labels only.

export const title = {
  lemmas: "CkbTxFormal Skeleton Template - Lemma Dependency and Trust Audit",
  proof: "CkbTxFormal Skeleton Template - Proof Tree",
};

const LEMMA_LABELS = {
  "CkbTxFormal.Contracts.Skeleton.alwaysSuccess_accepts":
    "alwaysSuccess_accepts: For any context, AlwaysSuccess accepts",
  "CkbTxFormal.Contracts.Skeleton.alwaysFail_rejects":
    "alwaysFail_rejects: For any context, AlwaysFail rejects with failed",
  "CkbTxFormal.Contracts.Skeleton.alwaysSuccess_run_empty":
    "alwaysSuccess_run_empty: Empty context is accepted by AlwaysSuccess",
  "CkbTxFormal.Contracts.Skeleton.alwaysFail_run_empty":
    "alwaysFail_run_empty: Empty context is rejected by AlwaysFail",
  "CkbTxFormal.Contracts.Skeleton.alwaysSuccess_run_forall":
    "alwaysSuccess_run_forall: For any script and tx, AlwaysSuccess accepts",
  "CkbTxFormal.Contracts.Skeleton.alwaysFail_run_forall":
    "alwaysFail_run_forall: For any script and tx, AlwaysFail rejects with failed",
  "CkbTxFormal.Contracts.Skeleton.alwaysSuccess_never_rejects":
    "alwaysSuccess_never_rejects: AlwaysSuccess never rejects",
  "CkbTxFormal.Contracts.Skeleton.alwaysFail_never_accepts":
    "alwaysFail_never_accepts: AlwaysFail never accepts",
  "CkbTxFormal.Contracts.Skeleton.alwaysSuccess_run_empty_decide":
    "alwaysSuccess_run_empty_decide: Empty context accepted (kernel decide fixture)",
  "CkbTxFormal.Contracts.Skeleton.alwaysFail_run_empty_decide":
    "alwaysFail_run_empty_decide: Empty context rejected (kernel decide fixture)",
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
  if (info.name === "CkbTxFormal.Contracts.Skeleton.Unlock") {
    return "Skeleton Template Locks";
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
  return undefined;
}
