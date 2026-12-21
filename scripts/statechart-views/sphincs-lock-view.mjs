// Plain-English statechart view for CkbTxFormal SphincsLock theorems.
// Strictly preserves soundness: never hides targets, native computation nodes, sorry, or axioms.
// ASCII labels only.

export const title = {
  lemmas: "CKB SphincsLock - Lemma Dependency and Trust Audit",
  proof: "CKB SphincsLock - Proof Tree",
};

const LEMMA_LABELS = {
  // ParamId.lean: parameter IDs, key / signature sizes, multisig flag encoding
  "CkbTxFormal.Contracts.SphincsLock.pkBytes_isSome_48":
    "pkBytes_isSome_48: Param ID 48 has a defined public-key size",
  "CkbTxFormal.Contracts.SphincsLock.pkBytes_isSome_59":
    "pkBytes_isSome_59: Param ID 59 has a defined public-key size",
  "CkbTxFormal.Contracts.SphincsLock.pkBytes_none_47":
    "pkBytes_none_47: Param ID 47 is unsupported (no public-key size)",
  "CkbTxFormal.Contracts.SphincsLock.pkBytes_none_60":
    "pkBytes_none_60: Param ID 60 is unsupported (no public-key size)",
  "CkbTxFormal.Contracts.SphincsLock.signBytes_sha2_128s":
    "signBytes_sha2_128s: SHA2-128s signature is 7856 bytes",
  "CkbTxFormal.Contracts.SphincsLock.signBytes_sha2_256f":
    "signBytes_sha2_256f: SHA2-256f signature is 49856 bytes",
  "CkbTxFormal.Contracts.SphincsLock.isValidParamId_48":
    "isValidParamId_48: Param ID 48 is valid",
  "CkbTxFormal.Contracts.SphincsLock.isValidParamId_59":
    "isValidParamId_59: Param ID 59 is valid",
  "CkbTxFormal.Contracts.SphincsLock.isValidParamId_47":
    "isValidParamId_47: Param ID 47 is invalid",
  "CkbTxFormal.Contracts.SphincsLock.constructFlag_sha2256s_unsigned":
    "constructFlag_sha2256s_unsigned: Param 53 unsigned encodes flag 0x6a (kernel decide)",
  "CkbTxFormal.Contracts.SphincsLock.constructFlag_sha2256s_signed":
    "constructFlag_sha2256s_signed: Param 53 signed encodes flag 0x6b (kernel decide)",
  "CkbTxFormal.Contracts.SphincsLock.flagToParamId_0x6a":
    "flagToParamId_0x6a: Flag 0x6a decodes to param 53 (kernel decide)",
  "CkbTxFormal.Contracts.SphincsLock.flagToParamId_0x6b":
    "flagToParamId_0x6b: Flag 0x6b decodes to param 53 (kernel decide)",
  "CkbTxFormal.Contracts.SphincsLock.hasSignature_0x6a":
    "hasSignature_0x6a: Flag 0x6a is unsigned (kernel decide)",
  "CkbTxFormal.Contracts.SphincsLock.hasSignature_0x6b":
    "hasSignature_0x6b: Flag 0x6b is signed (kernel decide)",

  // Error.lean
  "CkbTxFormal.Contracts.SphincsLock.ErrorCode.toNat_ofNat?":
    "ErrorCode.toNat_ofNat?: Every error code round-trips through its numeric code",

  // Theorems/Header.lean
  "CkbTxFormal.Contracts.SphincsLock.check_none_of_valid":
    "check_none_of_valid: A valid multisig header passes the header check",
  "CkbTxFormal.Contracts.SphincsLock.valid_of_check_none":
    "valid_of_check_none: A header passing the check is valid",
  "CkbTxFormal.Contracts.SphincsLock.check_none_iff_valid":
    "check_none_iff_valid: Header check passes iff S = 0x80, N > 0, 0 < M <= N, R <= M",

  // Theorems/Args.lean
  "CkbTxFormal.Contracts.SphincsLock.argsLenOk_iff":
    "argsLenOk_iff: Args length check passes iff args is exactly 32 bytes",
  "CkbTxFormal.Contracts.SphincsLock.reject_args_len":
    "reject_args_len: Wrong args length is rejected (104)",
  "CkbTxFormal.Contracts.SphincsLock.reject_multisig_hash":
    "reject_multisig_hash: Config hash mismatch is rejected (105)",

  // Theorems/Header.lean rejections
  "CkbTxFormal.Contracts.SphincsLock.reject_S_ne_reserved":
    "reject_S_ne_reserved: Reserved byte S != 0x80 is rejected",
  "CkbTxFormal.Contracts.SphincsLock.reject_N_zero":
    "reject_N_zero: N = 0 is rejected",
  "CkbTxFormal.Contracts.SphincsLock.reject_M_zero":
    "reject_M_zero: M = 0 is rejected",
  "CkbTxFormal.Contracts.SphincsLock.reject_M_gt_N":
    "reject_M_gt_N: M > N is rejected",
  "CkbTxFormal.Contracts.SphincsLock.reject_R_gt_M":
    "reject_R_gt_M: R > M is rejected",

  // Theorems/Witness.lean
  "CkbTxFormal.Contracts.SphincsLock.reject_missing_witness":
    "reject_missing_witness: Missing witness lock is rejected",
  "CkbTxFormal.Contracts.SphincsLock.reject_entry_count_ne_N":
    "reject_entry_count_ne_N: Entry count != N is rejected",
  "CkbTxFormal.Contracts.SphincsLock.reject_sig_count_ne_M":
    "reject_sig_count_ne_M: Signature count != M is rejected",
  "CkbTxFormal.Contracts.SphincsLock.reject_first_R_unsigned":
    "reject_first_R_unsigned: Unsigned entry among the first R is rejected",
  "CkbTxFormal.Contracts.SphincsLock.reject_bad_params_or_lens":
    "reject_bad_params_or_lens: Invalid param ID or key/signature length is rejected",

  // Theorems/Accept.lean
  "CkbTxFormal.Contracts.SphincsLock.unlock_accepts_well_formed":
    "unlock_accepts_well_formed: Well-formed spend with valid signatures is accepted",
  "CkbTxFormal.Contracts.SphincsLock.reject_message":
    "reject_message: Bad signing message is rejected",
  "CkbTxFormal.Contracts.SphincsLock.reject_leaf_verify":
    "reject_leaf_verify: Invalid SPHINCS+ signature is rejected",

  // Intentional crypto axioms (uninterpreted; not proved)
  "CkbTxFormal.blake2bPersonal":
    "AXIOM blake2bPersonal: Uninterpreted Blake2b-256 with personalization (shared crypto axiom)",
  "CkbTxFormal.ckbTxMessageAll":
    "AXIOM ckbTxMessageAll: Uninterpreted CKB_TX_MESSAGE_ALL hash (shared crypto axiom)",
  "CkbTxFormal.Contracts.SphincsLock.sphincsVerify":
    "AXIOM sphincsVerify: Uninterpreted SPHINCS+ / SLH-DSA verification oracle",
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
  if (info.name === "CkbTxFormal.Contracts.SphincsLock.ParamId") {
    return "SphincsLock Param IDs and Flag Encoding";
  }
  if (info.name === "CkbTxFormal.Contracts.SphincsLock.Error") {
    return "SphincsLock Error Codes";
  }
  if (info.name === "CkbTxFormal.Contracts.SphincsLock.Multisig") {
    return "SphincsLock Multisig Witness Model";
  }
  if (info.name === "CkbTxFormal.Contracts.SphincsLock.Unlock") {
    return "SphincsLock Unlock Logic";
  }
  if (info.name === "CkbTxFormal.Contracts.SphincsLock.Crypto" || info.name === "CkbTxFormal.Crypto") {
    return "Axiomatized Crypto (intentional trust boundary)";
  }
  if (info.name && info.name.startsWith("CkbTxFormal.Contracts.SphincsLock.Theorems.")) {
    return "SphincsLock " + info.name.slice("CkbTxFormal.Contracts.SphincsLock.Theorems.".length) + " Theorems";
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
