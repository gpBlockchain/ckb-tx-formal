#!/usr/bin/env bash
# pstack /statechart exit-0 trust audit for the core pure-kernel theorems of
# NervosDao, SphincsLock and Skeleton.
#
# Locates the pstack statechart tool via:
#   1. $PSTACK_STATECHART (explicit path)
#   2. auto-discovery under the pstack plugin cache
#      (/home/box/{agent-data,sand-data}/plugins/cache/*/pstack/*/skills/statechart/scripts/statechart
#       and ~/.cursor/plugins/...)
#
# The package is copied to a temporary directory so lake does not pollute the
# checkout. Exit code: 0 if every gated theorem passes /statechart with exit 0;
# 1 otherwise; 2 if statechart cannot be found.
#
# SphincsLock theorems whose statement unfolds `unlock` depend on the shared
# crypto axiom `blake2bPersonal` (intentional trust boundary). They are audited
# in "informational" mode: the script checks that /statechart exits 1 and that
# the ONLY non-standard dependency reported is `blake2bPersonal`.
set -uo pipefail
cd "$(dirname "$0")/.."
ROOT="$PWD"
export PATH="${HOME}/.elan/bin:${PATH}"

find_statechart() {
  if [ -n "${PSTACK_STATECHART:-}" ]; then
    [ -x "$PSTACK_STATECHART" ] && { echo "$PSTACK_STATECHART"; return 0; }
    echo "error: PSTACK_STATECHART=$PSTACK_STATECHART is not executable" >&2
    return 1
  fi
  local c
  for c in \
    /home/box/agent-data/plugins/cache/*/pstack/*/skills/statechart/scripts/statechart \
    /home/box/sand-data/plugins/cache/*/pstack/*/skills/statechart/scripts/statechart \
    "$HOME"/.cursor/plugins/cache/*/pstack/*/skills/statechart/scripts/statechart \
    "$HOME"/.cursor/plugins/*/skills/statechart/scripts/statechart; do
    [ -x "$c" ] && { echo "$c"; return 0; }
  done
  c=$(command -v statechart 2>/dev/null || true)
  [ -n "$c" ] && { echo "$c"; return 0; }
  return 1
}

STATECHART=$(find_statechart) || {
  echo "error: pstack statechart not found; set PSTACK_STATECHART=/path/to/statechart" >&2
  exit 2
}
echo "==> statechart: $STATECHART"

WORK=$(mktemp -d "${TMPDIR:-/tmp}/ckb-tx-formal-statechart.XXXXXX")
trap 'rm -rf "$WORK"' EXIT
PKG="$WORK/pkg"
mkdir -p "$PKG"
tar -C "$ROOT" --exclude=./.git --exclude=./.lake -cf - . | tar -C "$PKG" -xf -
echo "==> lake build (audit copy)"
(cd "$PKG" && lake build >/dev/null) || { echo "error: lake build failed in audit copy" >&2; exit 1; }

DAO_VIEW="$ROOT/scripts/statechart-views/nervos-dao-view.mjs"
SPH_VIEW="$ROOT/scripts/statechart-views/sphincs-lock-view.mjs"
SKEL_VIEW="$ROOT/scripts/statechart-views/skeleton-view.mjs"

# Gated theorems: must exit 0 (standard axioms only, no native computation).
GATED=(
  "NervosDao|CkbTxFormal/Contracts/NervosDao/Theorems/Universal.lean|verify_accept_implies_no_over_issuance|$DAO_VIEW"
  "NervosDao|CkbTxFormal/Contracts/NervosDao/Theorems/Universal.lean|verify_accept_implies_new_dao_output_zero_data|$DAO_VIEW"
  "NervosDao|CkbTxFormal/Contracts/NervosDao/Theorems/Universal.lean|lockEpochs_positive_multiple_of_180|$DAO_VIEW"
  "NervosDao|CkbTxFormal/Contracts/NervosDao/Theorems/Universal.lean|phase2Capacity_reject_since_before_minimal|$DAO_VIEW"
  "NervosDao|CkbTxFormal/Contracts/NervosDao/Theorems/Accept.lean|accept_phase2|$DAO_VIEW"
  "SphincsLock|CkbTxFormal/Contracts/SphincsLock/ParamId.lean|constructFlag_sha2256s_unsigned|$SPH_VIEW"
  "SphincsLock|CkbTxFormal/Contracts/SphincsLock/ParamId.lean|flagToParamId_0x6a|$SPH_VIEW"
  "SphincsLock|CkbTxFormal/Contracts/SphincsLock/ParamId.lean|hasSignature_0x6b|$SPH_VIEW"
  "SphincsLock|CkbTxFormal/Contracts/SphincsLock/Error.lean|ErrorCode.toNat_ofNat?|$SPH_VIEW"
  "SphincsLock|CkbTxFormal/Contracts/SphincsLock/Theorems/Header.lean|check_none_iff_valid|$SPH_VIEW"
  "SphincsLock|CkbTxFormal/Contracts/SphincsLock/Theorems/Args.lean|argsLenOk_iff|$SPH_VIEW"
  "Skeleton|CkbTxFormal/Contracts/Skeleton/Unlock.lean|alwaysSuccess_run_forall|$SKEL_VIEW"
  "Skeleton|CkbTxFormal/Contracts/Skeleton/Unlock.lean|alwaysFail_never_accepts|$SKEL_VIEW"
  "Skeleton|CkbTxFormal/Contracts/Skeleton/Unlock.lean|alwaysSuccess_run_empty_decide|$SKEL_VIEW"
  "Skeleton|CkbTxFormal/Contracts/Skeleton/Unlock.lean|alwaysFail_run_empty_decide|$SKEL_VIEW"
)

# Informational: SphincsLock `unlock` theorems that reach the axiomatized
# config hash. Expected exit 1, with blake2bPersonal as the only custom axiom.
INFO=(
  "SphincsLock|CkbTxFormal/Contracts/SphincsLock/Theorems/Accept.lean|unlock_accepts_well_formed|$SPH_VIEW"
  "SphincsLock|CkbTxFormal/Contracts/SphincsLock/Theorems/Header.lean|reject_S_ne_reserved|$SPH_VIEW"
  "SphincsLock|CkbTxFormal/Contracts/SphincsLock/Theorems/Witness.lean|reject_sig_count_ne_M|$SPH_VIEW"
)

fail=0
pass=0
printf '\n%-11s %-42s %-6s %s\n' "Contract" "Theorem" "Exit" "Result"
i=0
for row in "${GATED[@]}"; do
  IFS='|' read -r contract file thm view <<<"$row"
  i=$((i+1))
  out="$WORK/out-$i"
  log="$WORK/log-$i"
  "$STATECHART" "$PKG/$file" "$thm" --view "$view" --out "$out" >"$log" 2>&1
  code=$?
  if [ "$code" = "0" ]; then
    pass=$((pass+1)); res="clean (exit 0)"
  else
    fail=1; res="FAILED (expected 0)"
    sed 's/^/      /' "$log" | tail -20
  fi
  printf '%-11s %-42s %-6s %s\n' "$contract" "$thm" "$code" "$res"
done

for row in "${INFO[@]}"; do
  IFS='|' read -r contract file thm view <<<"$row"
  i=$((i+1))
  out="$WORK/out-$i"
  log="$WORK/log-$i"
  "$STATECHART" "$PKG/$file" "$thm" --view "$view" --out "$out" >"$log" 2>&1
  code=$?
  custom=$(grep -oE '^- `[^`]+` \(axiom' "$log" | sed -E 's/^- `([^`]+)`.*/\1/' \
    | grep -vE '^(propext|Quot\.sound|Classical\.choice)$' | sort -u | tr '\n' ' ')
  custom="${custom% }"
  if [ "$code" = "1" ] && [ "$custom" = "CkbTxFormal.blake2bPersonal" ]; then
    res="info: exit 1, only intentional crypto axiom ($custom)"
  else
    fail=1; res="FAILED (expected exit 1 with only blake2bPersonal; got: ${custom:-none})"
  fi
  printf '%-11s %-42s %-6s %s\n' "$contract" "$thm" "$code" "$res"
done

echo
if [ "$fail" = "0" ]; then
  echo "==> statechart audit OK: $pass/${#GATED[@]} gated theorems exit 0; ${#INFO[@]} SphincsLock crypto-axiom theorems reported as expected"
  exit 0
fi
echo "==> statechart audit FAILED" >&2
exit 1
