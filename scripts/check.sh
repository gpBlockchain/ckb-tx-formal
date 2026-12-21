#!/usr/bin/env bash
# Verify the CkbTxFormal Lean 4 project builds with no sorry/admit tactics and
# no native_decide tactics (pure Lean kernel only).
#
# Usage:
#   ./scripts/check.sh            build + sorry/admit + native_decide gates
#                                 (also runs the pstack /statechart audit when
#                                 $PSTACK_STATECHART is set)
#   ./scripts/check.sh --audit    additionally require the pstack /statechart
#                                 exit-0 audit (scripts/audit-statechart.sh)
#   RUN_STATECHART=1 ./scripts/check.sh   same as --audit
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="${HOME}/.elan/bin:${PATH}"

audit=0
for arg in "$@"; do
  case "$arg" in
    --audit) audit=1 ;;
    -h|--help)
      sed -n '2,11p' "$0" | sed 's/^# \{0,1\}//'
      exit 0 ;;
    *) echo "error: unknown argument: $arg" >&2; exit 2 ;;
  esac
done
if [ "${RUN_STATECHART:-0}" = "1" ]; then audit=1; fi

echo "==> lean toolchain: $(cat lean-toolchain)"

# Strip Lean comments (nested /- ... -/ block and doc comments, and -- line
# comments) while keeping line numbers, so gates only see real tactic usage.
strip_comments() {
  awk '
    {
      line = $0; out = ""
      i = 1; n = length(line)
      while (i <= n) {
        two = substr(line, i, 2)
        if (depth > 0) {
          if (two == "/-") { depth++; i += 2 }
          else if (two == "-/") { depth--; i += 2 }
          else { i++ }
        } else if (two == "/-") { depth = 1; i += 2; out = out "  " }
        else if (two == "--") { break }
        else { out = out substr(line, i, 1); i++ }
      }
      print out
    }' "$1"
}

gate() {
  local label="$1" pattern="$2"
  local hits=""
  local f stripped
  while IFS= read -r f; do
    stripped=$(strip_comments "$f" | grep -nE "$pattern" | sed "s|^|$f:|" || true)
    if [ -n "$stripped" ]; then hits+="$stripped"$'
'; fi
  done < <(find CkbTxFormal -name '*.lean' -print; echo CkbTxFormal.lean)
  if [ -n "$hits" ]; then
    printf '%s' "$hits"
    echo "error: found $label in Lean sources" >&2
    exit 1
  fi
  echo "    clean"
}

echo "==> scanning for sorry/admit tactics in sources"
gate "sorry/admit" '(^|[^[:alnum:]_'"'"'])(sorry|admit)([^[:alnum:]_'"'"']|$)'

echo "==> scanning for native_decide tactics in sources"
gate "native_decide" '(^|[^[:alnum:]_'"'"'])native_decide([^[:alnum:]_'"'"']|$)'

echo "==> lake build"
lake build
echo "==> build OK"

if [ "$audit" = "1" ]; then
  echo "==> pstack /statechart audit (required)"
  ./scripts/audit-statechart.sh
elif [ -n "${PSTACK_STATECHART:-}" ]; then
  echo "==> pstack /statechart audit (PSTACK_STATECHART is set)"
  ./scripts/audit-statechart.sh
else
  echo "==> note: pstack /statechart audit skipped; run ./scripts/check.sh --audit (or set PSTACK_STATECHART) to enforce exit-0 trust audits"
fi
echo "==> OK"
