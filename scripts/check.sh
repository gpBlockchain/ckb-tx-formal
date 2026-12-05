#!/usr/bin/env bash
# Verify the CkbTxFormal Lean 4 project builds with no sorry/admit tactics.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="${HOME}/.elan/bin:${PATH}"

echo "==> lean toolchain: $(cat lean-toolchain)"
echo "==> scanning for sorry/admit tactics in sources"
# Match Lean tactic/keyword uses, not the word inside comments/docs.
if rg -n --glob '*.lean' '(^|[^[:alnum]_`])(sorry|admit)([^[:alnum]_`]|$)' CkbTxFormal CkbTxFormal.lean \
    | rg -v '/--' | rg -v '/-' | rg -v '^[^:]*:.*--.*sorry' ; then
  echo "error: found sorry/admit in Statement/theorem sources" >&2
  exit 1
fi
echo "    clean"
echo "==> lake build"
lake build
echo "==> OK"
