# CkbTxFormal

**Generic Lean 4 formal-verification framework for CKB (Nervos) contracts**, with
a completed-enough **CKB base model** (transaction, header, epoch, `since`,
deps, script groups) and contract instances under `CkbTxFormal/Contracts/`.

Repo: https://github.com/gpBlockchain/ckb-tx-formal

## 中文说明

面向 **CKB 合约** 的通用形式化框架（Lean 4）：

* **基础层**：RFC 0022 交易字段、`Header` / `Epoch`、RFC 0017 **`since` 共识规则**、
  capacity、lock/type script group、`Transaction.WellFormed`。
* **合约层**：`LockContract` / `TypeContract`；实例含 `sphincs_lock` 与 Skeleton。
* **`since` 是共识规则**，不是锁脚本检查；除非合约源码自己读 `since`，实例里
  不要重复实现。形式化合约时应复用框架的 `sinceValid` / `WellFormed`。
* 加密为公理；详见 `LIMITATIONS.md`。

## Check / build

```bash
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
  | sh -s -- -y --default-toolchain leanprover/lean4:v4.14.0
source "$HOME/.elan/env"
git clone https://github.com/gpBlockchain/ckb-tx-formal.git
cd ckb-tx-formal
./scripts/check.sh
```

Toolchain: `leanprover/lean4:v4.14.0` (no Mathlib).

## Layout

```
CkbTxFormal/
  Basic.lean / Cell.lean     Bytes, Hash32, Script, Cell, OutPoint, CellInput.since
  Header.lean                Header, Epoch (pack/unpack, le, add)
  Since.lean                 RFC 0017 flags, decode, sinceSatisfied, txSinceValid
  Transaction.lean           version, deps, inputs/outputs/outputs_data, witnesses,
                             script groups, capacity, WellFormed
  Crypto.lean / Contract.lean
  Framework/
    ScriptGroup.lean         sameGroup + first-index witness theorems
    Since.lean               since decode / absolute+relative block theorems
    WellFormed.lean          empty tx WellFormed; outputs_data length; commit len
  Contracts/SphincsLock/ …   production SPHINCS+ lock instance
  Contracts/Skeleton/ …      AlwaysSuccess / AlwaysFail
skills/ckb-contract-formal-verification/SKILL.md
```

## CKB base model (framework)

| Piece | Module | Notes |
|-------|--------|-------|
| Script / Cell / OutPoint / CellInput | `Cell` | `since : UInt64` on every input; HashType data/type/data1/data2 |
| Header / Epoch | `Header` | number, epoch, timestamp (ms), hash; E/I/L pack |
| Since | `Since` | `LOCK_TYPE_FLAG`, metric block/epoch/timestamp, absolute/relative; `ChainContext` |
| Transaction | `Transaction` | `version`, `cellDeps`, `headerDeps`, `inputs`, `outputs`, `outputsData`, `witnesses`, `inputCells`, `expandedCellDeps` hook |
| Well-formedness | `Transaction.WellFormed` | inputs resolved, outputs↔outputs_data length, capacity conserved, `sinceValid` |
| Lock/Type API | `Contract` | `Verdict ε`, `LockContract`, `TypeContract`, `ScriptContext` |

### Since (consensus)

Constants and checks follow CKB / RFC 0017:

* `since = 0` → disabled (ok)
* reserved bits or metric `11` → invalid
* absolute/relative × block / epoch / timestamp against `ChainContext`
  (`targetBlockNumber` = tip+1, `targetEpoch`, precomputed `targetMedianTime`,
  per-input `InputCommitInfo`)

**Proved (block metric + decode):** zero ok; reserved/metric-11 invalid;
absolute block gt/le target; relative immature/mature; empty tx since;
commit-length mismatch rejected. Epoch/timestamp paths are implemented in
`sinceSatisfied`; see LIMITATIONS for median-window and dep_group gaps.

## How to add a new contract

1. Sit on the **base model**: reuse `Transaction.WellFormed`, `sinceValid`,
   script groups, capacity — do **not** re-encode `since` inside the lock
   unless the script source reads it.
2. Create `CkbTxFormal/Contracts/<Name>/` with `Error.lean`, model, `Unlock.lean`,
   `Theorems/`.
3. `abbrev Result := Verdict ErrorCode`; implement `LockContract` / `TypeContract`.
4. Prove accept/reject; no `sorry`. Import from `CkbTxFormal.lean`. Run
   `./scripts/check.sh`.

Full recipe: `skills/ckb-contract-formal-verification/SKILL.md`.

## Instances

* **SphincsLock** — quantum-resistant lock; theorems unchanged in coverage.
* **Skeleton** — AlwaysSuccess / AlwaysFail demos.
