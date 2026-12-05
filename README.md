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
  Basic.lean / Cell.lean
  Header.lean              Epoch, Header, MEDIAN_TIME_BLOCK_COUNT=37, median*
  Since.lean               RFC 0017 + ChainContext.fromTipAndCommits
  Capacity.lean            occupiedBytes / capacitySufficient
  DepGroup.lean            expandCellDeps (post-decode OutPointVec)
  Dao.lean                 RFC 0023 structural deposit/withdraw + compensation
  Transaction.lean         WellFormed (incl. occupied + since)
  Framework/{ScriptGroup,Since,Median,WellFormed}.lean
  Contracts/SphincsLock/ … Contracts/Skeleton/ …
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

**Proved:** since decode + absolute/relative **block**; epoch `add?` /
normalize / create; **37-block median** helpers; dep_group expand
empty/missing/members; occupied capacity examples; empty `WellFormed`.
Timestamp since uses computed or supplied median. See LIMITATIONS for
molecule decode and DAO AR formula.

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
