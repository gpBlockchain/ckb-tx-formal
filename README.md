# CkbTxFormal

**Generic Lean 4 formal-verification framework for CKB (Nervos) contracts**, with
a completed-enough **CKB base model** (transaction, header, epoch, `since`,
deps, script groups, DAO AR helpers) and contract instances under
`CkbTxFormal/Contracts/`.

Repo: https://github.com/gpBlockchain/ckb-tx-formal

## 中文说明

面向 **CKB 合约** 的通用形式化框架（Lean 4）：

* **基础层**：RFC 0022 交易字段、`Header` / `Epoch`（含 `dao` 字段）、RFC 0017
  **`since` 共识规则**、capacity、lock/type script group、`Transaction.WellFormed`、
  DAO 结构与利息公式辅助函数。
* **合约层**：`LockContract` / `TypeContract`；实例含 `sphincs_lock`、Skeleton、
  **NervosDao**（官方 DAO type script）。
* **`since` 是共识规则**，不是锁脚本检查；除非合约源码自己读 `since`，实例里
  不要重复实现。NervosDao 是例外：脚本本身校验绝对 epoch `since` / 180 epoch
  锁期。形式化合约时应复用框架的 `sinceValid` / `WellFormed`。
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
  Header.lean              Epoch, Header (+ dao), MEDIAN_TIME_BLOCK_COUNT=37
  Since.lean               RFC 0017 + ChainContext.fromTipAndCommits
  Capacity.lean            occupiedBytes / capacitySufficient
  DepGroup.lean            expandCellDeps (post-decode OutPointVec)
  Dao.lean                 RFC 0023 structure + extractDaoField + max withdraw
  Transaction.lean         WellFormed (incl. occupied + since)
  Framework/{ScriptGroup,Since,Median,WellFormed}.lean
  Contracts/SphincsLock/ … Contracts/Skeleton/ …
  Contracts/NervosDao/     Error, Model, Verify, Theorems/{Accept,Reject,Formula}
skills/ckb-contract-formal-verification/SKILL.md
```

## CKB base model (framework)

| Piece | Module | Notes |
|-------|--------|-------|
| Script / Cell / OutPoint / CellInput | `Cell` | `since : UInt64` on every input |
| Header / Epoch | `Header` | number, epoch, timestamp, **dao** (32 B) |
| Since | `Since` | absolute/relative × block/epoch/timestamp |
| DAO helpers | `Dao` | shape checks, `maximumWithdrawCapacity?`, `DaoField` |
| Transaction | `Transaction` | full RFC 0022 fields + `inputCells` |
| Well-formedness | `Transaction.WellFormed` | resolved, lengths, capacity, occupied, since |
| Lock/Type API | `Contract` | `Verdict ε`, `LockContract`, `TypeContract` |

## Instances

* **SphincsLock** — quantum-resistant lock; theorems unchanged in coverage.
* **Skeleton** — AlwaysSuccess / AlwaysFail demos.
* **NervosDao** — official DAO type script: deposit, withdraw phase-1 / phase-2,
  witness header index, 180-epoch since, AR interest formula. Does **not** prove
  live-chain AR accumulation or economic properties of secondary issuance.

## How to add a new contract

1. Sit on the **base model**: reuse `Transaction.WellFormed`, `sinceValid`,
   script groups, capacity — do **not** re-encode `since` inside the lock
   unless the script source reads it (NervosDao does).
2. Create `CkbTxFormal/Contracts/<Name>/` with `Error.lean`, model, verify,
   `Theorems/`.
3. `abbrev Result := Verdict ErrorCode`; implement `LockContract` / `TypeContract`.
4. Prove accept/reject; no `sorry`. Import from `CkbTxFormal.lean`. Run
   `./scripts/check.sh`.

Full recipe: `skills/ckb-contract-formal-verification/SKILL.md`.
