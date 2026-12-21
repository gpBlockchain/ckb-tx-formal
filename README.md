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
  | sh -s -- -y --default-toolchain leanprover/lean4:v4.34.1
source "$HOME/.elan/env"
git clone https://github.com/gpBlockchain/ckb-tx-formal.git
cd ckb-tx-formal
./scripts/check.sh          # build + zero sorry/admit + zero native_decide
./scripts/check.sh --audit  # also enforce the pstack /statechart exit-0 audit
```

Toolchain: `leanprover/lean4:v4.34.1` (no Mathlib).

## Verification gates and pstack `/statechart`

* `./scripts/check.sh` builds the library and fails on any `sorry`, `admit`, or
  `native_decide` tactic in `CkbTxFormal/` (comments are ignored). All proofs are
  checked by the Lean kernel; the repository is free of `native_decide`.
* `./scripts/check.sh --audit` (or `RUN_STATECHART=1`) additionally runs
  `scripts/audit-statechart.sh`, which locates the pstack `/statechart` tool via
  `$PSTACK_STATECHART` or auto-discovery and requires exit code `0` (standard
  axioms only) on the core theorems of **NervosDao**, **SphincsLock**, and
  **Skeleton**. Plain `./scripts/check.sh` runs the audit automatically when
  `$PSTACK_STATECHART` is set; otherwise it prints a note, so CI without pstack
  still passes.
* SphincsLock theorems that unfold `unlock` depend on the intentional crypto
  axiom `blake2bPersonal`; `/statechart` reports exit `1` with exactly that
  axiom. The audit checks this transparently instead of gating on it.
* Views: `scripts/statechart-views/{nervos-dao,sphincs-lock,skeleton}-view.mjs`.
  Details: `docs/STATECHART_AUDIT.md`.
* The reusable workflow (Layer 1 Lean + `/statechart`, Layer 2 TLA+ for
  cross-transaction lifecycles, drift maintenance) is in
  `skills/ckb-contract-formal-verification/SKILL.md`.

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
  Contracts/NervosDao/     Error, Model, Verify, Theorems/{Accept,Reject,Formula,Universal}
scripts/check.sh, scripts/audit-statechart.sh, scripts/statechart-views/
docs/STATECHART_AUDIT.md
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
2. Copy the pstack-ready template `CkbTxFormal/Contracts/Skeleton/` to
   `CkbTxFormal/Contracts/<Name>/` with `Error.lean`, model, verify,
   `Theorems/`.
3. `abbrev Result := Verdict ErrorCode`; implement `LockContract` / `TypeContract`.
4. Prove accept/reject fixtures with kernel `decide` and core safety properties
   as universal (`∀`) theorems; no `sorry`/`admit`/`native_decide`. Import from
   `CkbTxFormal.lean`, add `scripts/statechart-views/<name>-view.mjs`, and run
   `./scripts/check.sh --audit`.

Full recipe: `skills/ckb-contract-formal-verification/SKILL.md`.
