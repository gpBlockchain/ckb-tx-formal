---
name: ckb-contract-formal-verification
description: >-
  Use when the user gives a CKB (Nervos) contract (repo, source, lock or type
  script) and wants formal verification or formal testing against the CKB
  transaction model, or wants to add a contract instance to the CkbTxFormal Lean
  4 framework.
---
# CKB contract formal verification

Formalize a CKB lock or type script as a Lean 4 instance of **CkbTxFormal**.
This is modeling and proving accept/reject theorems on top of the framework’s
**CKB base structures**, not running the contract on a node.

Default repo: [gpBlockchain/ckb-tx-formal](https://github.com/gpBlockchain/ckb-tx-formal) (Lean 4.14, no Mathlib). Work on a clone; never force-push unless asked.

## What the user sends

One sentence is enough, e.g.:

> 用 CkbTxFormal 对 <合约仓库或文档链接> 做形式化验证，按 ckb-contract-formal-verification 加成合约实例并跑通 check.sh

## Steps

1. **Read the contract, do not invent rules.** Prefer source (C/Rust) over docs for error codes and checks; record doc↔code mismatches.

2. **Use the CKB base model (framework) first.** Contract work sits on:
   - `CkbTxFormal.Cell` — `Script`, `Cell`, `OutPoint`, `CellInput` (**`since`**)
   - `CkbTxFormal.Header` — `Header` (**incl. `dao`**), `Epoch` (`add?`, bounds), **37-block median**
   - `CkbTxFormal.Since` — RFC 0017 decode / `sinceSatisfied` / `txSinceValid` / `ChainContext`
   - `CkbTxFormal.Capacity` / `DepGroup` / `Dao` — occupied capacity, dep_group expand, DAO structure + **`maximumWithdrawCapacity?`** / `DaoField`
   - `CkbTxFormal.Transaction` — full tx fields, script groups, **`Transaction.WellFormed`** (occupied + since)
   - `CkbTxFormal.Framework.Since` / `Framework.WellFormed` / `Framework.ScriptGroup` — generic theorems
   - `CkbTxFormal.Contract` — `Verdict ε`, `ScriptContext`, `LockContract`, `TypeContract`

   **`since` is consensus, not a lock check.** Reuse `tx.sinceValid ctx` /
   `Transaction.WellFormed` for base validity. Only add since logic inside a
   contract instance if **that script’s source** reads `since` (NervosDao does).

3. **Clone / open the framework** and add `CkbTxFormal/Contracts/<Name>/`.
   References: `Contracts/SphincsLock/` (lock), `Contracts/NervosDao/` (type),
   `Contracts/Skeleton/` (minimal).

4. **Define errors** in `Error.lean`: contract-specific `ErrorCode`,
   `abbrev Result := Verdict ErrorCode`.

5. **Model** args / cell data / witnesses as structures and predicates.

6. **Implement** `Unlock.lean` / `Verify.lean`: decision function +
   `LockContract` / `TypeContract`. Reuse framework crypto axioms
   (`blake2bPersonal`, `ckbTxMessageAll`); put scheme-specific axioms in the
   instance. Do not pretend to prove cryptographic security.

7. **Prove** accept/reject theorems under `Theorems/` with **no `sorry`/`admit`**.
   Unfinished work → `LIMITATIONS.md`.

8. **Wire** imports in root `CkbTxFormal.lean`. Run `./scripts/check.sh`.

9. **Report** what was modeled, proved vs assumed, and limitations.

## Framework API (quick reference)

| Symbol | Module |
|--------|--------|
| `Verdict ε`, `ScriptContext`, `LockContract`, `TypeContract` | `CkbTxFormal.Contract` |
| `Epoch`, `Header` (+ `dao`), median helpers | `CkbTxFormal.Header` |
| `decodeSince`, `sinceSatisfied`, `txSinceValid`, `ChainContext` | `CkbTxFormal.Since` |
| `Cell.occupiedBytes`, `capacitySufficient` | `CkbTxFormal.Capacity` |
| `expandCellDep`, `expandCellDeps`, `DepGroupLookup` | `CkbTxFormal.DepGroup` |
| `DaoScriptId`, `DaoField`, `extractDaoField`, `maximumWithdrawCapacity?`, phase helpers | `CkbTxFormal.Dao` |
| `Transaction`, `WellFormed`, `effectiveCellDeps` | `CkbTxFormal.Transaction` |
| NervosDao `TypeContract` / lock-period / witness index | `Contracts.NervosDao` |
| Generic theorems | `CkbTxFormal.Framework.{ScriptGroup,Since,Median,WellFormed}` |

## Existing instances

* **SphincsLock** — lock script; crypto axiomatized.
* **Skeleton** — AlwaysSuccess / AlwaysFail demos.
* **NervosDao** — DAO type script (deposit, phase-1, phase-2). Proves accept/reject
  for script checks including AR formula and 180-epoch since. Does **not** prove
  live-chain AR induction or economic dilution properties. Header `dao` values
  are model inputs.

## Out of scope unless asked

- Proving hash/signature schemes themselves
- Binary↔source reproducible builds
- Live-chain AR accumulation / issuance economics
- Exploit PoCs / substituting proofs with full-node regression
