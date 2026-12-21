---
name: ckb-contract-formal-verification
description: >-
  Use when the user gives a CKB (Nervos) contract (repo, source, lock or type
  script) and wants formal verification or formal testing against the CKB
  transaction model, wants to add a contract instance to the CkbTxFormal Lean 4
  framework, or wants to reuse the pstack formal-verification workflow
  (/statechart, create-formal-verification-skill,
  maintain-formal-verification-skill) for CKB on-chain contracts.
---
# CKB contract formal verification (CkbTxFormal + pstack)

Formalize a CKB lock or type script as a Lean 4 instance of **CkbTxFormal**,
then audit it with the **pstack** formal-verification workflow. This is modeling
and proving accept/reject and safety theorems on top of the framework's **CKB
base structures**, not running the contract on a node.

Default repo: [gpBlockchain/ckb-tx-formal](https://github.com/gpBlockchain/ckb-tx-formal) (Lean **v4.34.1**, no Mathlib). Work on a clone and a feature branch; never force-push unless asked.

## What the user sends

One sentence is enough, e.g.:

> 用 CkbTxFormal 对 <合约仓库或文档链接> 做形式化验证，按 ckb-contract-formal-verification 加成合约实例并跑通 check.sh --audit

## Workflow overview

| Layer | When | Tools | Gate |
| --- | --- | --- | --- |
| **Layer 1: single transaction** | Always (mandatory) | Lean 4 / CkbTxFormal + pstack `/statechart` | `./scripts/check.sh --audit` exit 0; `/statechart` exit 0 on core theorems |
| **Layer 2: cross-transaction state machine** | Only when the contract has state that spans multiple transactions | pstack `create-formal-verification-skill` + TLA+ / TLC + mutation tests + source guard script | TLC / `/statechart` exit 0 on the clean model; every mutant produces a counterexample |
| **Maintenance** | After upstream contract changes | pstack `maintain-formal-verification-skill` | Diff-driven drift audit from the recorded synced commit |

## Layer 1: single-transaction verification (mandatory)

1. **Read the contract, do not invent rules.** Prefer source (C/Rust) over docs for error codes and checks; record doc/code mismatches and the **upstream repo + commit SHA** you synced to.

2. **Use the CKB base model (framework) first.** Contract work sits on:
   - `CkbTxFormal.Cell`: `Script`, `Cell`, `OutPoint`, `CellInput` (**`since`**)
   - `CkbTxFormal.Header`: `Header` (**incl. `dao`**), `Epoch` (`add?`, bounds), **37-block median**
   - `CkbTxFormal.Since`: RFC 0017 decode / `sinceSatisfied` / `txSinceValid` / `ChainContext`
   - `CkbTxFormal.Capacity` / `DepGroup` / `Dao`: occupied capacity, dep_group expand, DAO structure + **`maximumWithdrawCapacity?`** / `DaoField`
   - `CkbTxFormal.Transaction`: full tx fields, script groups, **`Transaction.WellFormed`** (occupied + since)
   - `CkbTxFormal.Framework.Since` / `Framework.WellFormed` / `Framework.ScriptGroup`: generic theorems
   - `CkbTxFormal.Contract`: `Verdict ε`, `ScriptContext`, `LockContract`, `TypeContract`

   **`since` is consensus, not a lock check.** Reuse `tx.sinceValid ctx` /
   `Transaction.WellFormed` for base validity. Only add since logic inside a
   contract instance if **that script's source** reads `since` (NervosDao does).

3. **Clone / open the framework** and copy `CkbTxFormal/Contracts/Skeleton/` to
   `CkbTxFormal/Contracts/<Name>/`. The Skeleton template is pstack-ready: it
   shows universal (`∀`) theorems and pure-kernel `decide` fixtures, and has
   `scripts/statechart-views/skeleton-view.mjs`. References:
   `Contracts/SphincsLock/` (lock), `Contracts/NervosDao/` (type, with
   `Theorems/Universal.lean`), `Contracts/Skeleton/` (minimal template).

4. **Define errors** in `Error.lean`: contract-specific `ErrorCode`,
   `abbrev Result := Verdict ErrorCode`.

5. **Model** args / cell data / witnesses as structures and predicates.

6. **Implement** `Unlock.lean` / `Verify.lean`: decision function +
   `LockContract` / `TypeContract`. Model the source's loop over **all inputs
   and outputs** when the script iterates by index, so theorems can quantify over
   arbitrary multi-input / multi-output transactions. Reuse framework crypto
   axioms (`blake2bPersonal`, `ckbTxMessageAll`); put scheme-specific axioms in
   the instance's `Crypto.lean`. Do not pretend to prove cryptographic security.

7. **Prove, pure kernel only.** Under `Theorems/`:
   - **zero `sorry`, zero `admit`, zero `native_decide`** anywhere;
   - concrete accept/reject fixtures closed by kernel `decide` / `rfl`;
   - core safety properties stated as **universal (`∀`) theorems** over arbitrary
     scripts, cells, and arbitrary-length input/output lists (e.g. NervosDao
     `verify_accept_implies_no_over_issuance`), not only 1-in-1-out fixtures.
   Unfinished work goes to `LIMITATIONS.md`.

8. **Add a view**: `scripts/statechart-views/<contract>-view.mjs` with
   plain-English **ASCII** labels, following `nervos-dao-view.mjs`. A view may
   relabel nodes but must never hide targets, axioms, `sorry`, or native
   computation nodes.

9. **Wire** imports in root `CkbTxFormal.lean`. Run `./scripts/check.sh`
   (build + sorry/admit + native_decide gates), then
   `./scripts/check.sh --audit` for the pstack `/statechart` exit-0 gate.
   Add the new contract's core theorems to the `GATED` list in
   `scripts/audit-statechart.sh`.

10. **Run `/statechart` directly** on each key theorem when investigating:
    `"$STATECHART" <File.lean> <theorem> --view scripts/statechart-views/<contract>-view.mjs --out <new-dir>`.
    Exit 0 = clean; exit 1 = audit finding (sorry, native computation, or
    non-standard axiom); exit 2 = tool error.

    **Intentional crypto axioms.** If a theorem's statement or proof reaches an
    axiomatized primitive (e.g. SphincsLock `unlock` theorems reach
    `blake2bPersonal`), `/statechart` exits 1 and names the custom axiom. Keep
    such axioms isolated in `Crypto.lean`, prove the non-crypto logic (param
    encoding, header checks, length checks) with exit 0, and document the
    axiom-dependent theorems honestly instead of hiding them.

11. **Report** what was modeled, what was proved vs assumed, the `/statechart`
    exit codes and axioms, and the limitations (e.g. `Nat` vs machine-integer
    overflow, serialization simplifications, compiler/VM not covered).

## Layer 2: cross-transaction state machine (conditional)

Trigger this layer when the contract has a lifecycle or state that spans
multiple transactions, for example lock periods, withdrawal phases, payment
channel states, or session-key rotation / revocation.

1. Follow pstack `create-formal-verification-skill`: identify the highest-risk
   paths and state the safety invariants in plain language first.
2. Write a TLA+ model of the lifecycle (e.g. deposit, phase-1, phase-2 for
   Nervos DAO) and a TLC config listing the invariants.
3. Add **mutation tests**: deliberately break each rule and confirm TLC reports
   a counterexample with a short attack trace. A model that no mutant can break
   is suspect.
4. Add a **source guard script** (e.g. `check-guards.mjs`) that checks the
   contract source still contains the guards the model assumes, so source drift
   is caught.
5. Run `/statechart` on the spec to draw the state graph and any
   counterexample trace; the clean model must exit 0.
6. Keep a traceability document mapping each Layer 2 invariant to the Layer 1
   Lean theorems and to source lines.

Existing example: `gpBlockchain/ckb-dao-formal-verification` (Nervos DAO
lifecycle, 5 invariants, mutation tests, `check-guards.mjs`, dual-layer
traceability matrix).

## Ongoing maintenance

- Record for every contract instance: upstream repo URL, upstream commit SHA,
  and the framework commit.
- When upstream changes, use pstack `maintain-formal-verification-skill`:
  diff from the recorded synced commit, map changed source lines to model
  definitions, guards, and theorems, update the model, and re-run
  `./scripts/check.sh --audit` (and Layer 2 checks if present).
- Update the recorded synced commit only after all gates pass.

## Commands

```bash
./scripts/check.sh            # build + zero sorry/admit + zero native_decide
./scripts/check.sh --audit    # additionally enforce pstack /statechart exit 0
RUN_STATECHART=1 ./scripts/check.sh
PSTACK_STATECHART=/path/to/statechart ./scripts/check.sh
./scripts/audit-statechart.sh # statechart audit only
```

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

* **SphincsLock**: lock script; crypto axiomatized. Param/flag encoding, error
  round-trip, header validity and args-length theorems pass `/statechart`
  exit 0; theorems that unfold `unlock` exit 1 only because of the intentional
  `blake2bPersonal` axiom.
* **Skeleton**: AlwaysSuccess / AlwaysFail template with universal theorems and
  kernel `decide` fixtures; all pass `/statechart` exit 0.
* **NervosDao**: DAO type script (deposit, phase-1, phase-2). 29 fixture
  theorems (kernel `decide`) and 22 universal (`∀`) theorems in
  `Theorems/Universal.lean`, including global no-over-issuance for arbitrary
  multi-input / multi-output transactions. Does **not** prove live-chain AR
  induction or economic dilution properties. Header `dao` values are model
  inputs.

Audit details: `docs/STATECHART_AUDIT.md`.

## Out of scope unless asked

- Proving hash/signature schemes themselves
- Binary/source reproducible builds
- Live-chain AR accumulation / issuance economics
- Exploit PoCs / substituting proofs with full-node regression
