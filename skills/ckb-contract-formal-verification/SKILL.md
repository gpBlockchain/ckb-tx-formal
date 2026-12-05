---
name: ckb-contract-formal-verification
description: >-
  Use when the user gives a CKB (Nervos) contract (repo, source, lock or type
  script) and wants formal verification or formal testing against the CKB
  transaction model, or wants to add a contract instance to the CkbTxFormal Lean
  4 framework.
---
# CKB contract formal verification

Formalize a CKB lock or type script as a Lean 4 instance of the **CkbTxFormal** framework (generic transaction / cell / script-group model + `LockContract` / `TypeContract`). This is modeling and proving accept/reject theorems, not running the contract on a node.

Default framework repo: [gpBlockchain/ckb-tx-formal](https://github.com/gpBlockchain/ckb-tx-formal) (Lean 4.14, no Mathlib). Work on a clone; do not force-push unless the user asks.

## What the user sends

Usage is one sentence they can copy to an agent, for example:

> 用 CkbTxFormal 对 <合约仓库或文档链接> 做形式化验证，按 ckb-contract-formal-verification 把它加成一个合约实例并跑通 check.sh

No separate install step. If Lean 4.14 / elan is missing on the machine doing the work, install it as in the framework README, then continue.

## Steps

1. **Read the contract, do not invent rules.** Start from the contract source (C/Rust) and any official docs (error codes, args, witness layout, constraints). If docs and code disagree, follow the **code** and record the discrepancy. Never invent error codes or checks that are not in the source.

2. **Open or clone the framework** and add an instance under `CkbTxFormal/Contracts/<Name>/` (PascalCase name, e.g. `SphincsLock`, `Acp`). Look at:
   - Full lock: `Contracts/SphincsLock/`
   - Minimal hook-up: `Contracts/Skeleton/Unlock.lean` (AlwaysSuccess / AlwaysFail)

3. **Define errors** in `Error.lean` under namespace `CkbTxFormal.Contracts.<Name>`:
   - Contract-specific `inductive ErrorCode` (or another `ε`)
   - `abbrev Result := Verdict ErrorCode`
   - Do not put this contract's codes into the framework; `Verdict ε` is already parameterized.

4. **Model** script `args`, cell data, and witness layouts as structures and predicates (see `SphincsLock/Multisig.lean`). Prefer an explicit parse of `WitnessArgs.lock` / `WitnessArgs.input_type` when the source does that. If you must start from a pre-parsed structure, say so in `LIMITATIONS.md` and still prove the checks that exist at that layer.

5. **Implement** `Unlock.lean` (or a type-script equivalent):
   - A decision function `unlock` (or `verify`) returning `Verdict ErrorCode`
   - Package it as `def lockContract : LockContract ErrorCode where verify := …` (or `TypeContract`)
   - Use `CkbTxFormal.Contract`: `ScriptContext` (`script`, `tx`), helpers `groupLockBytes?`, `firstGroupIndex?`, and `LockContract.run`
   - Reuse framework modules: `Basic`, `Cell`, `Transaction` (lock/type groups, `capacityConserved`), `Crypto` (`blake2bPersonal`, `ckbTxMessageAll`)
   - Contract-specific crypto (other schemes, personalization strings) stays in the instance, e.g. `Contracts/<Name>/Crypto.lean` — axiomatize verification, do **not** pretend to have proved cryptographic security.

6. **Prove** accept/reject theorems under `Contracts/<Name>/Theorems/`:
   - Each documented or source-level reject path should have a theorem naming the error
   - At least one well-formed accept theorem (crypto may be an assumption/hypothesis)
   - End theorems must have **no `sorry` / `admit`**. Unfinished work goes in `LIMITATIONS.md`, not as a claimed theorem.
   - Generic script-group facts already live in `CkbTxFormal.Framework.ScriptGroup`; prove only what is new for this contract.

7. **Wire and check.** Import the new modules from root `CkbTxFormal.lean`. Run:
   ```bash
   source "$HOME/.elan/env"   # if needed
   ./scripts/check.sh          # sorry/admit scan + lake build
   ```
   Fix until it passes. If the user wants the work in the public repo, commit and push normally (never force-push unless they ask).

8. **Report** in the user's language: what was modeled, which theorems were actually proved vs axiomatized, doc-vs-code mismatches, and leftover limitations. Do not imply the deployed binary was verified unless that was in scope and done.

## Framework API (quick reference)

- `Verdict ε` := `.accept` | `.reject err`
- `ScriptContext` := `script` + `tx`
- `LockContract ε` / `TypeContract ε` := `verify : ScriptContext → Verdict ε`
- `LockContract.run c script tx`
- Transaction helpers: `lockGroupIndices`, `typeGroupIndices`, `groupWitness?`, `groupLockBytes?`, `capacityConserved`

## Out of scope unless the user asks

- Proving the hash or signature scheme itself (SPHINCS+, secp256k1, …)
- Reproducible-build / binary-vs-source audits of a deployed code hash
- Exploit PoCs, or running a full node regression in place of proofs
