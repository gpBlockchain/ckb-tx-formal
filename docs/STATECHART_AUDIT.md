# Lean v4.34.1 Upgrade & pstack `/statechart` Audit Report (NervosDao, SphincsLock, Skeleton)

## 1. Lean v4.14.0 → v4.34.1 Compatibility Summary

| File | Change | Reason |
| --- | --- | --- |
| `lean-toolchain` | `leanprover/lean4:v4.14.0` → `leanprover/lean4:v4.34.1` | Required by pstack `/statechart` Lean 4 mode |
| `CkbTxFormal/Header.lean:130` | `sorted.get? (sorted.length / 2)` → `sorted[sorted.length / 2]? ` | `List.get?` removed in Lean 4.34 |
| `CkbTxFormal/Contracts/SphincsLock/Multisig.lean:71` | `w.entries.get? i` → `w.entries[i]? ` | `List.get?` removed in Lean 4.34 |
| `CkbTxFormal/Contracts/SphincsLock/Unlock.lean:23` | `w.entries.get? idx` → `w.entries[idx]? ` | `List.get?` removed in Lean 4.34 |
| `CkbTxFormal/Transaction.lean:58` | `List.enum tx.inputCells` → `tx.inputCells.zipIdx.map fun (c, i) => (i, c)` | `List.enum` replaced by `List.zipIdx` |
| `CkbTxFormal/Dao.lean:55` | `List.enum bs \|> .foldl (fun acc (i, b) => ...)` → `bs.zipIdx \|> .foldl (fun acc (b, i) => ...)` | `List.enum` replaced by `List.zipIdx` |
| `CkbTxFormal/Contracts/NervosDao/Verify.lean:186` | `(List.enum tx.inputCells).foldl step (some 0)` → `(tx.inputCells.zipIdx.map fun (c, i) => (i, c)).foldl step (some 0)` | `List.enum` replaced by `List.zipIdx` |

## 2. Kernel Trust-Boundary Hardening & Universal (`∀`) Theorems

### 2.1 `native_decide` → Pure Kernel `decide` Upgrade (29 / 29 Upgraded)

All 29 concrete example theorems in `CkbTxFormal/Contracts/NervosDao/Theorems/` were upgraded from `native_decide` to pure Lean kernel `decide`:

| File | Upgraded Theorems | Build Time | Status |
| --- | :---: | :---: | --- |
| `Theorems/Accept.lean` | 6 / 6 | ~396 ms | All kernel-checked (`decide`) |
| `Theorems/Reject.lean` | 13 / 13 | ~445 ms | All kernel-checked (`decide`) |
| `Theorems/Formula.lean` | 10 / 10 | ~312 ms | All kernel-checked (`decide`) |

Zero `native_decide` tactics remain anywhere under `CkbTxFormal/Contracts/NervosDao/`.

### 2.2 New Universal (`∀`) Theorems (`Theorems/Universal.lean`)

Added 22 public universal (`∀`) theorems & supporting lemmas covering arbitrary scripts, cells, headers, epochs, and arbitrary-length multi-input / multi-output transactions (all closed purely in the Lean kernel with `Quot.sound` and `propext` at most):

| Category | Theorem | Property Proven |
| --- | --- | --- |
| Script Args | `argsOk_eq_false_of_ne_nil` | Non-empty `script.args` makes `argsOk = false` |
| Script Args | `verify_reject_nonempty_args` | Any tx with non-empty DAO `script.args` is rejected with `wrongNumberOfArguments` |
| Script Identity | `verify_reject_non_dao_script` | Any tx whose script fails `isDao` is rejected with `wrongNumberOfArguments` |
| Anti-Forgery (Cell) | `validateNewDepositOutput_reject_bad_len` | Any new DAO output with `data.length ≠ 8` is rejected with `syscall` |
| Anti-Forgery (Cell) | `validateNewDepositOutput_reject_nonzero` | Any new DAO output with 8-byte non-zero data is rejected with `newlyCreatedCell` |
| Anti-Forgery (Cell) | `validateNewDepositOutput_eq_none_iff` | Exact iff: accepted iff `data.length = 8 ∧ bytesToU64LE data = some 0` |
| Anti-Forgery (Step) | `validateOutput_reject_forged_deposit` | Any non-phase-1 DAO output with non-zero 8-byte data is rejected with `newlyCreatedCell` |
| Phase-1 Binding | `validateWithdrawingCell_eq_none_iff` | Exact iff: Phase-1 output exists at same index, is DAO-typed, preserves exact capacity, and writes 8-byte LE deposit block number |
| Phase-1 Binding | `validateInput_phase1_implies_output_binding` | Any accepted Phase-1 deposit input contributes exact principal (zero interest), sets `phase1 = true`, and binds the same-index output |
| 180-Epoch Lock | `depositedEpochs_pos_of_epochAfter` | `epochAfter deposit withdraw = true → depositedEpochs ≥ 1` |
| 180-Epoch Lock | `lockEpochs_dvd_180` | `lockEpochs deposited % 180 = 0` for all `deposited` |
| 180-Epoch Lock | `lockEpochs_ge_180_of_pos` | `deposited ≥ 1 → lockEpochs deposited ≥ 180` |
| 180-Epoch Lock | `lockEpochs_ge_deposited` | `lockEpochs deposited ≥ deposited` for all `deposited` |
| 180-Epoch Lock | `lockEpochs_positive_multiple_of_180` | For any valid `epochAfter` pair, `lockEpochs` is a positive multiple of 180 and `≥ depositedEpochs` |
| Phase-2 Since | `sinceLockPeriodOk_reject_non_absolute_epoch` | Any non-absolute-epoch `since` (`since >>> 56 ≠ 0x20`) is rejected with `incorrectSince` |
| Phase-2 Since | `sinceLockPeriodOk_reject_before_minimal` | Any absolute-epoch `since` before `minimalSinceEpoch` is rejected with `incorrectSince` |
| Header-Dep Binding | `phase2Capacity_reject_header_dep_mismatch` | Mismatch between cell data block number and witness-referenced `header_dep.number` is rejected with `invalidWithdrawBlock` |
| Phase-2 Since (Lifted) | `phase2Capacity_reject_since_before_minimal` | Early Phase-2 `since` causes `phase2Capacity` to reject with `incorrectSince` |
| Global Conservation | `loopFuel_accept_implies_capacity_bound` | Inductive loop invariant: accepted `loopFuel` bounds remaining outputs ≤ remaining validated inputs |
| Global Conservation | `verify_accept_implies_no_over_issuance` | For ANY transaction, `verify i = .accept → i.tx.outputsCapacityNat ≤ totalValidatedInputCapacity i.tx i.env` |
| Global Anti-Forgery | `loopFuel_accept_implies_new_dao_output_valid` | Inductive loop invariant: every non-phase-1 DAO output in an accepted loop satisfies `validateNewDepositOutput = none` |
| Global Anti-Forgery | `verify_accept_implies_new_dao_output_zero_data` | For ANY accepted transaction and ANY output index `k`, every non-phase-1 DAO output has 8-byte zero data |

Verification: `./scripts/check.sh` passes cleanly (`lake build`: 35/35 jobs, zero `sorry`/`admit`, zero `native_decide`, zero warnings).

## 3. `/statechart` Trust-Boundary & Axiom Audit Results (All Exit Code `0`)

| Theorem | Source File | Exit Code | Standard Axioms | Audit Findings |
| --- | --- | :---: | --- | --- |
| `verify_accept_implies_no_over_issuance` | `Theorems/Universal.lean` | `0` | `Quot.sound`, `propext` | **Clean** (15 lemmas, 12 proof blocks; pure kernel) |
| `verify_accept_implies_new_dao_output_zero_data` | `Theorems/Universal.lean` | `0` | `Quot.sound`, `propext` | **Clean** (7 lemmas, 12 proof blocks; pure kernel) |
| `lockEpochs_positive_multiple_of_180` | `Theorems/Universal.lean` | `0` | `Quot.sound`, `propext` | **Clean** (5 lemmas, 1 proof block; pure kernel) |
| `phase2Capacity_reject_since_before_minimal` | `Theorems/Universal.lean` | `0` | `Quot.sound`, `propext` | **Clean** (7 lemmas, 1 proof block; pure kernel) |
| `accept_phase2` (upgraded from `native_decide`) | `Theorems/Accept.lean` | `0` | `Quot.sound`, `propext` | **Clean** (1 lemma, 1 proof block; kernel `decide`) |

## 4. Generated Charts

### 4.1 `verify_accept_implies_no_over_issuance` — `lemmas.mmd`

```mermaid
---
title: "CKB Nervos DAO - Lemma Dependency and Trust Audit"
---
flowchart TD
  n0("verify_accept_implies_no_over_issuance: Accepted tx satisfies outputsCap #60;= validatedInputsCap")
  n1["loopFuel_accept_implies_capacity_bound: Loop invariant bounding remaining outputs #60;= inputs"]
  n2["Contracts.NervosDao.drop_eq_cons_of_getElem?"]
  n3["Contracts.NervosDao.drop_eq_nil_of_getElem?_none"]
  n4["Contracts.NervosDao.foldl_add_shift"]
  n5["Contracts.NervosDao.le_of_getElem?_none"]
  n6["Contracts.NervosDao.lt_length_of_getElem?_some"]
  n7["Contracts.NervosDao.phase2Capacity_inl_ne_accept"]
  n8["Contracts.NervosDao.sumOutputCapFrom_cons"]
  n9["Contracts.NervosDao.sumOutputCapFrom_none"]
  n10["Contracts.NervosDao.sumValidatedInputCapFrom_cons"]
  n11["Contracts.NervosDao.sumValidatedInputCapFrom_none"]
  n12["Contracts.NervosDao.validateInput_inl_ne_accept"]
  n13["Contracts.NervosDao.validateOutput_inl_ne_accept"]
  n14["Contracts.NervosDao.validateOutput_inr_cap"]
  n0 --> n1
  n1 --> n8
  n1 --> n9
  n1 --> n10
  n1 --> n11
  n1 --> n12
  n1 --> n13
  n1 --> n14
  n2 --> n6
  n3 --> n5
  n8 --> n2
  n8 --> n4
  n9 --> n3
  n10 --> n2
  n10 --> n4
  n11 --> n5
  n12 --> n7
  subgraph lg ["Legend"]
    lg0["Theorem"]
    lg1["Arrows mean uses"]
  end
  classDef target fill:#e8f2ff,stroke:#1680f3,stroke-width:2.5px,color:#0d4ea6
  classDef note fill:#fafafa,stroke:#d4d4d8,stroke-width:1px,color:#52525b
  class n0 target
  class lg0 target
  class lg1 note
```

### 4.2 `phase2Capacity_reject_since_before_minimal` — `lemmas.mmd`

```mermaid
---
title: "CKB Nervos DAO - Lemma Dependency and Trust Audit"
---
flowchart TD
  n0("phase2Capacity_reject_since_before_minimal: Phase-2 early since returns incorrectSince")
  n1["depositedEpochs_pos_of_epochAfter: epochAfter implies depositedEpochs #62;= 1"]
  n2["lockEpochs_dvd_180: lockEpochs is always a multiple of 180"]
  n3["lockEpochs_ge_180_of_pos: Positive depositedEpochs implies lockEpochs #62;= 180"]
  n4["lockEpochs_ge_deposited: lockEpochs never rounds below depositedEpochs"]
  n5["lockEpochs_positive_multiple_of_180: Valid epochs enforce #62;= 180 multiple lock period"]
  n6["sinceLockPeriodOk_reject_before_minimal: Since before minimalSinceEpoch rejected"]
  n0 --> n6
  n5 --> n1
  n5 --> n2
  n5 --> n3
  n5 --> n4
  n6 --> n5
  subgraph lg ["Legend"]
    lg0["Theorem"]
    lg1["Arrows mean uses"]
  end
  classDef target fill:#e8f2ff,stroke:#1680f3,stroke-width:2.5px,color:#0d4ea6
  classDef note fill:#fafafa,stroke:#d4d4d8,stroke-width:1px,color:#52525b
  class n0 target
  class lg0 target
  class lg1 note
```

### 4.3 `accept_phase2` (Upgraded to Pure Kernel `decide`) — `lemmas.mmd`

```mermaid
---
title: "CKB Nervos DAO - Lemma Dependency and Trust Audit"
---
flowchart TD
  n0("accept_phase2: Valid Phase-2 withdraw transaction is accepted (kernel decide)")
  subgraph lg ["Legend"]
    lg0["Theorem"]
  end
  classDef target fill:#e8f2ff,stroke:#1680f3,stroke-width:2.5px,color:#0d4ea6
  class n0 target
  class lg0 target
```

## 5. Reproduce Locally

Copy the package to a temporary directory (so `lake setup-file` does not pollute the checkout) and run `statechart`:

```sh
rm -rf /tmp/ckb-tx-formal-sc-pkg-univ
mkdir -p /tmp/ckb-tx-formal-sc-pkg-univ
cp -a . /tmp/ckb-tx-formal-sc-pkg-univ/
rm -rf /tmp/ckb-tx-formal-sc-pkg-univ/.git /tmp/ckb-tx-formal-sc-pkg-univ/.lake
(cd /tmp/ckb-tx-formal-sc-pkg-univ && lake build)

STATECHART="<pstack-skill-dir>/statechart/scripts/statechart"

"$STATECHART" /tmp/ckb-tx-formal-sc-pkg-univ/CkbTxFormal/Contracts/NervosDao/Theorems/Universal.lean verify_accept_implies_no_over_issuance \
  --view scripts/statechart-views/nervos-dao-view.mjs \
  --out /tmp/sc-out-univ-no-over-issuance

"$STATECHART" /tmp/ckb-tx-formal-sc-pkg-univ/CkbTxFormal/Contracts/NervosDao/Theorems/Universal.lean verify_accept_implies_new_dao_output_zero_data \
  --view scripts/statechart-views/nervos-dao-view.mjs \
  --out /tmp/sc-out-univ-new-dao-zero

"$STATECHART" /tmp/ckb-tx-formal-sc-pkg-univ/CkbTxFormal/Contracts/NervosDao/Theorems/Universal.lean lockEpochs_positive_multiple_of_180 \
  --view scripts/statechart-views/nervos-dao-view.mjs \
  --out /tmp/sc-out-univ-lock-epochs

"$STATECHART" /tmp/ckb-tx-formal-sc-pkg-univ/CkbTxFormal/Contracts/NervosDao/Theorems/Universal.lean phase2Capacity_reject_since_before_minimal \
  --view scripts/statechart-views/nervos-dao-view.mjs \
  --out /tmp/sc-out-univ-phase2-since

"$STATECHART" /tmp/ckb-tx-formal-sc-pkg-univ/CkbTxFormal/Contracts/NervosDao/Theorems/Accept.lean accept_phase2 \
  --view scripts/statechart-views/nervos-dao-view.mjs \
  --out /tmp/sc-out-univ-accept-phase2
```

## 6. pstack Workflow Integration (SphincsLock, Skeleton, Repo-wide Gates)

### 6.1 Repo-wide pure-kernel gate

The remaining `native_decide` tactics outside NervosDao were replaced by pure-kernel `decide`. Every replacement compiled without changes to the statements:

| File | Replaced | Replacement |
| --- | :---: | --- |
| `CkbTxFormal/Contracts/SphincsLock/ParamId.lean` | 6 | `by native_decide` → `by decide` (`constructFlag_sha2256s_unsigned`, `constructFlag_sha2256s_signed`, `flagToParamId_0x6a`, `flagToParamId_0x6b`, `hasSignature_0x6a`, `hasSignature_0x6b`) |
| `CkbTxFormal/Framework/Since.lean` | 13 | `native_decide` → `decide` |
| `CkbTxFormal/Dao.lean` | 6 | `native_decide` → `decide` |
| `CkbTxFormal/Framework/Median.lean` | 5 | `native_decide` → `decide` |
| `CkbTxFormal/Capacity.lean` | 3 | `native_decide` → `decide` |
| `CkbTxFormal/Framework/WellFormed.lean` | 1 | `native_decide` → `decide` |

`scripts/check.sh` now strips Lean comments (nested `/- … -/`, `/-- … -/`, and `--` line comments) and fails if any `sorry`, `admit`, or `native_decide` tactic remains under `CkbTxFormal/` or in `CkbTxFormal.lean`. The only remaining textual mention of `native_decide` is inside the module doc comment of `NervosDao/Theorems/Universal.lean`, which the gate ignores.

New `scripts/audit-statechart.sh` locates pstack `statechart` via `$PSTACK_STATECHART` or auto-discovery, copies the package to a temp dir, and runs the Lean `/statechart` audit. `./scripts/check.sh --audit` (or `RUN_STATECHART=1`) requires it; plain `./scripts/check.sh` runs it automatically when `$PSTACK_STATECHART` is set, otherwise prints a note and still passes, so CI without pstack keeps working.

### 6.2 SphincsLock audit

Pure logic / encoding theorems (exit `0`, standard axioms only):

| Theorem | Source File | Exit Code | Result |
| --- | --- | :---: | --- |
| `constructFlag_sha2256s_unsigned` | `SphincsLock/ParamId.lean` | `0` | Clean (kernel `decide`) |
| `flagToParamId_0x6a` | `SphincsLock/ParamId.lean` | `0` | Clean (kernel `decide`) |
| `hasSignature_0x6b` | `SphincsLock/ParamId.lean` | `0` | Clean (kernel `decide`) |
| `ErrorCode.toNat_ofNat?` | `SphincsLock/Error.lean` | `0` | Clean |
| `check_none_iff_valid` | `SphincsLock/Theorems/Header.lean` | `0` | Clean (`∀` over headers) |
| `argsLenOk_iff` | `SphincsLock/Theorems/Args.lean` | `0` | Clean (`∀` over args) |

All 15 theorems in `ParamId.lean`, the `Error.lean` round-trip theorem, `argsLenOk_iff`, and the three header iff/validity theorems were checked manually and all exit `0`.

Intentional crypto trust boundary (exit `1`, expected): every SphincsLock theorem that unfolds `unlock` reaches the configuration-hash check `argsHashOk`, which calls `configHash` → the shared axiom `blake2bPersonal` (`CkbTxFormal/Crypto.lean`). `/statechart` reports exactly that one custom axiom for each of them:

| Theorem | Source File | Exit Code | Custom axioms reported |
| --- | --- | :---: | --- |
| `unlock_accepts_well_formed` | `Theorems/Accept.lean` | `1` | `CkbTxFormal.blake2bPersonal` only |
| `reject_message`, `reject_leaf_verify` | `Theorems/Accept.lean` | `1` | `CkbTxFormal.blake2bPersonal` only |
| `reject_args_len`, `reject_multisig_hash` | `Theorems/Args.lean` | `1` | `CkbTxFormal.blake2bPersonal` only |
| `reject_S_ne_reserved`, `reject_N_zero`, `reject_M_zero`, `reject_M_gt_N`, `reject_R_gt_M` | `Theorems/Header.lean` | `1` | `CkbTxFormal.blake2bPersonal` only |
| `reject_missing_witness`, `reject_entry_count_ne_N`, `reject_sig_count_ne_M`, `reject_first_R_unsigned`, `reject_bad_params_or_lens` | `Theorems/Witness.lean` | `1` | `CkbTxFormal.blake2bPersonal` only |

This is expected and transparent: cryptographic primitives are intentionally left uninterpreted (`blake2bPersonal`, `ckbTxMessageAll`, `sphincsVerify`); signature validity enters the acceptance theorem as a hypothesis (`allSigsValid`). `scripts/audit-statechart.sh` checks three of these informationally: it requires exit `1` and `blake2bPersonal` as the only custom axiom, and fails if anything else appears.

### 6.3 Skeleton template audit

`Contracts/Skeleton/Unlock.lean` gained template theorems: universal (`∀`) `alwaysSuccess_run_forall`, `alwaysFail_run_forall`, `alwaysSuccess_never_rejects`, `alwaysFail_never_accepts`, and kernel-`decide` fixtures `alwaysSuccess_run_empty_decide`, `alwaysFail_run_empty_decide`.

| Theorem | Exit Code | Result |
| --- | :---: | --- |
| `alwaysSuccess_run_forall` | `0` | Clean |
| `alwaysFail_never_accepts` | `0` | Clean |
| `alwaysSuccess_run_empty_decide` | `0` | Clean (kernel `decide`) |
| `alwaysFail_run_empty_decide` | `0` | Clean (kernel `decide`) |

All 10 Skeleton theorems exit `0`.

### 6.4 `./scripts/check.sh --audit` summary

15 / 15 gated theorems exit `0` (NervosDao 5, SphincsLock 6, Skeleton 4); 3 informational SphincsLock theorems exit `1` with only `blake2bPersonal`; overall exit code `0`.

### 6.5 Charts

SphincsLock `constructFlag_sha2256s_unsigned`:

```mermaid
---
title: "CKB SphincsLock - Lemma Dependency and Trust Audit"
---
flowchart TD
  n0("constructFlag_sha2256s_unsigned: Param 53 unsigned encodes flag 0x6a (kernel decide)")
  subgraph lg ["Legend"]
    lg0["Theorem"]
  end
  classDef target fill:#e8f2ff,stroke:#1680f3,stroke-width:2.5px,color:#0d4ea6
  class n0 target
  class lg0 target
```

SphincsLock `unlock_accepts_well_formed` (exit `1`, intentional crypto axiom):

```mermaid
---
title: "CKB SphincsLock - Lemma Dependency and Trust Audit"
---
flowchart TD
  subgraph g0 ["CkbTxFormal.Contracts.SphincsLock.Theorems.Accept"]
    n0("unlock_accepts_well_formed: Well-formed spend with valid signatures is accepted")
  end
  subgraph g1 ["CkbTxFormal.Crypto"]
    n1{{"AXIOM blake2bPersonal: Uninterpreted Blake2b-256 with personalization (shared crypto axiom)<br/>Custom axiom"}}
  end
  n0 ==>|"via def"| n1
  subgraph lg ["Legend"]
    lg0["Theorem"]
    lg1["Custom axiom"]
    lg2["Arrows mean uses"]
  end
  classDef target fill:#e8f2ff,stroke:#1680f3,stroke-width:2.5px,color:#0d4ea6
  classDef axiom fill:#fff3e6,stroke:#e8730c,stroke-width:2.5px,color:#b85a06
  classDef note fill:#fafafa,stroke:#d4d4d8,stroke-width:1px,color:#52525b
  class n0 target
  class n1 axiom
  class lg0 target
  class lg1 axiom
  class lg2 note
```

Skeleton `alwaysSuccess_run_empty_decide`:

```mermaid
---
title: "CkbTxFormal Skeleton Template - Lemma Dependency and Trust Audit"
---
flowchart TD
  n0("alwaysSuccess_run_empty_decide: Empty context accepted (kernel decide fixture)")
  subgraph lg ["Legend"]
    lg0["Theorem"]
  end
  classDef target fill:#e8f2ff,stroke:#1680f3,stroke-width:2.5px,color:#0d4ea6
  class n0 target
  class lg0 target
```
