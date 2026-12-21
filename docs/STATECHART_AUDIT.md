# Lean v4.34.1 Upgrade & pstack `/statechart` Audit Report (NervosDao)

## 1. Lean v4.14.0 → v4.34.1 Compatibility Summary

| File | Change | Reason |
| --- | --- | --- |
| `lean-toolchain` | `leanprover/lean4:v4.14.0` → `leanprover/lean4:v4.34.1` | Required by pstack `/statechart` Lean 4 mode |
| `CkbTxFormal/Header.lean:130` | `sorted.get? (sorted.length / 2)` → `sorted[sorted.length / 2]?` | `List.get?` removed in Lean 4.34 |
| `CkbTxFormal/Contracts/SphincsLock/Multisig.lean:71` | `w.entries.get? i` → `w.entries[i]?` | `List.get?` removed in Lean 4.34 |
| `CkbTxFormal/Contracts/SphincsLock/Unlock.lean:23` | `w.entries.get? idx` → `w.entries[idx]?` | `List.get?` removed in Lean 4.34 |
| `CkbTxFormal/Transaction.lean:58` | `List.enum tx.inputCells` → `tx.inputCells.zipIdx.map fun (c, i) => (i, c)` | `List.enum` replaced by `List.zipIdx` |
| `CkbTxFormal/Dao.lean:55` | `List.enum bs \|> .foldl (fun acc (i, b) => ...)` → `bs.zipIdx \|> .foldl (fun acc (b, i) => ...)` | `List.enum` replaced by `List.zipIdx` |
| `CkbTxFormal/Contracts/NervosDao/Verify.lean:186` | `(List.enum tx.inputCells).foldl step (some 0)` → `(tx.inputCells.zipIdx.map fun (c, i) => (i, c)).foldl step (some 0)` | `List.enum` replaced by `List.zipIdx` |

Verification: `./scripts/check.sh` passes cleanly (`lake build`: 34/34 jobs, zero `sorry`/`admit`, zero theorem weakenings).

## 2. `/statechart` Trust-Boundary & Axiom Audit Results

| Theorem | Source File | Exit Code | Standard Axioms | Audit Findings |
| --- | --- | :---: | --- | --- |
| `accept_phase2` | `CkbTxFormal/Contracts/NervosDao/Theorems/Accept.lean` | `1` | `propext`, `Quot.sound` | Unchecked native code (`..._native.native_decide.ax_1`) — no `sorry`, no custom axioms |
| `reject_phase2_since_before_minimal` | `CkbTxFormal/Contracts/NervosDao/Theorems/Reject.lean` | `1` | `propext`, `Quot.sound` | Unchecked native code (`..._native.native_decide.ax_1`) — no `sorry`, no custom axioms |
| `reject_output_capacity_exceeds_max` | `CkbTxFormal/Contracts/NervosDao/Theorems/Reject.lean` | `1` | `propext`, `Quot.sound` | Unchecked native code (`..._native.native_decide.ax_1`) — no `sorry`, no custom axioms |
| `deposit_data_zeros` (kernel baseline) | `CkbTxFormal/Dao.lean` | `0` | `Classical.choice`, `propext`, `Quot.sound` | Clean closed kernel proof (`simp`) |

> **Key takeaway**: None of the `NervosDao` theorems use `sorry`, `admit`, or user-declared custom axioms. However, all theorems under `CkbTxFormal/Contracts/NervosDao/Theorems/` close their goals with `native_decide`, which trusts the Lean native compiler/evaluator (`_native.native_decide.ax_1`) rather than the Lean kernel. `/statechart` intentionally flags this trust boundary with exit code `1`.

## 3. Generated Charts

### 3.1 `accept_phase2` — `lemmas.mmd`

```mermaid
---
title: "CKB Nervos DAO - Lemma Dependency and Trust Audit"
---
flowchart TD
  n0("accept_phase2: Valid Phase-2 withdraw transaction is accepted by Nervos DAO")
  n1{{"native_decide native evaluation axiom<br/>Unchecked native code"}}
  n0 ==> n1
  subgraph lg ["Legend"]
    lg0["Theorem"]
    lg1["Unchecked native code"]
    lg2["Arrows mean uses"]
  end
  classDef target fill:#e8f2ff,stroke:#1680f3,stroke-width:2.5px,color:#0d4ea6
  classDef native fill:#ffecee,stroke:#e72e3b,stroke-width:2.5px,color:#cd2834
  classDef note fill:#fafafa,stroke:#d4d4d8,stroke-width:1px,color:#52525b
  class n0 target
  class n1 native
  class lg0 target
  class lg1 native
  class lg2 note
```

### 3.2 `reject_phase2_since_before_minimal` — `lemmas.mmd`

```mermaid
---
title: "CKB Nervos DAO - Lemma Dependency and Trust Audit"
---
flowchart TD
  n0("reject_phase2_since_before_minimal: Since before 180-epoch lock returns incorrectSince")
  n1{{"native_decide native evaluation axiom<br/>Unchecked native code"}}
  n0 ==> n1
  subgraph lg ["Legend"]
    lg0["Theorem"]
    lg1["Unchecked native code"]
    lg2["Arrows mean uses"]
  end
  classDef target fill:#e8f2ff,stroke:#1680f3,stroke-width:2.5px,color:#0d4ea6
  classDef native fill:#ffecee,stroke:#e72e3b,stroke-width:2.5px,color:#cd2834
  classDef note fill:#fafafa,stroke:#d4d4d8,stroke-width:1px,color:#52525b
  class n0 target
  class n1 native
  class lg0 target
  class lg1 native
  class lg2 note
```

### 3.3 `reject_output_capacity_exceeds_max` — `lemmas.mmd`

```mermaid
---
title: "CKB Nervos DAO - Lemma Dependency and Trust Audit"
---
flowchart TD
  n0("reject_output_capacity_exceeds_max: Output over AR max withdraw returns incorrectCapacity")
  n1{{"native_decide native evaluation axiom<br/>Unchecked native code"}}
  n0 ==> n1
  subgraph lg ["Legend"]
    lg0["Theorem"]
    lg1["Unchecked native code"]
    lg2["Arrows mean uses"]
  end
  classDef target fill:#e8f2ff,stroke:#1680f3,stroke-width:2.5px,color:#0d4ea6
  classDef native fill:#ffecee,stroke:#e72e3b,stroke-width:2.5px,color:#cd2834
  classDef note fill:#fafafa,stroke:#d4d4d8,stroke-width:1px,color:#52525b
  class n0 target
  class n1 native
  class lg0 target
  class lg1 native
  class lg2 note
```

### 3.4 `deposit_data_zeros` (Clean Kernel Baseline) — `lemmas.mmd`

```mermaid
---
title: "CKB Nervos DAO - Lemma Dependency and Trust Audit"
---
flowchart TD
  n0("deposit_data_zeros: 8-byte all-zero DAO cell satisfies isDaoDeposit")
  subgraph lg ["Legend"]
    lg0["Theorem"]
  end
  classDef target fill:#e8f2ff,stroke:#1680f3,stroke-width:2.5px,color:#0d4ea6
  class n0 target
  class lg0 target
```

## 4. Reproduce Locally

Copy the package to a temporary directory (so `lake setup-file` does not pollute the checkout) and run `statechart`:

```sh
rm -rf /tmp/ckb-tx-formal-sc-pkg
mkdir -p /tmp/ckb-tx-formal-sc-pkg
cp -a . /tmp/ckb-tx-formal-sc-pkg/
rm -rf /tmp/ckb-tx-formal-sc-pkg/.git /tmp/ckb-tx-formal-sc-pkg/.lake
(cd /tmp/ckb-tx-formal-sc-pkg && lake build)

STATECHART="<pstack-skill-dir>/statechart/scripts/statechart"

"$STATECHART" /tmp/ckb-tx-formal-sc-pkg/CkbTxFormal/Contracts/NervosDao/Theorems/Accept.lean accept_phase2 \
  --view scripts/statechart-views/nervos-dao-view.mjs \
  --out /tmp/ckb-tx-formal-sc-out-accept_phase2

"$STATECHART" /tmp/ckb-tx-formal-sc-pkg/CkbTxFormal/Contracts/NervosDao/Theorems/Reject.lean reject_phase2_since_before_minimal \
  --view scripts/statechart-views/nervos-dao-view.mjs \
  --out /tmp/ckb-tx-formal-sc-out-reject_since

"$STATECHART" /tmp/ckb-tx-formal-sc-pkg/CkbTxFormal/Contracts/NervosDao/Theorems/Reject.lean reject_output_capacity_exceeds_max \
  --view scripts/statechart-views/nervos-dao-view.mjs \
  --out /tmp/ckb-tx-formal-sc-out-reject_capacity

"$STATECHART" /tmp/ckb-tx-formal-sc-pkg/CkbTxFormal/Dao.lean deposit_data_zeros \
  --view scripts/statechart-views/nervos-dao-view.mjs \
  --out /tmp/ckb-tx-formal-sc-out-deposit_data_zeros
```
