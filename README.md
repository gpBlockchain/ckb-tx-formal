# CkbTxFormal

Lean 4 formal model of the **CKB transaction / cell / script-group model** as
required by **`sphincs_lock`**
([nervosnetwork/quantum-resistant-lock-script](https://github.com/nervosnetwork/quantum-resistant-lock-script),
community-scripts id [`sphincs_lock`](https://retricsu.github.io/community-scripts/sphincs_lock.md)).

Built for Guopeng / Acceptance Team — Statement layer + checkable theorems,
crypto assumed (no pretend SPHINCS+ security proof).

## 中文说明

本仓库用 Lean 4 把 CKB 交易模型（Cell / Script / Script Group / Witness）以及
`sphincs_lock`（SPHINCS+ / SLH-DSA 多签锁）的**文档化约束与错误码**建成可
`lake build` 的形式化工程：

* **已证明**：错误的 header / args 长度 / witness 结构 / 配置哈希会导致文档中的
  拒绝码（103 / 104 / 106 / 105 等）；结构正确且签名假设有效时接受。
* **未证明（公理）**：Blake2b、SPHINCS+ 验签、`CKB_TX_MESSAGE_ALL` 的具体字节编排。
* 详见 `LIMITATIONS.md`。

## Check / build

```bash
# once: install elan + Lean 4.14 (see lean-toolchain)
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
  | sh -s -- -y --default-toolchain leanprover/lean4:v4.14.0
source "$HOME/.elan/env"

git clone https://github.com/gpBlockchain/ckb-tx-formal.git
cd ckb-tx-formal
./scripts/check.sh
# or: lake build
```

Toolchain: `leanprover/lean4:v4.14.0` (no Mathlib).

## Layout

```
CkbTxFormal/
  Basic.lean              Bytes, Hash32, HashType, Capacity
  Cell.lean               Script, Cell, OutPoint, CellInput
  Transaction.lean        Transaction, WitnessArgs, lock script groups
  Crypto.lean             Trusted axioms (blake2b, message-all, sphincsVerify)
  SphincsLock/
    Error.lean            Error codes 101–111 (from ckb-sphincsplus-common.h)
    ParamId.lean          Param IDs 48–59 + pk/sig sizes (FIPS 205 / sizes.rs)
    Multisig.lean         S/R/M/N header, PWOS, config hash bytes
    Unlock.lean           Statement-level unlock decision procedure
  Theorems/
    Header.lean           Reject 103 on bad S/R/M/N; check ↔ Valid
    Args.lean             Reject 104 / 105
    Witness.lean          Reject 106 (missing lock, N/M/R/param/lens)
    Accept.lean           Well-formed + valid sigs → Accept; 102 / 111
    ScriptGroup.lean      sameGroup refl/symm/trans; first-index witness
```

## What is modeled

### CKB tx model (lock-relevant)

* Cell: `capacity`, `lock`, optional `type`, `data`
* Script: `code_hash`, `hash_type`, `args`
* Transaction: inputs, resolved `inputCells`, outputs, witnesses, cell/header deps
* **Lock script group**: inputs with `Script.sameGroup`; unlock reads
  `WitnessArgs.lock` at the **first group input index**
  (matches docs/advanced.md and sphincs_lock.md)

### sphincs_lock constraints (from docs + C)

| Check | Error |
|-------|-------|
| `args` length ≠ 32 | **104** `ARGS` |
| Missing / empty group `WitnessArgs.lock` | **106** `WITNESS` |
| Header: `S≠0x80`, `N=0`, `M=0`, `M>N`, `R>M` | **103** `ENCODING` |
| PWOS count ≠ N; sig count ≠ M; first R unsigned; bad param/lens; leftover | **106** `WITNESS` |
| `blake2b("ckb-sphincs+-sct", config) ≠ args` | **105** `MULTISIG_HASH` |
| `CKB_TX_MESSAGE_ALL` failure | **102** `MESSAGE` |
| Leaf signature failure | **111** `LEAF_VERIFY` (also **107** `VERIFY` in C leaf path) |

Personalization strings (from `ckb-sphincsplus-common.h`):

* `"ckb-sphincs+-sct"` — multisig configuration → script args
* `"ckb-sphincs+-msg"` — signing message

Param IDs **48–59** and sizes match `ckb-fips205-utils` / generated `sizes.rs`.

## Trusted surface vs proofs

* **Trusted (axioms)**: `blake2bPersonal`, `ckbTxMessageAll`, `sphincsVerify`
* **Proved (no `sorry`)**: see `CkbTxFormal/Theorems/*`
  - `reject_S_ne_reserved`, `reject_N_zero`, `reject_M_zero`, `reject_M_gt_N`, `reject_R_gt_M`
  - `check_none_iff_valid`
  - `reject_args_len`, `reject_multisig_hash`
  - `reject_missing_witness`, `reject_entry_count_ne_N`, `reject_sig_count_ne_M`,
    `reject_first_R_unsigned`, `reject_bad_params_or_lens`
  - `unlock_accepts_well_formed`, `reject_message`, `reject_leaf_verify`
  - script-group `sameGroup` equivalence + first-index witness lemmas

## Doc vs code

Sources consulted:

1. https://retricsu.github.io/community-scripts/sphincs_lock.md
2. https://retricsu.github.io/community-scripts/llms.txt
3. Repo `contracts/c-sphincs-all-in-one-lock/ckb-sphincsplus-{common.h,root-lock.c}`
4. `docs/advanced.md`, `crates/ckb-fips205-utils/src/lib.rs`

Observed notes:

* Community-scripts lists error names matching the C enum **101–111**; the model
  uses those numeric codes.
* Docs say signature failures map to **102 / 107 / 111**; the root lock surfaces
  message-all as **102**, leaf IPC failure as **111**, and leaf verify paths as
  **107**. Our Statement layer distinguishes `message` vs `leafVerify` via
  `UnlockInput` flags (parsing/IPC collapsed).
* Docs mark binary-vs-source as **unverified** for the deployed mainnet hash;
  this project models the **source** behavior, not a binary audit.
* When docs and C disagree on which failure is raised first, the model follows
  the **C** control flow in `multisig_preliminary_check` / `main`.

## Suggested next proofs

1. Byte-level parser from raw `WitnessArgs.lock` → `WitnessLock` with leftover ⇒ 106
2. Relate `WitnessLock.configBytes` to the C blake2b update order (sign_flag cleared)
3. Multisig 2-of-3 / require_first_n scenario lemmas with concrete headers
4. Optional: wire a concrete (axiomatized) `sphincsVerify` fold into `allSigsValid`

## Defaults

* Lean 4.14, no Mathlib
* Only the deployed pure-C lock path (`c-sphincs-all-in-one-lock`)
* Lock-script source of truth: [nervosnetwork/quantum-resistant-lock-script](https://github.com/nervosnetwork/quantum-resistant-lock-script) (not vendored here)
