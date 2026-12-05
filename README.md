# CkbTxFormal

**Generic Lean 4 formal-verification framework for CKB (Nervos) contracts**, with
contract instances under `CkbTxFormal/Contracts/`.

* **Framework** — transaction / cell / script-group model, polymorphic
  `LockContract` / `TypeContract`, shared Blake2b & `CKB_TX_MESSAGE_ALL` axioms.
* **Instances** — `Contracts/SphincsLock` (production SPHINCS+ lock) and
  `Contracts/Skeleton` (AlwaysSuccess / AlwaysFail toys).

Repo: https://github.com/gpBlockchain/ckb-tx-formal

## 中文说明

这是面向 **CKB 合约** 的通用形式化验证框架（Lean 4），不是只服务某一个锁：

* 框架层：Cell / Script / Transaction、lock & type script group、通用
  `Verdict ε` / `LockContract ε` 接口。
* 实例层：`sphincs_lock` 把文档与 C 源码中的约束、错误码 101–111 建成可证明的
  Statement；另有 AlwaysSuccess / AlwaysFail 演示如何挂接接口。
* 加密（Blake2b、SPHINCS+ 验签等）为公理，不假装证明后量子安全性。
* 新增合约：按下方 “How to add a new contract” 在 `Contracts/<Name>/` 实现即可。
* 技能：仓库内 [`skills/ckb-contract-formal-verification/SKILL.md`](skills/ckb-contract-formal-verification/SKILL.md)，说明如何对一个合约做形式化验证。

## Check / build

```bash
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
  | sh -s -- -y --default-toolchain leanprover/lean4:v4.14.0
source "$HOME/.elan/env"

git clone https://github.com/gpBlockchain/ckb-tx-formal.git
cd ckb-tx-formal
./scripts/check.sh    # sorry/admit scan + lake build
# or: lake build
```

Toolchain: `leanprover/lean4:v4.14.0` (no Mathlib).

## Layout

```
CkbTxFormal/
  Basic.lean                 Bytes, Hash32, HashType, Capacity
  Cell.lean                  Script, Cell, OutPoint, CellInput
  Transaction.lean           Tx, WitnessArgs, lock/type groups, capacity sums
  Crypto.lean                Shared axioms: blake2bPersonal, ckbTxMessageAll
  Contract.lean              Verdict ε, ScriptContext, LockContract, TypeContract
  Framework/
    ScriptGroup.lean         sameGroup + first-index witness theorems (generic)
  Contracts/
    SphincsLock/
      Error.lean             ErrorCode 101–111; abbrev Result := Verdict ErrorCode
      ParamId.lean           Param IDs 48–59, pk/sig sizes, flag helpers
      Crypto.lean            ckb-sphincs+-sct/msg, configHash, sphincsVerify
      Multisig.lean          S/R/M/N, PWOS, WitnessLock
      Unlock.lean            unlock, lockContract
      Theorems/              Header, Args, Witness, Accept (no sorry)
    Skeleton/
      Unlock.lean            AlwaysSuccess / AlwaysFail + tiny theorems
```

## Framework API (for agents / new contracts)

| Piece | Module | Role |
|-------|--------|------|
| Bytes / Hash32 | `CkbTxFormal.Basic` | Byte strings, 32-byte digests |
| Script / Cell | `CkbTxFormal.Cell` | `Script.sameGroup`, capacity, lock/type |
| Transaction | `CkbTxFormal.Transaction` | inputs, `inputCells`, witnesses, deps; `lockGroupIndices`, `typeGroupIndices`, `groupLockBytes?`, `capacityConserved` |
| Shared crypto | `CkbTxFormal.Crypto` | `blake2bPersonal`, `ckbTxMessageAll` |
| Contract API | `CkbTxFormal.Contract` | see below |
| Generic theorems | `CkbTxFormal.Framework.ScriptGroup` | `sameGroup` refl/symm/trans; first-index lock/type witness lemmas |

### `CkbTxFormal.Contract`

```lean
inductive Verdict (ε : Type) where
  | accept
  | reject (err : ε)

structure ScriptContext where
  script : Script
  tx : Transaction

structure LockContract (ε : Type) where
  verify : ScriptContext → Verdict ε

structure TypeContract (ε : Type) where
  verify : ScriptContext → Verdict ε

def LockContract.run (c : LockContract ε) (script : Script) (tx : Transaction) : Verdict ε
```

Helpers on context: `ScriptContext.groupLockBytes?`, `ScriptContext.firstGroupIndex?`.

Error codes are **per contract** (`ε`). The framework never hardcodes 101–111.

## How to add a new contract

### English recipe

1. **Create a folder** `CkbTxFormal/Contracts/<Name>/` (e.g. `Acp`, `Xudt`).
2. **Define errors** in `Error.lean` under namespace
   `CkbTxFormal.Contracts.<Name>`:
   - `inductive ErrorCode` (or any `ε`)
   - `abbrev Result := Verdict ErrorCode`
3. **Model** args / cell data / witness layouts as structures + predicates
   (see `SphincsLock/Multisig.lean` for a full example, or `Skeleton` for minimal).
4. **Implement unlock** in `Unlock.lean`:
   - A decision function `unlock : … → Verdict ErrorCode` (or `Result`)
   - Optionally package it as
     `def lockContract : LockContract ErrorCode where verify := …`
     using `ScriptContext` (`ctx.script`, `ctx.tx`, `ctx.groupLockBytes?`).
5. **Prove** reject/accept theorems under `Contracts/<Name>/Theorems/` with
   **no `sorry`/`admit`** in end theorems (list unfinished work in
   `LIMITATIONS.md` instead).
6. **Import** the new modules from root `CkbTxFormal.lean`.
7. **Run** `./scripts/check.sh`.

Contract-specific crypto (non-Blake2b schemes, personalization strings) goes
under the instance (e.g. `SphincsLock/Crypto.lean`), not in the framework
`Crypto.lean`.

### 中文步骤（简）

1. 新建 `CkbTxFormal/Contracts/<名字>/`
2. `Error.lean`：合约自己的错误码，`abbrev Result := Verdict ErrorCode`
3. 把 args / witness / 约束建成结构和谓词
4. `Unlock.lean`：写出 `unlock`，需要时包成 `LockContract`
5. `Theorems/` 里证明拒绝/接受；禁止用 `sorry` 冒充完成
6. 根模块 `CkbTxFormal.lean` 加上 import
7. 跑 `./scripts/check.sh`

参考实例：

* 完整锁：`Contracts/SphincsLock/`
* 最小挂接：`Contracts/Skeleton/Unlock.lean`

## Instance: sphincs_lock

Models
[sphincs_lock](https://retricsu.github.io/community-scripts/sphincs_lock.md) /
[quantum-resistant-lock-script](https://github.com/nervosnetwork/quantum-resistant-lock-script).

| Check | Error |
|-------|-------|
| args length ≠ 32 | **104** ARGS |
| missing WitnessArgs.lock | **106** WITNESS |
| bad S/R/M/N header | **103** ENCODING |
| PWOS / N / M / R / param / lengths | **106** WITNESS |
| config hash ≠ args | **105** MULTISIG_HASH |
| message-all failure | **102** MESSAGE |
| leaf sig failure | **111** LEAF_VERIFY |

**Proved** (under `Contracts/SphincsLock/Theorems/`): header/args/witness rejects,
`unlock_accepts_well_formed`, message/leaf rejects, plus framework script-group
lemmas. **Assumed:** Blake2b, SPHINCS+ verify, concrete message-all bytes.

## Instance: Skeleton

`alwaysSuccess` / `alwaysFail` implement `LockContract` directly; theorems are
`rfl`. Use as a template when adding a new contract.

## Trusted surface vs proofs

* **Framework axioms:** `blake2bPersonal`, `ckbTxMessageAll`
* **Sphincs axioms:** `sphincsVerify`, personalization via `configHash`
* **Proved:** all theorems currently imported by `CkbTxFormal.lean` (no sorry)

See `LIMITATIONS.md`.

## Defaults

* Lean 4.14, no Mathlib
* Deployed pure-C sphincs path only for that instance
* Public repo under gpBlockchain; do not force-push
