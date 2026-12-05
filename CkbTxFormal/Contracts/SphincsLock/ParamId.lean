import CkbTxFormal.Basic

/-!
# SPHINCS+ / SLH-DSA parameter IDs and sizes

Canonical source: `crates/ckb-fips205-utils/src/lib.rs` (`ParamId` enum).
Sizes from generated `sizes.rs` / FIPS 205 Table 2 (as cited by sphincs_lock.md).

| ID | Suite              | pk | sig   |
|----|--------------------|----|-------|
| 48 | SHA2-128f          | 32 | 17088 |
| 49 | SHA2-128s          | 32 | 7856  |
| 50 | SHA2-192f          | 48 | 35664 |
| 51 | SHA2-192s          | 48 | 16224 |
| 52 | SHA2-256f          | 64 | 49856 |
| 53 | SHA2-256s          | 64 | 29792 |
| 54 | SHAKE-128f         | 32 | 17088 |
| 55 | SHAKE-128s         | 32 | 7856  |
| 56 | SHAKE-192f         | 48 | 35664 |
| 57 | SHAKE-192s         | 48 | 16224 |
| 58 | SHAKE-256f         | 64 | 49856 |
| 59 | SHAKE-256s         | 64 | 29792 |

Flag layout (`ckb-sphincsplus-common.h`):
* `MULTISIG_HAS_SIGNATURE(flag) = (flag & 1) != 0`
* `MULTISIG_SIGN_FLAG(flag)     = flag & 0xFE`
* `MULTISIG_FLAG_TO_PARAM_ID(flag) = flag >> 1`
-/

namespace CkbTxFormal.Contracts.SphincsLock

/-- Supported param IDs are exactly `{48,…,59}`. -/
def isValidParamId (id : Nat) : Bool :=
  decide (48 ≤ id ∧ id ≤ 59)

/-- Public-key length in bytes for a param ID. -/
def pkBytes : Nat → Option Nat
  | 48 | 49 | 54 | 55 => some 32
  | 50 | 51 | 56 | 57 => some 48
  | 52 | 53 | 58 | 59 => some 64
  | _ => none

/-- Signature length in bytes for a param ID. -/
def signBytes : Nat → Option Nat
  | 48 | 54 => some 17088
  | 49 | 55 => some 7856
  | 50 | 56 => some 35664
  | 51 | 57 => some 16224
  | 52 | 58 => some 49856
  | 53 | 59 => some 29792
  | _ => none

theorem pkBytes_isSome_48 : (pkBytes 48).isSome = true := rfl
theorem pkBytes_isSome_59 : (pkBytes 59).isSome = true := rfl
theorem pkBytes_none_47 : pkBytes 47 = none := rfl
theorem pkBytes_none_60 : pkBytes 60 = none := rfl

theorem signBytes_sha2_128s : signBytes 49 = some 7856 := rfl
theorem signBytes_sha2_256f : signBytes 52 = some 49856 := rfl

theorem isValidParamId_48 : isValidParamId 48 = true := rfl
theorem isValidParamId_59 : isValidParamId 59 = true := rfl
theorem isValidParamId_47 : isValidParamId 47 = false := rfl

/-- Flag helpers matching the C macros. -/
def hasSignature (flag : UInt8) : Bool :=
  (flag &&& (1 : UInt8)) != 0

def signFlag (flag : UInt8) : UInt8 :=
  flag &&& (0xFE : UInt8)

def flagToParamId (flag : UInt8) : Nat :=
  flag.toNat / 2

def constructFlag (paramId : Nat) (signed : Bool) : UInt8 :=
  UInt8.ofNat (paramId * 2 + if signed then 1 else 0)

/-- Concrete 1-of-1 SHA2-256s config flag (docs/advanced.md: `0x6a` = param 53, unsigned). -/
theorem constructFlag_sha2256s_unsigned :
    constructFlag 53 false = (0x6a : UInt8) := by native_decide

theorem constructFlag_sha2256s_signed :
    constructFlag 53 true = (0x6b : UInt8) := by native_decide

theorem flagToParamId_0x6a : flagToParamId 0x6a = 53 := by native_decide
theorem flagToParamId_0x6b : flagToParamId 0x6b = 53 := by native_decide
theorem hasSignature_0x6a : hasSignature 0x6a = false := by native_decide
theorem hasSignature_0x6b : hasSignature 0x6b = true := by native_decide

end CkbTxFormal.Contracts.SphincsLock
