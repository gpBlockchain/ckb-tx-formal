
/-!
# sphincs_lock error codes

Exact enum from `contracts/c-sphincs-all-in-one-lock/ckb-sphincsplus-common.h`:

```
ERROR_SPHINCSPLUS_ARGUMENTS_LEN = 101
ERROR_SPHINCSPLUS_MESSAGE       = 102
ERROR_SPHINCSPLUS_ENCODING      = 103
ERROR_SPHINCSPLUS_ARGS          = 104
ERROR_SPHINCSPLUS_MULTISIG_HASH = 105
ERROR_SPHINCSPLUS_WITNESS       = 106
ERROR_SPHINCSPLUS_VERIFY        = 107
ERROR_SPHINCSPLUS_ARGV          = 108
ERROR_SPHINCSPLUS_PARAMS        = 109
ERROR_SPHINCSPLUS_UNEXPECTED    = 110
ERROR_SPHINCSPLUS_LEAF_VERIFY   = 111
```

Also documented in https://retricsu.github.io/community-scripts/sphincs_lock.md
-/

namespace CkbTxFormal.SphincsLock

inductive ErrorCode where
  | argumentsLen   -- 101
  | message        -- 102
  | encoding       -- 103
  | args           -- 104
  | multisigHash   -- 105
  | witness        -- 106
  | verify         -- 107
  | argv           -- 108
  | params         -- 109
  | unexpected     -- 110
  | leafVerify     -- 111
  deriving DecidableEq, Repr, Inhabited

/-- Numeric code returned by the on-chain script. -/
def ErrorCode.toNat : ErrorCode → Nat
  | .argumentsLen => 101
  | .message      => 102
  | .encoding     => 103
  | .args         => 104
  | .multisigHash => 105
  | .witness      => 106
  | .verify       => 107
  | .argv         => 108
  | .params       => 109
  | .unexpected   => 110
  | .leafVerify   => 111

/-- Inverse of `toNat` for the documented range. -/
def ErrorCode.ofNat? : Nat → Option ErrorCode
  | 101 => some .argumentsLen
  | 102 => some .message
  | 103 => some .encoding
  | 104 => some .args
  | 105 => some .multisigHash
  | 106 => some .witness
  | 107 => some .verify
  | 108 => some .argv
  | 109 => some .params
  | 110 => some .unexpected
  | 111 => some .leafVerify
  | _   => none

theorem ErrorCode.toNat_ofNat? (e : ErrorCode) :
    ErrorCode.ofNat? e.toNat = some e := by
  cases e <;> rfl

/-- Lock verification result. -/
inductive Result where
  | accept
  | reject (code : ErrorCode)
  deriving DecidableEq, Repr

def Result.isAccept : Result → Bool
  | .accept => true
  | .reject _ => false

end CkbTxFormal.SphincsLock
