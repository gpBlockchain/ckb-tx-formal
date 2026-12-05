import CkbTxFormal.Contract

/-!
# sphincs_lock error codes

Exact enum from `contracts/c-sphincs-all-in-one-lock/ckb-sphincsplus-common.h`
(also https://retricsu.github.io/community-scripts/sphincs_lock.md).

Framework verdict type is `CkbTxFormal.Verdict ε`; here `ε = ErrorCode`.
-/

namespace CkbTxFormal.Contracts.SphincsLock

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

/-- sphincs_lock result = framework `Verdict ErrorCode`. -/
abbrev Result := Verdict ErrorCode

end CkbTxFormal.Contracts.SphincsLock
