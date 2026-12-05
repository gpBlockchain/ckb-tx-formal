import CkbTxFormal.Crypto
import CkbTxFormal.Basic

/-!
# sphincs_lock cryptographic surface

Personalization strings and SPHINCS+ verify are **specific to this contract**.
Generic Blake2b / message-all axioms live in `CkbTxFormal.Crypto`.
-/

namespace CkbTxFormal.Contracts.SphincsLock

/-- Blake2b personalization for multisig configuration → args
    (`PERSONAL_SCRIPT` in ckb-sphincsplus-common.h). -/
def personalScript : String := "ckb-sphincs+-sct"

/-- Blake2b personalization for CKB_TX_MESSAGE_ALL
    (`PERSONAL_MESSAGE` in ckb-sphincsplus-common.h). -/
def personalMessage : String := "ckb-sphincs+-msg"

/-- Configuration hash: `blake2b("ckb-sphincs+-sct", multisig_configuration)`. -/
noncomputable def configHash (config : Bytes) : Hash32 :=
  blake2bPersonal personalScript config

/-- SPHINCS+ / SLH-DSA verification oracle (parameterized by param ID). -/
axiom sphincsVerify (paramId : Nat) (pk sig msg : Bytes) : Bool

end CkbTxFormal.Contracts.SphincsLock
