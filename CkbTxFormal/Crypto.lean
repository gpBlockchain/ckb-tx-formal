import CkbTxFormal.Basic
import CkbTxFormal.Transaction

/-!
# Trusted cryptographic surface

SPHINCS+ (FIPS 205 / SLH-DSA) and personalized Blake2b are **axiomatized**.
This project does **not** claim to prove post-quantum signature security.

Personalization strings from `ckb-sphincsplus-common.h`:
* `PERSONAL_SCRIPT  = "ckb-sphincs+-sct"` — multisig configuration hash → script args
* `PERSONAL_MESSAGE = "ckb-sphincs+-msg"` — `CKB_TX_MESSAGE_ALL` signing message
-/

namespace CkbTxFormal

/-- Blake2b personalization for multisig configuration → args. -/
def personalScript : String := "ckb-sphincs+-sct"

/-- Blake2b personalization for CKB_TX_MESSAGE_ALL. -/
def personalMessage : String := "ckb-sphincs+-msg"

/-- Axiomatized Blake2b-256 with a 16-byte personalization string.
    Models `blake2b_init_param` + update + final as used by the lock. -/
axiom blake2bPersonal (personal : String) (msg : Bytes) : Hash32

/-- Configuration hash: `blake2b("ckb-sphincs+-sct", multisig_configuration)`. -/
noncomputable def configHash (config : Bytes) : Hash32 :=
  blake2bPersonal personalScript config

/-- Abstract message digester for `CKB_TX_MESSAGE_ALL` (RFC draft / PR #446).
    The concrete byte schedule is left opaque; only the personalization and
    32-byte output are fixed by the lock. -/
axiom ckbTxMessageAll (tx : Transaction) (witnessArgs : WitnessArgs) : Hash32

/-- SPHINCS+ / SLH-DSA verification oracle (parameterized by param ID).
    Returning `true` means the leaf lock would accept `(pk, sig, msg)`. -/
axiom sphincsVerify (paramId : Nat) (pk sig msg : Bytes) : Bool

end CkbTxFormal
