import CkbTxFormal.Basic
import CkbTxFormal.Transaction

/-!
# Shared cryptographic axioms (contract-agnostic)

Personalized Blake2b and `CKB_TX_MESSAGE_ALL` are used by many CKB locks.
Contract-specific schemes (e.g. SPHINCS+) live under `Contracts/…`.
-/

namespace CkbTxFormal

/-- Axiomatized Blake2b-256 with a personalization string.
    Models `blake2b_init_param` + update + final. -/
axiom blake2bPersonal (personal : String) (msg : Bytes) : Hash32

/-- Abstract `CKB_TX_MESSAGE_ALL` digester (RFC draft / nervosnetwork/rfcs#446).
    Personalization is chosen by the calling contract when hashing further. -/
axiom ckbTxMessageAll (tx : Transaction) (witnessArgs : WitnessArgs) : Hash32

end CkbTxFormal
