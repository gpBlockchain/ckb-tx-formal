import CkbTxFormal.Basic
import CkbTxFormal.Cell
import CkbTxFormal.Transaction
import CkbTxFormal.Crypto
import CkbTxFormal.SphincsLock.Error
import CkbTxFormal.SphincsLock.ParamId
import CkbTxFormal.SphincsLock.Multisig
import CkbTxFormal.SphincsLock.Unlock
import CkbTxFormal.Theorems.Header
import CkbTxFormal.Theorems.Args
import CkbTxFormal.Theorems.Witness
import CkbTxFormal.Theorems.Accept
import CkbTxFormal.Theorems.ScriptGroup

/-!
# CkbTxFormal — formal model of the CKB tx model for sphincs_lock

Statement layer + proved unlock constraints for
`nervosnetwork/quantum-resistant-lock-script` (community id `sphincs_lock`).
-/
