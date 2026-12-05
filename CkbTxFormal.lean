import CkbTxFormal.Basic
import CkbTxFormal.Cell
import CkbTxFormal.Header
import CkbTxFormal.Since
import CkbTxFormal.Transaction
import CkbTxFormal.Crypto
import CkbTxFormal.Contract
import CkbTxFormal.Framework.ScriptGroup
import CkbTxFormal.Framework.Since
import CkbTxFormal.Framework.WellFormed
import CkbTxFormal.Contracts.SphincsLock.Error
import CkbTxFormal.Contracts.SphincsLock.ParamId
import CkbTxFormal.Contracts.SphincsLock.Crypto
import CkbTxFormal.Contracts.SphincsLock.Multisig
import CkbTxFormal.Contracts.SphincsLock.Unlock
import CkbTxFormal.Contracts.SphincsLock.Theorems.Header
import CkbTxFormal.Contracts.SphincsLock.Theorems.Args
import CkbTxFormal.Contracts.SphincsLock.Theorems.Witness
import CkbTxFormal.Contracts.SphincsLock.Theorems.Accept
import CkbTxFormal.Contracts.Skeleton.Unlock

/-!
# CkbTxFormal — generic CKB contract formal-verification framework

Framework: CKB base structures (tx, header, epoch, since), script groups,
`LockContract` / `TypeContract`, plus contract instances under `Contracts.*`.
-/
