import CkbTxFormal.Transaction
import CkbTxFormal.Crypto
import CkbTxFormal.SphincsLock.Error
import CkbTxFormal.SphincsLock.Multisig

/-!
# sphincs_lock unlock semantics

Models the root-lock decision procedure from
`ckb-sphincsplus-root-lock.c` at the Statement level:

1. Load current script; require `args.size == 32` → else **104 ARGS**
2. Load first group witness as WitnessArgs; require non-empty `lock` → else **106 WITNESS**
3. Parse header; encoding fails → **103 ENCODING**
4. Walk PWOS; param/length/threshold/require_first_n/leftover → **106 WITNESS**
5. Config hash ≠ args → **105 MULTISIG_HASH**
6. Build `CKB_TX_MESSAGE_ALL` message → failure **102 MESSAGE**
7. Verify each present signature (via leaf exec/spawn) → **107 VERIFY** / **111 LEAF_VERIFY**

Crypto steps 6–7 are parameterized by axioms in `Crypto.lean`.
-/

namespace CkbTxFormal.SphincsLock

/-- Abstract parsed view fed to the unlock checker. -/
structure UnlockInput where
  script : Script
  tx : Transaction
  witnessLock : Option WitnessLock
  messageOk : Bool := true
  allSigsValid : Bool := true

/-- First `R` PWOS entries must all be signed (require_first_n). -/
def firstRSigned (w : WitnessLock) : Bool :=
  (List.range w.header.r).all fun idx =>
    match w.entries.get? idx with
    | some p => p.signed
    | none => false

/-- Param ID + pubkey/sig length checks for every PWOS. -/
def paramsAndLensOk (w : WitnessLock) : Bool :=
  w.entries.all fun p =>
    isValidParamId p.paramId &&
    (match pkBytes p.paramId with
     | some n => decide (p.pubkey.length = n)
     | none => false) &&
    (if p.signed then
       match p.signature, signBytes p.paramId with
       | some sig, some n => decide (sig.length = n)
       | _, _ => false
     else decide (p.signature = none))

/-- Args equal the blake2b("ckb-sphincs+-sct", config) digest bytes. -/
noncomputable def argsHashOk (args : Bytes) (w : WitnessLock) : Bool :=
  argsLenOk args && (args == w.expectedArgs.bytes)

/-- High-level unlock decision (Statement layer). -/
noncomputable def unlock (i : UnlockInput) : Result :=
  if argsLenOk i.script.args = false then
    .reject .args
  else
    match i.witnessLock with
    | none => .reject .witness
    | some w =>
      match MultisigHeader.check w.header with
      | some e => .reject e
      | none =>
        if w.entries.length ≠ w.header.n then .reject .witness
        else if w.sigCount ≠ w.header.m then .reject .witness
        else if firstRSigned w = false then .reject .witness
        else if paramsAndLensOk w = false then .reject .witness
        else if argsHashOk i.script.args w = false then .reject .multisigHash
        else if i.messageOk = false then .reject .message
        else if i.allSigsValid = false then .reject .leafVerify
        else .accept

/-- Convenience: reject with encoding when header is invalid. -/
def headerReject (h : MultisigHeader) : Result :=
  match MultisigHeader.check h with
  | some e => .reject e
  | none => .accept

end CkbTxFormal.SphincsLock
