import CkbTxFormal.Contract
import CkbTxFormal.Contracts.SphincsLock.Error
import CkbTxFormal.Contracts.SphincsLock.Multisig

/-!
# sphincs_lock unlock semantics

Statement-level decision procedure from `ckb-sphincsplus-root-lock.c`.
Hooks the generic `LockContract` interface via `lockContract`.
-/

namespace CkbTxFormal.Contracts.SphincsLock

structure UnlockInput where
  script : Script
  tx : Transaction
  witnessLock : Option WitnessLock
  messageOk : Bool := true
  allSigsValid : Bool := true

def firstRSigned (w : WitnessLock) : Bool :=
  (List.range w.header.r).all fun idx =>
    match w.entries.get? idx with
    | some p => p.signed
    | none => false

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

noncomputable def argsHashOk (args : Bytes) (w : WitnessLock) : Bool :=
  argsLenOk args && (args == w.expectedArgs.bytes)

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

def headerReject (h : MultisigHeader) : Result :=
  match MultisigHeader.check h with
  | some e => .reject e
  | none => .accept

/-- Bridge: build `UnlockInput` from a generic `ScriptContext` when the
    caller has already parsed the group witness lock bytes. -/
noncomputable def verifyFromParsed
    (ctx : ScriptContext) (witnessLock : Option WitnessLock)
    (messageOk allSigsValid : Bool) : Result :=
  unlock {
    script := ctx.script
    tx := ctx.tx
    witnessLock := witnessLock
    messageOk := messageOk
    allSigsValid := allSigsValid
  }

/-- Generic `LockContract` instance. Parsing / crypto flags are parameters
    of `verifyFromParsed`; the packaged contract always rejects with
    `.witness` when no parsed lock is supplied via a richer driver.
    For theorem work prefer `unlock` / `verifyFromParsed` directly. -/
noncomputable def lockContract (witnessLock : Option WitnessLock)
    (messageOk allSigsValid : Bool) : LockContract ErrorCode where
  verify := fun ctx =>
    verifyFromParsed ctx witnessLock messageOk allSigsValid

end CkbTxFormal.Contracts.SphincsLock
