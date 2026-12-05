import CkbTxFormal.Basic
import CkbTxFormal.Contracts.SphincsLock.Crypto
import CkbTxFormal.Contracts.SphincsLock.Error
import CkbTxFormal.Contracts.SphincsLock.ParamId

/-!
# Multisig configuration and PWOS (sphincs_lock)

Layouts from `docs/advanced.md` and
https://retricsu.github.io/community-scripts/sphincs_lock.md
-/

namespace CkbTxFormal.Contracts.SphincsLock

def reservedS : UInt8 := 0x80

structure MultisigHeader where
  s : UInt8
  r : Nat
  m : Nat
  n : Nat
  deriving Repr, DecidableEq

structure MultisigHeader.Valid (h : MultisigHeader) : Prop where
  s_ok : h.s = reservedS
  n_pos : h.n > 0
  m_pos : h.m > 0
  m_le_n : h.m ≤ h.n
  r_le_m : h.r ≤ h.m

def MultisigHeader.check (h : MultisigHeader) : Option ErrorCode :=
  if h.s ≠ reservedS then some .encoding
  else if h.n = 0 then some .encoding
  else if h.m = 0 then some .encoding
  else if h.m > h.n then some .encoding
  else if h.r > h.m then some .encoding
  else none

structure Pwos where
  flag : UInt8
  pubkey : Bytes
  signature : Option Bytes
  deriving Repr

def Pwos.paramId (p : Pwos) : Nat := flagToParamId p.flag
def Pwos.signed (p : Pwos) : Bool := hasSignature p.flag

structure WitnessLock where
  header : MultisigHeader
  entries : List Pwos
  deriving Repr

def WitnessLock.sigCount (w : WitnessLock) : Nat :=
  w.entries.filter (·.signed = true) |>.length

def WitnessLock.configBytes (w : WitnessLock) : Bytes :=
  let hdr : Bytes := [w.header.s, UInt8.ofNat w.header.r, UInt8.ofNat w.header.m,
                      UInt8.ofNat w.header.n]
  let body := w.entries.flatMap fun p => (signFlag p.flag) :: p.pubkey
  hdr ++ body

noncomputable def WitnessLock.expectedArgs (w : WitnessLock) : Hash32 :=
  configHash w.configBytes

structure WitnessLock.StructurallyValid (w : WitnessLock) : Prop where
  header_ok : MultisigHeader.Valid w.header
  len_eq_n : w.entries.length = w.header.n
  sig_eq_m : w.sigCount = w.header.m
  first_r_signed :
    ∀ i : Nat, i < w.header.r →
      ∃ p, w.entries.get? i = some p ∧ p.signed = true
  params_ok :
    ∀ p ∈ w.entries, isValidParamId p.paramId = true
  pk_len_ok :
    ∀ p ∈ w.entries, pkBytes p.paramId = some p.pubkey.length
  sig_len_ok :
    ∀ p ∈ w.entries,
      (p.signed = true →
        ∃ sig, p.signature = some sig ∧ signBytes p.paramId = some sig.length) ∧
      (p.signed = false → p.signature = none)

def argsLenOk (args : Bytes) : Bool :=
  decide (args.length = 32)

def argsMatchConfig (args : Bytes) (w : WitnessLock) : Prop :=
  argsLenOk args = true ∧
  ∃ h : args.length = 32, Hash32.ofBytes args h = w.expectedArgs

end CkbTxFormal.Contracts.SphincsLock
