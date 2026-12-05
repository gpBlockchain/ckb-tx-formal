import CkbTxFormal.Basic
import CkbTxFormal.Crypto
import CkbTxFormal.SphincsLock.Error
import CkbTxFormal.SphincsLock.ParamId

/-!
# Multisig configuration and PWOS

Layouts from `docs/advanced.md` and
https://retricsu.github.io/community-scripts/sphincs_lock.md

**Configuration** (hashed into script `args` with personal `"ckb-sphincs+-sct"`):
```
S(1) ‖ R(1) ‖ M(1) ‖ N(1) ‖ (sign_flag ‖ pubkey)×N
```
`S = 0x80`, `N > 0`, `0 < M ≤ N`, `R ≤ M`; config flags have lowest bit 0.

**Witness lock**:
```
S ‖ R ‖ M ‖ N ‖ PWOS×N
```
Exactly `M` signatures; first `R` PWOS must be signed; no trailing bytes.

Errors: header → **103**; PWOS/leftover/empty lock → **106**; hash ≠ args → **105**.
-/

namespace CkbTxFormal.SphincsLock

/-- Reserved header byte (`MULTISIG_RESERVED_FIELD_VALUE`). -/
def reservedS : UInt8 := 0x80

/-- Multisig header S, R, M, N. -/
structure MultisigHeader where
  s : UInt8
  r : Nat
  m : Nat
  n : Nat
  deriving Repr, DecidableEq

/-- Doc / C encoding constraints on the header. -/
structure MultisigHeader.Valid (h : MultisigHeader) : Prop where
  s_ok : h.s = reservedS
  n_pos : h.n > 0
  m_pos : h.m > 0
  m_le_n : h.m ≤ h.n
  r_le_m : h.r ≤ h.m

/-- Executable checker: `none` = OK, `some code` = reject. -/
def MultisigHeader.check (h : MultisigHeader) : Option ErrorCode :=
  if h.s ≠ reservedS then some .encoding
  else if h.n = 0 then some .encoding
  else if h.m = 0 then some .encoding
  else if h.m > h.n then some .encoding
  else if h.r > h.m then some .encoding
  else none

/-- One PWOS entry: param flag, pubkey, optional signature. -/
structure Pwos where
  flag : UInt8
  pubkey : Bytes
  signature : Option Bytes
  deriving Repr

def Pwos.paramId (p : Pwos) : Nat := flagToParamId p.flag

def Pwos.signed (p : Pwos) : Bool := hasSignature p.flag

/-- Full witness-lock payload after parsing. -/
structure WitnessLock where
  header : MultisigHeader
  entries : List Pwos
  deriving Repr

/-- Count of PWOS entries that carry a signature. -/
def WitnessLock.sigCount (w : WitnessLock) : Nat :=
  w.entries.filter (·.signed = true) |>.length

/-- Config bytes hashed into args: header + (sign_flag ‖ pubkey)×N
    (signature bit cleared on each flag). -/
def WitnessLock.configBytes (w : WitnessLock) : Bytes :=
  let hdr : Bytes := [w.header.s, UInt8.ofNat w.header.r, UInt8.ofNat w.header.m,
                      UInt8.ofNat w.header.n]
  let body := w.entries.flatMap fun p =>
    (signFlag p.flag) :: p.pubkey
  hdr ++ body

/-- Predicted script args = blake2b personal script of config bytes. -/
noncomputable def WitnessLock.expectedArgs (w : WitnessLock) : Hash32 :=
  configHash w.configBytes

/-- Structural witness-lock constraints (excluding crypto verify). -/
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
    ∀ p ∈ w.entries,
      pkBytes p.paramId = some p.pubkey.length
  sig_len_ok :
    ∀ p ∈ w.entries,
      (p.signed = true →
        ∃ sig, p.signature = some sig ∧ signBytes p.paramId = some sig.length) ∧
      (p.signed = false → p.signature = none)

/-- Script `args` must be exactly 32 bytes (error 104). -/
def argsLenOk (args : Bytes) : Bool :=
  decide (args.length = 32)

/-- Args match the configuration hash (error 105 on mismatch). -/
def argsMatchConfig (args : Bytes) (w : WitnessLock) : Prop :=
  argsLenOk args = true ∧
  ∃ h : args.length = 32, Hash32.ofBytes args h = w.expectedArgs

end CkbTxFormal.SphincsLock
