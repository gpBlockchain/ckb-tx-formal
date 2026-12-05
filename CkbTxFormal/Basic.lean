
/-!
# Basic types for the CKB formal model

Byte strings and fixed-length digests used throughout the Statement layer.
No Mathlib dependency.
-/

namespace CkbTxFormal

/-- A byte. -/
abbrev Byte := UInt8

/-- Arbitrary-length byte string. -/
abbrev Bytes := List Byte

/-- Blake2b-256 digest length used by CKB and by sphincs_lock args / message. -/
def blake2bOutLen : Nat := 32

/-- A 32-byte digest (e.g. script `args`, `CKB_TX_MESSAGE_ALL` output). -/
structure Hash32 where
  bytes : Bytes
  len_eq : bytes.length = blake2bOutLen
  deriving Repr

instance : BEq Hash32 where
  beq a b := a.bytes == b.bytes

theorem Hash32.ext {a b : Hash32} (h : a.bytes = b.bytes) : a = b := by
  cases a; cases b; cases h; rfl

/-- Convenience: build a `Hash32` when length is known. -/
def Hash32.ofBytes (bs : Bytes) (h : bs.length = blake2bOutLen := by decide) : Hash32 :=
  ⟨bs, h⟩

/-- Zero digest (placeholder / default). -/
def Hash32.zero : Hash32 :=
  Hash32.ofBytes (List.replicate 32 (0 : Byte)) (by decide)

/-- Capacity is a 64-bit shannons value in CKB. -/
abbrev Capacity := UInt64

/-- Script hash type as used on chain. -/
inductive HashType where
  | data
  | type
  | data1
  | data2
  deriving DecidableEq, Repr, Inhabited

end CkbTxFormal
