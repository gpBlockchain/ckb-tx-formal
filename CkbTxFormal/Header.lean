import CkbTxFormal.Basic

/-!
# Block header and packed epoch

Enough fields for `since` (RFC 0017) and `header_deps`.

Epoch packing matches CKB `EpochNumberWithFraction` / RFC 0017:

* `E` (number): bits 0–23
* `I` (index):  bits 24–39
* `L` (length): bits 40–55
-/

namespace CkbTxFormal

/-- Fractional epoch `E + I/L` as used in headers and since-metric `01`. -/
structure Epoch where
  number : Nat
  index  : Nat
  length : Nat
  deriving Repr, DecidableEq

/-- Wire / since value occupies at most 56 bits. -/
def epochValueMask : Nat := (1 <<< 56) - 1

def Epoch.pack (e : Epoch) : Nat :=
  (e.length <<< 40) ||| (e.index <<< 24) ||| e.number

def Epoch.unpack (v : Nat) : Epoch :=
  { number := v &&& ((1 <<< 24) - 1)
    index  := (v >>> 24) &&& ((1 <<< 16) - 1)
    length := (v >>> 40) &&& ((1 <<< 16) - 1) }

/-- RFC 0017: for epoch metric, `I < L`, or both zero (then treat as `I=0, L=1`). -/
def Epoch.sinceFormatOk (e : Epoch) : Bool :=
  decide (e.index < e.length ∨ (e.index = 0 ∧ e.length = 0))

/-- Normalize the both-zero case to `0/1`. -/
def Epoch.normalize (e : Epoch) : Epoch :=
  if e.index = 0 ∧ e.length = 0 then { number := e.number, index := 0, length := 1 }
  else e

/-- Compare fractional epochs: `a ≤ b` ↔
    `(a.number * a.length + a.index) / a.length ≤ (b.number * b.length + b.index) / b.length`
    (after normalize; requires positive lengths). -/
def Epoch.le (a b : Epoch) : Bool :=
  let a := a.normalize
  let b := b.normalize
  if a.length = 0 ∨ b.length = 0 then false
  else
    decide
      ((a.number * a.length + a.index) * b.length ≤
       (b.number * b.length + b.index) * a.length)

def Epoch.lt (a b : Epoch) : Bool :=
  Epoch.le a b && !Epoch.le b a

/-- Add two fractional epochs via rational sum, then re-encode as
    `number = num/den`, `index = num%den`, `length = den` (statement-level;
    wire packing may still fail if fields exceed 24/16/16 bits). -/
def Epoch.add (a b : Epoch) : Epoch :=
  let a := a.normalize
  let b := b.normalize
  let la := max a.length 1
  let lb := max b.length 1
  let num := (a.number * la + a.index) * lb + (b.number * lb + b.index) * la
  let den := la * lb
  { number := num / den, index := num % den, length := den }

/-- Block header fields needed for since / header_deps. -/
structure Header where
  /-- Header hash (for matching `header_deps` entries). -/
  hash : Hash32
  number : Nat
  epoch : Epoch
  /-- Block timestamp in milliseconds (CKB consensus unit). -/
  timestamp : Nat
  version : UInt32 := 0
  parentHash : Hash32 := Hash32.zero
  deriving Repr

end CkbTxFormal
