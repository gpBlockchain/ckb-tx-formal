import CkbTxFormal.Basic

/-!
# Block header, packed epoch, and median time

Epoch packing matches CKB `EpochNumberWithFraction` / RFC 0017:

* `E` (number): bits 0–23 (max `2^24`)
* `I` (index):  bits 24–39 (max `2^16`)
* `L` (length): bits 40–55 (max `2^16`)

`Epoch.add?` follows `ckb-std` / CKB `Add for EpochNumberWithFraction`
(rational add + GCD reduce + field bounds via `create`).

Median time: consensus constant `MEDIAN_TIME_BLOCK_COUNT = 37`
(`ckb` `spec/src/consensus.rs`).

Header `dao` is the 32-byte field from RFC 0023 / RFC 0027:
`C_i ‖ AR_i ‖ S_i ‖ U_i` (each unsigned 64-bit little-endian).
-/

namespace CkbTxFormal

/-- Past blocks used for median timestamp (CKB consensus default). -/
def MEDIAN_TIME_BLOCK_COUNT : Nat := 37

structure Epoch where
  number : Nat
  index  : Nat
  length : Nat
  deriving Repr, DecidableEq

def epochNumberMax : Nat := 1 <<< 24
def epochIndexMax  : Nat := 1 <<< 16
def epochLengthMax : Nat := 1 <<< 16

def Epoch.pack (e : Epoch) : Nat :=
  (e.length <<< 40) ||| (e.index <<< 24) ||| e.number

def Epoch.unpack (v : Nat) : Epoch :=
  { number := v &&& ((1 <<< 24) - 1)
    index  := (v >>> 24) &&& ((1 <<< 16) - 1)
    length := (v >>> 40) &&& ((1 <<< 16) - 1) }

/-- CKB `is_well_formed`: length > 0 ∧ index < length. -/
def Epoch.isWellFormed (e : Epoch) : Bool :=
  decide (e.length > 0 ∧ e.index < e.length)

/-- RFC 0017 since-increment: `I < L`, or both zero. -/
def Epoch.isWellFormedIncrement (e : Epoch) : Bool :=
  decide (e.index < e.length ∨ (e.index = 0 ∧ e.length = 0))

/-- Alias used by since decode. -/
def Epoch.sinceFormatOk (e : Epoch) : Bool :=
  Epoch.isWellFormedIncrement e

/-- CKB `normalize`: length 0 → `{number, 0, 1}`. -/
def Epoch.normalize (e : Epoch) : Epoch :=
  if e.length = 0 then { number := e.number, index := 0, length := 1 } else e

/-- Bounded constructor (`EpochNumberWithFraction::create`). -/
def Epoch.create (number index length : Nat) : Option Epoch :=
  if number < epochNumberMax ∧ index < epochIndexMax ∧ length < epochLengthMax
      ∧ length > 0 ∧ index < length then
    some { number := number, index := index, length := length }
  else none

/-- Compare like CKB `PartialOrd`: by number, then
    `index * other.length` vs `other.index * length`. -/
def Epoch.le (a b : Epoch) : Bool :=
  let a := a.normalize
  let b := b.normalize
  if a.number < b.number then true
  else if a.number > b.number then false
  else decide (a.index * b.length ≤ b.index * a.length)

def Epoch.lt (a b : Epoch) : Bool :=
  Epoch.le a b && !Epoch.le b a

/-- CKB-style add; `none` on overflow / out-of-bounds fields. -/
def Epoch.add? (self rhs : Epoch) : Option Epoch :=
  let self := self.normalize
  let rhs := rhs.normalize
  let number0 := self.number + rhs.number
  let numerator := self.index * rhs.length + rhs.index * self.length
  let denominator := self.length * rhs.length
  if denominator = 0 then none
  else
    let g := Nat.gcd numerator denominator
    let numerator := numerator / g
    let denominator := denominator / g
    let full := numerator / denominator
    let number := number0 + full
    let numerator := numerator % denominator
    Epoch.create number numerator denominator

/-- Total add used by since when overflow must reject. -/
def Epoch.add (a b : Epoch) : Epoch :=
  (Epoch.add? a b).getD { number := 0, index := 0, length := 1 }

structure Header where
  hash : Hash32
  number : Nat
  epoch : Epoch
  /-- Timestamp in milliseconds. -/
  timestamp : Nat
  version : UInt32 := 0
  parentHash : Hash32 := Hash32.zero
  /-- RFC 0023/0027: 32-byte `dao` = `C_i ‖ AR_i ‖ S_i ‖ U_i` (u64 LE each). -/
  dao : Bytes := List.replicate 32 (0 : Byte)
  deriving Repr

/-- Insert `x` into an ascending list. -/
def listInsertAsc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: yt => if x ≤ y then x :: y :: yt else y :: listInsertAsc x yt

/-- Insertion sort ascending (no Mathlib). -/
def listSortAsc (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => listInsertAsc x acc) []

/-- Median of a non-empty list: sort ascending, take middle element
    (`sorted[len/2]`). For the consensus window of 37 this is the 19th
    element (0-based index 18). Empty → `none`. -/
def medianTimestamp (timestamps : List Nat) : Option Nat :=
  match timestamps with
  | [] => none
  | _ =>
    let sorted := listSortAsc timestamps
    sorted.get? (sorted.length / 2)

/-- Take up to `MEDIAN_TIME_BLOCK_COUNT` most recent timestamps when the list
    is ordered **oldest → newest** (drop from the front). Near genesis, fewer
    than 37 headers may be supplied. -/
def medianTimeFromHeaderTimestamps (timestamps : List Nat) : Option Nat :=
  let window :=
    if timestamps.length ≤ MEDIAN_TIME_BLOCK_COUNT then timestamps
    else timestamps.drop (timestamps.length - MEDIAN_TIME_BLOCK_COUNT)
  medianTimestamp window

/-- Convenience: median from header list (oldest → newest). -/
def medianTimeFromHeaders (headers : List Header) : Option Nat :=
  medianTimeFromHeaderTimestamps (headers.map (·.timestamp))

end CkbTxFormal
