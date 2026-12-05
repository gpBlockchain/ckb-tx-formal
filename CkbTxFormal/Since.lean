import CkbTxFormal.Header
import CkbTxFormal.Cell

/-!
# Transaction input `since` (RFC 0017 / CKB consensus)

Flag constants match CKB (`LOCK_TYPE_FLAG`, `METRIC_TYPE_FLAG_MASK`,
`VALUE_MASK`, `REMAIN_FLAGS_BITS`):

* bit 63: relative (1) vs absolute (0)
* bits 61–62: metric — `00` block, `01` epoch, `10` timestamp, `11` invalid
* bits 56–60: reserved, must be zero
* bits 0–55: value

`since = 0` disables the precondition (always ok).

This is a **consensus** rule on inputs, not a lock-script check.
-/

namespace CkbTxFormal

def LOCK_TYPE_FLAG : UInt64 := (1 : UInt64) <<< 63
/-- Bits 61–62. -/
def METRIC_TYPE_FLAG_MASK : UInt64 := (3 : UInt64) <<< 61
/-- Lower 56 bits. -/
def VALUE_MASK : UInt64 := UInt64.ofNat ((1 <<< 56) - 1)
/-- Bits 56–60 reserved. -/
def REMAIN_FLAGS_BITS : UInt64 := (31 : UInt64) <<< 56

inductive SinceMetric where
  | blockNumber
  | epoch
  | timestamp
  deriving DecidableEq, Repr

/-- Commitment info of the block that created the input cell (relative since). -/
structure InputCommitInfo where
  blockNumber : Nat
  epoch : Epoch
  /-- Commitment-block timestamp in ms. -/
  timestamp : Nat
  deriving Repr

/-- Chain view for since verification (RFC 0017 target values).
    Median-time-of-37 is supplied precomputed — not recalculated here. -/
structure ChainContext where
  /-- Target block number = tip number + 1. -/
  targetBlockNumber : Nat
  /-- Target epoch = next index after tip (RFC 0017). -/
  targetEpoch : Epoch
  /-- Median timestamp (ms) of the 37 blocks preceding the target. -/
  targetMedianTime : Nat
  /-- Parallel to transaction inputs: commitment block of each input cell. -/
  inputCommits : List InputCommitInfo := []
  deriving Repr

/-- Flags valid: reserved bits clear and metric ≠ `11`. -/
def sinceFlagsValid (since : UInt64) : Bool :=
  (since &&& REMAIN_FLAGS_BITS) == 0 &&
  (since &&& METRIC_TYPE_FLAG_MASK) != METRIC_TYPE_FLAG_MASK

def sinceIsRelative (since : UInt64) : Bool :=
  (since &&& LOCK_TYPE_FLAG) != 0

def sinceIsAbsolute (since : UInt64) : Bool :=
  !sinceIsRelative since

def sinceValue (since : UInt64) : Nat :=
  (since &&& VALUE_MASK).toNat

def sinceMetric? (since : UInt64) : Option SinceMetric :=
  let m := since &&& METRIC_TYPE_FLAG_MASK
  if m == 0 then some .blockNumber
  else if m == ((1 : UInt64) <<< 61) then some .epoch
  else if m == ((2 : UInt64) <<< 61) then some .timestamp
  else none

/-- Decode + format check (step 1). `none` means disabled (`since=0`).
    `some none` would be awkward; use inductive. -/
inductive SinceDecode where
  | disabled
  | invalid
  | ok (relative : Bool) (metric : SinceMetric) (value : Nat)
  deriving DecidableEq, Repr

def decodeSince (since : UInt64) : SinceDecode :=
  if since == 0 then .disabled
  else if !sinceFlagsValid since then .invalid
  else
    match sinceMetric? since with
    | none => .invalid
    | some metric =>
      let v := sinceValue since
      match metric with
      | .epoch =>
        let e := Epoch.unpack v
        if !Epoch.sinceFormatOk e then .invalid
        else .ok (sinceIsRelative since) metric v
      | _ => .ok (sinceIsRelative since) metric v

/-- Whether one input's since is satisfied under `ctx` and its commit info. -/
def sinceSatisfied (since : UInt64) (ctx : ChainContext)
    (commit : InputCommitInfo) : Bool :=
  match decodeSince since with
  | .disabled => true
  | .invalid => false
  | .ok relative metric value =>
    match metric with
    | .blockNumber =>
      let threshold :=
        if relative then commit.blockNumber + value else value
      decide (ctx.targetBlockNumber ≥ threshold)
    | .timestamp =>
      let threshold :=
        if relative then commit.timestamp + value else value
      decide (ctx.targetMedianTime ≥ threshold)
    | .epoch =>
      let off := Epoch.normalize (Epoch.unpack value)
      let threshold :=
        if relative then Epoch.add commit.epoch off else off
      Epoch.le threshold ctx.targetEpoch

/-- All inputs satisfy since (lengths of inputs and commits must match). -/
def txSinceValid (inputs : List CellInput) (ctx : ChainContext) : Bool :=
  if inputs.length != ctx.inputCommits.length then false
  else
    List.and <|
      (List.zip inputs ctx.inputCommits).map fun (inp, commit) =>
        sinceSatisfied inp.since ctx commit

/-- Build an absolute block-number since (metric `00`, absolute). -/
def sinceAbsoluteBlock (n : Nat) : UInt64 :=
  UInt64.ofNat (n &&& epochValueMask)

/-- Build a relative block-number since. -/
def sinceRelativeBlock (n : Nat) : UInt64 :=
  LOCK_TYPE_FLAG ||| UInt64.ofNat (n &&& epochValueMask)

end CkbTxFormal
