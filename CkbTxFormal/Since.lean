import CkbTxFormal.Header
import CkbTxFormal.Cell

/-!
# Transaction input `since` (RFC 0017 / CKB consensus)

Flag constants match CKB. Timestamp / epoch / block metrics are checked against
`ChainContext`. Prefer building the context with
`ChainContext.fromTipAndCommits` so `targetMedianTime` comes from the
37-block median of provided header timestamps.
-/

namespace CkbTxFormal

def epoch0 : Epoch := { number := 0, index := 0, length := 1 }


def LOCK_TYPE_FLAG : UInt64 := (1 : UInt64) <<< 63
def METRIC_TYPE_FLAG_MASK : UInt64 := (3 : UInt64) <<< 61
def VALUE_MASK : UInt64 := UInt64.ofNat ((1 <<< 56) - 1)
def REMAIN_FLAGS_BITS : UInt64 := (31 : UInt64) <<< 56

inductive SinceMetric where
  | blockNumber
  | epoch
  | timestamp
  deriving DecidableEq, Repr

structure InputCommitInfo where
  blockNumber : Nat
  epoch : Epoch
  timestamp : Nat
  deriving Repr

structure ChainContext where
  targetBlockNumber : Nat
  targetEpoch : Epoch
  targetMedianTime : Nat
  inputCommits : List InputCommitInfo := []
  deriving Repr

/-- Build chain context; median from preceding header timestamps (oldest→newest).
    Fails if the timestamp list is empty. -/
def ChainContext.fromTipAndCommits
    (targetBlockNumber : Nat) (targetEpoch : Epoch)
    (precedingTimestamps : List Nat)
    (inputCommits : List InputCommitInfo) : Option ChainContext :=
  match medianTimeFromHeaderTimestamps precedingTimestamps with
  | none => none
  | some med =>
    some {
      targetBlockNumber := targetBlockNumber
      targetEpoch := targetEpoch
      targetMedianTime := med
      inputCommits := inputCommits
    }

def ChainContext.fromHeadersAndCommits
    (targetBlockNumber : Nat) (targetEpoch : Epoch)
    (precedingHeaders : List Header)
    (inputCommits : List InputCommitInfo) : Option ChainContext :=
  ChainContext.fromTipAndCommits targetBlockNumber targetEpoch
    (precedingHeaders.map (·.timestamp)) inputCommits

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

def sinceSatisfied (since : UInt64) (ctx : ChainContext)
    (commit : InputCommitInfo) : Bool :=
  match decodeSince since with
  | .disabled => true
  | .invalid => false
  | .ok relative metric value =>
    match metric with
    | .blockNumber =>
      let threshold := if relative then commit.blockNumber + value else value
      decide (ctx.targetBlockNumber ≥ threshold)
    | .timestamp =>
      let threshold := if relative then commit.timestamp + value else value
      decide (ctx.targetMedianTime ≥ threshold)
    | .epoch =>
      let off := Epoch.normalize (Epoch.unpack value)
      let th? := if relative then Epoch.add? commit.epoch off else some off
      match th? with
      | none => false
      | some threshold => Epoch.le threshold ctx.targetEpoch

def txSinceValid (inputs : List CellInput) (ctx : ChainContext) : Bool :=
  if inputs.length != ctx.inputCommits.length then false
  else
    List.and <|
      (List.zip inputs ctx.inputCommits).map fun (inp, commit) =>
        sinceSatisfied inp.since ctx commit

def sinceAbsoluteBlock (n : Nat) : UInt64 :=
  UInt64.ofNat (n &&& ((1 <<< 56) - 1))

def sinceRelativeBlock (n : Nat) : UInt64 :=
  LOCK_TYPE_FLAG ||| UInt64.ofNat (n &&& ((1 <<< 56) - 1))

end CkbTxFormal
