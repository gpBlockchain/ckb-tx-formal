import CkbTxFormal.Contract
import CkbTxFormal.Contracts.NervosDao.Model

/-!
# Nervos DAO type-script verification

Statement-level decision procedure from `ckb-system-scripts` `c/dao.c` `main`,
`validate_input`, `validate_output`, and `calculate_dao_input_capacity`.

Hooks the generic `TypeContract` interface via `typeContract`.
-/

namespace CkbTxFormal.Contracts.NervosDao

open CkbTxFormal

structure VerifyInput where
  script : Script
  tx : Transaction
  env : DaoEnv
  deriving Repr

/-- Phase-2 capacity contribution for one withdrawing input. -/
def phase2Capacity
    (tx : Transaction) (env : DaoEnv) (index : Nat)
    (cell : Cell) (depositBlockNumber : Nat) : Result ⊕ Nat :=
  match depositHeaderIndex? (witnessInputType? tx index) with
  | none => Sum.inl (.reject .encoding)
  | some depIdx =>
    match env.headerDeps[depIdx]?, env.inputHeaders[index]? with
    | none, _ => Sum.inl (.reject .syscall)
    | _, none => Sum.inl (.reject .syscall)
    | some depositHdr, some withdrawHdr =>
      if depositBlockNumber != depositHdr.number then
        Sum.inl (.reject .invalidWithdrawBlock)
      else
        let since :=
          match tx.inputs[index]? with
          | some inp => inp.since
          | none => (0 : UInt64)
        match sinceLockPeriodOk since depositHdr.epoch withdrawHdr.epoch with
        | some e => Sum.inl (.reject e)
        | none =>
          match maxWithdrawFromHeaders cell depositHdr withdrawHdr with
          | none => Sum.inl (.reject .overflow)
          | some cap => Sum.inr cap

/-- Process one input: returns error, or `(addedCapacity, isPhase1Withdrawing)`.
    When `index` is past the last input, returns `(0, false)` (exhausted). -/
def validateInput
    (tx : Transaction) (env : DaoEnv) (index : Nat) : Result ⊕ (Nat × Bool) :=
  match tx.inputCells[index]? with
  | none => Sum.inr (0, false)
  | some cell =>
    if !(cell.isDaoTyped env.dao) then
      Sum.inr (cell.capacity.toNat, false)
    else if cell.data.length != 8 then
      Sum.inl (.reject .syscall)
    else
      match bytesToU64LE cell.data with
      | none => Sum.inl (.reject .syscall)
      | some blockNumber =>
        if blockNumber > 0 then
          match phase2Capacity tx env index cell blockNumber with
          | Sum.inl err => Sum.inl err
          | Sum.inr cap => Sum.inr (cap, false)
        else
          match env.inputHeaders[index]? with
          | none => Sum.inl (.reject .syscall)
          | some depositHdr =>
            match validateWithdrawingCell env.dao cell.capacity
                depositHdr.number (tx.outputs[index]?) with
            | some e => Sum.inl (.reject e)
            | none => Sum.inr (cell.capacity.toNat, true)

/-- Process one output. `phase1AtIndex` means phase-1 already validated it. -/
def validateOutput
    (tx : Transaction) (env : DaoEnv) (index : Nat) (phase1AtIndex : Bool) :
    Result ⊕ Nat :=
  match tx.outputs[index]? with
  | none => Sum.inr 0
  | some cell =>
    let cap := cell.capacity.toNat
    if !(cell.isDaoTyped env.dao) then
      Sum.inr cap
    else if phase1AtIndex then
      Sum.inr cap
    else
      match validateNewDepositOutput cell with
      | some e => Sum.inl (.reject e)
      | none => Sum.inr cap

/-- Fuelled input/output walk matching `dao.c` `main` loop. -/
def loopFuel
    (tx : Transaction) (env : DaoEnv)
    (fuel index inputCap outputCap : Nat)
    (inputDone outputDone : Bool) : Result :=
  match fuel with
  | 0 => .reject .unknown
  | fuel'+1 =>
    if inputDone && outputDone then
      if outputCap > inputCap then .reject .incorrectCapacity
      else .accept
    else
      let inputRes : Option Result × Bool × Nat × Bool :=
        if inputDone then (none, true, inputCap, false)
        else
          match validateInput tx env index with
          | Sum.inl err => (some err, true, inputCap, false)
          | Sum.inr (cap, p1) =>
            if tx.inputCells[index]?.isNone then
              (none, true, inputCap, false)
            else
              (none, false, inputCap + cap, p1)
      match inputRes with
      | (some err, _, _, _) => err
      | (none, inputDone', inputCap', phase1) =>
        let outputRes : Option Result × Bool × Nat :=
          if outputDone then (none, true, outputCap)
          else
            match validateOutput tx env index phase1 with
            | Sum.inl err => (some err, true, outputCap)
            | Sum.inr cap =>
              if tx.outputs[index]?.isNone then
                (none, true, outputCap)
              else
                (none, false, outputCap + cap)
        match outputRes with
        | (some err, _, _) => err
        | (none, outputDone', outputCap') =>
          loopFuel tx env fuel' (index + 1) inputCap' outputCap'
            inputDone' outputDone'

/-- Header-deps / input-header list lengths must match the transaction. -/
def envLengthsOk (tx : Transaction) (env : DaoEnv) : Bool :=
  decide (env.headerDeps.length = tx.headerDeps.length) &&
  decide (env.inputHeaders.length = tx.inputCells.length) &&
  decide (tx.inputs.length = tx.inputCells.length)

/-- Resolved header hashes must match `tx.headerDeps`. -/
def headerDepsHashOk (tx : Transaction) (env : DaoEnv) : Bool :=
  List.and <|
    (List.zip tx.headerDeps env.headerDeps).map fun (h, hdr) =>
      h.bytes == hdr.hash.bytes

def verify (i : VerifyInput) : Result :=
  if argsOk i.script = false then
    .reject .wrongNumberOfArguments
  else if !(i.script.isDao i.env.dao) then
    .reject .wrongNumberOfArguments
  else if envLengthsOk i.tx i.env = false then
    .reject .syscall
  else if headerDepsHashOk i.tx i.env = false then
    .reject .syscall
  else
    let fuel := i.tx.inputCells.length + i.tx.outputs.length + 2
    loopFuel i.tx i.env fuel 0 0 0 false false

/-- Bridge from `ScriptContext` + `DaoEnv`. -/
def verifyFromEnv (ctx : ScriptContext) (env : DaoEnv) : Result :=
  verify { script := ctx.script, tx := ctx.tx, env := env }

/-- Generic `TypeContract` instance parameterized by a fixed `DaoEnv`. -/
def typeContract (env : DaoEnv) : TypeContract ErrorCode where
  verify := fun ctx => verifyFromEnv ctx env

/-- Derive total phase-2 compensation `Σ (maxWithdraw - capacity)`. -/
def daoCompensation? (tx : Transaction) (env : DaoEnv) : Option Nat :=
  let step (acc : Option Nat) (pair : Nat × Cell) : Option Nat :=
    match acc with
    | none => none
    | some sum =>
      let (idx, cell) := pair
      if !(cell.isDaoTyped env.dao) then some sum
      else if cell.data.length != 8 then none
      else
        match bytesToU64LE cell.data with
        | none => none
        | some 0 => some sum
        | some blockNumber =>
          match phase2Capacity tx env idx cell blockNumber with
          | Sum.inl _ => none
          | Sum.inr maxW =>
            if maxW < cell.capacity.toNat then none
            else some (sum + (maxW - cell.capacity.toNat))
  (tx.inputCells.zipIdx.map fun (c, i) => (i, c)).foldl step (some 0)

end CkbTxFormal.Contracts.NervosDao
