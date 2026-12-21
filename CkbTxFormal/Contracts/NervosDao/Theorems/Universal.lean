import CkbTxFormal.Contracts.NervosDao.Verify

/-!
# Universal (∀) kernel-checked safety theorems for Nervos DAO

Every theorem in this module is universally quantified over arbitrary scripts,
cells, epochs, headers, and multi-input / multi-output transactions, and is
closed purely in the Lean kernel (zero `sorry`, zero `admit`, zero
`native_decide`, zero custom axioms).
-/

namespace CkbTxFormal.Contracts.NervosDao

open CkbTxFormal

/-! ## 1. Script Arguments & DAO Script Identity -/

/-- Non-empty script args make `argsOk` return `false`. -/
theorem argsOk_eq_false_of_ne_nil (s : Script) (h : s.args ≠ []) :
    argsOk s = false := by
  simp [argsOk, h]

/-- Any transaction whose DAO type script carries non-empty `args` is rejected
    with `wrongNumberOfArguments`. -/
theorem verify_reject_nonempty_args (i : VerifyInput) (h : i.script.args ≠ []) :
    verify i = .reject .wrongNumberOfArguments := by
  unfold verify
  rw [argsOk_eq_false_of_ne_nil i.script h]
  simp

/-- Any transaction whose script does not match the DAO `DaoScriptId` is
    rejected with `wrongNumberOfArguments`. -/
theorem verify_reject_non_dao_script (i : VerifyInput)
    (h : i.script.isDao i.env.dao = false) :
    verify i = .reject .wrongNumberOfArguments := by
  unfold verify
  by_cases hArgs : argsOk i.script = false
  · simp [hArgs]
  · simp [hArgs, h]

/-! ## 2. New Deposit Output Validation (Anti-Forged Withdrawing Cell) -/

/-- Any new DAO deposit output whose data length is not 8 bytes is rejected
    with `syscall`. -/
theorem validateNewDepositOutput_reject_bad_len (cell : Cell)
    (hLen : cell.data.length ≠ 8) :
    validateNewDepositOutput cell = some .syscall := by
  unfold validateNewDepositOutput
  simp [hLen]

/-- Any new DAO deposit output with 8-byte data decoding to a non-zero block
    number is rejected with `newlyCreatedCell`. -/
theorem validateNewDepositOutput_reject_nonzero (cell : Cell) (n : Nat)
    (hLen : cell.data.length = 8)
    (hDec : bytesToU64LE cell.data = some n)
    (hNz : n ≠ 0) :
    validateNewDepositOutput cell = some .newlyCreatedCell := by
  unfold validateNewDepositOutput
  cases n with
  | zero => contradiction
  | succ _ => simp [hLen, hDec]

/-- Exact characterization: `validateNewDepositOutput` accepts a cell if and
    only if its data is 8 bytes decoding to `0`. -/
theorem validateNewDepositOutput_eq_none_iff (cell : Cell) :
    validateNewDepositOutput cell = none ↔
      cell.data.length = 8 ∧ bytesToU64LE cell.data = some 0 := by
  unfold validateNewDepositOutput
  by_cases hLen : cell.data.length = 8
  · simp [hLen]
    cases hDec : bytesToU64LE cell.data with
    | none => simp
    | some n =>
      cases n with
      | zero => simp
      | succ _ => simp
  · simp [hLen]

/-- For any non-phase-1 DAO-typed output cell whose 8-byte data decodes to a
    non-zero value, `validateOutput` rejects it with `newlyCreatedCell`. -/
theorem validateOutput_reject_forged_deposit
    (tx : Transaction) (env : DaoEnv) (index : Nat) (cell : Cell) (n : Nat)
    (hOut : tx.outputs[index]? = some cell)
    (hDao : cell.isDaoTyped env.dao = true)
    (hLen : cell.data.length = 8)
    (hDec : bytesToU64LE cell.data = some n)
    (hNz : n ≠ 0) :
    validateOutput tx env index false = Sum.inl (.reject .newlyCreatedCell) := by
  unfold validateOutput
  rw [hOut]
  simp [hDao, validateNewDepositOutput_reject_nonzero cell n hLen hDec hNz]

/-! ## 3. Phase-1 Withdrawing Cell Binding -/

/-- Exact characterization of `validateWithdrawingCell`: a Phase-1 output is
    accepted iff it exists at the same index, is DAO-typed, preserves exact
    input capacity, and stores the 8-byte LE deposit block number. -/
theorem validateWithdrawingCell_eq_none_iff
    (dao : DaoScriptId) (inputCap : Capacity) (depositBlockNumber : Nat)
    (out? : Option Cell) :
    validateWithdrawingCell dao inputCap depositBlockNumber out? = none ↔
      ∃ out, out? = some out ∧
        out.isDaoTyped dao = true ∧
        out.capacity = inputCap ∧
        out.data.length = 8 ∧
        bytesToU64LE out.data = some depositBlockNumber := by
  cases out? with
  | none =>
    simp [validateWithdrawingCell]
  | some out =>
    unfold validateWithdrawingCell
    by_cases hDao : out.isDaoTyped dao = true
    · by_cases hCap : out.capacity = inputCap
      · by_cases hLen : out.data.length = 8
        · simp [hDao, hCap, hLen]
          cases hDec : bytesToU64LE out.data with
          | none => simp
          | some n =>
            by_cases hEq : n = depositBlockNumber
            · simp [hEq]
            · simp [hEq]
        · simp [hDao, hCap, hLen]
      · simp [hDao, hCap]
    · simp [hDao]

/-- Any Phase-1 deposit input accepted by `validateInput` contributes exactly
    its own capacity (zero minted interest), sets `phase1 = true`, and forces
    the same-index output to be a matching DAO withdrawing cell bound to
    `depositHdr.number`. -/
theorem validateInput_phase1_implies_output_binding
    (tx : Transaction) (env : DaoEnv) (index : Nat)
    (cell : Cell) (depositHdr : Header) (cap : Nat) (p1 : Bool)
    (hIn : tx.inputCells[index]? = some cell)
    (hDao : cell.isDaoTyped env.dao = true)
    (hLen : cell.data.length = 8)
    (hZero : bytesToU64LE cell.data = some 0)
    (hHdr : env.inputHeaders[index]? = some depositHdr)
    (hOk : validateInput tx env index = Sum.inr (cap, p1)) :
    cap = cell.capacity.toNat ∧
    p1 = true ∧
    ∃ out, tx.outputs[index]? = some out ∧
      out.isDaoTyped env.dao = true ∧
      out.capacity = cell.capacity ∧
      out.data.length = 8 ∧
      bytesToU64LE out.data = some depositHdr.number := by
  unfold validateInput at hOk
  rw [hIn] at hOk
  simp [hDao, hLen, hZero, hHdr] at hOk
  cases hW : validateWithdrawingCell env.dao cell.capacity depositHdr.number tx.outputs[index]? with
  | some e =>
    rw [hW] at hOk
    simp at hOk
  | none =>
    rw [hW] at hOk
    simp at hOk
    rcases hOk with ⟨hCap, hP1⟩
    refine ⟨hCap.symm, hP1, ?_⟩
    exact (validateWithdrawingCell_eq_none_iff env.dao cell.capacity depositHdr.number tx.outputs[index]?).mp hW

/-! ## 4. Phase-2 180-Epoch Lock Period & Header-Dep Binding -/

/-- Whenever `withdraw` is strictly after `deposit` (`epochAfter = true`),
    `depositedEpochs` is at least 1. -/
theorem depositedEpochs_pos_of_epochAfter (deposit withdraw : Epoch)
    (h : epochAfter deposit withdraw = true) :
    depositedEpochs deposit withdraw ≥ 1 := by
  unfold epochAfter at h
  simp only [decide_eq_true_eq] at h
  unfold depositedEpochs
  dsimp only
  rcases h with hGt | ⟨hEq, hFrac⟩
  · split <;> omega
  · simp [hFrac]

/-- `lockEpochs` is always a multiple of `LOCK_PERIOD_EPOCHS` (180). -/
theorem lockEpochs_dvd_180 (deposited : Nat) :
    lockEpochs deposited % LOCK_PERIOD_EPOCHS = 0 := by
  unfold lockEpochs LOCK_PERIOD_EPOCHS
  exact Nat.mul_mod_left _ 180

/-- For any positive number of deposited epochs, `lockEpochs` is at least
    one full lock period (180 epochs). -/
theorem lockEpochs_ge_180_of_pos (deposited : Nat) (h : deposited ≥ 1) :
    lockEpochs deposited ≥ LOCK_PERIOD_EPOCHS := by
  unfold lockEpochs LOCK_PERIOD_EPOCHS
  omega

/-- `lockEpochs` never rounds below the deposited epoch count. -/
theorem lockEpochs_ge_deposited (deposited : Nat) :
    lockEpochs deposited ≥ deposited := by
  unfold lockEpochs LOCK_PERIOD_EPOCHS
  omega

/-- Universal 180-epoch lock-period invariant: for any valid deposit and
    withdraw epochs (`epochAfter deposit withdraw = true`), the required lock
    duration is a positive multiple of 180 epochs and at least the deposited
    duration. -/
theorem lockEpochs_positive_multiple_of_180 (deposit withdraw : Epoch)
    (h : epochAfter deposit withdraw = true) :
    lockEpochs (depositedEpochs deposit withdraw) ≥ LOCK_PERIOD_EPOCHS ∧
    lockEpochs (depositedEpochs deposit withdraw) % LOCK_PERIOD_EPOCHS = 0 ∧
    lockEpochs (depositedEpochs deposit withdraw) ≥ depositedEpochs deposit withdraw := by
  have hPos := depositedEpochs_pos_of_epochAfter deposit withdraw h
  exact ⟨lockEpochs_ge_180_of_pos _ hPos,
         lockEpochs_dvd_180 _,
         lockEpochs_ge_deposited _⟩

/-- Any Phase-2 `since` that is not an absolute-epoch `since`
    (`since >>> 56 ≠ 0x20`) is rejected by `sinceLockPeriodOk` with
    `incorrectSince`. -/
theorem sinceLockPeriodOk_reject_non_absolute_epoch
    (since : UInt64) (deposit withdraw : Epoch)
    (hAfter : epochAfter deposit withdraw = true)
    (hFlag : (since >>> 56) ≠ (0x20 : UInt64)) :
    sinceLockPeriodOk since deposit withdraw = some .incorrectSince := by
  have hLock := (lockEpochs_positive_multiple_of_180 deposit withdraw hAfter).1
  have hNotLt : ¬ (lockEpochs (depositedEpochs deposit withdraw) < LOCK_PERIOD_EPOCHS) := by
    omega
  unfold sinceLockPeriodOk
  simp [hAfter, hNotLt, decodeAbsoluteEpochSince, hFlag]

/-- Any Phase-2 absolute-epoch `since` strictly before `minimalSinceEpoch`
    (the 180-epoch-multiple boundary) is rejected by `sinceLockPeriodOk` with
    `incorrectSince`. -/
theorem sinceLockPeriodOk_reject_before_minimal
    (since : UInt64) (deposit withdraw sinceEp : Epoch)
    (hAfter : epochAfter deposit withdraw = true)
    (hDec : decodeAbsoluteEpochSince since = some sinceEp)
    (hEarly : epochMeetsMinimal sinceEp
      (minimalSinceEpoch deposit (lockEpochs (depositedEpochs deposit withdraw))) = false) :
    sinceLockPeriodOk since deposit withdraw = some .incorrectSince := by
  have hLock := (lockEpochs_positive_multiple_of_180 deposit withdraw hAfter).1
  have hNotLt : ¬ (lockEpochs (depositedEpochs deposit withdraw) < LOCK_PERIOD_EPOCHS) := by
    omega
  unfold sinceLockPeriodOk
  simp [hAfter, hNotLt, hDec, hEarly]

/-- Header-dep substitution guard: if the `header_dep` block number referenced
    by the witness does not equal the withdrawing cell's stored
    `depositBlockNumber`, `phase2Capacity` rejects with
    `invalidWithdrawBlock`. -/
theorem phase2Capacity_reject_header_dep_mismatch
    (tx : Transaction) (env : DaoEnv) (index : Nat)
    (cell : Cell) (depositBlockNumber depIdx : Nat)
    (depositHdr withdrawHdr : Header)
    (hWit : depositHeaderIndex? (witnessInputType? tx index) = some depIdx)
    (hDep : env.headerDeps[depIdx]? = some depositHdr)
    (hWd : env.inputHeaders[index]? = some withdrawHdr)
    (hNe : depositBlockNumber ≠ depositHdr.number) :
    phase2Capacity tx env index cell depositBlockNumber =
      Sum.inl (.reject .invalidWithdrawBlock) := by
  unfold phase2Capacity
  simp [hWit, hDep, hWd, hNe]

/-- Phase-2 `since` lock-period guard lifted to `phase2Capacity`: when
    `depositBlockNumber = depositHdr.number` but the input's `since` fails
    to meet `minimalSinceEpoch`, `phase2Capacity` rejects with
    `incorrectSince`. -/
theorem phase2Capacity_reject_since_before_minimal
    (tx : Transaction) (env : DaoEnv) (index : Nat)
    (cell : Cell) (depositBlockNumber depIdx : Nat)
    (depositHdr withdrawHdr : Header) (inp : CellInput) (sinceEp : Epoch)
    (hWit : depositHeaderIndex? (witnessInputType? tx index) = some depIdx)
    (hDep : env.headerDeps[depIdx]? = some depositHdr)
    (hWd : env.inputHeaders[index]? = some withdrawHdr)
    (hEq : depositBlockNumber = depositHdr.number)
    (hInp : tx.inputs[index]? = some inp)
    (hAfter : epochAfter depositHdr.epoch withdrawHdr.epoch = true)
    (hDec : decodeAbsoluteEpochSince inp.since = some sinceEp)
    (hEarly : epochMeetsMinimal sinceEp
      (minimalSinceEpoch depositHdr.epoch
        (lockEpochs (depositedEpochs depositHdr.epoch withdrawHdr.epoch))) = false) :
    phase2Capacity tx env index cell depositBlockNumber =
      Sum.inl (.reject .incorrectSince) := by
  unfold phase2Capacity
  simp [hWit, hDep, hWd, hEq, hInp,
        sinceLockPeriodOk_reject_before_minimal inp.since depositHdr.epoch withdrawHdr.epoch
          sinceEp hAfter hDec hEarly]

/-! ## 5. Global Transaction-Level Conservation & Anti-Forgery Theorems -/

/-- Validated maximum capacity contributed by input `idx` (0 if out of range
    or invalid). -/
def validatedInputCapAt (tx : Transaction) (env : DaoEnv) (idx : Nat) : Nat :=
  match tx.inputCells[idx]? with
  | none => 0
  | some _ =>
    match validateInput tx env idx with
    | Sum.inl _ => 0
    | Sum.inr (cap, _) => cap

/-- Sum of validated maximum input capacities from index `idx` onward. -/
def sumValidatedInputCapFrom (tx : Transaction) (env : DaoEnv) (idx : Nat) : Nat :=
  ((List.range tx.inputCells.length).drop idx).foldl
    (fun acc k => acc + validatedInputCapAt tx env k) 0

/-- Total validated maximum input capacity across the whole transaction. -/
def totalValidatedInputCapacity (tx : Transaction) (env : DaoEnv) : Nat :=
  sumValidatedInputCapFrom tx env 0

/-- Sum of output capacities from index `idx` onward. -/
def sumOutputCapFrom (outputs : List Cell) (idx : Nat) : Nat :=
  (outputs.drop idx).foldl (fun acc c => acc + c.capacity.toNat) 0

/-- Whether input `idx` is a valid Phase-1 DAO deposit input (setting
    `phase1AtIndex = true` for output `idx`). -/
def isPhase1InputAt (tx : Transaction) (env : DaoEnv) (idx : Nat) : Bool :=
  match tx.inputCells[idx]? with
  | none => false
  | some _ =>
    match validateInput tx env idx with
    | Sum.inl _ => false
    | Sum.inr (_, p1) => p1

private theorem foldl_add_shift {α : Type} (f : α → Nat) (xs : List α) (a b : Nat) :
    xs.foldl (fun acc x => acc + f x) (a + b) =
      a + xs.foldl (fun acc x => acc + f x) b := by
  induction xs generalizing a b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [Nat.add_assoc, ih]

private theorem lt_length_of_getElem?_some {α : Type} {xs : List α} {idx : Nat} {x : α}
    (h : xs[idx]? = some x) : idx < xs.length := by
  cases Nat.lt_or_ge idx xs.length with
  | inl hLt => exact hLt
  | inr hGe =>
    rw [List.getElem?_eq_none hGe] at h
    cases h

private theorem le_of_getElem?_none {α : Type} {xs : List α} {idx : Nat}
    (h : xs[idx]? = none) : xs.length ≤ idx := by
  cases Nat.lt_or_ge idx xs.length with
  | inl hLt =>
    rw [List.getElem?_eq_getElem hLt] at h
    cases h
  | inr hGe => exact hGe

private theorem drop_eq_cons_of_getElem? {α : Type} (xs : List α) (idx : Nat) (x : α)
    (h : xs[idx]? = some x) :
    xs.drop idx = x :: xs.drop (idx + 1) := by
  have hLt : idx < xs.length := lt_length_of_getElem?_some h
  have hGet : xs[idx] = x := by
    rw [List.getElem?_eq_getElem hLt] at h
    exact Option.some.inj h
  rw [List.drop_eq_getElem_cons hLt, hGet]

private theorem drop_eq_nil_of_getElem?_none {α : Type} (xs : List α) (idx : Nat)
    (h : xs[idx]? = none) :
    xs.drop idx = [] :=
  List.drop_eq_nil_of_le (le_of_getElem?_none h)

private theorem sumOutputCapFrom_cons (outputs : List Cell) (idx : Nat) (c : Cell)
    (h : outputs[idx]? = some c) :
    sumOutputCapFrom outputs idx = c.capacity.toNat + sumOutputCapFrom outputs (idx + 1) := by
  unfold sumOutputCapFrom
  rw [drop_eq_cons_of_getElem? outputs idx c h]
  simp only [List.foldl_cons, Nat.zero_add]
  have hShift := foldl_add_shift (fun x : Cell => x.capacity.toNat) (outputs.drop (idx + 1)) c.capacity.toNat 0
  simpa using hShift

private theorem sumOutputCapFrom_none (outputs : List Cell) (idx : Nat)
    (h : outputs[idx]? = none) :
    sumOutputCapFrom outputs idx = 0 := by
  unfold sumOutputCapFrom
  rw [drop_eq_nil_of_getElem?_none outputs idx h]
  rfl

private theorem sumValidatedInputCapFrom_cons
    (tx : Transaction) (env : DaoEnv) (idx : Nat) (c : Cell)
    (h : tx.inputCells[idx]? = some c) :
    sumValidatedInputCapFrom tx env idx =
      validatedInputCapAt tx env idx + sumValidatedInputCapFrom tx env (idx + 1) := by
  have hLt : idx < tx.inputCells.length := lt_length_of_getElem?_some h
  have hRangeGet : (List.range tx.inputCells.length)[idx]? = some idx := by
    rw [List.getElem?_range hLt]
  unfold sumValidatedInputCapFrom
  rw [drop_eq_cons_of_getElem? (List.range tx.inputCells.length) idx idx hRangeGet]
  simp only [List.foldl_cons, Nat.zero_add]
  have hShift := foldl_add_shift (fun k => validatedInputCapAt tx env k)
    ((List.range tx.inputCells.length).drop (idx + 1)) (validatedInputCapAt tx env idx) 0
  simpa using hShift

private theorem sumValidatedInputCapFrom_none
    (tx : Transaction) (env : DaoEnv) (idx : Nat)
    (h : tx.inputCells[idx]? = none) :
    sumValidatedInputCapFrom tx env idx = 0 := by
  have hGe : tx.inputCells.length ≤ idx := le_of_getElem?_none h
  unfold sumValidatedInputCapFrom
  have hDrop : (List.range tx.inputCells.length).drop idx = [] :=
    List.drop_eq_nil_of_le (by simpa [List.length_range] using hGe)
  rw [hDrop]
  rfl

private theorem validateOutput_inr_cap
    (tx : Transaction) (env : DaoEnv) (idx : Nat) (p1 : Bool) (c : Cell) (cap : Nat)
    (hOut : tx.outputs[idx]? = some c)
    (hRes : validateOutput tx env idx p1 = Sum.inr cap) :
    cap = c.capacity.toNat := by
  unfold validateOutput at hRes
  rw [hOut] at hRes
  simp only at hRes
  split at hRes
  · exact (Sum.inr.inj hRes).symm
  · split at hRes
    · exact (Sum.inr.inj hRes).symm
    · cases hNew : validateNewDepositOutput c with
      | some e => rw [hNew] at hRes; cases hRes
      | none => rw [hNew] at hRes; exact (Sum.inr.inj hRes).symm

private theorem phase2Capacity_inl_ne_accept
    (tx : Transaction) (env : DaoEnv) (idx : Nat) (cell : Cell) (bn : Nat)
    (err : Result) (h : phase2Capacity tx env idx cell bn = Sum.inl err) :
    err ≠ .accept := by
  unfold phase2Capacity at h
  cases hW : depositHeaderIndex? (witnessInputType? tx idx) with
  | none => simp only [hW] at h; cases h; intro hc; cases hc
  | some depIdx =>
    simp only [hW] at h
    cases hD : env.headerDeps[depIdx]? with
    | none => simp only [hD] at h; cases h; intro hc; cases hc
    | some dh =>
      simp only [hD] at h
      cases hI : env.inputHeaders[idx]? with
      | none => simp only [hI] at h; cases h; intro hc; cases hc
      | some wh =>
        simp only [hI] at h
        split at h
        · cases h; intro hc; cases hc
        · split at h
          · cases h; intro hc; cases hc
          · split at h
            · cases h; intro hc; cases hc
            · cases h

private theorem validateInput_inl_ne_accept
    (tx : Transaction) (env : DaoEnv) (idx : Nat) (err : Result)
    (h : validateInput tx env idx = Sum.inl err) :
    err ≠ .accept := by
  unfold validateInput at h
  cases hCell : tx.inputCells[idx]? with
  | none => simp only [hCell] at h; cases h
  | some cell =>
    simp only [hCell] at h
    split at h
    · cases h
    · split at h
      · cases h; intro hc; cases hc
      · cases hDec : bytesToU64LE cell.data with
        | none => simp only [hDec] at h; cases h; intro hc; cases hc
        | some bn =>
          simp only [hDec] at h
          split at h
          · cases hP2 : phase2Capacity tx env idx cell bn with
            | inl e =>
              simp only [hP2] at h; cases h
              exact phase2Capacity_inl_ne_accept tx env idx cell bn err hP2
            | inr _ => simp only [hP2] at h; cases h
          · cases hH : env.inputHeaders[idx]? with
            | none => simp only [hH] at h; cases h; intro hc; cases hc
            | some dh =>
              simp only [hH] at h
              cases hWC : validateWithdrawingCell env.dao cell.capacity dh.number tx.outputs[idx]? with
              | some _ => simp only [hWC] at h; cases h; intro hc; cases hc
              | none => simp only [hWC] at h; cases h

private theorem validateOutput_inl_ne_accept
    (tx : Transaction) (env : DaoEnv) (idx : Nat) (p1 : Bool) (err : Result)
    (h : validateOutput tx env idx p1 = Sum.inl err) :
    err ≠ .accept := by
  unfold validateOutput at h
  cases hOut : tx.outputs[idx]? with
  | none => rw [hOut] at h; cases h
  | some c =>
    rw [hOut] at h; simp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases hNew : validateNewDepositOutput c with
        | some _ => rw [hNew] at h; cases h; intro hc; cases hc
        | none => rw [hNew] at h; cases h

/-- Inductive invariant of `loopFuel`: whenever `loopFuel` accepts, the
    accumulated plus remaining output capacities do not exceed the accumulated
    plus remaining validated input capacities. -/
theorem loopFuel_accept_implies_capacity_bound
    (tx : Transaction) (env : DaoEnv) :
    ∀ (fuel idx inputCap outputCap : Nat) (inputDone outputDone : Bool),
      (inputDone = true → tx.inputCells.length ≤ idx) →
      (outputDone = true → tx.outputs.length ≤ idx) →
      loopFuel tx env fuel idx inputCap outputCap inputDone outputDone = .accept →
      outputCap + sumOutputCapFrom tx.outputs idx ≤
        inputCap + sumValidatedInputCapFrom tx env idx := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx inputCap outputCap inputDone outputDone _ _ hAcc
    simp [loopFuel] at hAcc
  | succ fuel' ih =>
    intro idx inputCap outputCap inputDone outputDone hInDone hOutDone hAcc
    unfold loopFuel at hAcc
    by_cases hBoth : (inputDone && outputDone) = true
    · simp only [hBoth, ↓reduceIte] at hAcc
      have hInD : inputDone = true := (Bool.and_eq_true _ _).mp hBoth |>.1
      have hOutD : outputDone = true := (Bool.and_eq_true _ _).mp hBoth |>.2
      have hInNone : tx.inputCells[idx]? = none := List.getElem?_eq_none (hInDone hInD)
      have hOutNone : tx.outputs[idx]? = none := List.getElem?_eq_none (hOutDone hOutD)
      rw [sumOutputCapFrom_none tx.outputs idx hOutNone,
          sumValidatedInputCapFrom_none tx env idx hInNone]
      by_cases hGt : outputCap > inputCap
      · simp [hGt] at hAcc
      · omega
    · simp only [hBoth, Bool.false_eq_true, ↓reduceIte] at hAcc
      -- Factor out the output step once we have (inputDone', inputCap', phase1)
      have hStep :
          ∀ (inputDone' : Bool) (inputCap' : Nat) (phase1 : Bool),
            (inputDone' = true → tx.inputCells.length ≤ idx + 1) →
            inputCap + sumValidatedInputCapFrom tx env idx =
              inputCap' + sumValidatedInputCapFrom tx env (idx + 1) →
            (match (if outputDone then (none, true, outputCap)
                    else
                      match validateOutput tx env idx phase1 with
                      | Sum.inl err => (some err, true, outputCap)
                      | Sum.inr cap =>
                        if tx.outputs[idx]?.isNone then (none, true, outputCap)
                        else (none, false, outputCap + cap)) with
             | (some err, _, _) => err
             | (none, outputDone', outputCap') =>
               loopFuel tx env fuel' (idx + 1) inputCap' outputCap' inputDone' outputDone') = .accept →
            outputCap + sumOutputCapFrom tx.outputs idx ≤
              inputCap + sumValidatedInputCapFrom tx env idx := by
        intro inputDone' inputCap' phase1 hInDone' hInSum hOutAcc
        cases hOd : outputDone
        · simp only [hOd, Bool.false_eq_true, ↓reduceIte] at hOutAcc
          cases hValOut : validateOutput tx env idx phase1 with
          | inl err =>
            simp only [hValOut] at hOutAcc
            exact False.elim (validateOutput_inl_ne_accept tx env idx phase1 err hValOut hOutAcc)
          | inr cap =>
            simp only [hValOut] at hOutAcc
            cases hOut : tx.outputs[idx]? with
            | none =>
              simp only [hOut, Option.isNone_none, ↓reduceIte] at hOutAcc
              have hGe : tx.outputs.length ≤ idx := le_of_getElem?_none hOut
              have hOutNone' : tx.outputs[idx + 1]? = none :=
                List.getElem?_eq_none (Nat.le_succ_of_le hGe)
              have hRec := ih (idx + 1) inputCap' outputCap inputDone' true
                hInDone' (fun _ => Nat.le_succ_of_le hGe) hOutAcc
              rw [sumOutputCapFrom_none tx.outputs idx hOut]
              rw [sumOutputCapFrom_none tx.outputs (idx + 1) hOutNone'] at hRec
              omega
            | some c =>
              simp only [hOut, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hOutAcc
              have hCapEq : cap = c.capacity.toNat :=
                validateOutput_inr_cap tx env idx phase1 c cap hOut hValOut
              have hRec := ih (idx + 1) inputCap' (outputCap + cap) inputDone' false
                hInDone' (fun hf => by cases hf) hOutAcc
              rw [sumOutputCapFrom_cons tx.outputs idx c hOut]
              omega
        · simp only [hOd, ↓reduceIte] at hOutAcc
          have hOutNone : tx.outputs[idx]? = none := List.getElem?_eq_none (hOutDone hOd)
          have hOutNone' : tx.outputs[idx + 1]? = none :=
            List.getElem?_eq_none (Nat.le_succ_of_le (hOutDone hOd))
          have hRec := ih (idx + 1) inputCap' outputCap inputDone' true
            hInDone' (fun _ => Nat.le_succ_of_le (hOutDone hOd)) hOutAcc
          rw [sumOutputCapFrom_none tx.outputs idx hOutNone]
          rw [sumOutputCapFrom_none tx.outputs (idx + 1) hOutNone'] at hRec
          omega
      cases hId : inputDone
      · simp only [hId, Bool.false_eq_true, ↓reduceIte] at hAcc
        cases hValIn : validateInput tx env idx with
        | inl err =>
          simp only [hValIn] at hAcc
          exact False.elim (validateInput_inl_ne_accept tx env idx err hValIn hAcc)
        | inr pair =>
          rcases pair with ⟨cap, p1⟩
          simp only [hValIn] at hAcc
          cases hCell : tx.inputCells[idx]? with
          | none =>
            simp only [hCell, Option.isNone_none, ↓reduceIte] at hAcc
            have hGe : tx.inputCells.length ≤ idx := le_of_getElem?_none hCell
            have hInNone' : tx.inputCells[idx + 1]? = none :=
              List.getElem?_eq_none (Nat.le_succ_of_le hGe)
            apply hStep true inputCap false (fun _ => Nat.le_succ_of_le hGe) _ hAcc
            rw [sumValidatedInputCapFrom_none tx env idx hCell,
                sumValidatedInputCapFrom_none tx env (idx + 1) hInNone']
          | some cell =>
            simp only [hCell, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hAcc
            apply hStep false (inputCap + cap) p1 (fun hf => by cases hf) _ hAcc
            rw [sumValidatedInputCapFrom_cons tx env idx cell hCell]
            simp only [validatedInputCapAt, hCell, hValIn]
            omega
      · simp only [hId, ↓reduceIte] at hAcc
        have hInNone : tx.inputCells[idx]? = none := List.getElem?_eq_none (hInDone hId)
        have hInNone' : tx.inputCells[idx + 1]? = none :=
          List.getElem?_eq_none (Nat.le_succ_of_le (hInDone hId))
        apply hStep true inputCap false (fun _ => Nat.le_succ_of_le (hInDone hId)) _ hAcc
        rw [sumValidatedInputCapFrom_none tx env idx hInNone,
            sumValidatedInputCapFrom_none tx env (idx + 1) hInNone']

/-- Global anti-over-issuance / capacity conservation theorem: for ANY
    transaction (arbitrary number of inputs, outputs, plain and DAO cells),
    if `verify i = .accept`, then total output capacity does not exceed the
    total validated maximum input capacity. -/
theorem verify_accept_implies_no_over_issuance (i : VerifyInput)
    (h : verify i = .accept) :
    i.tx.outputsCapacityNat ≤ totalValidatedInputCapacity i.tx i.env := by
  unfold verify at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  have hBound := loopFuel_accept_implies_capacity_bound i.tx i.env
    (i.tx.inputCells.length + i.tx.outputs.length + 2) 0 0 0 false false
    (by intro hf; cases hf) (by intro hf; cases hf) h
  simpa [totalValidatedInputCapacity, sumOutputCapFrom, Transaction.outputsCapacityNat] using hBound

/-- Inductive invariant of `loopFuel`: whenever `loopFuel` accepts, every
    remaining DAO-typed output at index `k ≥ idx` that is not paired with a
    Phase-1 deposit input must satisfy `validateNewDepositOutput cell = none`
    (8-byte all-zero data). -/
theorem loopFuel_accept_implies_new_dao_output_valid
    (tx : Transaction) (env : DaoEnv) :
    ∀ (fuel idx inputCap outputCap : Nat) (inputDone outputDone : Bool),
      (inputDone = true → tx.inputCells.length ≤ idx) →
      (outputDone = true → tx.outputs.length ≤ idx) →
      loopFuel tx env fuel idx inputCap outputCap inputDone outputDone = .accept →
      ∀ (k : Nat) (cell : Cell),
        idx ≤ k →
        tx.outputs[k]? = some cell →
        cell.isDaoTyped env.dao = true →
        isPhase1InputAt tx env k = false →
        validateNewDepositOutput cell = none := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx inputCap outputCap inputDone outputDone _ _ hAcc
    simp [loopFuel] at hAcc
  | succ fuel' ih =>
    intro idx inputCap outputCap inputDone outputDone hInDone hOutDone hAcc k cell hLe hOutK hDaoK hNotP1K
    unfold loopFuel at hAcc
    by_cases hBoth : (inputDone && outputDone) = true
    · have hOutD : outputDone = true := (Bool.and_eq_true _ _).mp hBoth |>.2
      have hGe : tx.outputs.length ≤ k := Nat.le_trans (hOutDone hOutD) hLe
      have hNone : tx.outputs[k]? = none := List.getElem?_eq_none hGe
      rw [hNone] at hOutK
      cases hOutK
    · simp only [hBoth, Bool.false_eq_true, ↓reduceIte] at hAcc
      have hStep :
          ∀ (inputDone' : Bool) (inputCap' : Nat) (phase1 : Bool),
            (inputDone' = true → tx.inputCells.length ≤ idx + 1) →
            phase1 = isPhase1InputAt tx env idx →
            (match (if outputDone then (none, true, outputCap)
                    else
                      match validateOutput tx env idx phase1 with
                      | Sum.inl err => (some err, true, outputCap)
                      | Sum.inr cap =>
                        if tx.outputs[idx]?.isNone then (none, true, outputCap)
                        else (none, false, outputCap + cap)) with
             | (some err, _, _) => err
             | (none, outputDone', outputCap') =>
               loopFuel tx env fuel' (idx + 1) inputCap' outputCap' inputDone' outputDone') = .accept →
            validateNewDepositOutput cell = none := by
        intro inputDone' inputCap' phase1 hInDone' hPhase1Eq hOutAcc
        cases hOd : outputDone
        · simp only [hOd, Bool.false_eq_true, ↓reduceIte] at hOutAcc
          cases hValOut : validateOutput tx env idx phase1 with
          | inl err =>
            simp only [hValOut] at hOutAcc
            exact False.elim (validateOutput_inl_ne_accept tx env idx phase1 err hValOut hOutAcc)
          | inr cap =>
            simp only [hValOut] at hOutAcc
            by_cases hEqIdx : k = idx
            · subst hEqIdx
              unfold validateOutput at hValOut
              rw [hOutK] at hValOut
              simp only [hDaoK, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                         hPhase1Eq, hNotP1K] at hValOut
              cases hNew : validateNewDepositOutput cell with
              | none => rfl
              | some e => rw [hNew] at hValOut; cases hValOut
            · have hLeNext : idx + 1 ≤ k := by omega
              cases hOut : tx.outputs[idx]? with
              | none =>
                have hGe : tx.outputs.length ≤ idx := le_of_getElem?_none hOut
                have hNoneK : tx.outputs[k]? = none :=
                  List.getElem?_eq_none (Nat.le_trans hGe hLe)
                rw [hNoneK] at hOutK
                cases hOutK
              | some c =>
                simp only [hOut, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hOutAcc
                exact ih (idx + 1) inputCap' (outputCap + cap) inputDone' false
                  hInDone' (fun hf => by cases hf) hOutAcc k cell hLeNext hOutK hDaoK hNotP1K
        · have hGe : tx.outputs.length ≤ k := Nat.le_trans (hOutDone hOd) hLe
          have hNone : tx.outputs[k]? = none := List.getElem?_eq_none hGe
          rw [hNone] at hOutK
          cases hOutK
      cases hId : inputDone
      · simp only [hId, Bool.false_eq_true, ↓reduceIte] at hAcc
        cases hValIn : validateInput tx env idx with
        | inl err =>
          simp only [hValIn] at hAcc
          exact False.elim (validateInput_inl_ne_accept tx env idx err hValIn hAcc)
        | inr pair =>
          rcases pair with ⟨cap, p1⟩
          simp only [hValIn] at hAcc
          cases hCell : tx.inputCells[idx]? with
          | none =>
            simp only [hCell, Option.isNone_none, ↓reduceIte] at hAcc
            have hGe : tx.inputCells.length ≤ idx := le_of_getElem?_none hCell
            exact hStep true inputCap false (fun _ => Nat.le_succ_of_le hGe)
              (by simp [isPhase1InputAt, hCell]) hAcc
          | some c =>
            simp only [hCell, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hAcc
            exact hStep false (inputCap + cap) p1 (fun hf => by cases hf)
              (by simp [isPhase1InputAt, hCell, hValIn]) hAcc
      · simp only [hId, ↓reduceIte] at hAcc
        have hInNone : tx.inputCells[idx]? = none := List.getElem?_eq_none (hInDone hId)
        exact hStep true inputCap false (fun _ => Nat.le_succ_of_le (hInDone hId))
          (by simp [isPhase1InputAt, hInNone]) hAcc

/-- Global anti-forgery theorem: in ANY accepted transaction, every DAO-typed
    output cell that is not a same-index Phase-1 withdrawing cell must carry
    8-byte data decoding to `0` (cannot forge a non-zero deposit block
    number). -/
theorem verify_accept_implies_new_dao_output_zero_data
    (i : VerifyInput) (k : Nat) (cell : Cell)
    (hAcc : verify i = .accept)
    (hOut : i.tx.outputs[k]? = some cell)
    (hDao : cell.isDaoTyped i.env.dao = true)
    (hNotP1 : isPhase1InputAt i.tx i.env k = false) :
    cell.data.length = 8 ∧ bytesToU64LE cell.data = some 0 := by
  unfold verify at hAcc
  split at hAcc; · cases hAcc
  split at hAcc; · cases hAcc
  split at hAcc; · cases hAcc
  split at hAcc; · cases hAcc
  have hNew := loopFuel_accept_implies_new_dao_output_valid i.tx i.env
    (i.tx.inputCells.length + i.tx.outputs.length + 2) 0 0 0 false false
    (by intro hf; cases hf) (by intro hf; cases hf) hAcc k cell (Nat.zero_le k) hOut hDao hNotP1
  exact (validateNewDepositOutput_eq_none_iff cell).mp hNew

end CkbTxFormal.Contracts.NervosDao
