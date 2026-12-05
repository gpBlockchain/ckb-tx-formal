import CkbTxFormal.Transaction
import CkbTxFormal.Framework.Since

/-!
# Transaction well-formedness theorems
-/

namespace CkbTxFormal

def emptyTx : Transaction :=
  { inputs := [], outputs := [], outputsData := [], witnesses := [], inputCells := [] }

theorem empty_outputsDataLenOk : emptyTx.outputsDataLenOk := by
  simp [Transaction.outputsDataLenOk, emptyTx]

theorem empty_capacityConserved : emptyTx.capacityConserved := by
  simp [Transaction.capacityConserved, Transaction.inputsCapacityNat,
        Transaction.outputsCapacityNat, emptyTx]

theorem empty_sinceValid : emptyTx.sinceValid (ctxBlock 0) = true := by
  simp [Transaction.sinceValid, emptyTx, ctxBlock, txSinceValid, epoch0]

theorem empty_outputsOccupiedOk : emptyTx.outputsOccupiedOk = true := by
  simp [Transaction.outputsOccupiedOk, outputsCapacitySufficient, emptyTx]

theorem empty_wellFormed : Transaction.WellFormed emptyTx (ctxBlock 0) where
  inputs_resolved := by simp [Transaction.inputsResolved, emptyTx]
  outputs_data_len := empty_outputsDataLenOk
  capacity_ok := empty_capacityConserved
  occupied_ok := empty_outputsOccupiedOk
  since_ok := empty_sinceValid

theorem outputsDataLen_mismatch (c : Cell) :
    ¬ ({ inputs := [], outputs := [c], outputsData := [], witnesses := [],
         inputCells := [] } : Transaction).outputsDataLenOk := by
  simp [Transaction.outputsDataLenOk]

theorem since_rejects_commit_len_mismatch :
    let tx : Transaction :=
      { inputs := [{ previousOutput := ⟨Hash32.zero, 0⟩, since := 0 }]
        outputs := []
        outputsData := []
        witnesses := []
        inputCells := [{ capacity := 0, lock := ⟨Hash32.zero, HashType.data1, []⟩ }] }
    tx.sinceValid (ctxBlock 0) = false := by
  native_decide

end CkbTxFormal
