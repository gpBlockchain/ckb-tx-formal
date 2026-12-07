import CkbTxFormal.Contracts.NervosDao.Verify

/-!
# Shared fixtures for NervosDao theorems
-/

namespace CkbTxFormal.Contracts.NervosDao

open CkbTxFormal

def daoCode : Hash32 := Hash32.zero

def daoId : DaoScriptId := { codeHash := daoCode, hashType := .type }

def daoScript : Script :=
  { codeHash := daoCode, hashType := .type, args := [] }

def lockScript : Script :=
  { codeHash := Hash32.ofBytes (List.replicate 32 1) (by decide)
    hashType := .type
    args := List.replicate 20 0 }

def daoType : Script := daoScript

/-- Pack a dao field with given AR (other fields dummy). -/
def daoBytesWithAR (ar : Nat) : Bytes :=
  packDaoField { c := 1000, ar := ar, s := 0, u := 100 }

def mkHeader (hash : Hash32) (number : Nat) (epoch : Epoch) (ar : Nat) : Header :=
  { hash := hash
    number := number
    epoch := epoch
    timestamp := 0
    dao := daoBytesWithAR ar }

def hdrHash1 : Hash32 := Hash32.ofBytes (List.replicate 31 0 ++ [1]) (by decide)
def hdrHash2 : Hash32 := Hash32.ofBytes (List.replicate 31 0 ++ [2]) (by decide)
def hdrHash9 : Hash32 := Hash32.ofBytes (List.replicate 31 0 ++ [9]) (by decide)

def depositEpoch : Epoch := { number := 2, index := 100, length := 1000 }
def withdrawEpoch : Epoch := { number := 182, index := 100, length := 1000 }

/-- Deposit header (block 10). -/
def depositHdr : Header :=
  mkHeader (hdrHash1) 10 depositEpoch daoAR0

/-- Withdraw/phase-1 commit header (block 500), AR slightly higher. -/
def withdrawHdr : Header :=
  mkHeader (hdrHash2) 500 withdrawEpoch (daoAR0 + 1000)

/-- Minimal DAO cell capacity covering occupied bytes. -/
def daoCellCap : Capacity :=
  -- 8 + 8 data + lock(32+1+20) + type(32+1+0) = 8+8+53+33 = 102
  (102 : UInt64)

def depositCell : Cell :=
  { capacity := daoCellCap
    lock := lockScript
    typeScript := some daoType
    data := List.replicate 8 0 }

def withdrawingCell : Cell :=
  { capacity := daoCellCap
    lock := lockScript
    typeScript := some daoType
    data := u64ToBytesLE 10 }

def plainCell (cap : Capacity) : Cell :=
  { capacity := cap
    lock := lockScript
    data := [] }

/-- Empty env for deposit-only (no DAO inputs). -/
def emptyEnv : DaoEnv :=
  { dao := daoId, headerDeps := [], inputHeaders := [] }

/-- Phase-1 env: one deposit input committed at `depositHdr`. -/
def phase1Env : DaoEnv :=
  { dao := daoId
    headerDeps := []
    inputHeaders := [depositHdr] }

/-- Phase-2 env: deposit header in header_deps; withdrawing commit = withdrawHdr. -/
def phase2Env : DaoEnv :=
  { dao := daoId
    headerDeps := [depositHdr]
    inputHeaders := [withdrawHdr] }

/-- Absolute since meeting lock period: deposit.number + 180 epochs. -/
def goodSince : UInt64 :=
  sinceAbsoluteEpoch { number := 182, index := 100, length := 1000 }

def badSinceRelative : UInt64 :=
  LOCK_TYPE_FLAG ||| ((1 : UInt64) <<< 61) ||| (5 : UInt64)

def phase1Tx : Transaction :=
  { inputs := [{ previousOutput := ⟨Hash32.zero, 0⟩, since := 0 }]
    outputs := [withdrawingCell]
    outputsData := [withdrawingCell.data]
    witnesses := [{ args := {} }]
    inputCells := [depositCell]
    headerDeps := [] }

def phase2Tx : Transaction :=
  { inputs := [{ previousOutput := ⟨Hash32.zero, 0⟩, since := goodSince }]
    outputs := [plainCell daoCellCap]
    outputsData := [[]]
    witnesses := [{ args := { inputType := some (u64ToBytesLE 0) } }]
    inputCells := [withdrawingCell]
    headerDeps := [depositHdr.hash] }

def depositOnlyTx : Transaction :=
  { inputs := [{ previousOutput := ⟨Hash32.zero, 0⟩, since := 0 }]
    outputs := [depositCell]
    outputsData := [depositCell.data]
    witnesses := [{ args := {} }]
    inputCells := [plainCell daoCellCap]
    headerDeps := [] }

def depositOnlyEnv : DaoEnv :=
  { dao := daoId
    headerDeps := []
    inputHeaders := [depositHdr] }

def mkInput (script : Script) (tx : Transaction) (env : DaoEnv) : VerifyInput :=
  { script := script, tx := tx, env := env }

end CkbTxFormal.Contracts.NervosDao
