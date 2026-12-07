import CkbTxFormal.Transaction

/-!
# Generic CKB contract interface

A lock (or type) script is a decision procedure over a transaction and the
current script / script group. Error codes are **contract-specific**: the
framework only provides a polymorphic verdict.
-/

namespace CkbTxFormal

/-- Contract verification outcome. `ε` is the contract's error type. -/
inductive Verdict (ε : Type) where
  | accept
  | reject (err : ε)
  deriving DecidableEq, Repr

def Verdict.isAccept {ε : Type} : Verdict ε → Bool
  | .accept => true
  | .reject _ => false

/-- Context passed to a lock (or type) script. -/
structure ScriptContext where
  /-- The script currently executing (lock or type). -/
  script : Script
  /-- Ambient transaction. -/
  tx : Transaction
  deriving Repr

/-- A lock contract: decide whether the current lock script group may unlock. -/
structure LockContract (ε : Type) where
  verify : ScriptContext → Verdict ε

/-- A type-script contract over inputs that share the same type script. -/
structure TypeContract (ε : Type) where
  verify : ScriptContext → Verdict ε

/-- Run a lock contract on `(script, tx)`. -/
def LockContract.run {ε : Type} (c : LockContract ε)
    (script : Script) (tx : Transaction) : Verdict ε :=
  c.verify { script := script, tx := tx }

/-- Run a type contract on `(script, tx)`. -/
def TypeContract.run {ε : Type} (c : TypeContract ε)
    (script : Script) (tx : Transaction) : Verdict ε :=
  c.verify { script := script, tx := tx }

/-- Convenience: group witness lock bytes for the context's script. -/
def ScriptContext.groupLockBytes? (ctx : ScriptContext) : Option Bytes :=
  ctx.tx.groupLockBytes? ctx.script

/-- Convenience: first group index for the context's lock script. -/
def ScriptContext.firstGroupIndex? (ctx : ScriptContext) : Option Nat :=
  ctx.tx.firstGroupIndex? ctx.script

end CkbTxFormal
