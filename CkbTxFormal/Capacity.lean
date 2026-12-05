import CkbTxFormal.Cell

/-!
# Occupied capacity

Formula from CKB wiki / `ckb-gen-types` `CellOutput::occupied_capacity`
(molecule serialization overhead is **not** counted):

```
occupied(script) = 32 + 1 + len(args)
occupied(cell)   = 8 + len(data) + occupied(lock) + occupied(type?)
```

Consensus requires `occupied(cell) ≤ cell.capacity` for every output.
-/

namespace CkbTxFormal

def Script.occupiedBytes (s : Script) : Nat :=
  32 + 1 + s.args.length

/-- Occupied capacity in bytes (also shannons at 1:1 for the storage bound). -/
def Cell.occupiedBytes (c : Cell) : Nat :=
  8 + c.data.length + c.lock.occupiedBytes +
    match c.typeScript with
    | some t => t.occupiedBytes
    | none => 0

def Cell.capacitySufficient (c : Cell) : Bool :=
  decide (c.occupiedBytes ≤ c.capacity.toNat)

def outputsCapacitySufficient (outputs : List Cell) : Bool :=
  outputs.all Cell.capacitySufficient

/-- Minimal secp256k1-blake160 style occupied size: 8+32+1+20 = 61. -/
theorem occupied_secp_blake160_args20 :
    let lock : Script := { codeHash := Hash32.zero, hashType := .type, args := List.replicate 20 0 }
    let c : Cell := { capacity := 61, lock := lock, data := [] }
    c.occupiedBytes = 61 := by native_decide

theorem capacitySufficient_exact_occupied :
    let lock : Script := { codeHash := Hash32.zero, hashType := .data, args := [] }
    let c : Cell := { capacity := 41, lock := lock, data := [] }  -- 8+32+1+0
    c.capacitySufficient = true := by native_decide

theorem capacityInsufficient_when_tight :
    let lock : Script := { codeHash := Hash32.zero, hashType := .data, args := [] }
    let c : Cell := { capacity := 40, lock := lock, data := [] }
    c.capacitySufficient = false := by native_decide

end CkbTxFormal
