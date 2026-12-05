# Limitations

## Base model — done vs open

**Covered**

* Tx wire-shaped fields: version, cell_deps, header_deps, inputs, outputs,
  outputs_data, witnesses (+ resolved inputCells).
* `outputs.length = outputs_data.length` predicate + theorem.
* Capacity conservation predicate + empty-tx theorem.
* Header / Epoch pack-unpack; epoch `≤` and rational `add` at statement level.
* Since flags (CKB constants), decode, absolute/relative block/epoch/timestamp
  in `sinceSatisfied`; block-metric theorems; `Transaction.WellFormed` includes
  since.

**Still limited**

* **Median time of 37 blocks** is an input to `ChainContext`, not computed from
  a header window.
* **Relative epoch** uses statement-level rational `Epoch.add`; not bit-for-bit
  matched to every CKB `EpochNumberWithFraction` overflow/saturating edge case.
* **dep_group expansion** is a hook (`expandedCellDeps` / `effectiveCellDeps`),
  not an algorithm that unpacks dep-group cell data.
* Occupied-capacity (`occupied(cell) ≤ capacity`) and DAO special since/header
  rules are not modeled.
* Header list for `header_deps` is hashes only; no proof that deps resolve to
  full headers in context.

## Contract instances

* SphincsLock: pre-parsed `WitnessLock`; SPHINCS+ / Blake2b axiomatized; no
  root→leaf IPC model.
* Skeleton: API demos only.
