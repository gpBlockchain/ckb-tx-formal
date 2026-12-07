# Limitations

## Base model — covered in this tree

* Tx fields (RFC 0022): version, cell_deps, header_deps, inputs, outputs,
  outputs_data, witnesses (+ resolved `inputCells`).
* `outputs.length = outputs_data.length`, capacity conservation, occupied
  capacity (`Capacity.lean`, CKB wiki / `ckb-gen-types` formula without molecule
  overhead). Framework capacity units are byte-cost units (proportional to
  on-chain shannons × `10^8`).
* Header / Epoch: pack-unpack, `normalize`, `create` bounds, CKB-style `le`,
  `add?` (ckb-std rational add + GCD + field limits); **`Header.dao`** 32-byte
  field (`C_i ‖ AR_i ‖ S_i ‖ U_i`, u64 LE each).
* Since (RFC 0017): flag decode; absolute/relative × block/epoch/timestamp;
  `ChainContext.fromTipAndCommits` fills `targetMedianTime` via **37-block**
  median (`MEDIAN_TIME_BLOCK_COUNT`, sort + middle element).
* Dep-group **expansion algorithm** (`DepGroup.lean`) after OutPointVec decode;
  empty/missing rejected; members become `code` deps.
* DAO **structural** rules (`Dao.lean`, RFC 0023): deposit / withdrawing cell
  shape, phase-1 index/capacity pairing, phase-2 absolute-epoch since,
  header_deps presence helper, **`maximumWithdrawCapacity?`** interest formula,
  `extractDaoField` / `packDaoField`.

## Contract instance: NervosDao

`Contracts/NervosDao` models the official `ckb-system-scripts` `dao.c` type
script as a `TypeContract`:

* Empty script args; deposit / phase-1 / phase-2 execution.
* Witness `input_type` → header_deps index (u64 LE) for the deposit header.
* 180-epoch lock period / absolute-epoch `since` check (script formula).
* Max withdraw `(c_t - c_o) * AR_n / AR_m + c_o` from header `dao` AR bytes;
  overflow / zero `AR_m` → reject.
* Capacity conservation with phase-2 compensation derived from the formula.

**Script vs RFC (script wins, documented in Model.lean):**

* Phase-1 does not require `header_deps` in the type script (deposit block
  number comes from the input’s committing header).
* Phase-1 does not enforce equal lock scripts on the withdrawing cell (RFC
  asks for same lock; script leaves that to the lock).
* Witness index: RFC packs u64 LE; C assigns the first byte only (equivalent
  for indices `< 256`). We decode full u64 LE.

## Still limited / deferred

* **Molecule `OutPointVec` bytes → OutPoints**: expansion takes a
  `DepGroupLookup` of **already decoded** members. Full molecule parser is not
  in-tree.
* **Median window selection from a live chain**: we median the timestamps you
  supply (oldest→newest, last ≤37). We do not walk a block store or verify
  parent links / PoW.
* **Live-chain AR accumulation**: we do **not** prove that header `dao` / AR
  values were produced by the consensus induction
  (`AR_i = AR_{i-1} + floor(AR_{i-1} * s_i / C_{i-1})`). Headers (including
  `dao`) are **inputs** to the model; the type script only reads AR from them.
* **Nested dep_group** inside members is not recursively expanded.
* Epoch `add?` matches ckb-std; rare u128 intermediate overflow is `none`
  (reject), same idea as Rust `checked_*`.
* Deployed-binary ↔ source equivalence is not proved.
* `DaoContext.compensation` remains a convenience field for composing capacity
  checks; prefer `daoCompensation?` / the TypeContract path which **derive**
  compensation from AR.

## Other contract instances

* SphincsLock / Skeleton unchanged in scope; they do not encode `since`.
