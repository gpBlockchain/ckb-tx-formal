# Limitations

## Base model — covered in this tree

* Tx fields (RFC 0022): version, cell_deps, header_deps, inputs, outputs,
  outputs_data, witnesses (+ resolved `inputCells`).
* `outputs.length = outputs_data.length`, capacity conservation, occupied
  capacity (`Capacity.lean`, CKB wiki / `ckb-gen-types` formula without molecule
  overhead).
* Header / Epoch: pack-unpack, `normalize`, `create` bounds, CKB-style `le`,
  `add?` (ckb-std rational add + GCD + field limits).
* Since (RFC 0017): flag decode; absolute/relative × block/epoch/timestamp;
  `ChainContext.fromTipAndCommits` fills `targetMedianTime` via **37-block**
  median (`MEDIAN_TIME_BLOCK_COUNT`, sort + middle element).
* Dep-group **expansion algorithm** (`DepGroup.lean`) after OutPointVec decode;
  empty/missing rejected; members become `code` deps.
* DAO **structural** rules (`Dao.lean`, RFC 0023): deposit / withdrawing cell
  shape, phase-1 index/capacity pairing, phase-2 absolute-epoch since,
  header_deps presence, capacity with axiomatized `compensation`.

## Still limited / deferred

* **Molecule `OutPointVec` bytes → OutPoints**: expansion takes a
  `DepGroupLookup` of **already decoded** members. Full molecule parser is not
  in-tree (large generated code); wire bytes must be decoded by the caller /
  a future parser module.
* **Median window selection from a live chain**: we median the timestamps you
  supply (oldest→newest, last ≤37). We do not walk a block store or verify
  parent links / PoW.
* **DAO AR interest formula** `(c_t - c_o) * AR_n / AR_m + c_o`: compensation
  is an input on `DaoContext`, not computed from header `dao` fields / AR
  tables (needs header DAO field model + checked arithmetic).
* **DAO witness deposit-header index** pairing and full type-script execution
  belong in a future `Contracts/NervosDao` instance, not the base layer.
* **Nested dep_group** inside members is not recursively expanded (matches
  CKB resolving members as ordinary cells).
* Epoch `add?` matches ckb-std; rare u128 intermediate overflow is `none`
  (reject), same idea as Rust `checked_*`.

## Contract instances

* SphincsLock / Skeleton unchanged in scope; they do not encode `since`.
