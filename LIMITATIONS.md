# Limitations

Anything not proved is listed here, not advertised as a theorem.

## Framework

* `blake2bPersonal` and `ckbTxMessageAll` are axioms (no Blake2b compression
  proof, no molecule byte schedule for message-all).
* Capacity helpers (`inputsCapacityNat`, `capacityConserved`) exist in the
  model; only a trivial empty-tx conservation lemma is proved so far.
* Type-script groups are modeled (`typeGroupIndices`, first-index witness);
  no production type-script instance is formalized yet (only lock examples).
* `LockContract.verify` is a pure function of `ScriptContext`; contracts that
  need pre-parsed witnesses (sphincs) expose a richer `unlock` /
  `verifyFromParsed` alongside the packaged `lockContract`.

## SphincsLock instance

* `UnlockInput` takes a **pre-parsed** `WitnessLock` and boolean
  `messageOk` / `allSigsValid`. Raw byte parsing and root→leaf exec/spawn IPC
  are not modeled.
* SPHINCS+ / SLH-DSA security is **not** proved (`sphincsVerify` axiom).
* Models **source** behavior of `c-sphincs-all-in-one-lock`; deployed binary
  vs source was marked unverified in community-scripts docs.
* Hybrid / Rust lock variants are out of scope.

## Skeleton

* AlwaysSuccess / AlwaysFail are API demos only, not on-chain scripts.
