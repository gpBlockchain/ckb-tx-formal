# Limitations

Style inspired by leanVM’s `LIMITATIONS.md`: anything not proved is listed here,
not advertised as a theorem.

## Trusted / axiomatized surface

| Symbol | Meaning |
|--------|---------|
| `blake2bPersonal` | Personalized Blake2b-256 (`ckb-sphincs+-sct` / `ckb-sphincs+-msg`) |
| `ckbTxMessageAll` | Full `CKB_TX_MESSAGE_ALL` byte schedule (RFC draft / nervosnetwork/rfcs#446) |
| `sphincsVerify` | FIPS 205 / SLH-DSA verification for a given param ID |

This project **does not** prove SPHINCS+ (SLH-DSA) cryptographic security, nor
the concrete Blake2b compression function, nor the exact `CKB_TX_MESSAGE_ALL`
serialization against a molecule encoder.

## Modeled but not fully connected

* `UnlockInput` takes a **pre-parsed** `WitnessLock` and boolean flags
  `messageOk` / `allSigsValid`. A future layer should parse raw
  `WitnessArgs.lock` bytes and fold `sphincsVerify` over each signed PWOS.
* Leaf `exec` / `spawn` IPC (zero-escape argv, ckb-script-ipc headers) is
  collapsed into the `allSigsValid` / `leafVerify` outcome; the root→leaf
  protocol itself is not modeled.
* Capacity conservation, type-script groups, `since`, and header deps are
  present in the tx model structs but unused by current unlock theorems
  (the lock does not check them).

## Doc vs code notes

See README “Doc vs code”. Models follow the **C sources** when they diverge
from the community-scripts markdown.

## Intentionally out of scope (for now)

* Reproducible-build / binary-vs-source verification of the deployed code hash
* Quantum-purse wallet flow
* Hybrid / Rust lock variants (only the deployed pure-C root+leaf path)
