import Lake
open Lake DSL

package «ckb-tx-formal» where
  -- Formal model of the CKB transaction / cell / script-group model
  -- as used by nervosnetwork/quantum-resistant-lock-script (sphincs_lock).

@[default_target]
lean_lib «CkbTxFormal» where
