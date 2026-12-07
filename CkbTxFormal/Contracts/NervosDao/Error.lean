import CkbTxFormal.Contract

/-!
# Nervos DAO type-script error codes

Numeric values match `ckb-system-scripts` `c/dao.c` (`ERROR_*` macros).
Framework verdict type is `CkbTxFormal.Verdict ε`; here `ε = ErrorCode`.
-/

namespace CkbTxFormal.Contracts.NervosDao

inductive ErrorCode where
  | unknown                 -- -1
  | wrongNumberOfArguments  -- -2
  | encoding                -- -11
  | overflow                -- -13
  | invalidWithdrawBlock    -- -14
  | incorrectCapacity       -- -15
  | incorrectEpoch          -- -16
  | incorrectSince          -- -17
  | newlyCreatedCell        -- -19
  | invalidWithdrawingCell  -- -20
  | syscall                 -- missing header / bad cell data length / etc.
  deriving DecidableEq, Repr, Inhabited

/-- Absolute value of the C `ERROR_*` constant (script returns negatives). -/
def ErrorCode.toNat : ErrorCode → Nat
  | .unknown                => 1
  | .wrongNumberOfArguments => 2
  | .encoding               => 11
  | .overflow               => 13
  | .invalidWithdrawBlock   => 14
  | .incorrectCapacity      => 15
  | .incorrectEpoch         => 16
  | .incorrectSince         => 17
  | .newlyCreatedCell       => 19
  | .invalidWithdrawingCell => 20
  | .syscall                => 4

def ErrorCode.ofNat? : Nat → Option ErrorCode
  | 1  => some .unknown
  | 2  => some .wrongNumberOfArguments
  | 11 => some .encoding
  | 13 => some .overflow
  | 14 => some .invalidWithdrawBlock
  | 15 => some .incorrectCapacity
  | 16 => some .incorrectEpoch
  | 17 => some .incorrectSince
  | 19 => some .newlyCreatedCell
  | 20 => some .invalidWithdrawingCell
  | 4  => some .syscall
  | _  => none

theorem ErrorCode.toNat_ofNat? (e : ErrorCode) :
    ErrorCode.ofNat? e.toNat = some e := by
  cases e <;> rfl

abbrev Result := Verdict ErrorCode

end CkbTxFormal.Contracts.NervosDao
