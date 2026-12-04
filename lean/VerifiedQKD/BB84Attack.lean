/-
  VerifiedQKD.BB84Attack
  Exact probabilistic verification of Intercept-Resend eavesdropping on BB84:
    - Exact error probability derived directly from the quantum Born rule (`bb84ProbQ`)
    - Proof that intercept-resend induces an exact QBER of 1/4 (25%) on sifted bits
    - Proof that Eve's undetected survival probability decays exponentially as (3/4)^m
-/
import VerifiedQKD.Quantum

namespace VerifiedQKD
namespace BB84Attack

open Quantum

/--
  Probability that Bob measures bit `bBob` when Alice prepares `(bA, x)`,
  Eve measures in basis `bE` and resends her outcome state in basis `bE`,
  and Bob measures in basis `bB`.
  Computed directly from the Born rule `bb84ProbQ`.
-/
def interceptResendProb (bA : Basis) (x : Bool) (bE bB : Basis) (bBob : Bool) : Q :=
  bb84ProbQ bA x bE false * bb84ProbQ bE false bB bBob +
  bb84ProbQ bA x bE true  * bb84ProbQ bE true  bB bBob

/-- Error probability when Alice and Bob share basis `b` and Eve intercepts in basis `bE`. -/
def interceptResendErrProb (b : Basis) (x : Bool) (bE : Basis) : Q :=
  interceptResendProb b x bE b (!x)

/-- If Eve guesses Alice's basis (`bE = b`), she induces 0 error. -/
theorem intercept_resend_same_basis_zero_err (b : Basis) (x : Bool) :
    interceptResendErrProb b x b = 0 := by
  cases b <;> cases x <;> decide

/-- If Eve guesses the conjugate basis (`bE ≠ b`), she induces exact 1/2 bit error. -/
theorem intercept_resend_wrong_basis_half_err {b bE : Basis} (h : bE ≠ b) (x : Bool) :
    interceptResendErrProb b x bE = Q.half := by
  cases b <;> cases bE
  · exact absurd rfl h
  · cases x <;> decide
  · cases x <;> decide
  · exact absurd rfl h

/--
  Average QBER on a sifted bit when Eve picks her interception basis uniformly at random
  from `{Z, X}` (each with probability 1/2).
-/
def interceptResendExpectedQBER (b : Basis) (x : Bool) : Q :=
  Q.half * interceptResendErrProb b x Basis.Z +
  Q.half * interceptResendErrProb b x Basis.X

/--
  **Intercept-Resend QBER Theorem**:
  On every sifted bit (for any basis `b` and secret bit `x`), an intercept-resend
  eavesdropper introduces an exact Quantum Bit Error Rate (QBER) of **1/4 (25%)**.
-/
theorem intercept_resend_qber_quarter (b : Basis) (x : Bool) :
    interceptResendExpectedQBER b x = Q.quarter := by
  cases b <;> cases x <;> decide

/--
  Probability that an intercept-resend eavesdropper escapes detection across `m`
  independent sifted check bits (`(1 - 1/4)^m = (3/4)^m`).
-/
def undetectedProb (m : Nat) : Q :=
  Q.threeQuarters ^ m

/-- Eavesdropper escape probability is strictly positive yet strictly decreasing with check bits `m`. -/
theorem undetected_prob_strict_anti {m n : Nat} (h : m < n) :
    undetectedProb n < undetectedProb m :=
  Q.pow_strict_anti (by decide) (by decide) h

/-- With just 25 sifted check bits, an intercept-resend Eve escapes detection with prob < 1/1000. -/
theorem undetected_prob_25_lt_one_thousandth :
    undetectedProb 25 < Q.mk 1 1000 (by omega) := by
  decide

/-- With 50 sifted check bits, an intercept-resend Eve escapes detection with prob < 1/1,000,000. -/
theorem undetected_prob_50_lt_one_millionth :
    undetectedProb 50 < Q.mk 1 1000000 (by omega) := by
  decide

end BB84Attack
end VerifiedQKD
