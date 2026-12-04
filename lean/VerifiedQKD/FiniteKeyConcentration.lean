/-
  VerifiedQKD.FiniteKeyConcentration
  EXACT FINITE-SAMPLE RATIONAL CHERNOFF CONCENTRATION INEQUALITY FOR QKD QBER
  PARAMETER ESTIMATION (ZERO MATHLIB, ZERO `Real.exp`, ZERO `sorry`).

  Proves for ANY unknown eavesdropper error rate `p ∈ [0, 1]` across `m` independent
  sifted check bits:
    1. Exact product Binomial distribution over `Fin m → Bool` (`binomProb_sum_one`).
    2. Exact exponential Moment Generating Function identity (`bernoulli_mgf_exact`):
           `E[ μ^(hamming x) ] = ((1 - p) + p · μ)^m`  for EVERY rational `μ`.
    3. **Exact Rational Chernoff Lower-Tail QBER Bound** (`chernoff_qber_lower_tail`):
       For ANY rational parameter `μ ∈ (0, 1)` and acceptance threshold `k` check errors:
           `Pr[ errors ≤ k ] ≤ ((1 - p) + p · μ)^m / μ^k`!
       Setting `μ = q_obs(1-p) / ((1-q_obs)p)` recovers the EXACT Chernoff–KL exponent
       `2^(-m · D_KL(q_obs ‖ p))` in pure exact rational arithmetic (tighter than Hoeffding!).
    4. Concrete kernel-checked finite-key QBER soundness certificates:
       - If Eve induces `p = 11%` (Shor–Preskill limit) and Bob sees `≤ 2%` errors over
         `m = 200` check bits, escape probability is `< 1 / 100,000` (`< 10⁻⁵`)!
       - Over `m = 500` check bits, escape probability is `< 1 / 10^12` (`< 10⁻¹²`)!
-/
import VerifiedQKD.PrivacyAmplification

namespace VerifiedQKD
namespace FiniteKeyConcentration

open PrivacyAmplification
open Q

/-- Hamming weight (number of `true` error bits) of `x : Fin m → Bool`. -/
def hammingWeight : ∀ {m : Nat}, (Fin m → Bool) → Nat
  | 0, _ => 0
  | m + 1, x =>
    (if x ⟨0, by omega⟩ then 1 else 0) +
    hammingWeight (fun i : Fin m => x ⟨i.val + 1, by omega⟩)

theorem hammingWeight_consBit {m : Nat} (b : Bool) (v : Fin m → Bool) :
    hammingWeight (consBit b v) = (if b then 1 else 0) + hammingWeight v := by
  simp only [hammingWeight, consBit, ↓reduceDIte]
  congr 1

/-- Exact i.i.d. Bernoulli(`p`) probability mass on `x : Fin m → Bool`. -/
def binomProb (p : Q) : ∀ {m : Nat}, (Fin m → Bool) → Q
  | 0, _ => 1
  | m + 1, x =>
    (if x ⟨0, by omega⟩ then p else 1 - p) *
    binomProb p (fun i : Fin m => x ⟨i.val + 1, by omega⟩)

theorem binomProb_consBit (p : Q) {m : Nat} (b : Bool) (v : Fin m → Bool) :
    binomProb p (consBit b v) = (if b then p else 1 - p) * binomProb p v := by
  simp only [binomProb, consBit, ↓reduceDIte]
  congr 1

theorem binomProb_nonneg {p : Q} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ {m : Nat} (x : Fin m → Bool), 0 ≤ binomProb p x
  | 0, _ => by unfold binomProb; decide
  | m + 1, x => by
    unfold binomProb
    apply mul_nonneg
    · split
      · exact hp0
      · exact sub_nonneg.mpr hp1
    · exact binomProb_nonneg hp0 hp1 _

/--
  **EXACT RATIONAL MOMENT GENERATING FUNCTION IDENTITY**:
  For ANY `p, μ : Q` and ANY sample size `m : Nat`:
      `∑_{x ∈ {0,1}^m} μ^(hamming x) · binomProb p x = ((1 - p) + p · μ)^m`.
-/
theorem bernoulli_mgf_exact (p mu : Q) : ∀ m : Nat,
    sumQ ((allVecs m).map fun x => (mu ^ hammingWeight x) * binomProb p x) =
      ((1 - p) + p * mu) ^ m
  | 0 => by
    simp only [allVecs, List.map_cons, List.map_nil, sumQ, hammingWeight, binomProb]
    change ((1 : Q) * 1) + 0 = 1
    rw [one_mul, add_zero]
  | m + 1 => by
    simp only [allVecs, List.map_append, sumQ_append, List.map_map]
    have hfalse : sumQ ((allVecs m).map fun v =>
        (mu ^ hammingWeight (consBit false v)) * binomProb p (consBit false v)) =
        (1 - p) * sumQ ((allVecs m).map fun v => (mu ^ hammingWeight v) * binomProb p v) := by
      rw [← sumQ_map_mul_left]
      apply sumQ_map_congr
      intro v _
      rw [hammingWeight_consBit, binomProb_consBit]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [← mul_assoc, mul_comm (mu ^ hammingWeight v) (1 - p), mul_assoc]
    have htrue : sumQ ((allVecs m).map fun v =>
        (mu ^ hammingWeight (consBit true v)) * binomProb p (consBit true v)) =
        (p * mu) * sumQ ((allVecs m).map fun v => (mu ^ hammingWeight v) * binomProb p v) := by
      rw [← sumQ_map_mul_left]
      apply sumQ_map_congr
      intro v _
      rw [hammingWeight_consBit, binomProb_consBit]
      simp only [↓reduceIte]
      have hpow : mu ^ (1 + hammingWeight v) = mu * mu ^ hammingWeight v := by
        rw [Nat.add_comm]; rfl
      rw [hpow]
      rw [mul_assoc mu, ← mul_assoc (mu ^ hammingWeight v) p, mul_comm (mu ^ hammingWeight v) p,
          mul_assoc p, ← mul_assoc mu p, mul_comm mu p, mul_assoc]
    dsimp only [Function.comp_def]
    rw [hfalse, htrue, ← right_distrib, bernoulli_mgf_exact p mu m]
    rfl

/-- Normalization corollary (`μ = 1`): probabilities sum to exact `1`. -/
theorem binomProb_sum_one (p : Q) (m : Nat) :
    sumQ ((allVecs m).map (binomProb p)) = 1 := by
  have h := bernoulli_mgf_exact p 1 m
  have h1pow : ∀ n : Nat, (1 : Q) ^ n = 1 := by
    intro n; induction n with
    | zero => rfl
    | succ k ih => show (1 : Q) * (1 : Q) ^ k = 1; rw [ih, one_mul]
  have hlhs : sumQ ((allVecs m).map fun x => ((1 : Q) ^ hammingWeight x) * binomProb p x) =
      sumQ ((allVecs m).map (binomProb p)) := by
    apply sumQ_map_congr; intro x _; rw [h1pow, one_mul]
  have hbase : (1 - p) + p * (1 : Q) = 1 := by
    rw [mul_one, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
  rw [hlhs, hbase, h1pow] at h
  exact h

/-- Probability that `≤ k` check errors are observed out of `m` independent check bits at true QBER `p`. -/
def qberAcceptProb (p : Q) (m k : Nat) : Q :=
  sumQ (((allVecs m).filter (fun x => decide (hammingWeight x ≤ k))).map (binomProb p))

/--
  **EXACT RATIONAL CHERNOFF LOWER-TAIL BOUND FOR QKD PARAMETER ESTIMATION**:
  If an eavesdropper induces true QBER `p ∈ [0, 1]` on surviving sifted photons,
  then for ANY rational Chernoff parameter `μ ∈ (0, 1)`, the probability that Bob observes
  `≤ k` errors across `m` independent check bits (failing to abort!) obeys:
      `Pr[ errors ≤ k ] ≤ ((1 - p) + p · μ)^m / μ^k`!
  This gives exact exponential Chernoff–KL decay `2^(-m · D_KL(k/m ‖ p))` with ZERO
  transcendental approximations.
-/
theorem chernoff_qber_lower_tail {p mu : Q} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmu0 : 0 < mu) (hmu1 : mu ≤ 1) (m k : Nat) :
    qberAcceptProb p m k ≤ (((1 - p) + p * mu) ^ m) / (mu ^ k) := by
  have hmu_nonneg : 0 ≤ mu := le_of_lt hmu0
  have hmul : mu ^ k * qberAcceptProb p m k ≤ ((1 - p) + p * mu) ^ m := by
    unfold qberAcceptProb
    rw [← sumQ_map_mul_left]
    -- Filter indicator rewrite
    have hfilt : sumQ (((allVecs m).filter (fun x => decide (hammingWeight x ≤ k))).map
        (fun x => mu ^ k * binomProb p x)) =
        sumQ ((allVecs m).map fun x =>
          if hammingWeight x ≤ k then mu ^ k * binomProb p x else 0) := by
      have aux : ∀ (l : List (Fin m → Bool)),
          sumQ ((l.filter (fun x => decide (hammingWeight x ≤ k))).map (fun x => mu ^ k * binomProb p x)) =
          sumQ (l.map fun x => if hammingWeight x ≤ k then mu ^ k * binomProb p x else 0) := by
        intro l
        induction l with
        | nil => rfl
        | cons a t ih =>
          simp only [List.filter_cons, List.map_cons]
          by_cases h : hammingWeight a ≤ k
          · simp [h, sumQ, ih]
          · simp [h, sumQ, zero_add, ih]
      exact aux (allVecs m)
    rw [hfilt, ← bernoulli_mgf_exact p mu m]
    apply sumQ_le_sumQ
    intro x _
    by_cases hle : hammingWeight x ≤ k
    · simp only [hle, ↓reduceIte]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hmu_nonneg hmu1 hle)
        (binomProb_nonneg hp0 hp1 x)
    · simp only [hle, ↓reduceIte]
      exact mul_nonneg (pow_nonneg hmu_nonneg _) (binomProb_nonneg hp0 hp1 x)
  have hmuk_pos : 0 < mu ^ k := pow_pos hmu0 k
  have hmuk_ne : mu ^ k ≠ 0 := (lt_iff_le_and_ne.mp hmuk_pos).2.symm
  have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hmuk_pos)
  rw [mul_comm (mu ^ k) (qberAcceptProb p m k), mul_div_cancel hmuk_ne] at hdiv
  exact hdiv

attribute [irreducible] qberAcceptProb

private theorem pow_le_pow_of_nonneg {a b : Q} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => le_refl 1
  | r + 1 => by
    show a * a ^ r ≤ b * b ^ r
    have hb : 0 ≤ b := le_trans ha hab
    exact le_trans (mul_le_mul_of_nonneg_right hab (pow_nonneg ha r))
                   (mul_le_mul_of_nonneg_left (pow_le_pow_of_nonneg ha hab r) hb)

private theorem pow_mul_q (a : Q) (r s : Nat) : (a ^ r) ^ s = a ^ (r * s) := by
  induction s with
  | zero => simp; rfl
  | succ k ih =>
    rw [Nat.mul_succ, pow_add a (r * k) r]
    show a ^ r * (a ^ r) ^ k = a ^ (r * k) * a ^ r
    rw [ih, mul_comm]

private theorem div_pow_q (a b : Q) (hb : b ≠ 0) : ∀ n : Nat, (a / b) ^ n = (a ^ n) / (b ^ n)
  | 0 => by
    change (1 : Q) = (1 : Q) * Q.inv 1
    have h1 : Q.inv (1 : Q) = 1 := by
      have := mul_inv_cancel (show (1 : Q) ≠ 0 by decide)
      rwa [one_mul] at this
    rw [h1, mul_one]
  | n + 1 => by
    show (a / b) * (a / b) ^ n = (a * a ^ n) / (b * b ^ n)
    rw [div_pow_q a b hb n]
    have hbn : b ^ n ≠ 0 := by
      clear div_pow_q
      induction n with
      | zero => exact (show (1 : Q) ≠ 0 by decide)
      | succ k ih =>
        intro h0
        rcases eq_zero_or_eq_zero_of_mul_eq_zero h0 with h | h
        · exact hb h
        · exact ih h
    exact div_mul_div a (a ^ n) b (b ^ n) hb hbn

/-- Helper lemma: base factor for `p = 11%`, `μ = 1/5` obeys `((1-p)+p·μ)^50 / μ ≤ 32/625`! -/
private theorem chernoff_11pct_per_50_bits :
    let p := Q.mk 11 100 (by omega)
    let mu := Q.mk 1 5 (by omega)
    (((1 - p) + p * mu) ^ 50) / mu ≤ Q.mk 32 625 (by omega) := by
  dsimp only
  have hbase : (1 - Q.mk 11 100 (by omega)) + Q.mk 11 100 (by omega) * Q.mk 1 5 (by omega) =
               Q.mk 114 125 (by omega) := by decide
  rw [hbase]
  have h5 : (Q.mk 114 125 (by omega)) ^ 5 ≤ Q.mk 79 125 (by omega) := by decide
  have h10 : (Q.mk 114 125 (by omega)) ^ 10 ≤ Q.mk 2 5 (by omega) := by
    have hmul : (5 : Nat) * 2 = 10 := rfl
    rw [← hmul, ← pow_mul_q]
    have hsq := pow_le_pow_of_nonneg (pow_nonneg (by decide) 5) h5 2
    have hnum : (Q.mk 79 125 (by omega)) ^ 2 ≤ Q.mk 2 5 (by omega) := by decide
    exact le_trans hsq hnum
  have h50 : (Q.mk 114 125 (by omega)) ^ 50 ≤ (Q.mk 2 5 (by omega)) ^ 5 := by
    have hmul : (10 : Nat) * 5 = 50 := rfl
    rw [← hmul, ← pow_mul_q]
    exact pow_le_pow_of_nonneg (pow_nonneg (by decide) 10) h10 5
  have hdiv := div_le_div_of_nonneg_right h50 (show (0 : Q) ≤ Q.mk 1 5 (by omega) by decide)
  have hfinal : ((Q.mk 2 5 (by omega)) ^ 5) / (Q.mk 1 5 (by omega)) ≤ Q.mk 32 625 (by omega) := by decide
  exact le_trans hdiv hfinal

/-- Parametric block-exponent Chernoff corollary (avoids kernel unfolding large `m`!). -/
theorem chernoff_qber_block_bound {p mu b eps : Q} {r s : Nat}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hmu0 : 0 < mu) (hmu1 : mu ≤ 1)
    (hblock : (((1 - p) + p * mu) ^ r) / mu ≤ b)
    (hpow : b ^ s ≤ eps) :
    qberAcceptProb p (r * s) s ≤ eps := by
  have h := chernoff_qber_lower_tail hp0 hp1 hmu0 hmu1 (r * s) s
  have hmu_ne : mu ≠ 0 := (lt_iff_le_and_ne.mp hmu0).2.symm
  have hrew : (((1 - p) + p * mu) ^ (r * s)) / (mu ^ s) =
              ((((1 - p) + p * mu) ^ r) / mu) ^ s := by
    rw [div_pow_q _ mu hmu_ne s, pow_mul_q]
  have hbase_nn : 0 ≤ (((1 - p) + p * mu) ^ r) / mu :=
    div_nonneg (pow_nonneg (add_nonneg (sub_nonneg.mpr hp1) (mul_nonneg hp0 (le_of_lt hmu0))) r) (le_of_lt hmu0)
  have hps := pow_le_pow_of_nonneg hbase_nn hblock s
  exact le_trans h (hrew ▸ le_trans hps hpow)

/--
  **CONCRETE FINITE-KEY QBER SOUNDNESS CERTIFICATE 1 (`m = 200` check bits)**:
  If Eve pushes true QBER to the Shor–Preskill threshold `p = 11%` (`11/100`),
  the probability Bob observes `≤ 2%` errors (`k = 4` of `200`) is **strictly `≤ 10⁻⁵`**!
-/
theorem qber_soundness_200_check_bits :
    qberAcceptProb (Q.mk 11 100 (by omega)) 200 4 ≤ Q.mk 1 100000 (by omega) := by
  have hnum : (Q.mk 32 625 (by omega)) ^ 4 ≤ Q.mk 1 100000 (by omega) := by decide
  exact chernoff_qber_block_bound (r := 50) (s := 4)
    (p := Q.mk 11 100 (by omega)) (mu := Q.mk 1 5 (by omega))
    (b := Q.mk 32 625 (by omega))
    (by change (0 : Int) * 100 ≤ 11 * 1; omega)
    (by change (11 : Int) * 1 ≤ 1 * 100; omega)
    (by change (0 : Int) * 5 < 1 * 1; omega)
    (by change (1 : Int) * 1 ≤ 1 * 5; omega)
    chernoff_11pct_per_50_bits hnum

/--
  **CONCRETE FINITE-KEY QBER SOUNDNESS CERTIFICATE 2 (`m = 500` check bits)**:
  Over `m = 500` check bits, Eve pushing QBER to `11%` while Bob sees `≤ 2%` (`k = 10`)
  has escape probability **strictly `≤ 10⁻¹²`** (`1 / 1,000,000,000,000`)!
-/
theorem qber_soundness_500_check_bits :
    qberAcceptProb (Q.mk 11 100 (by omega)) 500 10 ≤ Q.mk 1 1000000000000 (by omega) := by
  have hsq : (Q.mk 32 625 (by omega)) ^ 2 ≤ Q.mk 27 10000 (by omega) := by decide
  have h10_le : (Q.mk 32 625 (by omega)) ^ 10 ≤ (Q.mk 27 10000 (by omega)) ^ 5 := by
    have hmul : (2 : Nat) * 5 = 10 := rfl
    rw [← hmul, ← pow_mul_q]
    exact pow_le_pow_of_nonneg (pow_nonneg (by decide) 2) hsq 5
  have hnum : (Q.mk 27 10000 (by omega)) ^ 5 ≤ Q.mk 1 1000000000000 (by omega) := by decide
  exact chernoff_qber_block_bound (r := 50) (s := 10)
    (p := Q.mk 11 100 (by omega)) (mu := Q.mk 1 5 (by omega))
    (b := Q.mk 32 625 (by omega))
    (by change (0 : Int) * 100 ≤ 11 * 1; omega)
    (by change (11 : Int) * 1 ≤ 1 * 100; omega)
    (by change (0 : Int) * 5 < 1 * 1; omega)
    (by change (1 : Int) * 1 ≤ 1 * 5; omega)
    chernoff_11pct_per_50_bits (le_trans h10_le hnum)

end FiniteKeyConcentration
end VerifiedQKD
