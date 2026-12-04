/-
  VerifiedQKD.LeftoverHash
  COMPLETE MACHINE-CHECKED PROOF OF THE CLASSICAL LEFTOVER HASH LEMMA
  (Impagliazzo–Levin–Luby 1989 / Renner 2005) FOR TOEPLITZ PRIVACY AMPLIFICATION
  OVER EXACT RATIONALS (ZERO MATHLIB, ZERO `sorry`).

  Connects our constructive bijective proof `toeplitz_collision_count` directly to
  Total Variation / Statistical Distance between the extracted key `(S, T(S)·X)`
  and an ideal uniform random key `(S, U_m)`:
      `Δ((S, T(S)·X), (S, U_m))² ≤ (1/4) · 2^m · collProb(P)`
  and for any source with min-entropy bound `∀ x, P x ≤ 2^(-H_∞)` and classical
  reconciliation leakage `leak` bits:
      `Δ((S, T(S)·X), (S, U_m))² ≤ (1/4) · 2^(m + leak) · 2^(-H_∞)`.
-/
import VerifiedQKD.PrivacyAmplification

namespace VerifiedQKD
namespace LeftoverHash

open PrivacyAmplification
open Q

/-- A finite probability distribution `P` on `k`-bit strings `Fin k → Bool`. -/
structure BitDist (k : Nat) where
  prob : (Fin k → Bool) → Q
  nonneg : ∀ x, 0 ≤ prob x
  sum_one : sumQ ((allVecs k).map prob) = 1

/-- Collision probability `∑_x P(x)²` (= `2^(-H_2(X))` where `H_2` is Rényi-2 entropy). -/
def collProb {k : Nat} (P : BitDist k) : Q :=
  sumQ ((allVecs k).map fun x => P.prob x * P.prob x)

/-- Joint distribution `(S, T(S)·X)` on seed `s : Fin (n' + m) → Bool` and key `y : Fin m → Bool`. -/
def toeplitzJointProb {n' m : Nat} (P : BitDist (n' + 1))
    (s : Fin (n' + m) → Bool) (y : Fin m → Bool) : Q :=
  (sumQ (((allVecs (n' + 1)).filter (fun x => decide (toeplitzHash s x = y))).map P.prob)) /
    ofNat (2 ^ (n' + m))

/-- Ideal uniform joint probability `1 / (2^(n'+m) · 2^m)` for `(S, U_m)`. -/
def idealJointProb (n' m : Nat) : Q :=
  (1 : Q) / ofNat (2 ^ (n' + m) * 2 ^ m)

/-- Exact list of all `2^(n'+m) · 2^m` pairs `(s, y)`. -/
def allSeedOutPairs (n' m : Nat) : List ((Fin (n' + m) → Bool) × (Fin m → Bool)) :=
  (allVecs (n' + m)).flatMap (fun s => (allVecs m).map (fun y => (s, y)))

theorem allSeedOutPairs_length (n' m : Nat) :
    (allSeedOutPairs n' m).length = 2 ^ (n' + m) * 2 ^ m := by
  unfold allSeedOutPairs
  rw [List.length_flatMap]
  have hmap : ∀ s : Fin (n' + m) → Bool,
      ((allVecs m).map (fun y => (s, y))).length = 2 ^ m := by
    intro s; rw [List.length_map, allVecs_length]
  have hsum : ∀ l : List (Fin (n' + m) → Bool),
      (l.map (fun s => ((allVecs m).map (fun y => (s, y))).length)).sum = l.length * 2 ^ m := by
    intro l
    induction l with
    | nil => simp
    | cons _ t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [hmap, ih, Nat.succ_mul, Nat.add_comm]
  rw [hsum, allVecs_length]

/-- Total Variation (Statistical) Distance between `(S, T(S)·X)` and `(S, U_m)`. -/
def toeplitzTVDist {n' m : Nat} (P : BitDist (n' + 1)) : Q :=
  Q.half * sumQ ((allSeedOutPairs n' m).map fun p =>
    Q.abs (toeplitzJointProb P p.1 p.2 - idealJointProb n' m))

theorem toeplitzTVDist_nonneg {n' m : Nat} (P : BitDist (n' + 1)) :
    0 ≤ toeplitzTVDist (m := m) P := by
  unfold toeplitzTVDist
  apply mul_nonneg (by decide)
  exact sumQ_nonneg _ _ (fun _ _ => abs_nonneg _)

/-! ### Exact Summation Partition Lemmas -/

private theorem sumQ_filter_eq_indicator {α : Type} (l : List α) (p : α → Bool) (f : α → Q) :
    sumQ ((l.filter p).map f) = sumQ (l.map fun x => if p x then f x else 0) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, List.map_cons]
    cases h : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, sumQ, zero_add, ih]
    · simp only [↓reduceIte, List.map_cons, sumQ, ih]

private theorem sumQ_indicator_unique {α : Type} [DecidableEq α]
    (l : List α) (target : α) (hnd : l.Nodup) (hmem : target ∈ l) (c : Q) :
    sumQ (l.map fun y => if target = y then c else 0) = c := by
  induction l with
  | nil => simp at hmem
  | cons a rest ih =>
    have hndc := List.nodup_cons.mp hnd
    simp only [List.map_cons, sumQ]
    by_cases hta : target = a
    · subst hta
      have hrest0 : sumQ (rest.map fun y => if target = y then c else 0) = 0 := by
        have : ∀ u : List α, target ∉ u → sumQ (u.map fun y => if target = y then c else 0) = 0 := by
          intro u hnu
          induction u with
          | nil => rfl
          | cons b r ihr =>
            have hne : target ≠ b := fun h => hnu (h ▸ List.mem_cons_self ..)
            have hnr : target ∉ r := fun h => hnu (List.mem_cons_of_mem b h)
            simp [hne, sumQ, ihr hnr, zero_add]
        exact this rest hndc.1
      simp [hrest0, add_zero]
    · have hmem' : target ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact absurd rfl hta
        · exact hr
      simp [hta, ih hndc.2 hmem', zero_add]

private theorem sumQ_joint_eq_one {n' m : Nat} (P : BitDist (n' + 1)) :
    sumQ ((allSeedOutPairs n' m).map fun p => toeplitzJointProb P p.1 p.2) = 1 := by
  unfold allSeedOutPairs toeplitzJointProb
  rw [sumQ_map_flatMap]
  have hinner : ∀ s : Fin (n' + m) → Bool,
      sumQ (((allVecs m).map (fun y => (s, y))).map fun p =>
        sumQ (((allVecs (n' + 1)).filter (fun x => decide (toeplitzHash p.1 x = p.2))).map P.prob) /
          ofNat (2 ^ (n' + m))) =
      (1 : Q) / ofNat (2 ^ (n' + m)) := by
    intro s
    rw [List.map_map]
    dsimp only [Function.comp_def]
    have h1 : sumQ ((allVecs m).map fun y =>
        sumQ (((allVecs (n' + 1)).filter (fun x => decide (toeplitzHash s x = y))).map P.prob) *
          Q.inv (ofNat (2 ^ (n' + m)))) =
      sumQ ((allVecs m).map fun y =>
        sumQ (((allVecs (n' + 1)).filter (fun x => decide (toeplitzHash s x = y))).map P.prob)) *
          Q.inv (ofNat (2 ^ (n' + m))) :=
      sumQ_map_mul_right _ _ _
    change sumQ ((allVecs m).map fun y =>
        sumQ (((allVecs (n' + 1)).filter (fun x => decide (toeplitzHash s x = y))).map P.prob) *
          Q.inv (ofNat (2 ^ (n' + m)))) = (1 : Q) * Q.inv (ofNat (2 ^ (n' + m)))
    rw [h1]
    congr 1
    have hfilt : ∀ y : Fin m → Bool,
        sumQ (((allVecs (n' + 1)).filter (fun x => decide (toeplitzHash s x = y))).map P.prob) =
        sumQ ((allVecs (n' + 1)).map fun x => if toeplitzHash s x = y then P.prob x else 0) := by
      intro y
      rw [sumQ_filter_eq_indicator]
      apply sumQ_map_congr
      intro x _
      by_cases h : toeplitzHash s x = y <;> simp [h]
    rw [sumQ_map_congr _ (fun y _ => hfilt y)]
    rw [sumQ_swap]
    have hpick : ∀ x ∈ allVecs (n' + 1),
        sumQ ((allVecs m).map fun y => if toeplitzHash s x = y then P.prob x else 0) = P.prob x :=
      fun x _ => sumQ_indicator_unique (allVecs m) (toeplitzHash s x) (allVecs_nodup m) (mem_allVecs _) (P.prob x)
    rw [sumQ_map_congr _ hpick]
    exact P.sum_one
  rw [sumQ_map_congr _ (fun s _ => hinner s)]
  rw [sumQ_map_const, allVecs_length]
  show ofNat (2 ^ (n' + m)) * ((1 : Q) * Q.inv (ofNat (2 ^ (n' + m)))) = 1
  rw [one_mul]
  exact mul_inv_cancel (ofNat_ne_zero (Nat.two_pow_pos _))

/-- Exact $L_2$ sum of Toeplitz joint probabilities via `toeplitz_collision_count`. -/
private theorem sumQ_joint_sq_exact {n' m : Nat} (P : BitDist (n' + 1)) :
    sumQ ((allSeedOutPairs n' m).map fun p => toeplitzJointProb P p.1 p.2 * toeplitzJointProb P p.1 p.2) =
    collProb P / ofNat (2 ^ (n' + m)) + (1 - collProb P) / ofNat (2 ^ (n' + m) * 2 ^ m) := by
  let S : Q := ofNat (2 ^ (n' + m))
  let M : Q := ofNat (2 ^ m)
  have hS_ne : S ≠ 0 := ofNat_ne_zero (Nat.two_pow_pos _)
  have hM_ne : M ≠ 0 := ofNat_ne_zero (Nat.two_pow_pos _)
  have hSM_eq : ofNat (2 ^ (n' + m) * 2 ^ m) = S * M := ofNat_mul _ _
  -- Step 1: Factor out 1 / S^2 and expand square for each (s, y)
  have hinner_sq : ∀ s : Fin (n' + m) → Bool,
      sumQ (((allVecs m).map (fun y => (s, y))).map fun p =>
        toeplitzJointProb P p.1 p.2 * toeplitzJointProb P p.1 p.2) =
      (sumQ ((allVecs (n' + 1)).map fun x =>
        sumQ ((allVecs (n' + 1)).map fun x' =>
          if toeplitzHash s x = toeplitzHash s x' then P.prob x * P.prob x' else 0))) / (S * S) := by
    intro s
    rw [List.map_map]
    dsimp only [Function.comp_def]
    have hdiv_sq : ∀ y : Fin m → Bool,
        toeplitzJointProb P s y * toeplitzJointProb P s y =
        (sumQ (((allVecs (n' + 1)).filter (fun x => decide (toeplitzHash s x = y))).map P.prob) *
         sumQ (((allVecs (n' + 1)).filter (fun x => decide (toeplitzHash s x = y))).map P.prob)) *
        Q.inv (S * S) := by
      intro y
      unfold toeplitzJointProb
      exact div_mul_div _ _ S S hS_ne hS_ne
    rw [sumQ_map_congr _ (fun y _ => hdiv_sq y)]
    rw [sumQ_map_mul_right]
    congr 1
    -- Expand (∑_x 1[Tx=y] P(x))^2 = ∑_x ∑_x' 1[Tx=y] 1[Tx'=y] P(x) P(x')
    have hexp : ∀ y : Fin m → Bool,
        sumQ (((allVecs (n' + 1)).filter (fun x => decide (toeplitzHash s x = y))).map P.prob) *
        sumQ (((allVecs (n' + 1)).filter (fun x => decide (toeplitzHash s x = y))).map P.prob) =
        sumQ ((allVecs (n' + 1)).map fun x =>
          sumQ ((allVecs (n' + 1)).map fun x' =>
            if toeplitzHash s x = y then (if toeplitzHash s x' = y then P.prob x * P.prob x' else 0) else 0)) := by
      intro y
      rw [sumQ_filter_eq_indicator]
      rw [← sumQ_map_mul_right]
      apply sumQ_map_congr
      intro x _
      by_cases hx : toeplitzHash s x = y
      · simp only [hx, decide_true, ↓reduceIte]
        rw [← sumQ_map_mul_left]
        apply sumQ_map_congr
        intro x' _
        by_cases hx' : toeplitzHash s x' = y <;> simp [hx', mul_zero]
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, zero_mul]
        rw [sumQ_map_const, mul_zero]
    rw [sumQ_map_congr _ (fun y _ => hexp y)]
    rw [sumQ_swap]
    apply sumQ_map_congr
    intro x _
    rw [sumQ_swap]
    apply sumQ_map_congr
    intro x' _
    have hsimp : ∀ y : Fin m → Bool,
        (if toeplitzHash s x = y then (if toeplitzHash s x' = y then P.prob x * P.prob x' else 0) else 0) =
        (if toeplitzHash s x = y then (if toeplitzHash s x = toeplitzHash s x' then P.prob x * P.prob x' else 0) else 0) := by
      intro y
      by_cases h1 : toeplitzHash s x = y
      · subst h1
        by_cases h2 : toeplitzHash s x = toeplitzHash s x'
        · simp [h2]
        · have h2' : toeplitzHash s x' ≠ toeplitzHash s x := fun h => h2 h.symm
          simp [h2, h2']
      · simp [h1]
    rw [sumQ_map_congr _ (fun y _ => hsimp y)]
    exact sumQ_indicator_unique (allVecs m) (toeplitzHash s x) (allVecs_nodup m) (mem_allVecs _) _
  unfold allSeedOutPairs
  rw [sumQ_map_flatMap, sumQ_map_congr _ (fun s _ => hinner_sq s)]
  change sumQ ((allVecs (n' + m)).map fun s =>
    sumQ ((allVecs (n' + 1)).map fun x =>
      sumQ ((allVecs (n' + 1)).map fun x' =>
        if toeplitzHash s x = toeplitzHash s x' then P.prob x * P.prob x' else 0)) * Q.inv (S * S)) = _
  rw [sumQ_map_mul_right]
  -- Swap sum over s inside the double sum over x, x'
  rw [sumQ_swap]
  have hswap2 : ∀ x : Fin (n' + 1) → Bool,
      sumQ ((allVecs (n' + m)).map fun s =>
        sumQ ((allVecs (n' + 1)).map fun x' =>
          if toeplitzHash s x = toeplitzHash s x' then P.prob x * P.prob x' else 0)) =
      sumQ ((allVecs (n' + 1)).map fun x' =>
        sumQ ((allVecs (n' + m)).map fun s =>
          if toeplitzHash s x = toeplitzHash s x' then P.prob x * P.prob x' else 0)) :=
    fun x => sumQ_swap _ _ _
  rw [sumQ_map_congr _ (fun x _ => hswap2 x)]
  -- Evaluate the inner sum over s using `toeplitz_collision_count`!
  have hcount_eval : ∀ x x' : Fin (n' + 1) → Bool,
      sumQ ((allVecs (n' + m)).map fun s =>
        if toeplitzHash s x = toeplitzHash s x' then P.prob x * P.prob x' else 0) =
      if x = x' then S * (P.prob x * P.prob x) else ofNat (2 ^ n') * (P.prob x * P.prob x') := by
    intro x x'
    have hfilt : sumQ ((allVecs (n' + m)).map fun s =>
        if toeplitzHash s x = toeplitzHash s x' then P.prob x * P.prob x' else 0) =
        sumQ (((allVecs (n' + m)).filter (fun s => decide (toeplitzHash s x = toeplitzHash s x'))).map
          (fun _ => P.prob x * P.prob x')) := by
      rw [sumQ_filter_eq_indicator]
      apply sumQ_map_congr
      intro s _
      by_cases h : toeplitzHash s x = toeplitzHash s x' <;> simp [h]
    rw [hfilt, sumQ_map_const]
    by_cases hxx : x = x'
    · subst hxx
      simp only [↓reduceIte]
      have hall : (allVecs (n' + m)).filter (fun _ => decide True) = allVecs (n' + m) := by
        apply List.filter_eq_self.mpr; intro s _; rfl
      rw [hall, allVecs_length]
    · simp only [hxx, ↓reduceIte]
      change ofNat (collisionSeedCount m x x') * (P.prob x * P.prob x') = _
      rw [toeplitz_collision_count m x x' hxx]
  rw [sumQ_map_congr _ (fun x _ => sumQ_map_congr _ (fun x' _ => hcount_eval x x'))]
  -- Split off-diagonal from diagonal:
  -- if x = x' then S*P(x)^2 else 2^n'*P(x)P(x') = 2^n'*P(x)P(x') + (if x = x' then (S - 2^n')*P(x)^2 else 0)
  have hsplit : ∀ x x' : Fin (n' + 1) → Bool,
      (if x = x' then S * (P.prob x * P.prob x) else ofNat (2 ^ n') * (P.prob x * P.prob x')) =
      ofNat (2 ^ n') * (P.prob x * P.prob x') +
      (if x = x' then (S - ofNat (2 ^ n')) * (P.prob x * P.prob x) else 0) := by
    intro x x'
    by_cases h : x = x'
    · subst h
      simp only [↓reduceIte]
      rw [sub_mul, add_comm, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    · simp [h, add_zero]
  rw [sumQ_map_congr _ (fun x _ => sumQ_map_congr _ (fun x' _ => hsplit x x'))]
  rw [sumQ_map_congr _ (fun x _ => sumQ_map_add _ _ _)]
  rw [sumQ_map_add]
  -- First sum: ∑_x ∑_x' 2^n' * P(x) P(x') = 2^n' * 1 * 1 = 2^n'
  have hsum1 : sumQ ((allVecs (n' + 1)).map fun x =>
      sumQ ((allVecs (n' + 1)).map fun x' => ofNat (2 ^ n') * (P.prob x * P.prob x'))) = ofNat (2 ^ n') := by
    have h1 : ∀ x : Fin (n' + 1) → Bool,
        sumQ ((allVecs (n' + 1)).map fun x' => ofNat (2 ^ n') * (P.prob x * P.prob x')) =
        ofNat (2 ^ n') * P.prob x := by
      intro x
      rw [sumQ_map_congr _ (fun x' _ => (mul_assoc (ofNat (2 ^ n')) (P.prob x) (P.prob x')).symm)]
      rw [sumQ_map_mul_left, P.sum_one, mul_one]
    rw [sumQ_map_congr _ (fun x _ => h1 x), sumQ_map_mul_left, P.sum_one, mul_one]
  -- Second sum: ∑_x (S - 2^n') * P(x)^2 = (S - 2^n') * collProb P
  have hsum2 : sumQ ((allVecs (n' + 1)).map fun x =>
      sumQ ((allVecs (n' + 1)).map fun x' => if x = x' then (S - ofNat (2 ^ n')) * (P.prob x * P.prob x) else 0)) =
      (S - ofNat (2 ^ n')) * collProb P := by
    have h1 : ∀ x ∈ allVecs (n' + 1),
        sumQ ((allVecs (n' + 1)).map fun x' => if x = x' then (S - ofNat (2 ^ n')) * (P.prob x * P.prob x) else 0) =
        (S - ofNat (2 ^ n')) * (P.prob x * P.prob x) :=
      fun x _ => sumQ_indicator_unique (allVecs (n' + 1)) x (allVecs_nodup _) (mem_allVecs _) _
    rw [sumQ_map_congr _ h1, sumQ_map_mul_left]
    rfl
  rw [hsum1, hsum2]
  -- Final rational identity: (2^n' + (S - 2^n') * C) / (S * S) = C / S + (1 - C) / (S * M)
  have hSM_rel : S = ofNat (2 ^ n') * M := by
    show ofNat (2 ^ (n' + m)) = ofNat (2 ^ n') * ofNat (2 ^ m)
    rw [Nat.pow_add, ofNat_mul]
  rw [hSM_eq]
  -- Multiply both sides by S * S * M (or simplify directly via inv)
  have hLHS : (ofNat (2 ^ n') + (S - ofNat (2 ^ n')) * collProb P) * Q.inv (S * S) =
              collProb P * Q.inv S + (1 - collProb P) * Q.inv (S * M) := by
    have h2n : ofNat (2 ^ n') = S / M := by
      rw [hSM_rel, mul_div_cancel hM_ne]
    rw [h2n]
    have hSinv : S * Q.inv (S * S) = Q.inv S := by
      have : (S / S) * (1 / S) = (S * 1) / (S * S) := div_mul_div S 1 S S hS_ne hS_ne
      rw [div_self hS_ne, one_mul, mul_one] at this
      change (1 : Q) * Q.inv S = S * Q.inv (S * S) at this
      rw [one_mul] at this
      exact this.symm
    have hSMinv : (S / M) * Q.inv (S * S) = Q.inv (S * M) := by
      calc (S / M) * Q.inv (S * S)
          = (S * Q.inv (S * S)) * Q.inv M := by
              show (S * Q.inv M) * Q.inv (S * S) = (S * Q.inv (S * S)) * Q.inv M
              rw [mul_assoc, mul_comm (Q.inv M), ← mul_assoc]
        _ = Q.inv S * Q.inv M := by rw [hSinv]
        _ = (1 / S) * (1 / M) := by
              show Q.inv S * Q.inv M = (1 * Q.inv S) * (1 * Q.inv M)
              rw [one_mul, one_mul]
        _ = (1 * 1) / (S * M) := div_mul_div 1 1 S M hS_ne hM_ne
        _ = Q.inv (S * M) := by show (1 * 1) * Q.inv (S * M) = Q.inv (S * M); rw [one_mul, one_mul]
    rw [right_distrib, sub_mul, sub_mul]
    rw [mul_comm S (collProb P), mul_comm (S / M) (collProb P)]
    rw [mul_assoc (collProb P) S, hSinv]
    rw [mul_assoc (collProb P) (S / M), hSMinv]
    rw [sub_mul, one_mul]
    generalize collProb P = C
    generalize Q.inv S = a
    generalize Q.inv (S * M) = b
    induction C using Quotient.ind with | _ C =>
    induction a using Quotient.ind with | _ a =>
    induction b using Quotient.ind with | _ b =>
    apply Quotient.sound; show QRaw.equiv _ _
    unfold QRaw.equiv QRaw.add QRaw.mul QRaw.neg; grind
  exact hLHS

/-- Exact $L_2$ deviation identity: `∑ (J - u)² = (1/S)·(1 - 1/2^m)·collProb(P) ≤ collProb(P)/S`. -/
theorem toeplitz_l2_deviation_le {n' m : Nat} (P : BitDist (n' + 1)) :
    sumQ ((allSeedOutPairs n' m).map fun p =>
      (toeplitzJointProb P p.1 p.2 - idealJointProb n' m) *
      (toeplitzJointProb P p.1 p.2 - idealJointProb n' m)) ≤
    collProb P / ofNat (2 ^ (n' + m)) := by
  let u := idealJointProb n' m
  let N := ofNat (2 ^ (n' + m) * 2 ^ m)
  have hN_ne : N ≠ 0 := ofNat_ne_zero (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  have hNu : N * u = 1 := by
    show N * ((1 : Q) * Q.inv N) = 1
    rw [one_mul, mul_inv_cancel hN_ne]
  have hexp : ∀ p : (Fin (n' + m) → Bool) × (Fin m → Bool),
      (toeplitzJointProb P p.1 p.2 - u) * (toeplitzJointProb P p.1 p.2 - u) =
      toeplitzJointProb P p.1 p.2 * toeplitzJointProb P p.1 p.2 -
        (2 : Q) * u * toeplitzJointProb P p.1 p.2 + u * u := by
    intro p
    generalize toeplitzJointProb P p.1 p.2 = j
    generalize u = v
    induction j using Quotient.ind with | _ j =>
    induction v using Quotient.ind with | _ v =>
    apply Quotient.sound; show QRaw.equiv _ _
    unfold QRaw.equiv QRaw.add QRaw.mul QRaw.neg QRaw.ofInt; grind
  rw [sumQ_map_congr _ (fun p _ => hexp p)]
  rw [sumQ_map_add, sumQ_map_sub, sumQ_map_mul_left, sumQ_map_const, allSeedOutPairs_length]
  rw [sumQ_joint_eq_one, mul_one]
  change sumQ ((allSeedOutPairs n' m).map fun p => toeplitzJointProb P p.1 p.2 * toeplitzJointProb P p.1 p.2) -
         (2 : Q) * u + N * (u * u) ≤ collProb P / ofNat (2 ^ (n' + m))
  rw [← mul_assoc N u u, hNu, one_mul]
  have h2u : -(2 : Q) * u + u = -u := by
    generalize u = v
    induction v using Quotient.ind with | _ v =>
    apply Quotient.sound; show QRaw.equiv _ _
    unfold QRaw.equiv QRaw.add QRaw.mul QRaw.neg QRaw.ofInt; grind
  rw [sub_eq_add_neg, add_assoc, ← neg_mul, h2u, ← sub_eq_add_neg]
  rw [sumQ_joint_sq_exact P]
  -- Now LHS = collProb/S + (1 - collProb)/N - 1/N = collProb/S - collProb/N ≤ collProb/S!
  have hu_def : u = (1 : Q) / N := rfl
  rw [hu_def]
  change collProb P / ofNat (2 ^ (n' + m)) + (1 - collProb P) / N - 1 / N ≤ collProb P / ofNat (2 ^ (n' + m))
  have hsub : (1 - collProb P) / N - 1 / N = -(collProb P / N) := by
    show (1 - collProb P) * Q.inv N - 1 * Q.inv N = -(collProb P * Q.inv N)
    rw [sub_mul, one_mul, sub_eq_add_neg, sub_eq_add_neg, add_comm (Q.inv N), add_assoc,
        add_neg_cancel, add_zero]
  rw [add_sub_assoc_q, hsub]
  have hC_nonneg : 0 ≤ collProb P := sumQ_nonneg _ _ (fun x _ => sq_nonneg (P.prob x))
  have hCN_nonneg : 0 ≤ collProb P / N := div_nonneg hC_nonneg (ofNat_nonneg _)
  have hle0 : -(collProb P / N) ≤ 0 := neg_nonpos_of_nonneg hCN_nonneg
  have := add_le_add (le_refl (collProb P / ofNat (2 ^ (n' + m)))) hle0
  rwa [add_zero] at this
where
  add_sub_assoc_q (a b c : Q) : a + b - c = a + (b - c) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]

/--
  **THE CLASSICAL LEFTOVER HASH LEMMA FOR TOEPLITZ PRIVACY AMPLIFICATION**:
  For ANY input distribution `P` on `(n' + 1)`-bit sifted keys and ANY output length `m`,
  the squared Total Variation Distance between `(S, T(S)·X)` and ideal uniform `(S, U_m)` obeys:
      `Δ((S, T(S)·X), (S, U_m))² ≤ (1 / 4) · 2^m · collProb(P)`
  i.e., `Δ ≤ (1/2) · √(2^m · 2^(-H_2(X)))` — EXACT textbook Impagliazzo–Levin–Luby / Renner bound!
-/
theorem leftover_hash_lemma_toeplitz {n' m : Nat} (P : BitDist (n' + 1)) :
    toeplitzTVDist (m := m) P * toeplitzTVDist (m := m) P ≤
      Q.quarter * ofNat (2 ^ m) * collProb P := by
  let l := (allSeedOutPairs n' m).map fun p => Q.abs (toeplitzJointProb P p.1 p.2 - idealJointProb n' m)
  have hcs := cauchy_schwarz_sumQ l
  have hl_len : l.length = 2 ^ (n' + m) * 2 ^ m := by
    simp [l, allSeedOutPairs_length]
  have hl_sq : sumQ (l.map fun x => x * x) =
      sumQ ((allSeedOutPairs n' m).map fun p =>
        (toeplitzJointProb P p.1 p.2 - idealJointProb n' m) *
        (toeplitzJointProb P p.1 p.2 - idealJointProb n' m)) := by
    simp only [l, List.map_map]
    apply sumQ_map_congr
    intro p _
    exact abs_sq _
  rw [hl_len, hl_sq] at hcs
  have hl2 := toeplitz_l2_deviation_le (m := m) P
  have hbound : sumQ l * sumQ l ≤ ofNat (2 ^ (n' + m) * 2 ^ m) * (collProb P / ofNat (2 ^ (n' + m))) :=
    le_trans hcs (mul_le_mul_of_nonneg_left hl2 (ofNat_nonneg _))
  have hS_ne : ofNat (2 ^ (n' + m)) ≠ 0 := ofNat_ne_zero (Nat.two_pow_pos _)
  have hsimp : ofNat (2 ^ (n' + m) * 2 ^ m) * (collProb P / ofNat (2 ^ (n' + m))) =
      ofNat (2 ^ m) * collProb P := by
    rw [ofNat_mul, mul_comm (ofNat (2 ^ (n' + m))) (ofNat (2 ^ m))]
    show (ofNat (2 ^ m) * ofNat (2 ^ (n' + m))) * (collProb P * Q.inv (ofNat (2 ^ (n' + m)))) = _
    rw [mul_assoc, mul_comm (ofNat (2 ^ (n' + m))) (collProb P * Q.inv _), mul_assoc (collProb P)]
    rw [inv_mul_cancel hS_ne, mul_one]
  rw [hsimp] at hbound
  -- Multiply both sides by 1/4 = half * half
  have htv_sq : toeplitzTVDist (m := m) P * toeplitzTVDist (m := m) P = Q.quarter * (sumQ l * sumQ l) := by
    unfold toeplitzTVDist
    have hq : Q.half * Q.half = Q.quarter := by decide
    calc (Q.half * sumQ l) * (Q.half * sumQ l)
        = (Q.half * Q.half) * (sumQ l * sumQ l) := by
            rw [mul_assoc, ← mul_assoc (sumQ l) Q.half (sumQ l), mul_comm (sumQ l) Q.half,
                mul_assoc Q.half (sumQ l) (sumQ l), ← mul_assoc]
      _ = Q.quarter * (sumQ l * sumQ l) := by rw [hq]
  rw [htv_sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound (by decide)

/-- Min-entropy bound corollary: if `∀ x, P(x) ≤ epsMin`, then `collProb(P) ≤ epsMin`. -/
theorem collProb_le_of_min_entropy {k : Nat} (P : BitDist k) (epsMin : Q)
    (hmin : ∀ x, P.prob x ≤ epsMin) :
    collProb P ≤ epsMin := by
  unfold collProb
  calc sumQ ((allVecs k).map fun x => P.prob x * P.prob x)
      ≤ sumQ ((allVecs k).map fun x => epsMin * P.prob x) :=
        sumQ_le_sumQ _ _ _ (fun x _ => mul_le_mul_of_nonneg_right (hmin x) (P.nonneg x))
    _ = epsMin * sumQ ((allVecs k).map P.prob) := sumQ_map_mul_left _ _ _
    _ = epsMin * 1 := by rw [P.sum_one]
    _ = epsMin := mul_one _

/--
  **LEFTOVER HASH LEMMA WITH MIN-ENTROPY & CLASSICAL EC LEAKAGE**:
  If the reconciled sifted key has min-entropy bound `∀ x, P(x) ≤ 2^leak * epsMin`
  (accounting for `leak` parity bits disclosed during Cascade reconciliation), then
  compressing to `m` secret bits via Toeplitz Privacy Amplification guarantees:
      `Δ((S, T(S)·X), (S, U_m))² ≤ (1 / 4) · 2^(m + leak) · epsMin`!
-/
theorem leftover_hash_with_ec_leakage {n' m leak : Nat} (P : BitDist (n' + 1)) (epsMin : Q)
    (hmin : ∀ x, P.prob x ≤ ofNat (2 ^ leak) * epsMin) :
    toeplitzTVDist (m := m) P * toeplitzTVDist (m := m) P ≤
      Q.quarter * ofNat (2 ^ (m + leak)) * epsMin := by
  have hcoll := collProb_le_of_min_entropy P (ofNat (2 ^ leak) * epsMin) hmin
  have hlhl := leftover_hash_lemma_toeplitz (m := m) P
  have h1 : Q.quarter * ofNat (2 ^ m) * collProb P ≤
            Q.quarter * ofNat (2 ^ m) * (ofNat (2 ^ leak) * epsMin) :=
    mul_le_mul_of_nonneg_left hcoll (mul_nonneg (by decide) (ofNat_nonneg _))
  have h2 : Q.quarter * ofNat (2 ^ m) * (ofNat (2 ^ leak) * epsMin) =
            Q.quarter * ofNat (2 ^ (m + leak)) * epsMin := by
    rw [Nat.pow_add, ofNat_mul, ← mul_assoc, mul_assoc Q.quarter]
  exact le_trans hlhl (h2 ▸ h1)

end LeftoverHash
end VerifiedQKD
