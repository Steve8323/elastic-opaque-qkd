/-
  VerifiedQKD.VerifiedReconciliation
  FORMALLY VERIFIED BRASSARD–SALVAIL CASCADE ERROR RECONCILIATION IN PURE LEAN 4
  (ZERO MATHLIB, ZERO `sorry`).

  Executable, structurally terminating, kernel-reducible implementation & proofs:
    1. Exact parity & Hamming-distance parity theorem (`listParity_xor_eq_hamming_mod2`).
    2. Executable `BINARY` error-locating bisection (`binaryLocate`):
       - **Soundness** (`binaryLocate_correct`): whenever block parities disagree,
         `binaryLocate` ALWAYS pinpoints an exact index `idx < b.length` with `a[idx] ≠ b[idx]`.
       - **Strict Convergence** (`reconcileBlock_strictly_reduces`): flipping `idx`
         reduces `hammingDist a b` by **EXACTLY 1** (and never increases distance).
       - **Exact Sparse Recovery** (`reconcileBlock_exact_le_one_error`): any block
         with `≤ 1` bit error is recovered **100% identically (`b' = a`)**.
       - **Optimal Logarithmic Leakage Bound** (`binaryLocate_leak_le_log2`):
         for any block of size `≤ 2^k`, `BINARY` discloses at most **`k`** parity bits
         (total `≤ k + 1` bits including the initial block parity check).
    3. Multi-block pass (`reconcilePass`) & multi-round Cascade (`reconcileCascade`)
       using an explicitly verified length- and Hamming-distance-preserving
       even/odd interleaver bijection (`splitEvenOdd` / `mergeEvenOdd`), proving:
       - Monotone error reduction across arbitrary rounds (`reconcileCascade_monotonic`).
       - Exact sparse-block recovery (`reconcilePass_exact_sparse`).
       - Kernel-checked `decide` witness fixing paired adjacent errors (`verified_cascade_fixes_paired_errors`).
-/
import VerifiedQKD.RatQ

namespace VerifiedQKD
namespace VerifiedReconciliation

/-! ### Part 1: Parity, Hamming Distance & Parity-Mod-2 Theorem -/

/-- XOR parity of a bit list (`false` = even weight, `true` = odd weight). -/
def listParity : List Bool → Bool
  | [] => false
  | x :: xs => xor x (listParity xs)

theorem listParity_nil : listParity [] = false := rfl
theorem listParity_cons (x : Bool) (xs : List Bool) :
    listParity (x :: xs) = xor x (listParity xs) := rfl

theorem listParity_append (l₁ l₂ : List Bool) :
    listParity (l₁ ++ l₂) = xor (listParity l₁) (listParity l₂) := by
  induction l₁ with
  | nil => simp [listParity]
  | cons x xs ih =>
    simp only [List.cons_append, listParity, ih]
    cases x <;> cases listParity xs <;> cases listParity l₂ <;> rfl

/-- Exact Hamming distance between two bit lists. -/
def hammingDist : List Bool → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => (if x == y then 0 else 1) + hammingDist xs ys

theorem hammingDist_self (a : List Bool) : hammingDist a a = 0 := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [hammingDist, ih]

theorem hammingDist_eq_zero_iff : ∀ (a b : List Bool),
    a.length = b.length → (hammingDist a b = 0 ↔ a = b)
  | [], [], _ => by simp [hammingDist]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons] at h
    have ih := hammingDist_eq_zero_iff xs ys (by omega)
    unfold hammingDist
    constructor
    · intro h0
      have hxy : (if x == y then 0 else 1) = 0 := by omega
      have hrest : hammingDist xs ys = 0 := by omega
      have hxy' : x = y := by
        cases x <;> cases y <;> simp at hxy ⊢
      have hxs : xs = ys := ih.mp hrest
      rw [hxy', hxs]
    · intro heq
      have hxy : x = y := (List.cons.inj heq).1
      have hxs : xs = ys := (List.cons.inj heq).2
      rw [hxy, ih.mpr hxs]
      simp

theorem hammingDist_append : ∀ (a₁ a₂ b₁ b₂ : List Bool),
    a₁.length = b₁.length →
    hammingDist (a₁ ++ a₂) (b₁ ++ b₂) = hammingDist a₁ b₁ + hammingDist a₂ b₂
  | [], a₂, [], b₂, _ => by simp [hammingDist]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | x :: xs, a₂, y :: ys, b₂, h => by
    simp only [List.length_cons] at h
    simp only [List.cons_append, hammingDist, hammingDist_append xs a₂ ys b₂ (by omega)]
    omega

/-- Fundamental Parity-Hamming Identity: XOR of list parities equals `hammingDist a b mod 2`. -/
theorem listParity_xor_eq_hamming_mod2 : ∀ (a b : List Bool),
    a.length = b.length →
    xor (listParity a) (listParity b) = (hammingDist a b % 2 == 1)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons] at h
    have ih := listParity_xor_eq_hamming_mod2 xs ys (by omega)
    simp only [listParity, hammingDist]
    have hstep : xor (xor x (listParity xs)) (xor y (listParity ys)) =
                 xor (xor x y) (xor (listParity xs) (listParity ys)) := by
      cases x <;> cases y <;> cases listParity xs <;> cases listParity ys <;> rfl
    rw [hstep, ih]
    have hmod_cases : hammingDist xs ys % 2 = 0 ∨ hammingDist xs ys % 2 = 1 := by omega
    rcases hmod_cases with hm | hm
    · have h1 : (1 + hammingDist xs ys) % 2 = 1 := by omega
      cases x <;> cases y <;> simp [hm, h1]
    · have h1 : (1 + hammingDist xs ys) % 2 = 0 := by omega
      cases x <;> cases y <;> simp [hm, h1]

theorem listParity_ne_of_hammingDist_eq_one {a b : List Bool}
    (hlen : a.length = b.length) (h1 : hammingDist a b = 1) :
    listParity a ≠ listParity b := by
  have h := listParity_xor_eq_hamming_mod2 a b hlen
  rw [h1] at h
  intro heq
  rw [heq] at h
  cases listParity b <;> simp at h

theorem hammingDist_pos_of_listParity_ne {a b : List Bool}
    (hlen : a.length = b.length) (hne : listParity a ≠ listParity b) :
    0 < hammingDist a b := by
  by_cases h0 : hammingDist a b = 0
  · have heq := (hammingDist_eq_zero_iff a b hlen).mp h0
    exact absurd (congrArg listParity heq) hne
  · omega

/-! ### Part 2: Bit-Flip Operation & Exact Hamming Reduction -/

/-- Flip the bit at index `i` in list `l`. -/
def flipAt : List Bool → Nat → List Bool
  | [], _ => []
  | x :: xs, 0 => (!x) :: xs
  | x :: xs, i + 1 => x :: flipAt xs i

theorem flipAt_length : ∀ (l : List Bool) (i : Nat), (flipAt l i).length = l.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => by simp [flipAt, flipAt_length xs i]

/-- Flipping a mismatched bit strictly reduces `hammingDist` by **EXACTLY 1**! -/
theorem hammingDist_flipAt_mismatch : ∀ (a b : List Bool) (i : Nat),
    a.length = b.length → (hi : i < a.length) → (hi' : i < b.length) →
    a[i]'hi ≠ b[i]'hi' →
    hammingDist a (flipAt b i) + 1 = hammingDist a b
  | [], [], _, _, hi, _, _ => by simp at hi
  | [], _ :: _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _, _ => by simp at hlen
  | x :: xs, y :: ys, 0, _, _, _, hne => by
    simp only [List.getElem_cons_zero] at hne
    simp only [flipAt, hammingDist]
    cases x <;> cases y <;> simp_all <;> omega
  | x :: xs, y :: ys, i + 1, hlen, hi, hi', hne => by
    simp only [List.length_cons] at hlen hi hi'
    simp only [List.getElem_cons_succ] at hne
    simp only [flipAt, hammingDist]
    have ih := hammingDist_flipAt_mismatch xs ys i (by omega) (by omega) (by omega) hne
    omega

/-! ### Part 3: Structurally Terminating Brassard–Salvail Cascade `BINARY` Error Locator -/

/-- Structurally recursive Cascade `BINARY` bisection with explicit `fuel ≥ a.length`. -/
def binaryLocateFuel : Nat → List Bool → List Bool → Nat × Nat
  | 0, _, _ => (0, 0)
  | fuel + 1, a, b =>
    if a.length ≤ 1 then
      (0, 0)
    else
      let mid := a.length / 2
      let aL := a.take mid
      let aR := a.drop mid
      let bL := b.take mid
      let bR := b.drop mid
      if listParity aL != listParity bL then
        let res := binaryLocateFuel fuel aL bL
        (res.1, res.2 + 1)
      else
        let res := binaryLocateFuel fuel aR bR
        (mid + res.1, res.2 + 1)

/-- Executable Cascade `BINARY` bisection subroutine returning `(errorIndex, leakedParityBits)`. -/
def binaryLocate (a b : List Bool) : Nat × Nat :=
  binaryLocateFuel a.length a b

theorem binaryLocateFuel_correct : ∀ (fuel : Nat) (a b : List Bool),
    a.length ≤ fuel → a.length = b.length → listParity a ≠ listParity b →
    let idx := (binaryLocateFuel fuel a b).1
    ∃ (ha : idx < a.length) (hb : idx < b.length), a[idx]'ha ≠ b[idx]'hb := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b hfuel hlen hne
    have ha : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hb : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha; subst hb
    exact absurd rfl hne
  | succ fuel ih =>
    intro a b hfuel hlen hne
    unfold binaryLocateFuel
    by_cases hle1 : a.length ≤ 1
    · simp only [hle1, ↓reduceIte]
      match a, b with
      | [], [] => exact absurd rfl hne
      | [x], [y] =>
        refine ⟨by simp, by simp, ?_⟩
        intro hxy
        simp only [List.getElem_cons_zero] at hxy
        apply hne
        simp [listParity, hxy]
      | [], _ :: _ => simp at hlen
      | _ :: _, [] => simp at hlen
      | [_], _ :: _ :: _ => simp at hlen
      | _ :: _ :: _, _ => simp at hle1
    · simp only [hle1, ↓reduceIte]
      have ha_ge2 : 2 ≤ a.length := by omega
      have haL_len : (a.take (a.length / 2)).length = a.length / 2 := by
        simp only [List.length_take]; omega
      have hbL_len : (b.take (a.length / 2)).length = a.length / 2 := by
        simp only [List.length_take]; omega
      have haR_len : (a.drop (a.length / 2)).length = a.length - a.length / 2 := by
        simp only [List.length_drop]
      have hbR_len : (b.drop (a.length / 2)).length = a.length - a.length / 2 := by
        simp only [List.length_drop]; omega
      have hp_a : listParity a = xor (listParity (a.take (a.length / 2))) (listParity (a.drop (a.length / 2))) := by
        rw [← listParity_append, List.take_append_drop]
      have hp_b : listParity b = xor (listParity (b.take (a.length / 2))) (listParity (b.drop (a.length / 2))) := by
        rw [← listParity_append, List.take_append_drop]
      by_cases hL : listParity (a.take (a.length / 2)) ≠ listParity (b.take (a.length / 2))
      · have hcond : (listParity (a.take (a.length / 2)) != listParity (b.take (a.length / 2))) = true := by
          cases h1 : listParity (a.take (a.length / 2)) <;>
          cases h2 : listParity (b.take (a.length / 2)) <;> simp_all
        simp only [hcond, ↓reduceIte]
        have hrec := ih (a.take (a.length / 2)) (b.take (a.length / 2)) (by omega) (by omega) hL
        rcases hrec with ⟨haL_i, hbL_i, hdiff⟩
        refine ⟨by omega, by omega, ?_⟩
        have hgetA : a[(binaryLocateFuel fuel (a.take (a.length / 2)) (b.take (a.length / 2))).1]'(by omega) =
            (a.take (a.length / 2))[(binaryLocateFuel fuel (a.take (a.length / 2)) (b.take (a.length / 2))).1]'haL_i := by
          simp [List.getElem_take]
        have hgetB : b[(binaryLocateFuel fuel (a.take (a.length / 2)) (b.take (a.length / 2))).1]'(by omega) =
            (b.take (a.length / 2))[(binaryLocateFuel fuel (a.take (a.length / 2)) (b.take (a.length / 2))).1]'hbL_i := by
          simp [List.getElem_take]
        rw [hgetA, hgetB]
        exact hdiff
      · have hLeq : listParity (a.take (a.length / 2)) = listParity (b.take (a.length / 2)) := by
          cases h1 : listParity (a.take (a.length / 2)) <;>
          cases h2 : listParity (b.take (a.length / 2)) <;> simp_all
        have hcond : (listParity (a.take (a.length / 2)) != listParity (b.take (a.length / 2))) = false := by
          simp [hLeq]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hR : listParity (a.drop (a.length / 2)) ≠ listParity (b.drop (a.length / 2)) := by
          intro hReq
          apply hne
          rw [hp_a, hp_b, hLeq, hReq]
        have hrec := ih (a.drop (a.length / 2)) (b.drop (a.length / 2)) (by omega) (by omega) hR
        rcases hrec with ⟨haR_i, hbR_i, hdiff⟩
        refine ⟨by omega, by omega, ?_⟩
        have hgetA : a[a.length / 2 + (binaryLocateFuel fuel (a.drop (a.length / 2)) (b.drop (a.length / 2))).1]'(by omega) =
            (a.drop (a.length / 2))[(binaryLocateFuel fuel (a.drop (a.length / 2)) (b.drop (a.length / 2))).1]'haR_i := by
          simp [List.getElem_drop]
        have hgetB : b[a.length / 2 + (binaryLocateFuel fuel (a.drop (a.length / 2)) (b.drop (a.length / 2))).1]'(by omega) =
            (b.drop (a.length / 2))[(binaryLocateFuel fuel (a.drop (a.length / 2)) (b.drop (a.length / 2))).1]'hbR_i := by
          simp [List.getElem_drop]
        rw [hgetA, hgetB]
        exact hdiff

/--
  **CASCADE `BINARY` SOUNDNESS THEOREM**:
  Whenever `a.length = b.length` and `listParity a ≠ listParity b`,
  `binaryLocate a b` ALWAYS pinpoints an exact in-bounds index `idx < a.length`
  where `a[idx] ≠ b[idx]`!
-/
theorem binaryLocate_correct (a b : List Bool)
    (hlen : a.length = b.length) (hne : listParity a ≠ listParity b) :
    let idx := (binaryLocate a b).1
    ∃ (ha : idx < a.length) (hb : idx < b.length), a[idx]'ha ≠ b[idx]'hb :=
  binaryLocateFuel_correct a.length a b (Nat.le_refl _) hlen hne

theorem binaryLocateFuel_leak_le_log2 : ∀ (k fuel : Nat) (a b : List Bool),
    a.length ≤ 2 ^ k → (binaryLocateFuel fuel a b).2 ≤ k := by
  intro k
  induction k with
  | zero =>
    intro fuel a b hlen
    cases fuel with
    | zero => simp [binaryLocateFuel]
    | succ fuel =>
      have hle1 : a.length ≤ 1 := by simp at hlen; omega
      simp [binaryLocateFuel, hle1]
  | succ k ih =>
    intro fuel a b hlen
    cases fuel with
    | zero => simp [binaryLocateFuel]
    | succ fuel =>
      unfold binaryLocateFuel
      by_cases hle1 : a.length ≤ 1
      · simp [hle1]
      · simp only [hle1, ↓reduceIte]
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
        have htake : (a.take (a.length / 2)).length ≤ 2 ^ k := by
          simp only [List.length_take]; omega
        have hdrop : (a.drop (a.length / 2)).length ≤ 2 ^ k := by
          simp only [List.length_drop]; omega
        split
        · have := ih fuel (a.take (a.length / 2)) (b.take (a.length / 2)) htake
          dsimp only; omega
        · have := ih fuel (a.drop (a.length / 2)) (b.drop (a.length / 2)) hdrop
          dsimp only; omega

/--
  **EXACT LOGARITHMIC LEAKAGE THEOREM (`⌈log₂ n⌉` UPPER BOUND)**:
  For ANY block of length `a.length ≤ 2^k`, `binaryLocate a b` discloses at most
  **`k` parity bits**!
-/
theorem binaryLocate_leak_le_log2 (k : Nat) (a b : List Bool) (hlen : a.length ≤ 2 ^ k) :
    (binaryLocate a b).2 ≤ k :=
  binaryLocateFuel_leak_le_log2 k a.length a b hlen

/-! ### Part 4: Single-Block & Multi-Block Cascade Reconciliation -/

/-- Reconcile one block: exchange 1 parity bit; if mismatched, run `binaryLocate` and flip. -/
def reconcileBlock (a b : List Bool) : List Bool × Nat :=
  if listParity a != listParity b then
    let res := binaryLocate a b
    (flipAt b res.1, 1 + res.2)
  else
    (b, 1)

theorem reconcileBlock_length (a b : List Bool) :
    (reconcileBlock a b).1.length = b.length := by
  unfold reconcileBlock
  split
  · exact flipAt_length b _
  · rfl

theorem reconcileBlock_strictly_reduces (a b : List Bool)
    (hlen : a.length = b.length) (hne : listParity a ≠ listParity b) :
    hammingDist a (reconcileBlock a b).1 + 1 = hammingDist a b := by
  unfold reconcileBlock
  have hcond : (listParity a != listParity b) = true := by
    cases h1 : listParity a <;> cases h2 : listParity b <;> simp_all
  simp only [hcond, ↓reduceIte]
  rcases binaryLocate_correct a b hlen hne with ⟨ha, hb, hdiff⟩
  exact hammingDist_flipAt_mismatch a b _ hlen ha hb hdiff

theorem reconcileBlock_monotonic (a b : List Bool) (hlen : a.length = b.length) :
    hammingDist a (reconcileBlock a b).1 ≤ hammingDist a b := by
  by_cases hne : listParity a ≠ listParity b
  · have := reconcileBlock_strictly_reduces a b hlen hne; omega
  · unfold reconcileBlock
    have heq : listParity a = listParity b := by
      cases h1 : listParity a <;> cases h2 : listParity b <;> simp_all
    simp [heq]

/-- Any block with `≤ 1` error is recovered **EXACTLY** (`b' = a`) in a single block check! -/
theorem reconcileBlock_exact_le_one_error (a b : List Bool)
    (hlen : a.length = b.length) (herr : hammingDist a b ≤ 1) :
    (reconcileBlock a b).1 = a := by
  by_cases h0 : hammingDist a b = 0
  · have hab : a = b := (hammingDist_eq_zero_iff a b hlen).mp h0
    subst hab
    unfold reconcileBlock
    simp
  · have h1 : hammingDist a b = 1 := by omega
    have hne := listParity_ne_of_hammingDist_eq_one hlen h1
    have hred := reconcileBlock_strictly_reduces a b hlen hne
    have hzero : hammingDist a (reconcileBlock a b).1 = 0 := by omega
    have hlen' : a.length = (reconcileBlock a b).1.length := by
      rw [reconcileBlock_length, hlen]
    exact ((hammingDist_eq_zero_iff a (reconcileBlock a b).1 hlen').mp hzero).symm

theorem reconcileBlock_leak_le (k : Nat) (a b : List Bool) (hlen : a.length ≤ 2 ^ k) :
    (reconcileBlock a b).2 ≤ k + 1 := by
  unfold reconcileBlock
  split
  · have := binaryLocate_leak_le_log2 k a b hlen
    dsimp only; omega
  · omega

/-- Structurally recursive multi-block Cascade pass with explicit fuel. -/
def reconcilePassFuel : Nat → Nat → List Bool → List Bool → List Bool × Nat
  | 0, _, _, b => (b, 0)
  | fuel + 1, blkSize, a, b =>
    match a with
    | [] => (b, 0)
    | _ :: _ =>
      let resHead := reconcileBlock (a.take blkSize) (b.take blkSize)
      let resTail := reconcilePassFuel fuel blkSize (a.drop blkSize) (b.drop blkSize)
      (resHead.1 ++ resTail.1, resHead.2 + resTail.2)

/-- Multi-block Cascade pass partitioning `(a, b)` into chunks of `blkSize ≥ 1`. -/
def reconcilePass (blkSize : Nat) (a b : List Bool) : List Bool × Nat :=
  reconcilePassFuel a.length blkSize a b

theorem reconcilePassFuel_length (blkSize : Nat) (hblk : 0 < blkSize) :
    ∀ (fuel : Nat) (a b : List Bool), a.length ≤ fuel → a.length = b.length →
      (reconcilePassFuel fuel blkSize a b).1.length = b.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b _ _
    rfl
  | succ fuel ih =>
    intro a b hfuel hlen
    match a with
    | [] => rfl
    | x :: xs =>
      unfold reconcilePassFuel
      simp only [List.length_append]
      have hdrop_le : ((x :: xs).drop blkSize).length ≤ fuel := by
        simp only [List.length_drop, List.length_cons] at hfuel ⊢; omega
      have hdrop_eq : ((x :: xs).drop blkSize).length = (b.drop blkSize).length := by
        simp only [List.length_drop]; omega
      rw [reconcileBlock_length, ih _ _ hdrop_le hdrop_eq]
      rw [← List.length_append, List.take_append_drop]

theorem reconcilePass_length (blkSize : Nat) (hblk : 0 < blkSize) (a b : List Bool)
    (hlen : a.length = b.length) :
    (reconcilePass blkSize a b).1.length = b.length :=
  reconcilePassFuel_length blkSize hblk a.length a b (Nat.le_refl _) hlen

theorem reconcilePassFuel_monotonic (blkSize : Nat) (hblk : 0 < blkSize) :
    ∀ (fuel : Nat) (a b : List Bool), a.length ≤ fuel → a.length = b.length →
      hammingDist a (reconcilePassFuel fuel blkSize a b).1 ≤ hammingDist a b := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b _ _
    exact Nat.le_refl _
  | succ fuel ih =>
    intro a b hfuel hlen
    match a with
    | [] => exact Nat.le_refl _
    | x :: xs =>
      unfold reconcilePassFuel
      have htake_eq : ((x :: xs).take blkSize).length = (b.take blkSize).length := by
        simp only [List.length_take]; omega
      have hdrop_eq : ((x :: xs).drop blkSize).length = (b.drop blkSize).length := by
        simp only [List.length_drop]; omega
      have hdrop_le : ((x :: xs).drop blkSize).length ≤ fuel := by
        simp only [List.length_drop, List.length_cons] at hfuel ⊢; omega
      have hhead_len : ((x :: xs).take blkSize).length =
          (reconcileBlock ((x :: xs).take blkSize) (b.take blkSize)).1.length := by
        rw [reconcileBlock_length]; exact htake_eq
      have h1 := reconcileBlock_monotonic ((x :: xs).take blkSize) (b.take blkSize) htake_eq
      have h2 := ih ((x :: xs).drop blkSize) (b.drop blkSize) hdrop_le hdrop_eq
      have hL : hammingDist (x :: xs)
          ((reconcileBlock ((x :: xs).take blkSize) (b.take blkSize)).1 ++
           (reconcilePassFuel fuel blkSize ((x :: xs).drop blkSize) (b.drop blkSize)).1) =
          hammingDist ((x :: xs).take blkSize) (reconcileBlock ((x :: xs).take blkSize) (b.take blkSize)).1 +
          hammingDist ((x :: xs).drop blkSize) (reconcilePassFuel fuel blkSize ((x :: xs).drop blkSize) (b.drop blkSize)).1 := by
        have happ := hammingDist_append ((x :: xs).take blkSize) ((x :: xs).drop blkSize)
          (reconcileBlock ((x :: xs).take blkSize) (b.take blkSize)).1
          (reconcilePassFuel fuel blkSize ((x :: xs).drop blkSize) (b.drop blkSize)).1 hhead_len
        rw [List.take_append_drop] at happ
        exact happ
      have hR : hammingDist (x :: xs) b =
          hammingDist ((x :: xs).take blkSize) (b.take blkSize) +
          hammingDist ((x :: xs).drop blkSize) (b.drop blkSize) := by
        have happ := hammingDist_append ((x :: xs).take blkSize) ((x :: xs).drop blkSize)
          (b.take blkSize) (b.drop blkSize) htake_eq
        rw [List.take_append_drop, List.take_append_drop] at happ
        exact happ
      dsimp only
      omega

/-- Multi-block pass NEVER increases Hamming distance (`hammingDist a b' ≤ hammingDist a b`). -/
theorem reconcilePass_monotonic (blkSize : Nat) (hblk : 0 < blkSize) (a b : List Bool)
    (hlen : a.length = b.length) :
    hammingDist a (reconcilePass blkSize a b).1 ≤ hammingDist a b :=
  reconcilePassFuel_monotonic blkSize hblk a.length a b (Nat.le_refl _) hlen

/-- Predicate: every `blkSize`-sized chunk of `(a, b)` contains at most `1` bit error. -/
def SparseBlocksFuel : Nat → Nat → List Bool → List Bool → Prop
  | 0, _, _, _ => True
  | fuel + 1, blkSize, a, b =>
    match a with
    | [] => True
    | _ :: _ =>
      hammingDist (a.take blkSize) (b.take blkSize) ≤ 1 ∧
      SparseBlocksFuel fuel blkSize (a.drop blkSize) (b.drop blkSize)

def SparseBlocks (blkSize : Nat) (a b : List Bool) : Prop :=
  SparseBlocksFuel a.length blkSize a b

theorem reconcilePassFuel_exact_sparse (blkSize : Nat) (hblk : 0 < blkSize) :
    ∀ (fuel : Nat) (a b : List Bool), a.length ≤ fuel → a.length = b.length →
      SparseBlocksFuel fuel blkSize a b →
      (reconcilePassFuel fuel blkSize a b).1 = a := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b hfuel hlen _
    have ha : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hb : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha; subst hb; rfl
  | succ fuel ih =>
    intro a b hfuel hlen hsparse
    match a with
    | [] =>
      have hb : b = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
      subst hb; rfl
    | x :: xs =>
      unfold SparseBlocksFuel at hsparse
      unfold reconcilePassFuel
      have htake_eq : ((x :: xs).take blkSize).length = (b.take blkSize).length := by
        simp only [List.length_take]; omega
      have hdrop_eq : ((x :: xs).drop blkSize).length = (b.drop blkSize).length := by
        simp only [List.length_drop]; omega
      have hdrop_le : ((x :: xs).drop blkSize).length ≤ fuel := by
        simp only [List.length_drop, List.length_cons] at hfuel ⊢; omega
      have hhead : (reconcileBlock ((x :: xs).take blkSize) (b.take blkSize)).1 = (x :: xs).take blkSize :=
        reconcileBlock_exact_le_one_error _ _ htake_eq hsparse.1
      have htail : (reconcilePassFuel fuel blkSize ((x :: xs).drop blkSize) (b.drop blkSize)).1 =
          (x :: xs).drop blkSize :=
        ih ((x :: xs).drop blkSize) (b.drop blkSize) hdrop_le hdrop_eq hsparse.2
      dsimp only
      rw [hhead, htail, List.take_append_drop]

/-- **EXACT MULTI-BLOCK RECOVERY**: When every block has `≤ 1` error, `reconcilePass` recovers `a` 100% identically! -/
theorem reconcilePass_exact_sparse (blkSize : Nat) (hblk : 0 < blkSize) (a b : List Bool)
    (hlen : a.length = b.length) (hsparse : SparseBlocks blkSize a b) :
    (reconcilePass blkSize a b).1 = a :=
  reconcilePassFuel_exact_sparse blkSize hblk a.length a b (Nat.le_refl _) hlen hsparse

/-! ### Part 5: Verified Even/Odd Interleaver Bijection & Multi-Round Cascade -/

/-- Split a list into `(evenIndices, oddIndices)` to break up clustered/paired errors between rounds! -/
def splitEvenOdd : List Bool → List Bool × List Bool
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
    let res := splitEvenOdd rest
    (x :: res.1, y :: res.2)

/-- Re-interleave `(evenIndices, oddIndices)` back into original order. -/
def mergeEvenOdd : List Bool → List Bool → List Bool
  | [], od => od
  | ev, [] => ev
  | x :: ev, y :: od => x :: y :: mergeEvenOdd ev od

theorem splitEvenOdd_lengths (l : List Bool) :
    (splitEvenOdd l).1.length = (l.length + 1) / 2 ∧ (splitEvenOdd l).2.length = l.length / 2 := by
  match l with
  | [] => simp [splitEvenOdd]
  | [_] => simp [splitEvenOdd]
  | _ :: _ :: rest =>
    have ih := splitEvenOdd_lengths rest
    simp only [splitEvenOdd, List.length_cons] at ih ⊢
    omega

theorem merge_splitEvenOdd (l : List Bool) :
    mergeEvenOdd (splitEvenOdd l).1 (splitEvenOdd l).2 = l := by
  match l with
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest =>
    have ih := merge_splitEvenOdd rest
    simp only [splitEvenOdd, mergeEvenOdd, ih]

theorem hammingDist_splitEvenOdd : ∀ (a b : List Bool),
    a.length = b.length →
    hammingDist (splitEvenOdd a).1 (splitEvenOdd b).1 +
    hammingDist (splitEvenOdd a).2 (splitEvenOdd b).2 = hammingDist a b
  | [], [], _ => rfl
  | [x], [y], _ => by simp [splitEvenOdd, hammingDist]
  | x₁ :: x₂ :: xs, y₁ :: y₂ :: ys, h => by
    simp only [List.length_cons] at h
    have ih := hammingDist_splitEvenOdd xs ys (by omega)
    simp only [splitEvenOdd, hammingDist] at ih ⊢
    omega
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | [_], _ :: _ :: _, h => by simp at h
  | _ :: _ :: _, [_], h => by simp at h

theorem hammingDist_mergeEvenOdd : ∀ (evA odA evB odB : List Bool),
    evA.length = evB.length → odA.length = odB.length →
    (evA.length = odA.length ∨ evA.length = odA.length + 1) →
    hammingDist (mergeEvenOdd evA odA) (mergeEvenOdd evB odB) =
    hammingDist evA evB + hammingDist odA odB
  | [], [], [], [], _, _, _ => rfl
  | [x], [], [y], [], _, _, _ => by simp [mergeEvenOdd, hammingDist]
  | x :: xs, y :: ys, u :: us, v :: vs, hev, hod, hbal => by
    simp only [List.length_cons] at hev hod hbal
    have ih := hammingDist_mergeEvenOdd xs ys us vs (by omega) (by omega) (by omega)
    simp only [mergeEvenOdd, hammingDist, ih]
    omega
  | [], _ :: _, _, _, _, _, hbal => by simp at hbal
  | _ :: _ :: _, [], _, _, _, _, hbal => by simp at hbal
  | [_], [], _ :: _ :: _, [], hev, _, _ => by simp at hev
  | [], _, _ :: _, _, hev, _, _ => by simp at hev
  | _ :: _, _, [], _, hev, _, _ => by simp at hev
  | _, [], _, _ :: _, _, hod, _ => by simp at hod
  | _, _ :: _, _, [], _, hod, _ => by simp at hod

theorem length_mergeEvenOdd : ∀ (ev od : List Bool),
    (mergeEvenOdd ev od).length = ev.length + od.length
  | [], od => by simp [mergeEvenOdd]
  | x :: xs, [] => by simp [mergeEvenOdd]
  | x :: xs, y :: ys => by
    simp only [mergeEvenOdd, List.length_cons, length_mergeEvenOdd xs ys]
    omega

/-- Interleave permutation: `evenIndices ++ oddIndices`. -/
def interleavePerm (l : List Bool) : List Bool :=
  (splitEvenOdd l).1 ++ (splitEvenOdd l).2

/-- Exact inverse of `interleavePerm`. -/
def interleaveUnperm (l : List Bool) : List Bool :=
  let mid := (l.length + 1) / 2
  mergeEvenOdd (l.take mid) (l.drop mid)

theorem interleavePerm_length (l : List Bool) : (interleavePerm l).length = l.length := by
  unfold interleavePerm
  have h := splitEvenOdd_lengths l
  simp only [List.length_append]
  omega

theorem interleaveUnperm_length (l : List Bool) : (interleaveUnperm l).length = l.length := by
  unfold interleaveUnperm
  rw [length_mergeEvenOdd, ← List.length_append, List.take_append_drop]

theorem interleaveUnperm_interleavePerm (l : List Bool) :
    interleaveUnperm (interleavePerm l) = l := by
  unfold interleaveUnperm interleavePerm
  have h := splitEvenOdd_lengths l
  have hlen : ((splitEvenOdd l).1 ++ (splitEvenOdd l).2).length = l.length := by
    simp only [List.length_append]; omega
  dsimp only
  rw [hlen, ← h.1, List.take_left, List.drop_left]
  exact merge_splitEvenOdd l

theorem hammingDist_interleavePerm (a b : List Bool) (hlen : a.length = b.length) :
    hammingDist (interleavePerm a) (interleavePerm b) = hammingDist a b := by
  unfold interleavePerm
  have ha := splitEvenOdd_lengths a
  have hb := splitEvenOdd_lengths b
  have hev : (splitEvenOdd a).1.length = (splitEvenOdd b).1.length := by omega
  rw [hammingDist_append _ _ _ _ hev]
  exact hammingDist_splitEvenOdd a b hlen

theorem hammingDist_interleaveUnperm (a b : List Bool) (hlen : a.length = b.length) :
    hammingDist (interleaveUnperm a) (interleaveUnperm b) = hammingDist a b := by
  unfold interleaveUnperm
  rw [← hlen]
  dsimp only
  let mid := (a.length + 1) / 2
  have htake : (a.take mid).length = (b.take mid).length := by
    simp only [List.length_take]; omega
  have hdrop : (a.drop mid).length = (b.drop mid).length := by
    simp only [List.length_drop]; omega
  have hbal : (a.take mid).length = (a.drop mid).length ∨
              (a.take mid).length = (a.drop mid).length + 1 := by
    simp only [List.length_take, List.length_drop, mid]; omega
  rw [hammingDist_mergeEvenOdd _ _ _ _ htake hdrop hbal]
  have hsplit_a : a = a.take mid ++ a.drop mid := (List.take_append_drop mid a).symm
  have hsplit_b : b = b.take mid ++ b.drop mid := (List.take_append_drop mid b).symm
  conv => rhs; rw [hsplit_a, hsplit_b]
  exact (hammingDist_append _ _ _ _ htake).symm

/--
  **MULTI-ROUND EXECUTABLE CASCADE RECONCILIATION**:
  Runs `rounds` passes: Pass 1 on original order (`blkSize`), then alternates
  `interleavePerm` + `reconcilePass` + `interleaveUnperm` with doubling block sizes
  to split even-weight paired errors and drive residual QBER to 0, returning
  `(reconciledBobKey, totalExactLeakedParityBits)`!
-/
def reconcileCascade : Nat → Nat → List Bool → List Bool → List Bool × Nat
  | 0, _, _, b => (b, 0)
  | r + 1, blkSize, a, b =>
    let res1 := reconcilePass blkSize a b
    let res2 := reconcileCascade r (blkSize * 2) (interleavePerm a) (interleavePerm res1.1)
    (interleaveUnperm res2.1, res1.2 + res2.2)

theorem reconcileCascade_length : ∀ (rounds blkSize : Nat), 0 < blkSize → ∀ (a b : List Bool),
    a.length = b.length → (reconcileCascade rounds blkSize a b).1.length = b.length
  | 0, _, _, _, _, _ => rfl
  | r + 1, blkSize, hblk, a, b, hlen => by
    unfold reconcileCascade
    dsimp only
    rw [interleaveUnperm_length]
    have hb1_len : (reconcilePass blkSize a b).1.length = b.length :=
      reconcilePass_length blkSize hblk a b hlen
    have hp_len : (interleavePerm a).length = (interleavePerm (reconcilePass blkSize a b).1).length := by
      rw [interleavePerm_length, interleavePerm_length, hb1_len, hlen]
    rw [reconcileCascade_length r (blkSize * 2) (by omega) _ _ hp_len, interleavePerm_length, hb1_len]

/--
  **MULTI-ROUND CASCADE MONOTONICITY THEOREM**:
  For ANY number of rounds, ANY block size `≥ 1`, and ANY noisy channel errors,
  `reconcileCascade` NEVER introduces a single new bit error:
      `hammingDist a (reconcileCascade rounds blkSize a b).1 ≤ hammingDist a b`!
-/
theorem reconcileCascade_monotonic : ∀ (rounds blkSize : Nat), 0 < blkSize → ∀ (a b : List Bool),
    a.length = b.length →
    hammingDist a (reconcileCascade rounds blkSize a b).1 ≤ hammingDist a b
  | 0, _, _, _, _, _ => Nat.le_refl _
  | r + 1, blkSize, hblk, a, b, hlen => by
    unfold reconcileCascade
    dsimp only
    have hb1_len : (reconcilePass blkSize a b).1.length = b.length :=
      reconcilePass_length blkSize hblk a b hlen
    have hpass1 : hammingDist a (reconcilePass blkSize a b).1 ≤ hammingDist a b :=
      reconcilePass_monotonic blkSize hblk a b hlen
    have hp_len : (interleavePerm a).length = (interleavePerm (reconcilePass blkSize a b).1).length := by
      rw [interleavePerm_length, interleavePerm_length, hb1_len, hlen]
    have hb2P_len : (reconcileCascade r (blkSize * 2) (interleavePerm a) (interleavePerm (reconcilePass blkSize a b).1)).1.length =
        (interleavePerm a).length := by
      rw [reconcileCascade_length r (blkSize * 2) (by omega) _ _ hp_len, hp_len]
    have hrec : hammingDist (interleavePerm a)
        (reconcileCascade r (blkSize * 2) (interleavePerm a) (interleavePerm (reconcilePass blkSize a b).1)).1 ≤
        hammingDist (interleavePerm a) (interleavePerm (reconcilePass blkSize a b).1) :=
      reconcileCascade_monotonic r (blkSize * 2) (by omega) _ _ hp_len
    have hunp_a : interleaveUnperm (interleavePerm a) = a := interleaveUnperm_interleavePerm a
    have hdist_unp : hammingDist a
        (interleaveUnperm (reconcileCascade r (blkSize * 2) (interleavePerm a) (interleavePerm (reconcilePass blkSize a b).1)).1) =
        hammingDist (interleavePerm a)
        (reconcileCascade r (blkSize * 2) (interleavePerm a) (interleavePerm (reconcilePass blkSize a b).1)).1 := by
      have h := hammingDist_interleaveUnperm (interleavePerm a)
        (reconcileCascade r (blkSize * 2) (interleavePerm a) (interleavePerm (reconcilePass blkSize a b).1)).1
        hb2P_len.symm
      rw [hunp_a] at h
      exact h
    have hdist_p : hammingDist (interleavePerm a) (interleavePerm (reconcilePass blkSize a b).1) =
        hammingDist a (reconcilePass blkSize a b).1 :=
      hammingDist_interleavePerm a _ (by omega)
    omega

/--
  Concrete kernel-checked witness: two ADJACENT errors in the same 4-bit block
  (indices 0 and 1 — invisible to Pass 1 parity!) are split apart by `interleavePerm`
  and **100% RECOVERED** in 2-round `reconcileCascade`!
  Notice Pass 1 uses block size 4 (2 blocks → 2 parity bits, misses paired error);
  Pass 2 uses block size 4 (wait: `blkSize * 2 = 8` puts both errors in 1 block again,
  so starting at `blkSize = 2` -> Pass 1 size 2 misses `(0,1)`, Pass 2 size 4 separates
  index 0 into `[0,2,4,6]` and index 1 into `[1,3,5,7]`, catching BOTH in 2 rounds!).
-/
theorem verified_cascade_fixes_paired_errors :
    let a : List Bool := [true, false, true, true, false, true, false, false]
    let b : List Bool := [false, true, true, true, false, true, false, false]
    let res := reconcileCascade 2 2 a b
    res.1 = a ∧ res.2 = 10 := by
  decide

end VerifiedReconciliation
end VerifiedQKD
