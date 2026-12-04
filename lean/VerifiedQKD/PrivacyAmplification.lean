/-
  VerifiedQKD.PrivacyAmplification
  Formally verified Toeplitz Matrix Hashing over GF(2) (Bool / XOR) for QKD
  Privacy Amplification (Leftover Hash Lemma / Renner 2005):
    - Exact definition of Toeplitz matrix-vector product over GF(2)
    - Proof of GF(2)-linearity: T(s)(x ⊕ y) = T(s)(x) ⊕ T(s)(y)
    - Constructive bijective proof of **2-Universality**:
      For ANY two distinct input keys `x ≠ y` of length `n = n' + 1` and ANY output
      length `m`, across all `2^(n' + m)` uniform Toeplitz seeds `s`:
        - Exact number of colliding seeds is `2^n'`
        - Exact collision probability is `2^n' / 2^(n' + m) = 1 / 2^m`!
-/
import VerifiedQKD.RatQ

namespace VerifiedQKD
namespace PrivacyAmplification

/-- Pointwise XOR of two bitvectors `Fin k → Bool`. -/
def xorVec {k : Nat} (x y : Fin k → Bool) : Fin k → Bool :=
  fun i => xor (x i) (y i)

/-- The all-zeros bitvector of length `k`. -/
def zeroVec (k : Nat) : Fin k → Bool :=
  fun _ => false

theorem xorVec_self {k : Nat} (x : Fin k → Bool) : xorVec x x = zeroVec k := by
  funext i; simp [xorVec, zeroVec]

theorem xorVec_eq_zero_iff {k : Nat} (x y : Fin k → Bool) :
    xorVec x y = zeroVec k ↔ x = y := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    simp only [xorVec, zeroVec] at hi
    cases hx : x i <;> cases hy : y i <;> simp_all
  · intro h; subst h; exact xorVec_self x

/-- Fold XOR over `f : Fin k → Bool`. -/
def xorFin : ∀ {k : Nat}, (Fin k → Bool) → Bool
  | 0, _ => false
  | k + 1, f => xor (xorFin (fun i : Fin k => f i.castSucc)) (f (Fin.last k))

theorem xorFin_congr {k : Nat} {f g : Fin k → Bool} (h : ∀ i, f i = g i) :
    xorFin f = xorFin g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [xorFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem xorFin_zero {k : Nat} : xorFin (fun _ : Fin k => false) = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [xorFin, ih]

theorem xorFin_xor {k : Nat} (f g : Fin k → Bool) :
    xorFin (fun i => xor (f i) (g i)) = xor (xorFin f) (xorFin g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [xorFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    cases xorFin (fun i : Fin k => f i.castSucc) <;>
    cases xorFin (fun i : Fin k => g i.castSucc) <;>
    cases f (Fin.last k) <;> cases g (Fin.last k) <;> rfl

/-- Extract a single coordinate `j₀` from `xorFin` by zeroing it out in the remainder. -/
theorem xorFin_split {k : Nat} (f : Fin k → Bool) (j0 : Fin k) :
    xorFin f = xor (f j0) (xorFin (fun j => if j = j0 then false else f j)) := by
  induction k with
  | zero => exact Fin.elim0 j0
  | succ k ih =>
    simp only [xorFin]
    by_cases hlast : j0 = Fin.last k
    · subst hlast
      have hcast : (fun i : Fin k => if i.castSucc = Fin.last k then false else f i.castSucc) =
                   (fun i : Fin k => f i.castSucc) := by
        funext i
        have hne : i.castSucc ≠ Fin.last k := by
          intro h
          have hv := congrArg Fin.val h
          simp [Fin.castSucc, Fin.last] at hv
          omega
        simp [hne]
      rw [hcast]
      simp only [↓reduceIte]
      cases xorFin (fun i : Fin k => f i.castSucc) <;> cases f (Fin.last k) <;> rfl
    · have hlt : j0.val < k := by
        have := j0.isLt
        have hne : j0.val ≠ k := fun hv => hlast (Fin.ext hv)
        omega
      let j0' : Fin k := ⟨j0.val, hlt⟩
      have hj0_eq : j0'.castSucc = j0 := Fin.ext rfl
      have hlast_ne : Fin.last k ≠ j0 := fun h => hlast h.symm
      simp only [hlast_ne, ↓reduceIte]
      have hih := ih (fun i : Fin k => f i.castSucc) j0'
      rw [hih, hj0_eq]
      have hcast : (fun i : Fin k => if i = j0' then false else f i.castSucc) =
                   (fun i : Fin k => if i.castSucc = j0 then false else f i.castSucc) := by
        funext i
        by_cases hi : i = j0'
        · subst hi; simp [hj0_eq]
        · have hne : i.castSucc ≠ j0 := by
            intro h; apply hi; apply Fin.ext
            have hv := congrArg Fin.val h
            exact hv
          simp [hi, hne]
      rw [hcast]
      cases f j0 <;>
      cases xorFin (fun i : Fin k => if i.castSucc = j0 then false else f i.castSucc) <;>
      cases f (Fin.last k) <;> rfl

/--
  Single output bit `i` of Toeplitz matrix hashing over GF(2):
    `(T(s) · x)[i] = ⊕_{j=0}^{n'} (s[i + (n' - j)] ∧ x[j])`
  where input length is `n = n' + 1`, output length is `m`, and seed length is `n' + m = n + m - 1`.
-/
def toeplitzBit {n' m : Nat} (s : Fin (n' + m) → Bool) (x : Fin (n' + 1) → Bool) (i : Fin m) : Bool :=
  xorFin (fun j : Fin (n' + 1) => s ⟨i.val + (n' - j.val), by omega⟩ && x j)

/-- Full `m`-bit Toeplitz hash `T(s) · x`. -/
def toeplitzHash {n' m : Nat} (s : Fin (n' + m) → Bool) (x : Fin (n' + 1) → Bool) : Fin m → Bool :=
  fun i => toeplitzBit s x i

/-- **GF(2) Linearity of Toeplitz Hashing**: `T(s)(x ⊕ y) = T(s)(x) ⊕ T(s)(y)`. -/
theorem toeplitzHash_xor {n' m : Nat} (s : Fin (n' + m) → Bool) (x y : Fin (n' + 1) → Bool) :
    toeplitzHash s (xorVec x y) = xorVec (toeplitzHash s x) (toeplitzHash s y) := by
  funext i
  simp only [toeplitzHash, toeplitzBit, xorVec]
  have hand : (fun j : Fin (n' + 1) => s ⟨i.val + (n' - j.val), by omega⟩ && xor (x j) (y j)) =
              (fun j : Fin (n' + 1) => xor (s ⟨i.val + (n' - j.val), by omega⟩ && x j)
                                           (s ⟨i.val + (n' - j.val), by omega⟩ && y j)) := by
    funext j
    cases s ⟨i.val + (n' - j.val), by omega⟩ <;> cases x j <;> cases y j <;> rfl
  rw [hand, xorFin_xor]

/-- Collision characterization: `T(s) x = T(s) y ↔ T(s) (x ⊕ y) = 0`. -/
theorem toeplitzHash_eq_iff_xor_zero {n' m : Nat} (s : Fin (n' + m) → Bool) (x y : Fin (n' + 1) → Bool) :
    toeplitzHash s x = toeplitzHash s y ↔ toeplitzHash s (xorVec x y) = zeroVec m := by
  rw [toeplitzHash_xor, xorVec_eq_zero_iff]

/-! ### Finding the Least Nonzero Coordinate of `d = x ⊕ y ≠ 0` -/

/-- Find the smallest index `j` where `d j = true`, if any exists. -/
private def findLeastTrueAux : ∀ (k : Nat), (Fin k → Bool) → Option (Fin k)
  | 0, _ => none
  | k + 1, d =>
    if d ⟨0, by omega⟩ then
      some ⟨0, by omega⟩
    else
      match findLeastTrueAux k (fun i => d ⟨i.val + 1, by omega⟩) with
      | none => none
      | some j => some ⟨j.val + 1, by omega⟩

private theorem findLeastTrueAux_spec {k : Nat} (d : Fin k → Bool) :
    match findLeastTrueAux k d with
    | none => ∀ j : Fin k, d j = false
    | some j0 => d j0 = true ∧ ∀ j : Fin k, j.val < j0.val → d j = false := by
  induction k with
  | zero =>
    simp only [findLeastTrueAux]
    intro j; exact Fin.elim0 j
  | succ k ih =>
    simp only [findLeastTrueAux]
    cases h0 : d ⟨0, by omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hih := ih (fun i : Fin k => d ⟨i.val + 1, by omega⟩)
      cases hrec : findLeastTrueAux k (fun i : Fin k => d ⟨i.val + 1, by omega⟩) with
      | none =>
        rw [hrec] at hih
        intro j
        cases hj : j.val with
        | zero =>
          have : j = ⟨0, by omega⟩ := Fin.ext hj
          rw [this]; exact h0
        | succ r =>
          have hlt : r < k := by have := j.isLt; omega
          have : j = ⟨r + 1, by omega⟩ := Fin.ext hj
          rw [this]; exact hih ⟨r, hlt⟩
      | some j0 =>
        rw [hrec] at hih
        refine ⟨hih.1, ?_⟩
        intro j hjlt
        simp only at hjlt
        cases hj : j.val with
        | zero =>
          have : j = ⟨0, by omega⟩ := Fin.ext hj
          rw [this]; exact h0
        | succ r =>
          have hlt : r < k := by have := j.isLt; omega
          have hrl : r < j0.val := by omega
          have : j = ⟨r + 1, by omega⟩ := Fin.ext hj
          rw [this]
          exact hih.2 ⟨r, hlt⟩ hrl
    · simp only [↓reduceIte]
      refine ⟨h0, ?_⟩
      intro j hjlt
      omega

/-- Every nonzero vector `d ≠ 0` has a strictly least coordinate `j0` with `d j0 = true`. -/
theorem exists_least_true {k : Nat} {d : Fin k → Bool} (hd : d ≠ zeroVec k) :
    ∃ j0 : Fin k, d j0 = true ∧ ∀ j : Fin k, j.val < j0.val → d j = false := by
  have hspec := findLeastTrueAux_spec d
  cases h : findLeastTrueAux k d with
  | none =>
    rw [h] at hspec
    exfalso
    apply hd
    funext j
    exact hspec j
  | some j0 =>
    rw [h] at hspec
    exact ⟨j0, hspec⟩

/-! ### Constructive Lower-Triangular Bijection for Toeplitz Seeds -/

/--
  Given `d : Fin (n' + 1) → Bool` with least nonzero coordinate `j0`,
  every Toeplitz seed `s : Fin (n' + m) → Bool` decomposes uniquely into:
    - `low  : Fin (n' - j0.val) → Bool` (free seed bits `< k0`),
    - `high : Fin j0.val → Bool` (free seed bits `≥ k0 + m`),
    - `out  : Fin m → Bool` (the exact Toeplitz output `T(s) · d`).
-/
def encodeSeed {n' m : Nat} (d : Fin (n' + 1) → Bool) (j0 : Fin (n' + 1))
    (s : Fin (n' + m) → Bool) :
    (Fin (n' - j0.val) → Bool) × (Fin j0.val → Bool) × (Fin m → Bool) :=
  (fun a => s ⟨a.val, by omega⟩,
   fun b => s ⟨(n' - j0.val) + m + b.val, by omega⟩,
   toeplitzHash s d)

/--
  Constructive inverse `decodeSeedAt`: recovers the unique Toeplitz seed `s` from
  `(low, high, target)` by lower-triangular back-substitution on the pivot interval
  `[k0, k0 + m)` using well-founded recursion on `idx`.
-/
def decodeSeedAt {n' m : Nat} (d : Fin (n' + 1) → Bool) (j0 : Fin (n' + 1))
    (low : Fin (n' - j0.val) → Bool)
    (high : Fin j0.val → Bool)
    (target : Fin m → Bool)
    (idx : Nat) (hlt : idx < n' + m) : Bool :=
  let k0 := n' - j0.val
  if h1 : idx < k0 then
    low ⟨idx, h1⟩
  else if h2 : idx < k0 + m then
    let i := idx - k0
    let rest := xorFin (fun j : Fin (n' + 1) =>
      if hgt : j0.val < j.val then
        decodeSeedAt d j0 low high target (i + (n' - j.val)) (by omega) && d j
      else
        false)
    xor (target ⟨i, by omega⟩) rest
  else
    high ⟨idx - (k0 + m), by omega⟩
termination_by idx

def decodeSeed {n' m : Nat} (d : Fin (n' + 1) → Bool) (j0 : Fin (n' + 1))
    (low : Fin (n' - j0.val) → Bool)
    (high : Fin j0.val → Bool)
    (target : Fin m → Bool) : Fin (n' + m) → Bool :=
  fun idx => decodeSeedAt d j0 low high target idx.val idx.isLt

/-- Helper: decomposing `toeplitzBit s d i` at the least nonzero coordinate `j0`. -/
private theorem toeplitzBit_split_least {n' m : Nat}
    (s : Fin (n' + m) → Bool) (d : Fin (n' + 1) → Bool) (j0 : Fin (n' + 1))
    (hdj0 : d j0 = true) (hmin : ∀ j : Fin (n' + 1), j.val < j0.val → d j = false)
    (i : Fin m) :
    toeplitzBit s d i =
      xor (s ⟨i.val + (n' - j0.val), by omega⟩)
          (xorFin (fun j : Fin (n' + 1) =>
            if j0.val < j.val then s ⟨i.val + (n' - j.val), by omega⟩ && d j else false)) := by
  unfold toeplitzBit
  rw [xorFin_split _ j0]
  simp only [hdj0, Bool.and_true]
  congr 1
  apply xorFin_congr
  intro j
  by_cases hgt : j0.val < j.val
  · have hne : j ≠ j0 := fun h => by rw [h] at hgt; omega
    simp [hne, hgt]
  · by_cases heq : j = j0
    · simp [heq]
    · have hlt : j.val < j0.val := by
        have hne : j.val ≠ j0.val := fun hv => heq (Fin.ext hv)
        omega
      simp [heq, hgt, hmin j hlt]

private theorem decode_encode_seed_at {n' m : Nat} (d : Fin (n' + 1) → Bool) (j0 : Fin (n' + 1))
    (hdj0 : d j0 = true) (hmin : ∀ j : Fin (n' + 1), j.val < j0.val → d j = false)
    (s : Fin (n' + m) → Bool) (idx : Nat) (hlt : idx < n' + m) :
    decodeSeedAt d j0 (fun a => s ⟨a.val, by omega⟩)
      (fun b => s ⟨(n' - j0.val) + m + b.val, by omega⟩) (toeplitzHash s d) idx hlt =
    s ⟨idx, hlt⟩ := by
  unfold decodeSeedAt
  dsimp only
  split
  · rfl
  · rename_i h1
    split
    · rename_i h2
      let k0 := n' - j0.val
      let i : Fin m := ⟨idx - k0, by omega⟩
      have htb := toeplitzBit_split_least s d j0 hdj0 hmin i
      have hrest :
          xorFin (fun j : Fin (n' + 1) =>
            if hgt : j0.val < j.val then
              decodeSeedAt d j0 (fun a => s ⟨a.val, by omega⟩)
                (fun b => s ⟨n' - j0.val + m + b.val, by omega⟩) (toeplitzHash s d)
                (idx - (n' - j0.val) + (n' - j.val)) (by omega) && d j
            else false) =
          xorFin (fun j : Fin (n' + 1) =>
            if j0.val < j.val then s ⟨i.val + (n' - j.val), by omega⟩ && d j else false) := by
        apply xorFin_congr
        intro j
        by_cases hgt : j0.val < j.val
        · simp only [hgt, ↓reduceDIte, ↓reduceIte]
          have hrec := decode_encode_seed_at d j0 hdj0 hmin s
            (idx - (n' - j0.val) + (n' - j.val)) (by omega)
          rw [hrec]
        · simp [hgt]
      rw [hrest]
      change xor (toeplitzBit s d i) _ = s ⟨idx, hlt⟩
      rw [htb]
      have hidx_eq : (⟨i.val + (n' - j0.val), by omega⟩ : Fin (n' + m)) = ⟨idx, hlt⟩ := by
        apply Fin.ext; simp [i, k0]; omega
      rw [hidx_eq]
      cases s ⟨idx, hlt⟩ <;>
      cases xorFin (fun j : Fin (n' + 1) =>
        if j0.val < j.val then s ⟨i.val + (n' - j.val), by omega⟩ && d j else false) <;> rfl
    · rename_i h2
      have hidx_eq : (⟨n' - j0.val + m + (idx - (n' - j0.val + m)), by omega⟩ : Fin (n' + m)) =
                     ⟨idx, hlt⟩ := by
        apply Fin.ext; simp only; omega
      rw [hidx_eq]
termination_by idx

/-- Left inverse: `decodeSeed (encodeSeed s) = s`. -/
theorem decode_encode_seed {n' m : Nat} (d : Fin (n' + 1) → Bool) (j0 : Fin (n' + 1))
    (hdj0 : d j0 = true) (hmin : ∀ j : Fin (n' + 1), j.val < j0.val → d j = false)
    (s : Fin (n' + m) → Bool) :
    let (low, high, out) := encodeSeed d j0 s
    decodeSeed d j0 low high out = s := by
  funext ⟨idx, hlt⟩
  exact decode_encode_seed_at d j0 hdj0 hmin s idx hlt

private theorem decodeSeedAt_congr {n' m : Nat} (d : Fin (n' + 1) → Bool) (j0 : Fin (n' + 1))
    (low : Fin (n' - j0.val) → Bool) (high : Fin j0.val → Bool) (target : Fin m → Bool)
    {a b : Nat} (ha : a < n' + m) (hb : b < n' + m) (hab : a = b) :
    decodeSeedAt d j0 low high target a ha = decodeSeedAt d j0 low high target b hb := by
  subst hab; rfl

private theorem decodeSeedAt_pivot {n' m : Nat} (d : Fin (n' + 1) → Bool) (j0 : Fin (n' + 1))
    (low : Fin (n' - j0.val) → Bool)
    (high : Fin j0.val → Bool)
    (target : Fin m → Bool)
    (i : Fin m) :
    decodeSeedAt d j0 low high target (i.val + (n' - j0.val)) (by omega) =
      xor (target i)
          (xorFin (fun j : Fin (n' + 1) =>
            if j0.val < j.val then
              decodeSeedAt d j0 low high target (i.val + (n' - j.val)) (by omega) && d j
            else false)) := by
  rw [decodeSeedAt]
  have h1 : ¬ (i.val + (n' - j0.val) < n' - j0.val) := by omega
  have h2 : i.val + (n' - j0.val) < n' - j0.val + m := by omega
  simp only [h1, h2, ↓reduceDIte]
  have hi_eq : (⟨i.val + (n' - j0.val) - (n' - j0.val), by omega⟩ : Fin m) = i := by
    apply Fin.ext; simp only; omega
  rw [hi_eq]
  congr 1
  apply xorFin_congr
  intro j
  by_cases hgt : j0.val < j.val
  · simp only [hgt, ↓reduceDIte, ↓reduceIte]
    rw [decodeSeedAt_congr d j0 low high target
      (a := i.val + (n' - j0.val) - (n' - j0.val) + (n' - j.val))
      (b := i.val + (n' - j.val)) (by omega) (by omega) (by omega)]
  · simp [hgt]

/-- Right inverse: `encodeSeed (decodeSeed low high target) = (low, high, target)`. -/
theorem encode_decode_seed {n' m : Nat} (d : Fin (n' + 1) → Bool) (j0 : Fin (n' + 1))
    (hdj0 : d j0 = true) (hmin : ∀ j : Fin (n' + 1), j.val < j0.val → d j = false)
    (low : Fin (n' - j0.val) → Bool)
    (high : Fin j0.val → Bool)
    (target : Fin m → Bool) :
    encodeSeed d j0 (decodeSeed d j0 low high target) = (low, high, target) := by
  unfold encodeSeed
  apply Prod.ext
  · funext a
    simp only [decodeSeed]
    rw [decodeSeedAt]
    simp [a.isLt]
  · apply Prod.ext
    · funext b
      simp only [decodeSeed]
      rw [decodeSeedAt]
      have h1 : ¬ (n' - j0.val + m + b.val < n' - j0.val) := by omega
      have h2 : ¬ (n' - j0.val + m + b.val < n' - j0.val + m) := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hb : (⟨n' - j0.val + m + b.val - (n' - j0.val + m), by omega⟩ : Fin j0.val) = b := by
        apply Fin.ext; simp only; omega
      rw [hb]
    · funext i
      change toeplitzBit (decodeSeed d j0 low high target) d i = target i
      rw [toeplitzBit_split_least _ d j0 hdj0 hmin i]
      simp only [decodeSeed]
      rw [decodeSeedAt_pivot d j0 low high target i]
      cases target i <;>
      cases xorFin (fun j : Fin (n' + 1) =>
        if j0.val < j.val then
          decodeSeedAt d j0 low high target (i.val + (n' - j.val)) (by omega) && d j
        else false) <;> rfl

/-! ### Exact Cardinality & 2-Universality Probability Proof -/

/-- Prepend a bit `b` to a bitvector `v : Fin k → Bool`. -/
def consBit {k : Nat} (b : Bool) (v : Fin k → Bool) : Fin (k + 1) → Bool :=
  fun i => if h : i.val = 0 then b else v ⟨i.val - 1, by omega⟩

private theorem consBit_zero {k : Nat} (b : Bool) (v : Fin k → Bool) :
    consBit b v ⟨0, by omega⟩ = b := by
  simp [consBit]

private theorem consBit_succ {k : Nat} (b : Bool) (v : Fin k → Bool) (i : Fin k) :
    consBit b v ⟨i.val + 1, by omega⟩ = v i := by
  simp [consBit]

/-- Exhaustive duplicate-free list of all `2^k` bitvectors `Fin k → Bool`. -/
def allVecs : (k : Nat) → List (Fin k → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | k + 1 =>
    let rest := allVecs k
    (rest.map (consBit false)) ++ (rest.map (consBit true))

theorem allVecs_length (k : Nat) : (allVecs k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [allVecs, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem mem_allVecs {k : Nat} (v : Fin k → Bool) : v ∈ allVecs k := by
  induction k with
  | zero =>
    simp only [allVecs, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ k ih =>
    simp only [allVecs, List.mem_append, List.mem_map]
    let tail : Fin k → Bool := fun i => v ⟨i.val + 1, by omega⟩
    have htail := ih tail
    have hrecon : v = consBit (v ⟨0, by omega⟩) tail := by
      funext i
      unfold consBit tail
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceDIte]
        have hi : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [hi]
      · simp only [h0, ↓reduceDIte]
        have hi : (⟨i.val - 1 + 1, by omega⟩ : Fin (k + 1)) = i := by
          apply Fin.ext; simp only; omega
        rw [hi]
    cases hv0 : v ⟨0, by omega⟩
    · left
      refine ⟨tail, htail, ?_⟩
      rw [← hv0]; exact hrecon.symm
    · right
      refine ⟨tail, htail, ?_⟩
      rw [← hv0]; exact hrecon.symm

/-- Pairwise distinctness (`List.Nodup`) of `allVecs k`. -/
theorem allVecs_nodup (k : Nat) : (allVecs k).Nodup := by
  induction k with
  | zero => simp [allVecs]
  | succ k ih =>
    simp only [allVecs]
    have hinj : ∀ b : Bool, ∀ u v : Fin k → Bool, consBit b u = consBit b v → u = v := by
      intro b u v huv
      funext i
      have := congrFun huv ⟨i.val + 1, by omega⟩
      simpa [consBit_succ] using this
    rw [List.nodup_append]
    refine ⟨List.Pairwise.map (consBit false) (fun u v hne h => hne (hinj false u v h)) ih,
            List.Pairwise.map (consBit true)  (fun u v hne h => hne (hinj true  u v h)) ih, ?_⟩
    intro a ha b hb hab
    rw [List.mem_map] at ha hb
    rcases ha with ⟨u, _, rfl⟩
    rcases hb with ⟨v, _, rfl⟩
    have h0 := congrFun hab ⟨0, by omega⟩
    simp [consBit] at h0

/-- Helper: `Nodup` for Cartesian product built via `flatMap`. -/
private theorem nodup_product {α β : Type} (la : List α) (lb : List β)
    (ha : la.Nodup) (hb : lb.Nodup) :
    (la.flatMap (fun a => lb.map (fun b => (a, b)))).Nodup := by
  induction la with
  | nil => simp
  | cons a rest ih =>
    have hnd := List.nodup_cons.mp ha
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨List.Pairwise.map (fun b => (a, b)) (fun x y hne h => hne (Prod.mk.inj h).2) hb, ih hnd.2, ?_⟩
    intro p hp1 q hp2 hpq
    rw [List.mem_map] at hp1
    rw [List.mem_flatMap] at hp2
    rcases hp1 with ⟨b1, _, rfl⟩
    rcases hp2 with ⟨a2, ha2, hq⟩
    rw [List.mem_map] at hq
    rcases hq with ⟨b2, _, rfl⟩
    have haeq : a = a2 := (Prod.mk.inj hpq).1
    exact hnd.1 (haeq ▸ ha2)

/--
  Bijection cardinality lemma on `Nodup` lists:
  If `l₁` is duplicate-free and `f` injects `l₁` into `l₂`, then `l₁.length ≤ l₂.length`.
-/
theorem length_le_of_inj_mem {α β : Type} [DecidableEq β]
    (l₁ : List α) (l₂ : List β) (f : α → β)
    (hnodup : l₁.Nodup)
    (hinj : ∀ a₁ ∈ l₁, ∀ a₂ ∈ l₁, f a₁ = f a₂ → a₁ = a₂)
    (hmem : ∀ a ∈ l₁, f a ∈ l₂) :
    l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a rest ih =>
    have hnd_cons := List.nodup_cons.mp hnodup
    have ha_in : f a ∈ l₂ := hmem a (List.mem_cons_self ..)
    have hlen_erase : (l₂.erase (f a)).length = l₂.length - 1 :=
      List.length_erase_of_mem ha_in
    have hpos : 0 < l₂.length := List.length_pos_of_mem ha_in
    have hrest_le : rest.length ≤ (l₂.erase (f a)).length := by
      apply ih (l₂.erase (f a)) hnd_cons.2
      · intro x hx y hy hxy
        exact hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy
      · intro x hx
        have hfx_in : f x ∈ l₂ := hmem x (List.mem_cons_of_mem a hx)
        have hfx_ne : f x ≠ f a := by
          intro heq
          have hx_eq_a := hinj x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) heq
          exact hnd_cons.1 (hx_eq_a ▸ hx)
        exact (List.mem_erase_of_ne hfx_ne).mpr hfx_in
    simp only [List.length_cons]
    omega

/-- Decidable equality on finite functions `Fin k → Bool`. -/
instance instDecEqFinBool (k : Nat) : DecidableEq (Fin k → Bool) := fun u v =>
  if h : ∀ i : Fin k, u i = v i then
    isTrue (funext h)
  else
    isFalse (fun heq => h (fun i => congrFun heq i))

/-- Exact count of Toeplitz seeds mapping `d` to arbitrary `target : Fin m → Bool`. -/
def targetSeedCount {n' m : Nat} (d : Fin (n' + 1) → Bool) (target : Fin m → Bool) : Nat :=
  ((allVecs (n' + m)).filter (fun s => decide (toeplitzHash s d = target))).length

/--
  **Exact Toeplitz Uniform Target Count Theorem (XOR-Universal / Strongly 2-Universal)**:
  For ANY nonzero vector `d ≠ 0` of length `n' + 1` and ANY target output `target : Fin m → Bool`,
  the exact number of Toeplitz seeds `s ∈ {0,1}^{n' + m}` such that
  `toeplitzHash s d = target` is **`2 ^ n'`**.
  This simultaneously powers 2-universal Privacy Amplification (`target = 0`) AND
  information-theoretic Carter–Wegman One-Time MAC unforgeability (`target = tag ⊕ tag'`).
-/
theorem toeplitz_target_count {n' m : Nat} (d : Fin (n' + 1) → Bool) (hd_ne : d ≠ zeroVec (n' + 1))
    (target : Fin m → Bool) :
    targetSeedCount d target = 2 ^ n' := by
  rcases exists_least_true hd_ne with ⟨j0, hdj0, hmin⟩
  let L1 := (allVecs (n' + m)).filter (fun s => decide (toeplitzHash s d = target))
  let L2 := (allVecs (n' - j0.val)).flatMap (fun low =>
              (allVecs j0.val).map (fun high => (low, high)))
  have hL2_len : L2.length = 2 ^ n' := by
    have hmap : ∀ low : Fin (n' - j0.val) → Bool,
        ((allVecs j0.val).map (fun high => (low, high))).length = 2 ^ j0.val := by
      intro low; rw [List.length_map, allVecs_length]
    have hflat : L2.length = (allVecs (n' - j0.val)).length * 2 ^ j0.val := by
      dsimp only [L2]
      rw [List.length_flatMap]
      have : ∀ l : List (Fin (n' - j0.val) → Bool),
          (l.map (fun low => ((allVecs j0.val).map (fun high => (low, high))).length)).sum =
          l.length * 2 ^ j0.val := by
        intro l
        induction l with
        | nil => simp
        | cons _ t ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          rw [hmap, ih, Nat.succ_mul, Nat.add_comm]
      exact this (allVecs (n' - j0.val))
    rw [hflat, allVecs_length, ← Nat.pow_add]
    have hsum : n' - j0.val + j0.val = n' := by have := j0.isLt; omega
    rw [hsum]
  have hL1_nodup : L1.Nodup := (allVecs_nodup (n' + m)).filter _
  have hL2_nodup : L2.Nodup :=
    nodup_product (allVecs (n' - j0.val)) (allVecs j0.val)
      (allVecs_nodup (n' - j0.val)) (allVecs_nodup j0.val)
  let fwd : (Fin (n' + m) → Bool) → (Fin (n' - j0.val) → Bool) × (Fin j0.val → Bool) :=
    fun s => ((encodeSeed d j0 s).1, (encodeSeed d j0 s).2.1)
  let bwd : (Fin (n' - j0.val) → Bool) × (Fin j0.val → Bool) → (Fin (n' + m) → Bool) :=
    fun p => decodeSeed d j0 p.1 p.2 target
  have hle1 : L1.length ≤ L2.length := by
    apply length_le_of_inj_mem L1 L2 fwd hL1_nodup
    · intro s₁ hs₁ s₂ hs₂ hEq
      have hz1 : toeplitzHash s₁ d = target := by
        simp only [L1, List.mem_filter, decide_eq_true_eq] at hs₁
        exact hs₁.2
      have hz2 : toeplitzHash s₂ d = target := by
        simp only [L1, List.mem_filter, decide_eq_true_eq] at hs₂
        exact hs₂.2
      have henc : encodeSeed d j0 s₁ = encodeSeed d j0 s₂ := by
        have h1 := (Prod.mk.inj hEq).1
        have h2 := (Prod.mk.inj hEq).2
        apply Prod.ext h1
        apply Prod.ext h2
        change toeplitzHash s₁ d = toeplitzHash s₂ d
        rw [hz1, hz2]
      have hd1 := decode_encode_seed d j0 hdj0 hmin s₁
      have hd2 := decode_encode_seed d j0 hdj0 hmin s₂
      dsimp only at hd1 hd2
      rw [← hd1, ← hd2, henc]
    · intro s _
      dsimp only [L2, fwd]
      rw [List.mem_flatMap]
      refine ⟨(encodeSeed d j0 s).1, mem_allVecs _, ?_⟩
      rw [List.mem_map]
      exact ⟨(encodeSeed d j0 s).2.1, mem_allVecs _, rfl⟩
  have hle2 : L2.length ≤ L1.length := by
    apply length_le_of_inj_mem L2 L1 bwd hL2_nodup
    · intro p₁ _ p₂ _ hEq
      have h1 := encode_decode_seed d j0 hdj0 hmin p₁.1 p₁.2 target
      have h2 := encode_decode_seed d j0 hdj0 hmin p₂.1 p₂.2 target
      dsimp only [bwd] at hEq
      rw [hEq] at h1
      have hpair := h1.symm.trans h2
      have hp1 := (Prod.mk.inj hpair).1
      have hp2 := (Prod.mk.inj (Prod.mk.inj hpair).2).1
      exact Prod.ext hp1 hp2
    · intro p _
      dsimp only [L1, bwd]
      rw [List.mem_filter]
      refine ⟨mem_allVecs _, ?_⟩
      rw [decide_eq_true_eq]
      have henc := encode_decode_seed d j0 hdj0 hmin p.1 p.2 target
      exact (Prod.mk.inj (Prod.mk.inj henc).2).2
  change L1.length = 2 ^ n'
  omega

/-- Exact count of Toeplitz seeds colliding on `(x, y)` for output length `m`. -/
def collisionSeedCount {n' : Nat} (m : Nat) (x y : Fin (n' + 1) → Bool) : Nat :=
  ((allVecs (n' + m)).filter (fun s => decide (toeplitzHash s x = toeplitzHash s y))).length

/--
  **Exact Toeplitz Collision Count Theorem**:
  For ANY two distinct keys `x ≠ y` of length `n' + 1` and ANY output length `m`,
  the exact number of colliding seeds `s ∈ {0,1}^{n' + m}` such that
  `toeplitzHash s x = toeplitzHash s y` is **`2 ^ n'`**.
-/
theorem toeplitz_collision_count {n' : Nat} (m : Nat) (x y : Fin (n' + 1) → Bool) (hxy : x ≠ y) :
    collisionSeedCount m x y = 2 ^ n' := by
  have hd_ne : xorVec x y ≠ zeroVec (n' + 1) := by
    intro h0; exact hxy ((xorVec_eq_zero_iff x y).mp h0)
  have heq : collisionSeedCount m x y = targetSeedCount (xorVec x y) (zeroVec m) := by
    unfold collisionSeedCount targetSeedCount
    congr 1
    apply List.filter_congr
    intro s _
    exact decide_eq_decide.mpr (toeplitzHash_eq_iff_xor_zero s x y)
  rw [heq]
  exact toeplitz_target_count (xorVec x y) hd_ne (zeroVec m)

/--
  **TOEPLITZ 2-UNIVERSALITY THEOREM (Exact Rational Probability)**:
  For ANY distinct sifted keys `x ≠ y` of length `n = n' + 1` and ANY compressed
  secret key length `m`:
      `Pr_{s ← U}[ T(s) · x = T(s) · y ] = 1 / 2^m`.
  This is the exact 2-universal hash property required by the Leftover Hash Lemma
  for information-theoretically secure QKD Privacy Amplification.
-/
theorem toeplitz_two_universal {n' : Nat} (m : Nat) (x y : Fin (n' + 1) → Bool) (hxy : x ≠ y) :
    Q.ofNat (collisionSeedCount m x y) / Q.ofNat (2 ^ (n' + m)) =
      (1 : Q) / Q.ofNat (2 ^ m) := by
  rw [toeplitz_collision_count m x y hxy]
  have hpos2 : (0 : Int) < Int.ofNat (2 ^ m) := Int.natCast_pos.mpr (Nat.two_pow_pos m)
  have hpos12 : (0 : Int) < Int.ofNat (2 ^ (n' + m)) := Int.natCast_pos.mpr (Nat.two_pow_pos (n' + m))
  apply Quotient.sound
  show QRaw.equiv _ _
  unfold QRaw.equiv QRaw.mul QRaw.inv QRaw.ofInt
  simp only [hpos2, hpos12, ↓reduceDIte]
  have hpow : (2 ^ (n' + m) : Nat) = 2 ^ n' * 2 ^ m := Nat.pow_add 2 n' m
  have hpowI : Int.ofNat (2 ^ (n' + m)) = Int.ofNat (2 ^ n') * Int.ofNat (2 ^ m) := by
    rw [hpow]; rfl
  rw [hpowI]
  grind

end PrivacyAmplification
end VerifiedQKD
