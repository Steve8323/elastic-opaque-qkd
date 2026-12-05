/-
  VerifiedQKD.MersennePrimes
  FIRST-PRINCIPLES PRIMALITY PROOFS OF MERSENNE PRIMES `2^61 - 1` AND `2^127 - 1`
  (Pure Lean 4, Zero Mathlib, Zero `sorry`, Zero Custom Axioms).

  Closes the prime-modulus trust gap completely:
    Our multi-Gbps constant-time C engine operates over `M61 = 2^61 - 1` (19 digits)
    and `M127 = 2^127 - 1` (39 digits!). Previously `CompactOpaque.poly_mac_unforgeable`
    was only instantiated at `p = 65521`.

  Here we prove Lucas's Primality Theorem from scratch using elementary arithmetic
  (multiplicative order + Euclid's Lemma + finite pigeonhole — ZERO group theory,
  ZERO Mathlib) and machine-certify:
    1. `isPrime_of_lucas`            — General Lucas/Pratt primality certification theorem
    2. `isPrime_mersenne61`          — `IsPrime (2 ^ 61 - 1)`   (19-digit Mersenne prime)
    3. `isPrime_mersenne127`         — `IsPrime (2 ^ 127 - 1)`  (39-digit Mersenne prime!)
    4. `poly_mac_m61_unforgeable`    — Unconditional `≤ k / (2^61 - 1)` bound
    5. `poly_mac_m127_unforgeable`   — Unconditional `≤ k / (2^127 - 1)` bound
       (4 KB + AAD frame = 4099 B: `≤ 276 / (2^127 - 1) < 2^(-118)` IT forgery security!)
    6. `multiframe_m127_unforgeable` — Unconditional `≤ N·k / (2^127 - 1)` multi-frame bound
-/
import VerifiedQKD.CompactOpaque
import VerifiedQKD.ComposableSecurity

namespace VerifiedQKD
namespace MersennePrimes

open VerifiedQKD.CompactOpaque
open VerifiedQKD.ComposableSecurity

/-! ### Part 1: Kernel-Reducible Binary Modular Exponentiation (`O(log e)`) -/

/-- Structural-recursion binary modular exponentiation (reduces directly in Lean's kernel!). -/
def modPowFuel : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc, _ => acc
  | fuel + 1, base, exp, acc, n =>
    if exp = 0 then acc
    else
      let acc' := if exp % 2 = 1 then (acc * base) % n else acc
      modPowFuel fuel ((base * base) % n) (exp / 2) acc' n

/-- Fast kernel-reducible modular exponentiation `a ^ e % n` for all `e < 2 ^ 130`. -/
def modPow (a e n : Nat) : Nat :=
  if n = 0 then 0
  else modPowFuel 130 (a % n) e (1 % n) n

private theorem pow_mod_base (a e n : Nat) : (a % n) ^ e % n = a ^ e % n := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]

private theorem pow_two_mul_eq (b k : Nat) : b ^ (2 * k) = (b * b) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [h1, Nat.pow_succ, Nat.pow_succ, ih, Nat.pow_succ, Nat.mul_assoc]

private theorem modPowFuel_eq (fuel : Nat) :
    ∀ (base exp acc n : Nat), 0 < n → acc < n → exp < 2 ^ fuel →
      modPowFuel fuel base exp acc n = (acc * base ^ exp) % n := by
  induction fuel with
  | zero =>
    intro base exp acc n _ hacc hexp
    have h0 : exp = 0 := by simp at hexp; omega
    subst h0
    simp only [modPowFuel, Nat.pow_zero, Nat.mul_one]
    exact (Nat.mod_eq_of_lt hacc).symm
  | succ f ih =>
    intro base exp acc n hn hacc hexp
    unfold modPowFuel
    by_cases h0 : exp = 0
    · simp only [h0, ↓reduceIte, Nat.pow_zero, Nat.mul_one]
      exact (Nat.mod_eq_of_lt hacc).symm
    · simp only [h0, ↓reduceIte]
      have hdiv_lt : exp / 2 < 2 ^ f := by
        have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      by_cases hodd : exp % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hacc' : (acc * base) % n < n := Nat.mod_lt _ hn
        rw [ih ((base * base) % n) (exp / 2) ((acc * base) % n) n hn hacc' hdiv_lt]
        have hexp_eq : exp = 2 * (exp / 2) + 1 := by omega
        calc (((acc * base) % n) * ((base * base) % n) ^ (exp / 2)) % n
            = (((acc * base) % n) * (((base * base) % n) ^ (exp / 2) % n)) % n := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (((acc * base) % n) * ((base * base) ^ (exp / 2) % n)) % n := by
                rw [pow_mod_base]
          _ = ((acc * base) * (base * base) ^ (exp / 2)) % n := by
                rw [← Nat.mul_mod]
          _ = (acc * ((base * base) ^ (exp / 2) * base)) % n := by
                have hcomm : (acc * base) * (base * base) ^ (exp / 2) =
                             acc * ((base * base) ^ (exp / 2) * base) := by
                  rw [Nat.mul_assoc, Nat.mul_comm base]
                rw [hcomm]
          _ = (acc * (base ^ (2 * (exp / 2)) * base)) % n := by
                rw [← pow_two_mul_eq]
          _ = (acc * base ^ exp) % n := by
                rw [← Nat.pow_succ, show (2 * (exp / 2)).succ = exp by omega]
      · simp only [hodd, ↓reduceIte]
        rw [ih ((base * base) % n) (exp / 2) acc n hn hacc hdiv_lt]
        have hexp_eq : exp = 2 * (exp / 2) := by omega
        calc (acc * ((base * base) % n) ^ (exp / 2)) % n
            = (acc % n * (((base * base) % n) ^ (exp / 2) % n)) % n := by
                rw [Nat.mul_mod]
          _ = (acc % n * ((base * base) ^ (exp / 2) % n)) % n := by
                rw [pow_mod_base]
          _ = (acc * (base * base) ^ (exp / 2)) % n := by
                rw [← Nat.mul_mod]
          _ = (acc * base ^ exp) % n := by
                rw [← pow_two_mul_eq, ← hexp_eq]

theorem modPow_eq (a e n : Nat) (hn : 0 < n) (he : e < 2 ^ 130) :
    modPow a e n = a ^ e % n := by
  unfold modPow
  have hne : n ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  rw [modPowFuel_eq 130 (a % n) e (1 % n) n hn (Nat.mod_lt 1 hn) he]
  rw [Nat.mul_mod, Nat.mod_mod, pow_mod_base, ← Nat.mul_mod, Nat.one_mul]

/-! ### Part 2: Elementary Coprimality, Order, and Finite Pigeonhole -/

private theorem dvd_of_dvd_mul_coprime {a b n : Nat}
    (hg : Nat.gcd a n = 1) (hd : n ∣ a * b) : n ∣ b := by
  rcases nat_bezout a n with ⟨x, y, hxy⟩
  rw [hg] at hxy
  rcases hd with ⟨k, hk⟩
  have h1 : (1 : Int) = x * (a : Int) + y * (n : Int) := by exact hxy
  have hmul : (b : Int) = (n : Int) * (x * (k : Int) + y * (b : Int)) := by
    have hkI : (a : Int) * (b : Int) = (n : Int) * (k : Int) := by exact_mod_cast hk
    calc (b : Int) = (1 : Int) * (b : Int) := by omega
      _ = (x * (a : Int) + y * (n : Int)) * (b : Int) := by rw [← h1]
      _ = x * ((a : Int) * (b : Int)) + y * (n : Int) * (b : Int) := by grind
      _ = x * ((n : Int) * (k : Int)) + y * (n : Int) * (b : Int) := by rw [hkI]
      _ = (n : Int) * (x * (k : Int) + y * (b : Int)) := by grind
  exact Int.ofNat_dvd.mp ⟨x * (k : Int) + y * (b : Int), hmul⟩

private theorem gcd_eq_one_of_pow_mod_eq_one {a e n : Nat}
    (he : 1 ≤ e) (hpow : a ^ e % n = 1) : Nat.gcd a n = 1 := by
  let g := Nat.gcd a n
  have hga : g ∣ a := Nat.gcd_dvd_left a n
  have hgn : g ∣ n := Nat.gcd_dvd_right a n
  have hga_pow : g ∣ a ^ e := by
    cases e with
    | zero => omega
    | succ k =>
      rw [Nat.pow_succ]
      exact Nat.dvd_mul_left_of_dvd hga _
  have hdiv : a ^ e = n * (a ^ e / n) + 1 := by
    have := (Nat.div_add_mod (a ^ e) n).symm
    omega
  have hg_prod : g ∣ n * (a ^ e / n) := Nat.dvd_mul_right_of_dvd hgn _
  have hg1 : g ∣ 1 := by
    rcases hga_pow with ⟨c1, hc1⟩
    rcases hg_prod with ⟨c2, hc2⟩
    refine ⟨c1 - c2, ?_⟩
    have hmul : g * (c1 - c2) = g * c1 - g * c2 := Nat.mul_sub_left_distrib g c1 c2
    omega
  exact Nat.eq_one_of_dvd_one hg1

private theorem gcd_mul_eq_one {a b n : Nat}
    (ha : Nat.gcd a n = 1) (hb : Nat.gcd b n = 1) : Nat.gcd (a * b) n = 1 := by
  rcases nat_bezout a n with ⟨x1, y1, h1⟩
  rcases nat_bezout b n with ⟨x2, y2, h2⟩
  rw [ha] at h1
  rw [hb] at h2
  have h1' : (1 : Int) = x1 * (a : Int) + y1 * (n : Int) := h1
  have h2' : (1 : Int) = x2 * (b : Int) + y2 * (n : Int) := h2
  let g := Nat.gcd (a * b) n
  have hgab : (g : Int) ∣ ((a : Int) * (b : Int)) := by
    exact_mod_cast Nat.gcd_dvd_left (a * b) n
  have hgn : (g : Int) ∣ (n : Int) := by
    exact_mod_cast Nat.gcd_dvd_right (a * b) n
  rcases hgab with ⟨c1, hc1⟩
  rcases hgn with ⟨c2, hc2⟩
  have h1eq : (1 : Int) = (g : Int) * (x1 * x2 * c1 + (x1 * (a : Int) * y2 + y1 * (b : Int) * x2 + y1 * y2 * (n : Int)) * c2) := by
    have hprod : (1 : Int) = (x1 * (a : Int) + y1 * (n : Int)) * (x2 * (b : Int) + y2 * (n : Int)) := by
      rw [← h1', ← h2']; omega
    calc (1 : Int)
        = (x1 * (a : Int) + y1 * (n : Int)) * (x2 * (b : Int) + y2 * (n : Int)) := hprod
      _ = x1 * x2 * ((a : Int) * (b : Int)) +
          (x1 * (a : Int) * y2 + y1 * (b : Int) * x2 + y1 * y2 * (n : Int)) * (n : Int) := by grind
      _ = x1 * x2 * ((g : Int) * c1) +
          (x1 * (a : Int) * y2 + y1 * (b : Int) * x2 + y1 * y2 * (n : Int)) * ((g : Int) * c2) := by
            rw [hc1, hc2]
      _ = (g : Int) * (x1 * x2 * c1 + (x1 * (a : Int) * y2 + y1 * (b : Int) * x2 + y1 * y2 * (n : Int)) * c2) := by grind
  have hgdvd : g ∣ 1 := Int.ofNat_dvd.mp ⟨_, h1eq⟩
  exact Nat.eq_one_of_dvd_one hgdvd

private theorem gcd_pow_eq_one {a n : Nat} (ha : Nat.gcd a n = 1) (k : Nat) :
    Nat.gcd (a ^ k) n = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact gcd_mul_eq_one ih ha

private theorem gcd_mod_eq_one {x n : Nat} (hx : Nat.gcd x n = 1) :
    Nat.gcd (x % n) n = 1 := by
  have h1 : Nat.gcd n x = Nat.gcd (x % n) n := Nat.gcd_rec n x
  rw [Nat.gcd_comm] at hx
  rw [h1] at hx
  exact hx

/-- Constructive existence of the least `m ≥ lo` satisfying a decidable predicate `P`. -/
private theorem exists_least_from (P : Nat → Prop) [DecidablePred P] (lo k : Nat)
    (hlo : lo ≤ k) (hP : P k) :
    ∃ m, lo ≤ m ∧ m ≤ k ∧ P m ∧ ∀ j, lo ≤ j → j < m → ¬ P j := by
  suffices ∀ fuel curr, lo ≤ curr → curr ≤ k →
      (∀ j, lo ≤ j → j < curr → ¬ P j) → k ≤ curr + fuel →
      ∃ m, lo ≤ m ∧ m ≤ k ∧ P m ∧ ∀ j, lo ≤ j → j < m → ¬ P j by
    exact this (k - lo) lo (Nat.le_refl lo) hlo (fun _ h1 h2 => by omega) (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro curr hloc hck hnone hge
    have hEq : curr = k := by omega
    subst hEq
    exact ⟨curr, hloc, Nat.le_refl _, hP, hnone⟩
  | succ f ih =>
    intro curr hloc hck hnone hge
    by_cases hPc : P curr
    · exact ⟨curr, hloc, hck, hPc, hnone⟩
    · by_cases hlt : curr < k
      · exact ih (curr + 1) (by omega) (by omega) (fun j hj1 hj2 => by
          by_cases hje : j = curr
          · subst hje; exact hPc
          · exact hnone j hj1 (by omega)) (by omega)
      · have hEq : curr = k := by omega
        subst hEq
        exact absurd hP hPc

private theorem pow_mul_mod_eq_one {a m q n : Nat} (hn : 2 ≤ n) (hm : a ^ m % n = 1) :
    a ^ (m * q) % n = 1 := by
  rw [Nat.pow_mul, ← pow_mod_base, hm, Nat.one_pow]
  exact Nat.mod_eq_of_lt (by omega)

private theorem order_dvd_of_pow_mod_eq_one {a m k n : Nat} (hn : 2 ≤ n)
    (hm_pos : 1 ≤ m) (hm_pow : a ^ m % n = 1)
    (hm_min : ∀ j, 1 ≤ j → j < m → a ^ j % n ≠ 1)
    (hk : a ^ k % n = 1) : m ∣ k := by
  have hr_lt : k % m < m := Nat.mod_lt k (by omega)
  have hdecomp : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
  have hr_pow : a ^ (k % m) % n = 1 := by
    have h1 : a ^ k % n = (a ^ (m * (k / m)) % n * (a ^ (k % m) % n)) % n := by
      conv => lhs; rw [hdecomp, Nat.pow_add, Nat.mul_mod]
    rw [hk, pow_mul_mod_eq_one hn hm_pow, Nat.one_mul, Nat.mod_mod] at h1
    exact h1.symm
  by_cases hr0 : k % m = 0
  · exact Nat.dvd_of_mod_eq_zero hr0
  · exact absurd hr_pow (hm_min (k % m) (by omega) hr_lt)

/-- Smallest divisor `≥ 2` of any `c ≥ 2` is prime. -/
private theorem exists_prime_dvd {c : Nat} (hc : 2 ≤ c) :
    ∃ p, IsPrime p ∧ p ∣ c := by
  rcases exists_least_from (fun d => d ∣ c) 2 c hc (Nat.dvd_refl c) with
    ⟨p, hp2, hpc, hpdvd, hpmin⟩
  refine ⟨p, isPrime_of_no_divisors p hp2 ?_, hpdvd⟩
  intro d hdp
  by_cases hd0 : d = 0
  · subst hd0
    rcases hdp with ⟨k, hk⟩
    omega
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · right
      have hdle : d ≤ p := Nat.le_of_dvd (by omega) hdp
      by_cases hdlt : d < p
      · exfalso
        exact hpmin d (by omega) hdlt (Nat.dvd_trans hdp hpdvd)
      · omega

private theorem prime_eq_of_dvd {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hd : p ∣ q) :
    p = q := by
  rcases hd with ⟨k, hk⟩
  have hp2 := hp.1
  have hq2 := hq.1
  by_cases hk0 : k = 0
  · subst hk0; omega
  · by_cases hk1 : k = 1
    · subst hk1; omega
    · exfalso
      have hq_dvd : q ∣ p * k := ⟨1, by omega⟩
      rcases hq.2 p k hq_dvd with hqp | hqk
      · have h1 := Nat.le_of_dvd (by omega) hqp
        have h2 := Nat.le_of_dvd (by omega) (⟨k, hk⟩ : p ∣ q)
        have hpeq : p = q := by omega
        subst hpeq
        have : p * 1 < p * k := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      · have hle := Nat.le_of_dvd (by omega) hqk
        have hlt : 1 * k < p * k := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega

/-- If a prime `p` divides `fs.prod` where all elements of `fs` are prime, then `p ∈ fs`. -/
private theorem prime_mem_of_dvd_prod (p : Nat) (hp : IsPrime p) :
    ∀ (fs : List Nat), (∀ q ∈ fs, IsPrime q) → p ∣ fs.prod → p ∈ fs := by
  intro fs
  induction fs with
  | nil =>
    intro _ hd
    simp only [List.prod_nil] at hd
    have := Nat.le_of_dvd (by omega) hd
    have := hp.1
    omega
  | cons q rest ih =>
    intro hpr hd
    simp only [List.prod_cons] at hd
    have hq_prime : IsPrime q := hpr q (List.mem_cons_self ..)
    rcases hp.2 q rest.prod hd with hpq | hprest
    · rw [prime_eq_of_dvd hp hq_prime hpq]
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem q
        (ih (fun x hx => hpr x (List.mem_cons_of_mem q hx)) hprest)

/-- If `c ≥ 2` divides a product of primes `fs`, some `q ∈ fs` divides `c`. -/
private theorem exists_mem_prime_dvd {fs : List Nat} (hpr : ∀ q ∈ fs, IsPrime q)
    {c : Nat} (hc : 2 ≤ c) (hdvd : c ∣ fs.prod) :
    ∃ q ∈ fs, q ∣ c := by
  rcases exists_prime_dvd hc with ⟨p, hp_prime, hpc⟩
  have hmem : p ∈ fs := prime_mem_of_dvd_prod p hp_prime fs hpr (Nat.dvd_trans hpc hdvd)
  exact ⟨p, hmem, hpc⟩

private theorem nodup_map_of_inj {α β : Type} (f : α → β) (hinj : ∀ x y, f x = f y → x = y) :
    ∀ (l : List α), l.Nodup → (l.map f).Nodup := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x rest ih =>
    intro hnd
    have hnd_cons := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih hnd_cons.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have hxy := hinj y x hfy
    subst hxy
    exact hnd_cons.1 hy

/-- Finite pigeonhole: if `xs` has no duplicates and every element of `xs` is in `ys`,
    then `xs.length ≤ ys.length`. -/
private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ a ∈ xs, a ∈ ys) → xs.length ≤ ys.length := by
  intro xs
  induction xs with
  | nil => intro _ _ _; simp
  | cons x rest ih =>
    intro ys hnd hsub
    have hnd_cons := List.nodup_cons.mp hnd
    have hx_in : x ∈ ys := hsub x (List.mem_cons_self ..)
    have hrest_sub : ∀ a ∈ rest, a ∈ ys.erase x := by
      intro a ha
      have hne : a ≠ x := fun h => hnd_cons.1 (h ▸ ha)
      have ha_ys : a ∈ ys := hsub a (List.mem_cons_of_mem x ha)
      exact (List.mem_erase_of_ne hne).mpr ha_ys
    have hle := ih (ys.erase x) hnd_cons.2 hrest_sub
    have herase : (ys.erase x).length + 1 = ys.length := by
      have h1 := List.length_erase_of_mem hx_in
      have hpos : 0 < ys.length := List.length_pos_of_mem hx_in
      omega
    simp only [List.length_cons]
    omega

/-- Any injective function `Fin k → Fin k` is surjective. -/
private theorem fin_surjective_of_injective {k : Nat} (f : Fin k → Fin k)
    (hinj : ∀ x y, f x = f y → x = y) :
    ∀ y : Fin k, ∃ x : Fin k, f x = y := by
  intro y
  let L := (List.finRange k).map f
  have hnd : L.Nodup := nodup_map_of_inj f hinj (List.finRange k) (List.nodup_finRange k)
  have hlen : L.length = k := by simp [L]
  by_cases hy : y ∈ L
  · rcases List.mem_map.mp hy with ⟨x, _, hfx⟩
    exact ⟨x, hfx⟩
  · exfalso
    have hnd2 : (y :: L).Nodup := List.nodup_cons.mpr ⟨hy, hnd⟩
    have hsub : ∀ z ∈ y :: L, z ∈ List.finRange k := fun z _ => List.mem_finRange z
    have hle := nodup_length_le_of_subset (y :: L) (List.finRange k) hnd2 hsub
    simp only [List.length_cons, hlen, List.length_finRange] at hle
    omega

/-! ### Part 3: Lucas's Primality Theorem (Zero Mathlib!) -/

/--
  **LUCAS'S PRIMALITY THEOREM (`isPrime_of_lucas`)**:
  If `2 ≤ n < 2^130`, `fs` is a list of primes with `fs.prod = n - 1`, and witness `a`
  satisfies:
    1. `modPow a (n - 1) n = 1`, and
    2. for every `q ∈ fs`, `modPow a ((n - 1) / q) n ≠ 1`,
  then **`IsPrime n`**!
-/
theorem isPrime_of_lucas (n a : Nat) (fs : List Nat)
    (hn : 2 ≤ n) (hn_bound : n < 2 ^ 130)
    (hprod : fs.prod = n - 1)
    (hprimes : ∀ q ∈ fs, IsPrime q)
    (hfermat : modPow a (n - 1) n = 1)
    (hcheck : ∀ q ∈ fs, modPow a ((n - 1) / q) n ≠ 1) :
    IsPrime n := by
  have hn_pos : 0 < n := by omega
  have hfermat' : a ^ (n - 1) % n = 1 := by
    rw [← modPow_eq a (n - 1) n hn_pos (by omega)]; exact hfermat
  have hcheck' : ∀ q ∈ fs, a ^ ((n - 1) / q) % n ≠ 1 := by
    intro q hq
    have hdiv_le : (n - 1) / q ≤ n - 1 := Nat.div_le_self _ _
    rw [← modPow_eq a ((n - 1) / q) n hn_pos (by omega)]
    exact hcheck q hq
  -- Step 1: Minimal positive order `m` of `a` mod `n`
  rcases exists_least_from (fun k => a ^ k % n = 1) 1 (n - 1) (by omega) hfermat' with
    ⟨m, hm1, hmle, hmpow, hmmin⟩
  -- Step 2: `m ∣ (n - 1)`, and if `m < n - 1` then some prime `q ∈ fs` gives `a^((n-1)/q) % n = 1`
  have hm_dvd : m ∣ (n - 1) := order_dvd_of_pow_mod_eq_one hn hm1 hmpow hmmin hfermat'
  have hm_eq : m = n - 1 := by
    by_cases hlt : m < n - 1
    · exfalso
      rcases hm_dvd with ⟨c, hc⟩
      have hc2 : 2 ≤ c := by
        by_cases hc0 : c = 0
        · subst hc0; omega
        · by_cases hc1 : c = 1
          · subst hc1; omega
          · omega
      have hc_dvd : c ∣ fs.prod := by
        rw [hprod]
        exact ⟨m, by rw [Nat.mul_comm]; exact hc⟩
      rcases exists_mem_prime_dvd hprimes hc2 hc_dvd with ⟨q, hq_mem, hqc⟩
      rcases hqc with ⟨t, ht⟩
      have hq_pos : 0 < q := by have := (hprimes q hq_mem).1; omega
      have hdiv_eq : (n - 1) / q = m * t := by
        have hnm : n - 1 = (m * t) * q := by
          calc n - 1 = m * c := hc
            _ = m * (q * t) := by rw [ht]
            _ = (m * t) * q := by rw [Nat.mul_comm q t, Nat.mul_assoc]
        rw [hnm, Nat.mul_div_cancel _ hq_pos]
      have hpow1 : a ^ ((n - 1) / q) % n = 1 := by
        rw [hdiv_eq]
        exact pow_mul_mod_eq_one hn hmpow
      exact hcheck' q hq_mem hpow1
    · omega
  -- Step 3: `gcd a n = 1`, so `i ↦ a^i % n` maps `Fin (n-1)` injectively into `{1, ..., n-1}`
  have hga : Nat.gcd a n = 1 := gcd_eq_one_of_pow_mod_eq_one (by omega) hfermat'
  have hpow_pos : ∀ i : Nat, 1 ≤ a ^ i % n := by
    intro i
    by_cases h0 : a ^ i % n = 0
    · exfalso
      have hdvd : n ∣ a ^ i := Nat.dvd_of_mod_eq_zero h0
      have hg : Nat.gcd (a ^ i) n = 1 := gcd_pow_eq_one hga i
      have hgn : n ∣ Nat.gcd (a ^ i) n := Nat.dvd_gcd hdvd (Nat.dvd_refl n)
      rw [hg] at hgn
      have := Nat.le_of_dvd (by omega) hgn
      omega
    · omega
  let f : Fin (n - 1) → Fin (n - 1) := fun i =>
    ⟨a ^ i.val % n - 1, by
      have hlt : a ^ i.val % n < n := Nat.mod_lt _ hn_pos
      have hge : 1 ≤ a ^ i.val % n := hpow_pos i.val
      omega⟩
  have hfinj : ∀ x y : Fin (n - 1), f x = f y → x = y := by
    intro x y hxy
    have hval : a ^ x.val % n = a ^ y.val % n := by
      have hv := congrArg Fin.val hxy
      simp only [f] at hv
      have hx1 := hpow_pos x.val
      have hy1 := hpow_pos y.val
      omega
    have hlt_contra : ∀ u v : Fin (n - 1), u.val < v.val → a ^ u.val % n = a ^ v.val % n → False := by
      intro u v huv heq
      let d := v.val - u.val
      have hd_pos : 1 ≤ d := by omega
      have hd_lt : d < m := by omega
      have hv_eq : v.val = u.val + d := by omega
      have hdiff_dvd : n ∣ a ^ u.val * (a ^ d - 1) := by
        have h1 : a ^ v.val = a ^ u.val * a ^ d := by rw [hv_eq, Nat.pow_add]
        have had_pos : 1 ≤ a ^ d := by
          have := hpow_pos d
          have hmod_le := Nat.mod_le (a ^ d) n
          omega
        have hsub : a ^ u.val * (a ^ d - 1) = a ^ v.val - a ^ u.val := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← h1]
        have hle_pow : a ^ u.val ≤ a ^ v.val := by
          rw [h1]
          exact Nat.le_mul_of_pos_right _ had_pos
        rw [hsub]
        have hmod_diff : (a ^ v.val - a ^ u.val) % n = 0 := by
          have hv_div := Nat.div_add_mod (a ^ v.val) n
          have hu_div := Nat.div_add_mod (a ^ u.val) n
          have hq_le : a ^ u.val / n ≤ a ^ v.val / n := Nat.div_le_div_right hle_pow
          have hmul_sub : a ^ v.val - a ^ u.val = n * (a ^ v.val / n - a ^ u.val / n) := by
            rw [Nat.mul_sub_left_distrib]
            omega
          rw [hmul_sub, Nat.mul_mod_right]
        exact Nat.dvd_of_mod_eq_zero hmod_diff
      have hndvd : n ∣ (a ^ d - 1) :=
        dvd_of_dvd_mul_coprime (gcd_pow_eq_one hga u.val) hdiff_dvd
      have had_mod : a ^ d % n = 1 := by
        rcases hndvd with ⟨k, hk⟩
        have had_pos : 1 ≤ a ^ d := by
          have := hpow_pos d
          have hmod_le := Nat.mod_le (a ^ d) n
          omega
        have hEq : a ^ d = 1 + n * k := by omega
        rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      exact hmmin d hd_pos hd_lt had_mod
    by_cases hlt1 : x.val < y.val
    · exact absurd hval (hlt_contra x y hlt1)
    · by_cases hlt2 : y.val < x.val
      · exact absurd hval.symm (hlt_contra y x hlt2)
      · exact Fin.ext (by omega)
  -- Step 4: By finite pigeonhole, every `d ∈ {1, ..., n-1}` equals `a^i % n`, hence `gcd d n = 1`!
  have hsurj := fin_surjective_of_injective f hfinj
  refine isPrime_of_no_divisors n hn ?_
  intro d hd
  by_cases hd0 : d = 0
  · subst hd0; rcases hd with ⟨k, hk⟩; omega
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdn : d = n
      · exact Or.inr hdn
      · exfalso
        have hd_lt : d < n := by
          have := Nat.le_of_dvd (by omega) hd
          omega
        rcases hsurj ⟨d - 1, by omega⟩ with ⟨i, hi⟩
        have hEq : a ^ i.val % n = d := by
          have hv := congrArg Fin.val hi
          simp only [f] at hv
          have hi1 := hpow_pos i.val
          omega
        have hgd : Nat.gcd d n = 1 := by
          rw [← hEq]
          exact gcd_mod_eq_one (gcd_pow_eq_one hga i.val)
        have hdd : d ∣ Nat.gcd d n := Nat.dvd_gcd (Nat.dvd_refl d) hd
        rw [hgd] at hdd
        have := Nat.le_of_dvd (by omega) hdd
        omega

/-- Decidable certificate checker for Lucas's Primality Theorem. -/
private def lucasWitnessCheck (n a : Nat) (fs : List Nat) : Bool :=
  (decide (2 ≤ n)) &&
  (decide (n < 2 ^ 130)) &&
  (fs.prod == n - 1) &&
  (modPow a (n - 1) n == 1) &&
  fs.all (fun q => modPow a ((n - 1) / q) n != 1)

private theorem isPrime_of_lucasCheck (n a : Nat) (fs : List Nat)
    (hprimes : ∀ q ∈ fs, IsPrime q)
    (hchk : lucasWitnessCheck n a fs = true) :
    IsPrime n := by
  unfold lucasWitnessCheck at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne] at hchk
  exact isPrime_of_lucas n a fs hchk.1.1.1.1 hchk.1.1.1.2 hchk.1.1.2 hprimes hchk.1.2 hchk.2

/-! ### Part 4: Machine-Checked Primality of `2^61 - 1` and `2^127 - 1` -/

private theorem isPrime_2 : IsPrime 2 := by
  refine isPrime_of_no_divisors 2 (by omega) ?_
  intro d hd
  have hle := Nat.le_of_dvd (by omega) hd
  rcases hd with ⟨k, hk⟩
  by_cases hd0 : d = 0
  · subst hd0; omega
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · right; omega

private theorem isPrime_3 : IsPrime 3 := by
  refine isPrime_of_no_divisors 3 (by omega) ?_
  intro d hd
  have hle := Nat.le_of_dvd (by omega) hd
  rcases hd with ⟨k, hk⟩
  by_cases hd0 : d = 0
  · subst hd0; omega
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hd3 : d = 3
      · exact Or.inr hd3
      · exfalso
        have : d = 2 := by omega
        subst this; omega

private theorem isPrime_5 : IsPrime 5 := by
  refine isPrime_of_no_divisors 5 (by omega) ?_
  intro d hd
  have hle := Nat.le_of_dvd (by omega) hd
  rcases hd with ⟨k, hk⟩
  by_cases hd0 : d = 0
  · subst hd0; omega
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hd5 : d = 5
      · exact Or.inr hd5
      · exfalso
        have : d = 2 ∨ d = 3 ∨ d = 4 := by omega
        rcases this with rfl | rfl | rfl <;> omega

private theorem isPrime_7      : IsPrime 7      := isPrime_of_trial_div 7      2 (by decide) (by decide) (by decide)
private theorem isPrime_11     : IsPrime 11     := isPrime_of_trial_div 11     2 (by decide) (by decide) (by decide)
private theorem isPrime_13     : IsPrime 13     := isPrime_of_trial_div 13     2 (by decide) (by decide) (by decide)
private theorem isPrime_19     : IsPrime 19     := isPrime_of_trial_div 19     3 (by decide) (by decide) (by decide)
private theorem isPrime_31     : IsPrime 31     := isPrime_of_trial_div 31     3 (by decide) (by decide) (by decide)
private theorem isPrime_41     : IsPrime 41     := isPrime_of_trial_div 41     3 (by decide) (by decide) (by decide)
private theorem isPrime_43     : IsPrime 43     := isPrime_of_trial_div 43     3 (by decide) (by decide) (by decide)
private theorem isPrime_61     : IsPrime 61     := isPrime_of_trial_div 61     3 (by decide) (by decide) (by decide)
private theorem isPrime_73     : IsPrime 73     := isPrime_of_trial_div 73     4 (by decide) (by decide) (by decide)
private theorem isPrime_127    : IsPrime 127    := isPrime_of_trial_div 127    4 (by decide) (by decide) (by decide)
private theorem isPrime_151    : IsPrime 151    := isPrime_of_trial_div 151    4 (by decide) (by decide) (by decide)
private theorem isPrime_331    : IsPrime 331    := isPrime_of_trial_div 331    5 (by decide) (by decide) (by decide)
private theorem isPrime_337    : IsPrime 337    := isPrime_of_trial_div 337    5 (by decide) (by decide) (by decide)
private theorem isPrime_1321   : IsPrime 1321   := isPrime_of_trial_div 1321   6 (by decide) (by decide) (by decide)
private theorem isPrime_5419   : IsPrime 5419   := isPrime_of_trial_div 5419   7 (by decide) (by decide) (by decide)
private theorem isPrime_92737  : IsPrime 92737  := isPrime_of_trial_div 92737  9 (by decide) (by decide) (by decide)
private theorem isPrime_649657 : IsPrime 649657 := isPrime_of_trial_div 649657 10 (by decide) (by decide) (by decide)
private theorem isPrime_699053 : IsPrime 699053 := isPrime_of_trial_div 699053 10 (by decide) (by decide) (by decide)

/-- Level-1 Pratt certificate for the 11-digit prime factor `77158673929` of `2^127 - 2`. -/
private theorem isPrime_77158673929 : IsPrime 77158673929 := by
  refine isPrime_of_lucasCheck 77158673929 11 [2, 2, 2, 3, 3, 3, 7, 73, 699053] ?_ (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isPrime_2
  · exact isPrime_2
  · exact isPrime_2
  · exact isPrime_3
  · exact isPrime_3
  · exact isPrime_3
  · exact isPrime_7
  · exact isPrime_73
  · exact isPrime_699053

set_option maxRecDepth 4096 in
/--
  **MERSENNE PRIME `2^61 - 1 = 2,305,843,009,213,693,951` CERTIFIED PRIME IN PURE LEAN 4**:
  Zero Mathlib, zero `sorry`, zero custom axioms!
  Witness `a = 37`, factorization `2^61 - 2 = 2 · 3² · 5² · 7 · 11 · 13 · 31 · 41 · 61 · 151 · 331 · 1321`.
-/
theorem isPrime_mersenne61 : IsPrime (2 ^ 61 - 1) := by
  refine isPrime_of_lucasCheck (2 ^ 61 - 1) 37
    [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321] ?_ (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isPrime_2
  · exact isPrime_3
  · exact isPrime_3
  · exact isPrime_5
  · exact isPrime_5
  · exact isPrime_7
  · exact isPrime_11
  · exact isPrime_13
  · exact isPrime_31
  · exact isPrime_41
  · exact isPrime_61
  · exact isPrime_151
  · exact isPrime_331
  · exact isPrime_1321

set_option maxRecDepth 8192 in
/--
  **MERSENNE PRIME `2^127 - 1 = 170,141,183,460,469,231,731,687,303,715,884,105,727` CERTIFIED PRIME IN PURE LEAN 4**:
  A **39-digit prime** verified from first principles with ZERO Mathlib and ZERO `sorry`!
  Witness `a = 43`, factorization `2^127 - 2 = 2 · 3³ · 7² · 19 · 43 · 73 · 127 · 337 · 5419 · 92737 · 649657 · 77158673929`.
-/
theorem isPrime_mersenne127 : IsPrime (2 ^ 127 - 1) := by
  refine isPrime_of_lucasCheck (2 ^ 127 - 1) 43
    [2, 3, 3, 3, 7, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929] ?_ (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isPrime_2
  · exact isPrime_3
  · exact isPrime_3
  · exact isPrime_3
  · exact isPrime_7
  · exact isPrime_7
  · exact isPrime_19
  · exact isPrime_43
  · exact isPrime_73
  · exact isPrime_127
  · exact isPrime_337
  · exact isPrime_5419
  · exact isPrime_92737
  · exact isPrime_649657
  · exact isPrime_77158673929

/-! ### Part 5: Unconditional Instantiation of Poly-MAC Unforgeability at `2^61-1` & `2^127-1` -/

/-- Unconditional single-frame Poly-MAC unforgeability over certified Mersenne prime `2^61 - 1`. -/
theorem poly_mac_m61_unforgeable (chunks chunks' : List Int)
    (hlen : chunks'.length = chunks.length)
    (hdiff : ∃ i : Nat, ∃ (h1 : i < chunks'.length) (h2 : i < chunks.length),
               chunks'[i]'h1 % ((2 ^ 61 - 1 : Nat) : Int) ≠ chunks[i]'h2 % ((2 ^ 61 - 1 : Nat) : Int))
    (tag tag' : Int) (htag'0 : 0 ≤ tag') (htag'p : tag' < ((2 ^ 61 - 1 : Nat) : Int)) :
    Q.ofNat (polyForgeryCount (2 ^ 61 - 1) chunks chunks' tag tag') / Q.ofNat (2 ^ 61 - 1) ≤
      Q.ofNat chunks.length / Q.ofNat (2 ^ 61 - 1) :=
  poly_mac_unforgeable isPrime_mersenne61 chunks chunks' hlen hdiff tag tag' htag'0 htag'p

/--
  **UNCONDITIONAL 127-BIT INFORMATION-THEORETIC POLY-MAC UNFORGEABILITY (`2^127 - 1`)**:
  For ANY two distinct frames `chunks ≠ chunks'` of `k` words (`4099 B` wire = `274` 15-byte
  words + `2` AAD words = `276` total words for 4 KB!), forgery probability is unconditionally
  `≤ k / (2^127 - 1) < 2^(-118)`!
-/
theorem poly_mac_m127_unforgeable (chunks chunks' : List Int)
    (hlen : chunks'.length = chunks.length)
    (hdiff : ∃ i : Nat, ∃ (h1 : i < chunks'.length) (h2 : i < chunks.length),
               chunks'[i]'h1 % ((2 ^ 127 - 1 : Nat) : Int) ≠ chunks[i]'h2 % ((2 ^ 127 - 1 : Nat) : Int))
    (tag tag' : Int) (htag'0 : 0 ≤ tag') (htag'p : tag' < ((2 ^ 127 - 1 : Nat) : Int)) :
    Q.ofNat (polyForgeryCount (2 ^ 127 - 1) chunks chunks' tag tag') / Q.ofNat (2 ^ 127 - 1) ≤
      Q.ofNat chunks.length / Q.ofNat (2 ^ 127 - 1) :=
  poly_mac_unforgeable isPrime_mersenne127 chunks chunks' hlen hdiff tag tag' htag'0 htag'p

/--
  **UNCONDITIONAL MULTI-FRAME REUSABLE-`r` 127-BIT POLY-MAC UNFORGEABILITY**:
  Across `N` frames sharing ONE secret `r ∈ F_{2^127 - 1}` (with fresh 127-bit pads),
  forging ANY frame succeeds with probability `≤ N · k / (2^127 - 1)`.
-/
theorem multiframe_m127_unforgeable {k : Nat} (attempts : List FrameForgeryAttempt)
    (hvalid : ∀ a ∈ attempts, ValidForgeryAttempt (2 ^ 127 - 1) k a) :
    Q.ofNat (anyFrameForgeryCount (2 ^ 127 - 1) attempts) / Q.ofNat (2 ^ 127 - 1) ≤
      Q.ofNat (attempts.length * k) / Q.ofNat (2 ^ 127 - 1) :=
  multi_frame_poly_mac_unforgeable isPrime_mersenne127 attempts hvalid

/-- Concrete verified security bar (exact `ceil((cap + 3) / 15) + 2` 15-byte words!):
    - 4 KB (`4099 B` wire = `274` payload + `2` AAD = **`276`** words): forgery prob `< 2^(-118)`!
    - 64 KB superframe (`65539 B` wire = `4370` payload + `2` AAD = **`4372`** words): `< 2^(-114)`!
    - **1 BILLION (`10^9`)** 4 KB frames under ONE reusable `r`: union bound `< 2^(-88)`! -/
theorem verified_m127_cryptographic_strength :
    276 * (2 ^ 118) < (2 ^ 127 - 1) ∧
    4372 * (2 ^ 114) < (2 ^ 127 - 1) ∧
    (1000000000 * 276) * (2 ^ 88) < (2 ^ 127 - 1) := by
  decide

end MersennePrimes
end VerifiedQKD
