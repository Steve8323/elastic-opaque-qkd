/-
  VerifiedQKD.QSqrt2
  Exact algebraic number field Q(√2) = { a + b√2 | a, b ∈ Q }.
  This makes every BB84 quantum amplitude (0, ±1, ±1/√2) and every Born rule
  probability (0, 1/2, 1) 100% EXACT with zero floating-point approximation.

  Includes a complete from-first-principles proof of the irrationality of √2
  (showing that a + b√2 = 0 implies a = 0 ∧ b = 0, and that Q(√2) is a field).
-/
import VerifiedQKD.RatQ

namespace VerifiedQKD

/-- Classical irrationality of √2 over ℕ: `p^2 = 2 * q^2` forces `p = 0 ∧ q = 0`. -/
theorem nat_sq_ne_two_mul_sq (p q : Nat) (hpq : p * p = 2 * (q * q)) : p = 0 ∧ q = 0 := by
  by_cases hp0 : p = 0
  · subst hp0
    have hq0 : q * q = 0 := by omega
    have hq : q = 0 := by
      cases q with
      | zero => rfl
      | succ k => simp at hq0
    exact ⟨rfl, hq⟩
  · have hpeven : p % 2 = 0 := by
      by_cases h0 : p % 2 = 0
      · exact h0
      · have h1 : p % 2 = 1 := by omega
        have hodd : (p * p) % 2 = 1 := by rw [Nat.mul_mod, h1]
        have hev : (2 * (q * q)) % 2 = 0 := by omega
        rw [hpq] at hodd
        omega
    let p' := p / 2
    have hp_eq : p = 2 * p' := by omega
    have hq_sq : q * q = 2 * (p' * p') := by grind
    have hqeven : q % 2 = 0 := by
      by_cases h0 : q % 2 = 0
      · exact h0
      · have h1 : q % 2 = 1 := by omega
        have hodd : (q * q) % 2 = 1 := by rw [Nat.mul_mod, h1]
        have hev : (2 * (p' * p')) % 2 = 0 := by omega
        rw [hq_sq] at hodd
        omega
    let q' := q / 2
    have hq_eq : q = 2 * q' := by omega
    have hp'_sq : p' * p' = 2 * (q' * q') := by grind
    have ⟨hp'0, hq'0⟩ := nat_sq_ne_two_mul_sq p' q' hp'_sq
    exact ⟨by omega, by omega⟩
termination_by p
decreasing_by omega

/-- Irrationality of √2 over ℤ: `a^2 = 2 * b^2` forces `a = 0 ∧ b = 0`. -/
theorem int_sq_ne_two_mul_sq (a b : Int) (h : a * a = 2 * (b * b)) : a = 0 ∧ b = 0 := by
  have ha : (Int.ofNat (a.natAbs * a.natAbs)) = a * a := by
    cases a <;> grind
  have hb : (Int.ofNat (b.natAbs * b.natAbs)) = b * b := by
    cases b <;> grind
  have hnat : a.natAbs * a.natAbs = 2 * (b.natAbs * b.natAbs) := by
    apply Int.ofNat.inj
    rw [ha, h, ← hb]
    rfl
  have ⟨ha0, hb0⟩ := nat_sq_ne_two_mul_sq a.natAbs b.natAbs hnat
  exact ⟨Int.natAbs_eq_zero.mp ha0, Int.natAbs_eq_zero.mp hb0⟩

/-- Irrationality of √2 over Q: `a^2 = 2 * b^2` implies `a = 0 ∧ b = 0`. -/
theorem q_sq_ne_two_mul_sq (a b : Q) (h : a * a = (2 : Q) * (b * b)) : a = 0 ∧ b = 0 := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  have hrel : (a.num * a.num) * (1 * (b.den * b.den)) = (2 * (b.num * b.num)) * (a.den * a.den) :=
    Quotient.exact h
  have hint : (a.num * b.den) * (a.num * b.den) = 2 * ((b.num * a.den) * (b.num * a.den)) := by
    grind
  have ⟨h1, h2⟩ := int_sq_ne_two_mul_sq (a.num * b.den) (b.num * a.den) hint
  have hbd : b.den ≠ 0 := by have := b.den_pos; omega
  have had : a.den ≠ 0 := by have := a.den_pos; omega
  have han : a.num = 0 := by
    rcases Int.mul_eq_zero.mp h1 with h0 | h0
    · exact h0
    · exact absurd h0 hbd
  have hbn : b.num = 0 := by
    rcases Int.mul_eq_zero.mp h2 with h0 | h0
    · exact h0
    · exact absurd h0 had
  constructor
  · apply Quotient.sound; show QRaw.equiv _ _; unfold QRaw.equiv QRaw.ofInt; simp [han]
  · apply Quotient.sound; show QRaw.equiv _ _; unfold QRaw.equiv QRaw.ofInt; simp [hbn]

/-- Exact element `a + b√2` of the quadratic field `Q(√2)`. -/
@[ext]
structure QSqrt2 where
  a : Q
  b : Q

instance : DecidableEq QSqrt2 := fun x y =>
  decidable_of_iff (x.a = y.a ∧ x.b = y.b) ⟨
    fun ⟨ha, hb⟩ => QSqrt2.ext ha hb,
    fun h => ⟨congrArg QSqrt2.a h, congrArg QSqrt2.b h⟩
  ⟩

namespace QSqrt2

def ofQ (q : Q) : QSqrt2 := ⟨q, 0⟩
def ofNat (n : Nat) : QSqrt2 := ⟨Q.ofNat n, 0⟩
instance (n : Nat) : OfNat QSqrt2 n where ofNat := ofNat n

/-- `√2 = 0 + 1·√2`. -/
def sqrt2 : QSqrt2 := ⟨0, 1⟩

/-- `1/√2 = √2 / 2 = 0 + (1/2)√2`. -/
def invSqrt2 : QSqrt2 := ⟨0, Q.half⟩

def add (x y : QSqrt2) : QSqrt2 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : QSqrt2) : QSqrt2 := ⟨-x.a, -x.b⟩
def sub (x y : QSqrt2) : QSqrt2 := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : QSqrt2) : QSqrt2 :=
  ⟨x.a * y.a + (2 : Q) * (x.b * y.b), x.a * y.b + x.b * y.a⟩

def conj (x : QSqrt2) : QSqrt2 := ⟨x.a, -x.b⟩
def fieldNorm (x : QSqrt2) : Q := x.a * x.a - (2 : Q) * (x.b * x.b)

def inv (x : QSqrt2) : QSqrt2 :=
  let n := fieldNorm x
  ⟨x.a / n, (-x.b) / n⟩

instance : Add QSqrt2 := ⟨add⟩
instance : Neg QSqrt2 := ⟨neg⟩
instance : Sub QSqrt2 := ⟨sub⟩
instance : Mul QSqrt2 := ⟨mul⟩

theorem fieldNorm_ne_zero {x : QSqrt2} (hx : x ≠ 0) : fieldNorm x ≠ 0 := by
  intro h0
  unfold fieldNorm at h0
  have heq : x.a * x.a = (2 : Q) * (x.b * x.b) := by
    have : x.a * x.a - (2 : Q) * (x.b * x.b) + (2 : Q) * (x.b * x.b) =
           0 + (2 : Q) * (x.b * x.b) := congrArg (· + (2 : Q) * (x.b * x.b)) h0
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero, Q.zero_add] at this
    exact this
  have ⟨ha, hb⟩ := q_sq_ne_two_mul_sq x.a x.b heq
  apply hx
  ext
  · exact ha
  · exact hb

theorem add_comm (x y : QSqrt2) : x + y = y + x := by
  ext <;> exact Q.add_comm _ _

theorem add_assoc (x y z : QSqrt2) : (x + y) + z = x + (y + z) := by
  ext <;> exact Q.add_assoc _ _ _

theorem zero_add (x : QSqrt2) : (0 : QSqrt2) + x = x := by
  ext <;> exact Q.zero_add _

theorem add_zero (x : QSqrt2) : x + (0 : QSqrt2) = x := by
  ext <;> exact Q.add_zero _

theorem add_neg_cancel (x : QSqrt2) : x + (-x) = 0 := by
  ext <;> exact Q.add_neg_cancel _

theorem mul_comm (x y : QSqrt2) : x * y = y * x := by
  ext
  · show x.a * y.a + 2 * (x.b * y.b) = y.a * x.a + 2 * (y.b * x.b)
    rw [Q.mul_comm x.a y.a, Q.mul_comm x.b y.b]
  · show x.a * y.b + x.b * y.a = y.a * x.b + y.b * x.a
    rw [Q.mul_comm x.a y.b, Q.mul_comm x.b y.a, Q.add_comm]

private theorem q_add4_swap (p q r s : Q) : (p + q) + (r + s) = (p + r) + (q + s) := by
  rw [Q.add_assoc, ← Q.add_assoc q r s, Q.add_comm q r, Q.add_assoc r q s, ← Q.add_assoc]

theorem mul_assoc (x y z : QSqrt2) : (x * y) * z = x * (y * z) := by
  ext
  · show (x.a * y.a + 2 * (x.b * y.b)) * z.a + 2 * ((x.a * y.b + x.b * y.a) * z.b) =
         x.a * (y.a * z.a + 2 * (y.b * z.b)) + 2 * (x.b * (y.a * z.b + y.b * z.a))
    simp only [Q.left_distrib, Q.right_distrib, Q.mul_assoc]
    have h2 : (2 : Q) * (x.a * (y.b * z.b)) = x.a * ((2 : Q) * (y.b * z.b)) := by
      rw [← Q.mul_assoc, Q.mul_comm (2 : Q) x.a, Q.mul_assoc]
    rw [h2, q_add4_swap]
    rw [Q.add_comm ((2 : Q) * (x.b * (y.b * z.a))) ((2 : Q) * (x.b * (y.a * z.b)))]
  · show (x.a * y.a + 2 * (x.b * y.b)) * z.b + (x.a * y.b + x.b * y.a) * z.a =
         x.a * (y.a * z.b + y.b * z.a) + x.b * (y.a * z.a + 2 * (y.b * z.b))
    simp only [Q.left_distrib, Q.right_distrib, Q.mul_assoc]
    have h1 : (2 : Q) * (x.b * (y.b * z.b)) = x.b * ((2 : Q) * (y.b * z.b)) := by
      rw [← Q.mul_assoc, Q.mul_comm (2 : Q) x.b, Q.mul_assoc]
    rw [h1, q_add4_swap]
    rw [Q.add_comm (x.b * ((2 : Q) * (y.b * z.b))) (x.b * (y.a * z.a))]

theorem one_mul (x : QSqrt2) : (1 : QSqrt2) * x = x := by
  ext
  · show (1 : Q) * x.a + 2 * ((0 : Q) * x.b) = x.a
    rw [Q.one_mul, Q.zero_mul, Q.mul_zero, Q.add_zero]
  · show (1 : Q) * x.b + (0 : Q) * x.a = x.b
    rw [Q.one_mul, Q.zero_mul, Q.add_zero]

theorem mul_one (x : QSqrt2) : x * (1 : QSqrt2) = x := by
  rw [mul_comm, one_mul]

theorem zero_mul (x : QSqrt2) : (0 : QSqrt2) * x = 0 := by
  ext
  · show (0 : Q) * x.a + 2 * ((0 : Q) * x.b) = 0
    rw [Q.zero_mul, Q.zero_mul, Q.mul_zero, Q.add_zero]
  · show (0 : Q) * x.b + (0 : Q) * x.a = 0
    rw [Q.zero_mul, Q.zero_mul, Q.add_zero]

theorem mul_zero (x : QSqrt2) : x * (0 : QSqrt2) = 0 := by
  rw [mul_comm, zero_mul]

theorem left_distrib (x y z : QSqrt2) : x * (y + z) = x * y + x * z := by
  ext
  · show x.a * (y.a + z.a) + 2 * (x.b * (y.b + z.b)) =
         (x.a * y.a + 2 * (x.b * y.b)) + (x.a * z.a + 2 * (x.b * z.b))
    simp only [Q.left_distrib]
    exact q_add4_swap _ _ _ _
  · show x.a * (y.b + z.b) + x.b * (y.a + z.a) =
         (x.a * y.b + x.b * y.a) + (x.a * z.b + x.b * z.a)
    simp only [Q.left_distrib]
    exact q_add4_swap _ _ _ _

theorem right_distrib (x y z : QSqrt2) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem mul_inv_cancel {x : QSqrt2} (hx : x ≠ 0) : x * inv x = 1 := by
  have hn : fieldNorm x ≠ 0 := fieldNorm_ne_zero hx
  ext
  · show x.a * (x.a * Q.inv (fieldNorm x)) + 2 * (x.b * ((-x.b) * Q.inv (fieldNorm x))) = 1
    rw [← Q.mul_assoc x.a, ← Q.mul_assoc x.b, ← Q.mul_assoc (2 : Q), Q.mul_neg, Q.mul_neg]
    rw [Q.neg_mul, ← Q.sub_eq_add_neg, ← Q.sub_mul]
    exact Q.mul_inv_cancel hn
  · show x.a * ((-x.b) * Q.inv (fieldNorm x)) + x.b * (x.a * Q.inv (fieldNorm x)) = 0
    rw [← Q.mul_assoc x.a, Q.mul_neg, Q.neg_mul, ← Q.mul_assoc x.b, Q.mul_comm x.b x.a]
    exact Q.neg_add_cancel _

theorem inv_mul_cancel {x : QSqrt2} (hx : x ≠ 0) : inv x * x = 1 := by
  rw [mul_comm, mul_inv_cancel hx]

theorem mul_left_cancel {c x y : QSqrt2} (hc : c ≠ 0) (h : c * x = c * y) : x = y := by
  calc x = 1 * x := (one_mul x).symm
    _ = (inv c * c) * x := by rw [inv_mul_cancel hc]
    _ = inv c * (c * x) := mul_assoc _ _ _
    _ = inv c * (c * y) := by rw [h]
    _ = (inv c * c) * y := (mul_assoc _ _ _).symm
    _ = 1 * y := by rw [inv_mul_cancel hc]
    _ = y := one_mul y

theorem eq_zero_or_eq_one_of_sq_eq_self {x : QSqrt2} (h : x * x = x) : x = 0 ∨ x = 1 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    apply mul_left_cancel hx
    rw [mul_one]
    exact h

-- Concrete identities for BB84 amplitudes
theorem sqrt2_sq : sqrt2 * sqrt2 = 2 := by
  ext <;> decide

theorem invSqrt2_sq : invSqrt2 * invSqrt2 = ofQ Q.half := by
  ext <;> decide

theorem invSqrt2_ne_zero : invSqrt2 ≠ 0 := by decide

theorem invSqrt2_ne_one : invSqrt2 ≠ 1 := by decide

theorem invSqrt2_sq_ne_self : invSqrt2 * invSqrt2 ≠ invSqrt2 := by decide

end QSqrt2
end VerifiedQKD
