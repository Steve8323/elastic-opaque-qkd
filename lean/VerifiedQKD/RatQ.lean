/-
  VerifiedQKD.RatQ
  Self-contained exact ordered rational field Q, with decidable equality and order.
  Zero external dependencies (pure Lean 4 core).
-/

namespace VerifiedQKD

/-- Raw rational fraction `num / den` with strictly positive denominator. -/
structure QRaw where
  num : Int
  den : Int
  den_pos : 0 < den

namespace QRaw

def equiv (a b : QRaw) : Prop :=
  a.num * b.den = b.num * a.den

theorem equiv_refl (a : QRaw) : equiv a a := rfl

theorem equiv_symm {a b : QRaw} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : QRaw} (hab : equiv a b) (hbc : equiv b c) : equiv a c := by
  unfold equiv at *
  have hbne : b.den ≠ 0 := by have := b.den_pos; omega
  apply Int.eq_of_mul_eq_mul_right hbne
  calc (a.num * c.den) * b.den
      = (a.num * b.den) * c.den := by grind
    _ = (b.num * a.den) * c.den := by rw [hab]
    _ = (b.num * c.den) * a.den := by grind
    _ = (c.num * b.den) * a.den := by rw [hbc]
    _ = (c.num * a.den) * b.den := by grind

instance instSetoid : Setoid QRaw where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def zero : QRaw := ⟨0, 1, by omega⟩
def one : QRaw := ⟨1, 1, by omega⟩
def ofInt (n : Int) : QRaw := ⟨n, 1, by omega⟩

def add (a b : QRaw) : QRaw :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def neg (a : QRaw) : QRaw :=
  ⟨-a.num, a.den, a.den_pos⟩

def mul (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def inv (a : QRaw) : QRaw :=
  if hpos : 0 < a.num then
    ⟨a.den, a.num, hpos⟩
  else if hneg : a.num < 0 then
    ⟨-a.den, -a.num, by omega⟩
  else
    zero

def le (a b : QRaw) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : QRaw) : Prop := a.num * b.den < b.num * a.den

theorem add_equiv {a₁ a₂ b₁ b₂ : QRaw} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    equiv (add a₁ b₁) (add a₂ b₂) := by
  unfold equiv add at *
  grind

theorem neg_equiv {a₁ a₂ : QRaw} (ha : equiv a₁ a₂) :
    equiv (neg a₁) (neg a₂) := by
  unfold equiv neg at *
  grind

theorem mul_equiv {a₁ a₂ b₁ b₂ : QRaw} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    equiv (mul a₁ b₁) (mul a₂ b₂) := by
  unfold equiv mul at *
  grind

private theorem pos_of_mul_pos_left {x c : Int} (hc : 0 < c) (h : 0 < x * c) : 0 < x := by
  by_cases hpos : 0 < x
  · exact hpos
  · have hle : x ≤ 0 := by omega
    have := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega : 0 ≤ c)
    omega

private theorem pos_iff_of_equiv {a b : QRaw} (h : equiv a b) : 0 < a.num ↔ 0 < b.num := by
  unfold equiv at h
  constructor
  · intro hpos
    have hmul : 0 < b.num * a.den := by rw [← h]; exact Int.mul_pos hpos b.den_pos
    exact pos_of_mul_pos_left a.den_pos hmul
  · intro hpos
    have hmul : 0 < a.num * b.den := by rw [h]; exact Int.mul_pos hpos a.den_pos
    exact pos_of_mul_pos_left b.den_pos hmul

private theorem neg_iff_of_equiv {a b : QRaw} (h : equiv a b) : a.num < 0 ↔ b.num < 0 := by
  have hneg : equiv (neg a) (neg b) := neg_equiv h
  have hpos := pos_iff_of_equiv hneg
  simp only [neg] at hpos
  omega

theorem inv_equiv {a b : QRaw} (h : equiv a b) : equiv (inv a) (inv b) := by
  have hp := pos_iff_of_equiv h
  have hn := neg_iff_of_equiv h
  unfold inv equiv at *
  split
  · rename_i ha
    have hb : 0 < b.num := hp.mp ha
    simp only [hb, ↓reduceDIte]
    grind
  · rename_i ha
    have hb : ¬ (0 < b.num) := fun x => ha (hp.mpr x)
    simp only [hb, ↓reduceDIte]
    split
    · rename_i han
      have hbn : b.num < 0 := hn.mp han
      simp only [hbn, ↓reduceDIte]
      grind
    · rename_i han
      have hbn : ¬ (b.num < 0) := fun x => han (hn.mpr x)
      simp only [hbn, ↓reduceDIte]

theorem le_cancel_right {x y c : Int} (hc : 0 < c) (h : x * c ≤ y * c) : x ≤ y := by
  by_cases hle : x ≤ y
  · exact hle
  · have : 0 < (x - y) * c := Int.mul_pos (by omega) hc
    grind

theorem lt_cancel_right {x y c : Int} (hc : 0 < c) (h : x * c < y * c) : x < y := by
  by_cases hlt : x < y
  · exact hlt
  · have : 0 ≤ (x - y) * c := Int.mul_nonneg (by omega) (by omega)
    grind

theorem le_equiv {a₁ a₂ b₁ b₂ : QRaw} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    le a₁ b₁ ↔ le a₂ b₂ := by
  unfold le equiv at *
  have hpos1 : 0 < a₁.den * b₁.den := Int.mul_pos a₁.den_pos b₁.den_pos
  have hpos2 : 0 < a₂.den * b₂.den := Int.mul_pos a₂.den_pos b₂.den_pos
  have heq1 : (a₁.num * b₁.den) * (a₂.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
    calc (a₁.num * b₁.den) * (a₂.den * b₂.den)
        = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by grind
      _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
      _ = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by grind
  have heq2 : (b₁.num * a₁.den) * (a₂.den * b₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
    calc (b₁.num * a₁.den) * (a₂.den * b₂.den)
        = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by grind
      _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
      _ = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by grind
  constructor
  · intro h
    apply le_cancel_right hpos1
    have hmul : (a₁.num * b₁.den) * (a₂.den * b₂.den) ≤ (b₁.num * a₁.den) * (a₂.den * b₂.den) := by
      have : 0 ≤ (b₁.num * a₁.den - a₁.num * b₁.den) * (a₂.den * b₂.den) :=
        Int.mul_nonneg (by omega) (by omega)
      grind
    rw [← heq1, ← heq2]
    exact hmul
  · intro h
    apply le_cancel_right hpos2
    have hmul : (a₂.num * b₂.den) * (a₁.den * b₁.den) ≤ (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
      have : 0 ≤ (b₂.num * a₂.den - a₂.num * b₂.den) * (a₁.den * b₁.den) :=
        Int.mul_nonneg (by omega) (by omega)
      grind
    rw [heq1, heq2]
    exact hmul

theorem lt_equiv {a₁ a₂ b₁ b₂ : QRaw} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    lt a₁ b₁ ↔ lt a₂ b₂ := by
  have h1 := le_equiv ha hb
  have h2 := le_equiv hb ha
  unfold le lt at *
  omega

end QRaw

/-- Exact rational numbers `Q` as a quotient of `QRaw`. -/
def Q : Type := Quotient QRaw.instSetoid

namespace Q

def mk (n d : Int) (hd : 0 < d) : Q := Quotient.mk' ⟨n, d, hd⟩
def ofInt (n : Int) : Q := Quotient.mk' (QRaw.ofInt n)
def ofNat (n : Nat) : Q := ofInt (Int.ofNat n)

instance (n : Nat) : OfNat Q n where ofNat := ofNat n

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk' (QRaw.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QRaw.add_equiv ha hb))

def neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk' (QRaw.neg a))
    (fun _ _ ha => Quotient.sound (QRaw.neg_equiv ha))

def sub (a b : Q) : Q := add a (neg b)

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk' (QRaw.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QRaw.mul_equiv ha hb))

def inv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk' (QRaw.inv a))
    (fun _ _ ha => Quotient.sound (QRaw.inv_equiv ha))

def div (a b : Q) : Q := mul a (inv b)

def pow (a : Q) : Nat → Q
  | 0 => 1
  | n + 1 => mul a (pow a n)

def le : Q → Q → Prop :=
  Quotient.lift₂ QRaw.le (fun _ _ _ _ ha hb => propext (QRaw.le_equiv ha hb))

def lt : Q → Q → Prop :=
  Quotient.lift₂ QRaw.lt (fun _ _ _ _ ha hb => propext (QRaw.lt_equiv ha hb))

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩
instance : HPow Q Nat Q := ⟨pow⟩
instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

private def beqRaw (a b : QRaw) : Bool := decide (a.num * b.den = b.num * a.den)
private def bleRaw (a b : QRaw) : Bool := decide (a.num * b.den ≤ b.num * a.den)
private def bltRaw (a b : QRaw) : Bool := decide (a.num * b.den < b.num * a.den)

private def beqQ : Q → Q → Bool :=
  Quotient.lift₂ beqRaw (fun a₁ b₁ a₂ b₂ ha hb => by
    simp only [beqRaw]
    have hiff : a₁.num * b₁.den = b₁.num * a₁.den ↔ a₂.num * b₂.den = b₂.num * a₂.den := by
      constructor
      · intro h; exact QRaw.equiv_trans (QRaw.equiv_symm ha) (QRaw.equiv_trans h hb)
      · intro h; exact QRaw.equiv_trans ha (QRaw.equiv_trans h (QRaw.equiv_symm hb))
    exact decide_eq_decide.mpr hiff)

private def bleQ : Q → Q → Bool :=
  Quotient.lift₂ bleRaw (fun a₁ b₁ a₂ b₂ ha hb => by
    simp only [bleRaw]
    exact decide_eq_decide.mpr (QRaw.le_equiv ha hb))

private def bltQ : Q → Q → Bool :=
  Quotient.lift₂ bltRaw (fun a₁ b₁ a₂ b₂ ha hb => by
    simp only [bltRaw]
    exact decide_eq_decide.mpr (QRaw.lt_equiv ha hb))

instance : DecidableEq Q := fun a b =>
  match h : beqQ a b with
  | true => isTrue (by
      induction a using Quotient.ind with | _ r1 =>
      induction b using Quotient.ind with | _ r2 =>
      apply Quotient.sound
      show r1.num * r2.den = r2.num * r1.den
      change decide (r1.num * r2.den = r2.num * r1.den) = true at h
      exact of_decide_eq_true h)
  | false => isFalse (by
      intro heq
      induction a using Quotient.ind with | _ r1 =>
      induction b using Quotient.ind with | _ r2 =>
      have hrel : r1.num * r2.den = r2.num * r1.den := Quotient.exact heq
      change decide (r1.num * r2.den = r2.num * r1.den) = false at h
      exact of_decide_eq_false h hrel)

instance (a b : Q) : Decidable (a ≤ b) :=
  match h : bleQ a b with
  | true => isTrue (by
      induction a using Quotient.ind with | _ r1 =>
      induction b using Quotient.ind with | _ r2 =>
      change r1.num * r2.den ≤ r2.num * r1.den
      change decide (r1.num * r2.den ≤ r2.num * r1.den) = true at h
      exact of_decide_eq_true h)
  | false => isFalse (by
      induction a using Quotient.ind with | _ r1 =>
      induction b using Quotient.ind with | _ r2 =>
      change ¬ (r1.num * r2.den ≤ r2.num * r1.den)
      change decide (r1.num * r2.den ≤ r2.num * r1.den) = false at h
      exact of_decide_eq_false h)

instance (a b : Q) : Decidable (a < b) :=
  match h : bltQ a b with
  | true => isTrue (by
      induction a using Quotient.ind with | _ r1 =>
      induction b using Quotient.ind with | _ r2 =>
      change r1.num * r2.den < r2.num * r1.den
      change decide (r1.num * r2.den < r2.num * r1.den) = true at h
      exact of_decide_eq_true h)
  | false => isFalse (by
      induction a using Quotient.ind with | _ r1 =>
      induction b using Quotient.ind with | _ r2 =>
      change ¬ (r1.num * r2.den < r2.num * r1.den)
      change decide (r1.num * r2.den < r2.num * r1.den) = false at h
      exact of_decide_eq_false h)

-- Algebraic field laws
theorem add_comm (a b : Q) : a + b = b + a := by
  induction a using Quotient.ind with | _ r1 =>
  induction b using Quotient.ind with | _ r2 =>
  apply Quotient.sound; show QRaw.equiv _ _; unfold QRaw.equiv QRaw.add; grind

theorem add_assoc (a b c : Q) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind with | _ r1 =>
  induction b using Quotient.ind with | _ r2 =>
  induction c using Quotient.ind with | _ r3 =>
  apply Quotient.sound; show QRaw.equiv _ _; unfold QRaw.equiv QRaw.add; grind

theorem zero_add (a : Q) : (0 : Q) + a = a := by
  induction a using Quotient.ind with | _ r =>
  apply Quotient.sound; show QRaw.equiv _ _; unfold QRaw.equiv QRaw.add QRaw.ofInt; grind

theorem add_zero (a : Q) : a + (0 : Q) = a := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (a : Q) : a + (-a) = 0 := by
  induction a using Quotient.ind with | _ r =>
  apply Quotient.sound; show QRaw.equiv _ _; unfold QRaw.equiv QRaw.add QRaw.neg QRaw.ofInt; grind

theorem neg_add_cancel (a : Q) : (-a) + a = 0 := by
  rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl

theorem sub_self (a : Q) : a - a = 0 := add_neg_cancel a

theorem neg_neg (a : Q) : -(-a) = a := by
  induction a using Quotient.ind with | _ r =>
  apply Quotient.sound; show QRaw.equiv _ _; unfold QRaw.equiv QRaw.neg; grind

theorem neg_zero : -(0 : Q) = 0 := by
  apply Quotient.sound; show QRaw.equiv _ _; unfold QRaw.equiv QRaw.neg QRaw.ofInt; grind

theorem neg_add (a b : Q) : -(a + b) = (-a) + (-b) := by
  induction a using Quotient.ind with | _ r1 =>
  induction b using Quotient.ind with | _ r2 =>
  apply Quotient.sound; show QRaw.equiv _ _; unfold QRaw.equiv QRaw.add QRaw.neg; grind

theorem mul_comm (a b : Q) : a * b = b * a := by
  induction a using Quotient.ind with | _ r1 =>
  induction b using Quotient.ind with | _ r2 =>
  apply Quotient.sound; show QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul; grind

theorem mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind with | _ r1 =>
  induction b using Quotient.ind with | _ r2 =>
  induction c using Quotient.ind with | _ r3 =>
  apply Quotient.sound; show QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul; grind

theorem one_mul (a : Q) : (1 : Q) * a = a := by
  induction a using Quotient.ind with | _ r =>
  apply Quotient.sound; show QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul QRaw.ofInt; grind

theorem mul_one (a : Q) : a * (1 : Q) = a := by
  rw [mul_comm, one_mul]

theorem zero_mul (a : Q) : (0 : Q) * a = 0 := by
  induction a using Quotient.ind with | _ r =>
  apply Quotient.sound; show QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul QRaw.ofInt; grind

theorem mul_zero (a : Q) : a * (0 : Q) = 0 := by
  rw [mul_comm, zero_mul]

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ r1 =>
  induction b using Quotient.ind with | _ r2 =>
  induction c using Quotient.ind with | _ r3 =>
  apply Quotient.sound; show QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul QRaw.add; grind

theorem right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  induction a using Quotient.ind with | _ r1 =>
  induction b using Quotient.ind with | _ r2 =>
  apply Quotient.sound; show QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul QRaw.neg; grind

theorem neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (a b c : Q) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : Q) : (a - b) * c = a * c - b * c := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

theorem mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * inv a = 1 := by
  induction a using Quotient.ind with
  | _ r =>
    have hne : r.num ≠ 0 := by
      intro h0
      apply ha
      apply Quotient.sound
      show QRaw.equiv _ _
      unfold QRaw.equiv QRaw.ofInt
      simp [h0]
    apply Quotient.sound
    show QRaw.equiv _ _
    unfold QRaw.equiv QRaw.mul QRaw.inv QRaw.ofInt
    split
    · grind
    · split
      · grind
      · omega

theorem inv_mul_cancel {a : Q} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm, mul_inv_cancel ha]

theorem div_self {a : Q} (ha : a ≠ 0) : a / a = 1 := mul_inv_cancel ha

theorem div_one (a : Q) : a / 1 = a := by
  have : inv (1 : Q) = 1 := by
    apply Quotient.sound; show QRaw.equiv _ _; unfold QRaw.equiv QRaw.inv QRaw.ofInt; decide
  show a * inv 1 = a
  rw [this, mul_one]

theorem eq_zero_or_eq_zero_of_mul_eq_zero {a b : Q} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    calc b = 1 * b := (one_mul b).symm
      _ = (inv a * a) * b := by rw [inv_mul_cancel ha]
      _ = inv a * (a * b) := mul_assoc _ _ _
      _ = inv a * 0 := by rw [h]
      _ = 0 := mul_zero _

-- Order lemmas
theorem le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind with | _ r =>
  show r.num * r.den ≤ r.num * r.den
  omega

theorem le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  change a.num * b.den ≤ b.num * a.den at hab
  change b.num * c.den ≤ c.num * b.den at hbc
  change a.num * c.den ≤ c.num * a.den
  have h1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den := by
    have := Int.mul_nonneg (show 0 ≤ b.num * a.den - a.num * b.den by omega) (show 0 ≤ c.den by have := c.den_pos; omega)
    grind
  have h2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den := by
    have := Int.mul_nonneg (show 0 ≤ c.num * b.den - b.num * c.den by omega) (show 0 ≤ a.den by have := a.den_pos; omega)
    grind
  have h3 : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by grind
  exact QRaw.le_cancel_right b.den_pos h3

theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := by
  induction a using Quotient.ind with | _ r1 =>
  induction b using Quotient.ind with | _ r2 =>
  change r1.num * r2.den < r2.num * r1.den at h
  change r1.num * r2.den ≤ r2.num * r1.den
  omega

theorem lt_iff_le_and_ne {a b : Q} : a < b ↔ a ≤ b ∧ a ≠ b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change a.num * b.den < b.num * a.den ↔ a.num * b.den ≤ b.num * a.den ∧ Quotient.mk' a ≠ Quotient.mk' b
  constructor
  · intro h
    refine ⟨by omega, fun heq => ?_⟩
    have hrel : a.num * b.den = b.num * a.den := Quotient.exact heq
    omega
  · intro ⟨hle, hne⟩
    have hne' : a.num * b.den ≠ b.num * a.den := fun heq => hne (Quotient.sound heq)
    omega

theorem lt_trans {a b c : Q} (hab : a < b) (hbc : b < c) : a < c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  change a.num * b.den < b.num * a.den at hab
  change b.num * c.den < c.num * b.den at hbc
  change a.num * c.den < c.num * a.den
  have h1 : 0 < (b.num * a.den - a.num * b.den) * c.den := Int.mul_pos (by omega) c.den_pos
  have h2 : 0 < (c.num * b.den - b.num * c.den) * a.den := Int.mul_pos (by omega) a.den_pos
  have h3 : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by grind
  exact QRaw.lt_cancel_right b.den_pos h3

theorem sub_pos {a b : Q} : 0 < a - b ↔ b < a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change (0 : Int) * (a.den * b.den) < (a.num * b.den + (-b.num) * a.den) * 1 ↔ b.num * a.den < a.num * b.den
  grind

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change (0 : Int) * a.den < a.num * 1 at ha
  change (0 : Int) * b.den < b.num * 1 at hb
  change (0 : Int) * (a.den * b.den) < (a.num * b.num) * 1
  have := Int.mul_pos (show 0 < a.num by omega) (show 0 < b.num by omega)
  omega

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change (0 : Int) * a.den ≤ a.num * 1 at ha
  change (0 : Int) * b.den ≤ b.num * 1 at hb
  change (0 : Int) * (a.den * b.den) ≤ (a.num * b.num) * 1
  have := Int.mul_nonneg (show 0 ≤ a.num by omega) (show 0 ≤ b.num by omega)
  omega

theorem mul_nonpos_of_nonneg_of_nonpos {a b : Q} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change (0 : Int) * a.den ≤ a.num * 1 at ha
  change b.num * 1 ≤ (0 : Int) * b.den at hb
  change (a.num * b.num) * 1 ≤ (0 : Int) * (a.den * b.den)
  have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a.num by omega) (show b.num ≤ 0 by omega)
  omega

theorem neg_nonpos_of_nonneg {a : Q} (ha : 0 ≤ a) : -a ≤ 0 := by
  induction a using Quotient.ind with | _ a =>
  change (0 : Int) * a.den ≤ a.num * 1 at ha
  change (-a.num) * 1 ≤ (0 : Int) * a.den
  omega

theorem mul_lt_mul_of_pos_left {a b c : Q} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have h1 : 0 < b - a := sub_pos.mpr h
  have h2 : 0 < c * (b - a) := mul_pos hc h1
  rw [mul_sub] at h2
  exact sub_pos.mp h2

theorem mul_lt_mul_of_pos_right {a b c : Q} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem inv_pos {a : Q} (ha : 0 < a) : 0 < inv a := by
  induction a using Quotient.ind with | _ r =>
  change (0 : Int) * r.den < r.num * 1 at ha
  have hrpos : 0 < r.num := by omega
  change (0 : Int) * (QRaw.inv r).den < (QRaw.inv r).num * 1
  unfold QRaw.inv
  simp only [hrpos, ↓reduceDIte]
  have hden := r.den_pos
  omega

theorem pow_pos {a : Q} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => show (0 : Q) < 1 by decide
  | n + 1 => mul_pos ha (pow_pos ha n)

theorem pow_lt_pow_succ {a : Q} (ha0 : 0 < a) (ha1 : a < 1) (n : Nat) :
    a ^ (n + 1) < a ^ n := by
  show a * a ^ n < a ^ n
  have hpow : 0 < a ^ n := pow_pos ha0 n
  calc a * a ^ n < 1 * a ^ n := mul_lt_mul_of_pos_right ha1 hpow
    _ = a ^ n := one_mul _

theorem pow_strict_anti {a : Q} (ha0 : 0 < a) (ha1 : a < 1) :
    ∀ {m n : Nat}, m < n → a ^ n < a ^ m := by
  intro m n h
  induction h with
  | refl => exact pow_lt_pow_succ ha0 ha1 m
  | step _ ih => exact lt_trans (pow_lt_pow_succ ha0 ha1 _) ih

def half : Q := mk 1 2 (by omega)
def quarter : Q := mk 1 4 (by omega)
def threeQuarters : Q := mk 3 4 (by omega)

/-! ### Additional Ordered-Field & Finite-Sum Analysis Lemmas for Composable Security -/

theorem ofNat_zero : ofNat 0 = 0 := rfl
theorem ofNat_one : ofNat 1 = 1 := rfl

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  apply Quotient.sound; show QRaw.equiv _ _
  unfold QRaw.equiv QRaw.add QRaw.ofInt; grind

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  apply Quotient.sound; show QRaw.equiv _ _
  unfold QRaw.equiv QRaw.mul QRaw.ofInt; grind

theorem ofNat_pow (b n : Nat) : ofNat (b ^ n) = (ofNat b) ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, ofNat_mul, ih, mul_comm]
    rfl

theorem ofNat_nonneg (n : Nat) : (0 : Q) ≤ ofNat n := by
  change (0 : Int) * 1 ≤ (n : Int) * 1; omega

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : Q) < ofNat n := by
  change (0 : Int) * 1 < (n : Int) * 1
  omega

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n := by
  change (m : Int) * 1 ≤ (n : Int) * 1
  omega

theorem ofNat_ne_zero {n : Nat} (hn : 0 < n) : ofNat n ≠ 0 :=
  (lt_iff_le_and_ne.mp (ofNat_pos hn)).2.symm

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change a.num * b.den ≤ b.num * a.den ∨ b.num * a.den ≤ a.num * b.den
  omega

theorem le_antisymm {a b : Q} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change a.num * b.den ≤ b.num * a.den at hab
  change b.num * a.den ≤ a.num * b.den at hba
  apply Quotient.sound
  show a.num * b.den = b.num * a.den
  omega

theorem sub_nonneg {a b : Q} : 0 ≤ a - b ↔ b ≤ a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change (0 : Int) * (a.den * b.den) ≤ (a.num * b.den + (-b.num) * a.den) * 1 ↔ b.num * a.den ≤ a.num * b.den
  grind

theorem add_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  change (0 : Int) * x.den ≤ x.num * 1 at ha
  change (0 : Int) * y.den ≤ y.num * 1 at hb
  change (0 : Int) * (x.den * y.den) ≤ (x.num * y.den + y.num * x.den) * 1
  have hx := Int.mul_nonneg (show 0 ≤ x.num by omega) (show 0 ≤ y.den by have := y.den_pos; omega)
  have hy := Int.mul_nonneg (show 0 ≤ y.num by omega) (show 0 ≤ x.den by have := x.den_pos; omega)
  omega

theorem add_le_add {a b c d : Q} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have h1 : 0 ≤ b - a := sub_nonneg.mpr hab
  have h2 : 0 ≤ d - c := sub_nonneg.mpr hcd
  have hsum : 0 ≤ (b - a) + (d - c) := add_nonneg h1 h2
  have heq : (b + d) - (a + c) = (b - a) + (d - c) := by
    rw [sub_eq_add_neg, neg_add, sub_eq_add_neg, sub_eq_add_neg]
    rw [add_assoc, ← add_assoc d (-a) (-c), add_comm d (-a), add_assoc (-a) d (-c), ← add_assoc]
  exact sub_nonneg.mp (heq ▸ hsum)

theorem mul_le_mul_of_nonneg_left {a b c : Q} (hab : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h := mul_nonneg hc (sub_nonneg.mpr hab)
  rw [mul_sub] at h
  exact sub_nonneg.mp h

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left hab hc

theorem inv_nonneg {a : Q} (ha : 0 ≤ a) : 0 ≤ inv a := by
  by_cases h0 : a = 0
  · subst h0
    have : inv (0 : Q) = 0 := by
      apply Quotient.sound; show QRaw.equiv _ _; unfold QRaw.equiv QRaw.inv QRaw.ofInt QRaw.zero; decide
    rw [this]; exact le_refl 0
  · exact le_of_lt (inv_pos (lt_iff_le_and_ne.mpr ⟨ha, fun h => h0 h.symm⟩))

theorem div_le_div_of_nonneg_right {a b c : Q} (hab : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c :=
  mul_le_mul_of_nonneg_right hab (inv_nonneg hc)

theorem div_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b :=
  mul_nonneg ha (inv_nonneg hb)

theorem div_mul_cancel {a b : Q} (hb : b ≠ 0) : (a / b) * b = a := by
  show (a * inv b) * b = a
  rw [mul_assoc, inv_mul_cancel hb, mul_one]

theorem mul_div_cancel {a b : Q} (hb : b ≠ 0) : (a * b) / b = a := by
  show (a * b) * inv b = a
  rw [mul_assoc, mul_inv_cancel hb, mul_one]

theorem div_add_div_same (a b c : Q) : a / c + b / c = (a + b) / c :=
  (right_distrib a b (inv c)).symm

theorem div_mul_div (a b c d : Q) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / c) * (b / d) = (a * b) / (c * d) := by
  have hcd : c * d ≠ 0 := by
    intro h0
    rcases eq_zero_or_eq_zero_of_mul_eq_zero h0 with h | h
    · exact hc h
    · exact hd h
  have hinv : inv c * inv d = inv (c * d) := by
    have h1 : (c * d) * (inv c * inv d) = 1 := by
      calc (c * d) * (inv c * inv d)
          = (c * inv c) * (d * inv d) := by
              rw [mul_assoc, ← mul_assoc d (inv c) (inv d), mul_comm d (inv c),
                  mul_assoc (inv c) d (inv d), ← mul_assoc]
        _ = 1 * 1 := by rw [mul_inv_cancel hc, mul_inv_cancel hd]
        _ = 1 := one_mul 1
    calc inv c * inv d = 1 * (inv c * inv d) := (one_mul _).symm
      _ = (inv (c * d) * (c * d)) * (inv c * inv d) := by rw [inv_mul_cancel hcd]
      _ = inv (c * d) * ((c * d) * (inv c * inv d)) := mul_assoc _ _ _
      _ = inv (c * d) * 1 := by rw [h1]
      _ = inv (c * d) := mul_one _
  show (a * inv c) * (b * inv d) = (a * b) * inv (c * d)
  rw [← hinv, mul_assoc, ← mul_assoc (inv c) b (inv d), mul_comm (inv c) b,
      mul_assoc b (inv c) (inv d), ← mul_assoc]

theorem sq_nonneg (a : Q) : 0 ≤ a * a := by
  rcases le_total 0 a with h | h
  · exact mul_nonneg h h
  · have hn : 0 ≤ -a := by
      have := sub_nonneg.mpr h
      rwa [sub_eq_add_neg, zero_add] at this
    have hsq : (-a) * (-a) = a * a := by rw [neg_mul, mul_neg, neg_neg]
    rw [← hsq]
    exact mul_nonneg hn hn

theorem pow_nonneg {a : Q} (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ a ^ n
  | 0 => show (0 : Q) ≤ 1 by decide
  | n + 1 => mul_nonneg ha (pow_nonneg ha n)

theorem pow_add (a : Q) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction m with
  | zero => simp [Nat.zero_add]; show a ^ n = (1 : Q) * a ^ n; rw [one_mul]
  | succ k ih =>
    rw [Nat.succ_add]
    show a * a ^ (k + n) = (a * a ^ k) * a ^ n
    rw [ih, mul_assoc]

theorem pow_le_pow_of_le_one {a : Q} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ {m n : Nat}, m ≤ n → a ^ n ≤ a ^ m := by
  intro m n h
  induction h with
  | refl => exact le_refl _
  | step _ ih =>
    rename_i k _
    have hstep : a ^ (k + 1) ≤ a ^ k := by
      show a * a ^ k ≤ a ^ k
      calc a * a ^ k ≤ 1 * a ^ k := mul_le_mul_of_nonneg_right ha1 (pow_nonneg ha0 k)
        _ = a ^ k := one_mul _
    exact le_trans hstep ih

/-- Absolute value on `Q`. -/
def abs (a : Q) : Q := if 0 ≤ a then a else -a

theorem abs_nonneg (a : Q) : 0 ≤ abs a := by
  unfold abs
  split
  · assumption
  · rename_i h
    rcases le_total 0 a with h1 | h2
    · exact absurd h1 h
    · have := sub_nonneg.mpr h2
      rwa [sub_eq_add_neg, zero_add] at this

theorem le_abs_self (a : Q) : a ≤ abs a := by
  unfold abs
  split
  · exact le_refl a
  · rename_i h
    rcases le_total 0 a with h1 | h2
    · exact absurd h1 h
    · have hn : 0 ≤ -a := by
        have := sub_nonneg.mpr h2
        rwa [sub_eq_add_neg, zero_add] at this
      exact le_trans h2 hn

theorem neg_le_abs_self (a : Q) : -a ≤ abs a := by
  unfold abs
  split
  · rename_i h
    exact le_trans (neg_nonpos_of_nonneg h) h
  · exact le_refl (-a)

theorem abs_le {a b : Q} (h1 : a ≤ b) (h2 : -a ≤ b) : abs a ≤ b := by
  unfold abs
  split
  · exact h1
  · exact h2

theorem abs_neg (a : Q) : abs (-a) = abs a := by
  apply le_antisymm
  · apply abs_le
    · exact neg_le_abs_self a
    · rw [neg_neg]; exact le_abs_self a
  · apply abs_le
    · have := neg_le_abs_self (-a); rwa [neg_neg] at this
    · exact le_abs_self (-a)

theorem abs_sub_comm (a b : Q) : abs (a - b) = abs (b - a) := by
  have h : -(a - b) = b - a := by
    rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
  rw [← h, abs_neg]

theorem abs_zero : abs 0 = 0 := by
  unfold abs; simp [le_refl]

theorem abs_of_nonneg {a : Q} (ha : 0 ≤ a) : abs a = a := by
  unfold abs; simp [ha]

theorem abs_sq (a : Q) : abs a * abs a = a * a := by
  unfold abs
  split
  · rfl
  · rw [neg_mul, mul_neg, neg_neg]

theorem abs_add_le (a b : Q) : abs (a + b) ≤ abs a + abs b := by
  apply abs_le
  · exact add_le_add (le_abs_self a) (le_abs_self b)
  · rw [neg_add]
    exact add_le_add (neg_le_abs_self a) (neg_le_abs_self b)

theorem abs_sub_le (a b c : Q) : abs (a - c) ≤ abs (a - b) + abs (b - c) := by
  have heq : a - c = (a - b) + (b - c) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-b) b (-c),
        neg_add_cancel, zero_add]
  rw [heq]
  exact abs_add_le (a - b) (b - c)

/-- Finite sum of rational numbers in a list. -/
def sumQ : List Q → Q
  | [] => 0
  | a :: t => a + sumQ t

theorem sumQ_nil : sumQ [] = 0 := rfl
theorem sumQ_cons (a : Q) (t : List Q) : sumQ (a :: t) = a + sumQ t := rfl

theorem sumQ_append (l₁ l₂ : List Q) : sumQ (l₁ ++ l₂) = sumQ l₁ + sumQ l₂ := by
  induction l₁ with
  | nil => simp [sumQ, zero_add]
  | cons a t ih => simp [sumQ, ih, add_assoc]

theorem sumQ_map_add {α : Type} (l : List α) (f g : α → Q) :
    sumQ (l.map fun x => f x + g x) = sumQ (l.map f) + sumQ (l.map g) := by
  induction l with
  | nil => simp [sumQ, zero_add]
  | cons a t ih =>
    simp only [List.map_cons, sumQ, ih]
    rw [add_assoc, ← add_assoc (g a), add_comm (g a) (sumQ (t.map f)), add_assoc (sumQ (t.map f)), ← add_assoc]

theorem sumQ_map_sub {α : Type} (l : List α) (f g : α → Q) :
    sumQ (l.map fun x => f x - g x) = sumQ (l.map f) - sumQ (l.map g) := by
  induction l with
  | nil => simp [sumQ, sub_self]
  | cons a t ih =>
    simp only [List.map_cons, sumQ]
    rw [ih]
    simp only [sub_eq_add_neg, neg_add]
    rw [add_assoc, ← add_assoc (-g a), add_comm (-g a) (sumQ (t.map f)), add_assoc (sumQ (t.map f)), ← add_assoc]

theorem sumQ_map_mul_left {α : Type} (l : List α) (c : Q) (f : α → Q) :
    sumQ (l.map fun x => c * f x) = c * sumQ (l.map f) := by
  induction l with
  | nil => simp [sumQ, mul_zero]
  | cons a t ih => simp [sumQ, ih, left_distrib]

theorem sumQ_map_mul_right {α : Type} (l : List α) (f : α → Q) (c : Q) :
    sumQ (l.map fun x => f x * c) = sumQ (l.map f) * c := by
  induction l with
  | nil => simp [sumQ, zero_mul]
  | cons a t ih => simp [sumQ, ih, right_distrib]

theorem sumQ_map_const {α : Type} (l : List α) (c : Q) :
    sumQ (l.map fun _ => c) = ofNat l.length * c := by
  induction l with
  | nil => simp [sumQ, ofNat_zero, zero_mul]
  | cons a t ih =>
    simp only [List.map_cons, sumQ, ih, List.length_cons, ofNat_add, ofNat_one, right_distrib, one_mul, add_comm]

theorem sumQ_nonneg {α : Type} (l : List α) (f : α → Q) (hf : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ sumQ (l.map f) := by
  induction l with
  | nil => exact le_refl 0
  | cons a t ih =>
    simp only [List.map_cons, sumQ]
    exact add_nonneg (hf a (List.mem_cons_self ..)) (ih (fun x hx => hf x (List.mem_cons_of_mem a hx)))

theorem sumQ_le_sumQ {α : Type} (l : List α) (f g : α → Q) (h : ∀ x ∈ l, f x ≤ g x) :
    sumQ (l.map f) ≤ sumQ (l.map g) := by
  induction l with
  | nil => exact le_refl 0
  | cons a t ih =>
    simp only [List.map_cons, sumQ]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem sumQ_map_congr {α : Type} (l : List α) {f g : α → Q} (h : ∀ x ∈ l, f x = g x) :
    sumQ (l.map f) = sumQ (l.map g) := by
  congr 1
  exact List.map_congr_left h

theorem sumQ_abs_le {α : Type} (l : List α) (f : α → Q) :
    abs (sumQ (l.map f)) ≤ sumQ (l.map fun x => abs (f x)) := by
  induction l with
  | nil => simp [sumQ, abs_zero, le_refl]
  | cons a t ih =>
    simp only [List.map_cons, sumQ]
    exact le_trans (abs_add_le _ _) (add_le_add (le_refl _) ih)

theorem sumQ_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Q) :
    sumQ (la.map fun a => sumQ (lb.map fun b => f a b)) =
    sumQ (lb.map fun b => sumQ (la.map fun a => f a b)) := by
  induction la with
  | nil =>
    simp only [List.map_nil, sumQ]
    have h0 : ∀ l : List β, sumQ (l.map fun _ => (0 : Q)) = 0 := by
      intro l; rw [sumQ_map_const, mul_zero]
    rw [h0]
  | cons a rest ih =>
    simp only [List.map_cons, sumQ, ih]
    rw [← sumQ_map_add]

theorem sumQ_map_flatMap {α β : Type} (la : List α) (f : α → List β) (g : β → Q) :
    sumQ ((la.flatMap f).map g) = sumQ (la.map fun a => sumQ ((f a).map g)) := by
  induction la with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.map_append, sumQ_append, List.map_cons, sumQ, ih]

/--
  **EXACT CAUCHY–SCHWARZ INEQUALITY OVER ℚ**:
  For EVERY finite list `l : List Q`, `(∑ x)² ≤ |l| · ∑ x²`.
-/
theorem cauchy_schwarz_sumQ (l : List Q) :
    sumQ l * sumQ l ≤ ofNat l.length * sumQ (l.map fun x => x * x) := by
  induction l with
  | nil =>
    simp [sumQ, ofNat_zero, zero_mul, le_refl]
  | cons a t ih =>
    let S := sumQ t
    let Q2 := sumQ (t.map fun x => x * x)
    have hdiff_nonneg : 0 ≤ sumQ (t.map fun x => (a - x) * (a - x)) :=
      sumQ_nonneg t (fun x => (a - x) * (a - x)) (fun x _ => sq_nonneg (a - x))
    have hexpand : sumQ (t.map fun x => (a - x) * (a - x)) =
        ofNat t.length * (a * a) - (2 : Q) * a * S + Q2 := by
      have hterm : ∀ x : Q, (a - x) * (a - x) = (a * a - (2 : Q) * a * x) + x * x := by
        intro x
        induction a using Quotient.ind with | _ a =>
        induction x using Quotient.ind with | _ x =>
        apply Quotient.sound
        show QRaw.equiv _ _
        unfold QRaw.equiv QRaw.add QRaw.mul QRaw.neg QRaw.ofInt
        grind
      rw [sumQ_map_congr t (fun x _ => hterm x)]
      rw [sumQ_map_add, sumQ_map_sub, sumQ_map_const, sumQ_map_mul_left]
      have hid : sumQ (t.map fun x => x) = S := by
        change sumQ (t.map id) = sumQ t
        rw [List.map_id]
      rw [hid]
    rw [hexpand] at hdiff_nonneg
    have hih_nonneg : 0 ≤ ofNat t.length * Q2 - S * S := sub_nonneg.mpr ih
    have hsum_nonneg : 0 ≤ (ofNat t.length * (a * a) - (2 : Q) * a * S + Q2) +
                           (ofNat t.length * Q2 - S * S) :=
      add_nonneg hdiff_nonneg hih_nonneg
    have hfinal_eq :
        ofNat (a :: t).length * sumQ ((a :: t).map fun x => x * x) - sumQ (a :: t) * sumQ (a :: t) =
        (ofNat t.length * (a * a) - (2 : Q) * a * S + Q2) + (ofNat t.length * Q2 - S * S) := by
      simp only [List.length_cons, List.map_cons, sumQ, ofNat_add, ofNat_one]
      show (ofNat t.length + 1) * (a * a + Q2) - (a + S) * (a + S) =
           (ofNat t.length * (a * a) - (2 : Q) * a * S + Q2) + (ofNat t.length * Q2 - S * S)
      generalize ofNat t.length = k
      induction k using Quotient.ind with | _ k =>
      induction a using Quotient.ind with | _ a =>
      induction S using Quotient.ind with | _ S =>
      induction Q2 using Quotient.ind with | _ Q2 =>
      apply Quotient.sound
      show QRaw.equiv _ _
      unfold QRaw.equiv QRaw.add QRaw.mul QRaw.neg QRaw.ofInt
      grind
    exact sub_nonneg.mp (hfinal_eq ▸ hsum_nonneg)

end Q
end VerifiedQKD

