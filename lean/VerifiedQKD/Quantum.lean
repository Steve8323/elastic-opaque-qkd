/-
  VerifiedQKD.Quantum
  Exact quantum mechanics of BB84 qubits over Q(√2):
    - Single-qubit and two-qubit Hilbert spaces with inner products and tensor products
    - BB84 Z-basis (|0⟩, |1⟩) and X-basis (|+⟩, |−⟩) states
    - Orthonormality, Mutually Unbiased Bases (MUB), and Born measurement completeness
    - Wootters-Zurek No-Cloning Theorem (general & specialized to BB84)
    - Information-Disturbance Tradeoff: zero disturbance on Z and X bases forces
      Eve's ancilla state to be completely independent of Alice's secret bit!
-/
import VerifiedQKD.QSqrt2

namespace VerifiedQKD

/-- BB84 measurement/preparation basis: rectilinear (`Z`) or diagonal (`X`). -/
inductive Basis where
  | Z
  | X
deriving DecidableEq, Repr

/-- Single-qubit state `α|0⟩ + β|1⟩` in the BB84 real plane over `Q(√2)`. -/
@[ext]
structure Qubit where
  c0 : QSqrt2
  c1 : QSqrt2
deriving DecidableEq

/-- Two-qubit state `c00|00⟩ + c01|01⟩ + c10|10⟩ + c11|11⟩` over `Q(√2)`. -/
@[ext]
structure TwoQubit where
  c00 : QSqrt2
  c01 : QSqrt2
  c10 : QSqrt2
  c11 : QSqrt2
deriving DecidableEq

namespace Quantum

/-- Inner product `⟨ψ|φ⟩` on single-qubit states. -/
def inner (ψ φ : Qubit) : QSqrt2 :=
  ψ.c0 * φ.c0 + ψ.c1 * φ.c1

/-- Inner product `⟨Ψ|Φ⟩` on two-qubit states. -/
def inner2 (Ψ Φ : TwoQubit) : QSqrt2 :=
  Ψ.c00 * Φ.c00 + Ψ.c01 * Φ.c01 + Ψ.c10 * Φ.c10 + Ψ.c11 * Φ.c11

/-- Tensor product `|ψ⟩ ⊗ |φ⟩`. -/
def tensor (ψ φ : Qubit) : TwoQubit where
  c00 := ψ.c0 * φ.c0
  c01 := ψ.c0 * φ.c1
  c10 := ψ.c1 * φ.c0
  c11 := ψ.c1 * φ.c1

/-- Tensor product inner product factorization: `⟨ψ₁⊗φ₁ | ψ₂⊗φ₂⟩ = ⟨ψ₁|ψ₂⟩ · ⟨φ₁|φ₂⟩`. -/
theorem inner2_tensor (ψ₁ φ₁ ψ₂ φ₂ : Qubit) :
    inner2 (tensor ψ₁ φ₁) (tensor ψ₂ φ₂) = inner ψ₁ ψ₂ * inner φ₁ φ₂ := by
  unfold inner2 tensor inner
  simp only [QSqrt2.left_distrib, QSqrt2.right_distrib]
  have rearrange (a b c d : QSqrt2) : (a * b) * (c * d) = (a * c) * (b * d) := by
    rw [QSqrt2.mul_assoc, ← QSqrt2.mul_assoc b c d, QSqrt2.mul_comm b c,
        QSqrt2.mul_assoc c b d, ← QSqrt2.mul_assoc]
  rw [rearrange ψ₁.c0 φ₁.c0 ψ₂.c0 φ₂.c0,
      rearrange ψ₁.c0 φ₁.c1 ψ₂.c0 φ₂.c1,
      rearrange ψ₁.c1 φ₁.c0 ψ₂.c1 φ₂.c0,
      rearrange ψ₁.c1 φ₁.c1 ψ₂.c1 φ₂.c1]
  simp only [QSqrt2.add_assoc]
  congr 1
  rw [← QSqrt2.add_assoc, QSqrt2.add_comm (ψ₁.c0 * ψ₂.c0 * (φ₁.c1 * φ₂.c1)), QSqrt2.add_assoc]

/-- Born rule measurement probability `P(φ | ψ) = |⟨φ|ψ⟩|^2`. -/
def bornProb (ψ φ : Qubit) : QSqrt2 :=
  let ip := inner φ ψ
  ip * ip

/-- BB84 rectilinear and diagonal basis states. -/
def ket0 : Qubit := ⟨1, 0⟩
def ket1 : Qubit := ⟨0, 1⟩
def ketPlus : Qubit := ⟨QSqrt2.invSqrt2, QSqrt2.invSqrt2⟩
def ketMinus : Qubit := ⟨QSqrt2.invSqrt2, -QSqrt2.invSqrt2⟩

/-- Prepare the BB84 qubit state for `(basis, bit)`. -/
def bb84State : Basis → Bool → Qubit
  | Basis.Z, false => ket0
  | Basis.Z, true  => ket1
  | Basis.X, false => ketPlus
  | Basis.X, true  => ketMinus

/-- All 4 BB84 states are unit-normalized (`⟨ψ|ψ⟩ = 1`). -/
theorem bb84_normalized (b : Basis) (x : Bool) :
    inner (bb84State b x) (bb84State b x) = 1 := by
  cases b <;> cases x <;> decide

/-- Opposite bit states within the same BB84 basis are orthogonal (`⟨ψ_0|ψ_1⟩ = 0`). -/
theorem bb84_orthogonal (b : Basis) :
    inner (bb84State b false) (bb84State b true) = 0 := by
  cases b <;> decide

/-- BB84 completeness: matching preparation & measurement bases yield deterministic recovery. -/
theorem bb84_matching_basis_prob (b : Basis) (x y : Bool) :
    bornProb (bb84State b x) (bb84State b y) = if x = y then 1 else 0 := by
  cases b <;> cases x <;> cases y <;> decide

/-- Mutually Unbiased Bases (MUB): mismatched bases yield exact `1/2` measurement probability. -/
theorem bb84_mismatched_basis_prob (b₁ b₂ : Basis) (hneq : b₁ ≠ b₂) (x y : Bool) :
    bornProb (bb84State b₁ x) (bb84State b₂ y) = QSqrt2.ofQ Q.half := by
  cases b₁ <;> cases b₂
  · exact absurd rfl hneq
  · cases x <;> cases y <;> decide
  · cases x <;> cases y <;> decide
  · exact absurd rfl hneq

/-- Exact rational Born probability `P(b₂, y | b₁, x)` extracted from the quantum inner product. -/
def bb84ProbQ (b₁ : Basis) (x : Bool) (b₂ : Basis) (y : Bool) : Q :=
  (bornProb (bb84State b₁ x) (bb84State b₂ y)).a

theorem bb84ProbQ_exact (b₁ : Basis) (x : Bool) (b₂ : Basis) (y : Bool) :
    bornProb (bb84State b₁ x) (bb84State b₂ y) = QSqrt2.ofQ (bb84ProbQ b₁ x b₂ y) := by
  cases b₁ <;> cases x <;> cases b₂ <;> cases y <;> decide

theorem bb84ProbQ_match (b : Basis) (x y : Bool) :
    bb84ProbQ b x b y = if x = y then 1 else 0 := by
  cases b <;> cases x <;> cases y <;> decide

theorem bb84ProbQ_mismatch {b₁ b₂ : Basis} (h : b₁ ≠ b₂) (x y : Bool) :
    bb84ProbQ b₁ x b₂ y = Q.half := by
  cases b₁ <;> cases b₂
  · exact absurd rfl h
  · cases x <;> cases y <;> decide
  · cases x <;> cases y <;> decide
  · exact absurd rfl h

/-! ### Wootters–Zurek No-Cloning Theorem (1982) -/

/-- A quantum evolution on two qubits preserves inner products (isometry / unitary). -/
def PreservesInner (U : TwoQubit → TwoQubit) : Prop :=
  ∀ Ψ Φ : TwoQubit, inner2 (U Ψ) (U Φ) = inner2 Ψ Φ

/--
  **General No-Cloning Theorem (Wootters–Zurek 1982)**:
  No inner-product-preserving quantum evolution `U` can clone two non-orthogonal,
  non-identical states `ψ, φ` (i.e. `⟨ψ|φ⟩ ≠ 0` and `⟨ψ|φ⟩ ≠ 1`) using a normalized
  blank register `e`.
-/
theorem no_cloning_general
    (ψ φ e : Qubit)
    (he : inner e e = 1)
    (h_nonorth : inner ψ φ ≠ 0)
    (h_distinct : inner ψ φ ≠ 1) :
    ¬ ∃ (U : TwoQubit → TwoQubit),
        PreservesInner U ∧
        U (tensor ψ e) = tensor ψ ψ ∧
        U (tensor φ e) = tensor φ φ := by
  rintro ⟨U, hU, hcloneψ, hcloneφ⟩
  have h1 : inner2 (U (tensor ψ e)) (U (tensor φ e)) = inner2 (tensor ψ e) (tensor φ e) :=
    hU (tensor ψ e) (tensor φ e)
  rw [hcloneψ, hcloneφ, inner2_tensor, inner2_tensor, he, QSqrt2.mul_one] at h1
  rcases QSqrt2.eq_zero_or_eq_one_of_sq_eq_self h1 with h0 | h1'
  · exact h_nonorth h0
  · exact h_distinct h1'

/--
  **BB84 No-Cloning Theorem**:
  No unitary/isometric quantum machine can clone the BB84 states `|0⟩` and `|+⟩`.
  Consequently, an eavesdropper cannot duplicate unknown single photons in flight.
-/
theorem no_cloning_bb84 (e : Qubit) (he : inner e e = 1) :
    ¬ ∃ (U : TwoQubit → TwoQubit),
        PreservesInner U ∧
        U (tensor ket0 e) = tensor ket0 ket0 ∧
        U (tensor ketPlus e) = tensor ketPlus ketPlus := by
  apply no_cloning_general ket0 ketPlus e he
  · decide
  · decide

/-! ### Information–Disturbance Tradeoff (Zero Disturbance ⇒ Zero Eve Information) -/

/--
  Eve's finite-dimensional ancilla Hilbert space of arbitrary dimension `d` over `Q(√2)`.
  A joint Bob–Eve state `|0⟩ ⊗ |e₀⟩ + |1⟩ ⊗ |e₁⟩` is represented by `(e₀, e₁)`.
-/
abbrev EnvState (d : Nat) := Fin d → QSqrt2

def envScale {d : Nat} (c : QSqrt2) (v : EnvState d) : EnvState d :=
  fun i => c * v i

def envAdd {d : Nat} (u v : EnvState d) : EnvState d :=
  fun i => u i + v i

def envZero (d : Nat) : EnvState d :=
  fun _ => 0

/--
  A linear quantum interaction `V` between Alice's single-photon qubit and Eve's
  arbitrary `d`-dimensional ancilla system maps `|ψ⟩` to `|0⟩⊗(V ψ).1 + |1⟩⊗(V ψ).2`.
-/
structure EveInteraction (d : Nat) where
  act : Qubit → EnvState d × EnvState d
  linear_comb : ∀ (a b : QSqrt2) (ψ φ : Qubit),
    act ⟨a * ψ.c0 + b * φ.c0, a * ψ.c1 + b * φ.c1⟩ =
      (envAdd (envScale a (act ψ).1) (envScale b (act φ).1),
       envAdd (envScale a (act ψ).2) (envScale b (act φ).2))

/--
  **Information–Disturbance Theorem for BB84**:
  Suppose Eve interacts linearly with a single BB84 photon via ANY `d`-dimensional
  quantum probe `V` and introduces **zero disturbance** on `|0⟩`, `|1⟩`, and `|+⟩`:
    - `V |0⟩ = |0⟩ ⊗ |e₀⟩`
    - `V |1⟩ = |1⟩ ⊗ |e₁⟩`
    - `V |+⟩ = |+⟩ ⊗ |e₊⟩`
  Then necessarily `|e₀⟩ = |e₁⟩ = |e₊⟩`!
  Eve's ancilla ends up in the EXACT SAME state whether Alice sent `0` or `1`,
  meaning Eve gains **zero information** without disturbing the photon.
-/
theorem info_disturbance_tradeoff {d : Nat} (V : EveInteraction d)
    (e0 e1 ePlus : EnvState d)
    (h0 : V.act ket0 = (e0, envZero d))
    (h1 : V.act ket1 = (envZero d, e1))
    (hPlus : V.act ketPlus = (envScale QSqrt2.invSqrt2 ePlus, envScale QSqrt2.invSqrt2 ePlus)) :
    e0 = e1 ∧ e0 = ePlus := by
  have hketPlus_decomp :
      ketPlus = ⟨QSqrt2.invSqrt2 * ket0.c0 + QSqrt2.invSqrt2 * ket1.c0,
                 QSqrt2.invSqrt2 * ket0.c1 + QSqrt2.invSqrt2 * ket1.c1⟩ := by
    ext <;> decide
  have hlin := V.linear_comb QSqrt2.invSqrt2 QSqrt2.invSqrt2 ket0 ket1
  rw [← hketPlus_decomp, h0, h1, hPlus] at hlin
  have hfst : envScale QSqrt2.invSqrt2 ePlus =
      envAdd (envScale QSqrt2.invSqrt2 e0) (envScale QSqrt2.invSqrt2 (envZero d)) :=
    congrArg Prod.fst hlin
  have hsnd : envScale QSqrt2.invSqrt2 ePlus =
      envAdd (envScale QSqrt2.invSqrt2 (envZero d)) (envScale QSqrt2.invSqrt2 e1) :=
    congrArg Prod.snd hlin
  have he0_eq : e0 = ePlus := by
    funext i
    have hi := congrFun hfst i
    simp only [envScale, envAdd, envZero, QSqrt2.mul_zero, QSqrt2.add_zero] at hi
    exact (QSqrt2.mul_left_cancel QSqrt2.invSqrt2_ne_zero hi).symm
  have he1_eq : e1 = ePlus := by
    funext i
    have hi := congrFun hsnd i
    simp only [envScale, envAdd, envZero, QSqrt2.mul_zero, QSqrt2.zero_add] at hi
    exact (QSqrt2.mul_left_cancel QSqrt2.invSqrt2_ne_zero hi).symm
  exact ⟨he0_eq.trans he1_eq.symm, he0_eq⟩

end Quantum
end VerifiedQKD
