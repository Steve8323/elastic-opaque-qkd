/-
  VerifiedQKD.StatefulCursor
  BIG-4 FORMAL-VERIFICATION UPGRADES FOR VERIFIEDQKD v4:
    1. **Stateful Adaptive-Cursor Multi-Block Security** (closing the reactive cursor-offset
       leakage & epoch-scaling vs PA-block-scaling reviewer objection):
       - Models a continuous stream of `R` independent privacy-amplified QKD blocks
         (`blockSize` bits each, `tvDist (K_blk r) (uniformDist blockSize) ≤ epsPA`)
         concatenated into a single flat key reservoir of `blockSize * R` bits
         (`meshJointDist R K_blk`).
       - Slices the reservoir dynamically using an **actual stateful `BitKeyCursor`** whose
         bit offset `pos(t)` depends on **all secret prior message lengths** (`1` bit for
         chaff, `1 + h + |m|` bits for real `m`) under a **fully adaptive adversary**
         `Adv : (t : Nat) → History t → Option (MsgLe B)` choosing each slot's input based
         on ALL previously observed wire ciphertexts.
       - Proves:
         * `stateful_adaptive_cursor_exact_indist`: Exact `Δ_TV = 0` between ANY two
           budget-respecting adaptive strategies under uniform reservoir keys — ZERO
           adaptive cursor-offset leakage!
         * `stateful_adaptive_cursor_block_bound`: `Δ_TV ≤ 2 * R * epsPA` across ALL `T`
           adaptive slots — scaling strictly with PA blocks consumed `R`, NOT epochs `T`!
         * `block_bound_strictly_tighter_than_epoch_bound`: Strict tightening
           `2 * R * epsPA < 2 * T * epsPA` whenever `R < T` and `epsPA > 0`, plus a concrete
           65,536-epoch / 1-block witness (`65,536×` tighter, `> 60,000×`).
         * `blackout_resync_wastage_bound`: Under an active adversary forcing `k` hard
           blackouts on fixed-stride slabs of size `E_cap`, total wasted tail bits are
           `≤ k * E_cap` with strictly disjoint key slices (zero reuse).
    2. **Dual-Fallback PQ-Hybrid Everlasting Traffic-Hiding (`HybridElastic`)**:
       - Defines `hybridElasticEncryptFlat`: XORs a free shared computational/PQC keystream
         `s_pqc : Fin (1 + h + B) → Bool` onto `elasticEncryptFlat` (burning 0 extra QKD bits).
       - Proves ALL 4 dual-fallback theorems:
         * `hybrid_elastic_roundtrip`: Exact lossless decryption given `(k_qkd, s_pqc)`.
         * `hybrid_chaff_zero_extra_qkd_bits`: Chaff burns strictly `1` shared QKD encryption
           bit (0 extra QKD bits + exact semantic invariance under flipping unused QKD bits).
         * `hybrid_elastic_it_fallback`: Everlasting IT traffic-hiding (`≤ 2 * epsPA`, exact `0`
           for ideal QKD) survives total break of PQC (ANY fixed/Eve-known `s_pqc`)!
         * `hybrid_elastic_pqc_fallback`: Computational traffic-hiding (`≤ 2 * epsPQC`, exact
           `0` for ideal stream) survives total compromise of BOTH QKD AND local QRNG!

  Pure Lean 4.36.0, Zero Mathlib, Zero `sorry`, Zero Custom Axioms, Zero `native_decide`.
-/
import VerifiedQKD.MeshOpaque

namespace VerifiedQKD
namespace StatefulCursor

open VerifiedQKD.Q
open VerifiedQKD.PrivacyAmplification
open VerifiedQKD.ReconciliationAndOTP
open VerifiedQKD.OpaqueFrame
open VerifiedQKD.CompactOpaque
open VerifiedQKD.LeftoverHash
open VerifiedQKD.ComposableSecurity
open VerifiedQKD.ElasticOpaque
open VerifiedQKD.ResilientElastic
open VerifiedQKD.MeshOpaque

/-! ### Part 0: General Bit-Vector & Pushforward Utilities -/

private theorem slot_index_lt {w T : Nat} (s : Fin T) (i : Fin w) :
    w * s.val + i.val < w * T := by
  have hs : s.val + 1 ≤ T := s.isLt
  have hmul : w * (s.val + 1) ≤ w * T := Nat.mul_le_mul_left w hs
  rw [Nat.mul_succ] at hmul
  have hi : i.val < w := i.isLt
  omega

private theorem prefix_index_lt {w t T : Nat} (ht : t ≤ T) (i : Fin (w * t)) :
    i.val < w * T :=
  Nat.lt_of_lt_of_le i.isLt (Nat.mul_le_mul_left w ht)

private theorem sumQ_filter_eq_ind {α : Type} (l : List α) (p : α → Bool) (f : α → Q) :
    sumQ ((l.filter p).map f) = sumQ (l.map fun x => if p x then f x else 0) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, List.map_cons]
    cases h : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, sumQ, Q.zero_add, ih]
    · simp only [↓reduceIte, List.map_cons, sumQ, ih]

private theorem sumQ_ind_unique {α : Type} [DecidableEq α]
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
        have aux : ∀ u : List α, target ∉ u → sumQ (u.map fun y => if target = y then c else 0) = 0 := by
          intro u hnu
          induction u with
          | nil => rfl
          | cons b r ihr =>
            have hne : target ≠ b := fun h => hnu (h ▸ List.mem_cons_self ..)
            have hnr : target ∉ r := fun h => hnu (List.mem_cons_of_mem b h)
            simp [hne, sumQ, ihr hnr, Q.zero_add]
        exact aux rest hndc.1
      simp [hrest0, Q.add_zero]
    · have hmem' : target ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact absurd rfl hta
        · exact hr
      simp [hta, ih hndc.2 hmem', Q.zero_add]

/-- Exact pushforward composition: `(pushforward (g ∘ f) D).prob z = (pushforward g (pushforward f D)).prob z`. -/
theorem pushforward_comp_prob {k m r : Nat}
    (f : (Fin k → Bool) → (Fin m → Bool))
    (g : (Fin m → Bool) → (Fin r → Bool))
    (D : BitDist k) (z : Fin r → Bool) :
    (pushforward (fun x => g (f x)) D).prob z =
      (pushforward g (pushforward f D)).prob z := by
  change sumQ (((allVecs k).filter (fun x => decide (g (f x) = z))).map D.prob) =
         sumQ (((allVecs m).filter (fun y => decide (g y = z))).map
           (fun y => sumQ (((allVecs k).filter (fun x => decide (f x = y))).map D.prob)))
  rw [sumQ_filter_eq_ind, sumQ_filter_eq_ind]
  have hinner : ∀ y : Fin m → Bool,
      (if decide (g y = z) then sumQ (((allVecs k).filter (fun x => decide (f x = y))).map D.prob) else 0) =
      sumQ ((allVecs k).map fun x => if f x = y then (if g y = z then D.prob x else 0) else 0) := by
    intro y
    by_cases hgy : g y = z
    · simp only [hgy, decide_true, ↓reduceIte]
      rw [sumQ_filter_eq_ind]
      apply sumQ_map_congr
      intro x _
      by_cases hfx : f x = y <;> simp [hfx]
    · simp only [hgy, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h0 : sumQ ((allVecs k).map fun x => if f x = y then (0 : Q) else 0) = 0 := by
        have hc : sumQ ((allVecs k).map fun x => if f x = y then (0 : Q) else 0) =
                  sumQ ((allVecs k).map fun _ => (0 : Q)) := by
          apply sumQ_map_congr; intro x _; split <;> rfl
        rw [hc, sumQ_map_const, Q.mul_zero]
      exact h0.symm
  rw [sumQ_map_congr _ (fun y _ => hinner y), sumQ_swap]
  apply sumQ_map_congr
  intro x _
  have hmatch : ∀ y : Fin m → Bool,
      (if f x = y then (if g y = z then D.prob x else 0) else 0) =
      (if f x = y then (if g (f x) = z then D.prob x else 0) else 0) := by
    intro y
    by_cases h : f x = y
    · subst h; rfl
    · simp [h]
  rw [sumQ_map_congr _ (fun y _ => hmatch y)]
  rw [sumQ_ind_unique (allVecs m) (f x) (allVecs_nodup m) (mem_allVecs _) _]
  by_cases hg : g (f x) = z <;> simp [hg]

private theorem xorVec_comm {k : Nat} (a b : Fin k → Bool) : xorVec a b = xorVec b a := by
  funext i; unfold xorVec; cases a i <;> cases b i <;> rfl

private theorem xorVec_cancel_right {k : Nat} (a b : Fin k → Bool) : xorVec (xorVec a b) b = a := by
  funext i; unfold xorVec; cases a i <;> cases b i <;> rfl

private theorem tvDist_congr_left {k : Nat} (P₁ P₂ R : BitDist k) (heq : ∀ x, P₁.prob x = P₂.prob x) :
    tvDist P₁ R = tvDist P₂ R := by
  rw [tvDist_symm P₁ R, tvDist_congr_right R P₁ P₂ heq, tvDist_symm R P₂]

/-! ### Part 1: Stateful `BitKeyCursor` & Adaptive Adversary Execution Model -/

/--
  Actual stateful bit-granular QKD key reservoir cursor over a flat `N`-bit reservoir
  (`N = blockSize * R` bits concatenated from `R` privacy-amplified QKD blocks).
  Its offset `pos` advances dynamically by `1` bit on chaff and `1 + h + |m|` bits on real
  messages, depending on EVERY secret prior message length!
-/
structure BitKeyCursor (N : Nat) where
  pos  : Nat
  hpos : pos ≤ N
  deriving DecidableEq, Repr

/-- Initial cursor at bit offset `0`. -/
def BitKeyCursor.init (N : Nat) : BitKeyCursor N :=
  { pos := 0, hpos := Nat.zero_le N }

/-- Remaining unused bits in the reservoir. -/
def BitKeyCursor.remaining {N : Nat} (c : BitKeyCursor N) : Nat :=
  N - c.pos

/-- Advance the stateful cursor by `k` consumed bits (clamped safely to `N` when totalized). -/
def BitKeyCursor.advanceClamped {N : Nat} (c : BitKeyCursor N) (k : Nat) : BitKeyCursor N :=
  { pos := Nat.min N (c.pos + k), hpos := Nat.min_le_left N _ }

/-- Exact shared QKD encryption bits consumed by `ElasticOpaque` on input `x`:
    `1` bit for chaff (`none`), `1 + h + |m|` bits for real message `some m`. -/
def elasticEncConsume (h : Nat) {B : Nat} : Option (MsgLe B) → Nat
  | none   => 1
  | some m => 1 + h + m.bits.length

theorem elasticEncConsume_pos (h : Nat) {B : Nat} (x : Option (MsgLe B)) :
    0 < elasticEncConsume h x := by
  cases x <;> simp [elasticEncConsume] <;> omega

theorem elasticEncConsume_le (h : Nat) {B : Nat} (x : Option (MsgLe B)) :
    elasticEncConsume h x ≤ 1 + h + B := by
  cases x with
  | none => simp [elasticEncConsume]; omega
  | some m => simp [elasticEncConsume]; have := m.hlen; omega

/-- Exact equivalence between `sharedKeySelector` and `< elasticEncConsume h x`! -/
theorem sharedKeySelector_eq_lt_consume {h B : Nat}
    (x : Option (MsgLe B)) (i : Fin (1 + h + B)) :
    sharedKeySelector x i = decide (i.val < elasticEncConsume h x) := by
  cases x with
  | none =>
    unfold sharedKeySelector elasticEncConsume
    by_cases h0 : i.val = 0 <;> simp [h0] <;> omega
  | some m =>
    unfold sharedKeySelector elasticEncConsume
    dsimp only
    by_cases h0 : i.val = 0
    · have hpos : 0 < 1 + h + m.bits.length := by omega
      simp [h0, hpos]
    · by_cases h1 : i.val < 1 + h
      · simp only [h0, h1, ↓reduceIte]
        have : i.val < 1 + h + m.bits.length := by omega
        simp [this]
      · simp only [h0, h1, ↓reduceIte]
        apply decide_eq_decide.mpr
        omega

/-- Read bit `idx` from the flat `N`-bit QKD reservoir (totalized outside `[0, N)`). -/
def readReservoirBit {N : Nat} (kStream : Fin N → Bool) (idx : Nat) : Bool :=
  if hi : idx < N then kStream ⟨idx, hi⟩ else false

/-- Slice a `(1 + h + B)`-bit window starting at cursor offset `pos` from the flat reservoir.
    On input `x`, `elasticEncryptFlat` reads ONLY the first `elasticEncConsume h x` bits! -/
def sliceAtCursor {N h B : Nat} (kStream : Fin N → Bool) (pos : Nat) : Fin (1 + h + B) → Bool :=
  fun i => readReservoirBit kStream (pos + i.val)

/-- Wire transcript history after `t` synchronous opaque epochs of width `1 + h + B`. -/
abbrev History (h B t : Nat) := Fin ((1 + h + B) * t) → Bool

/--
  **ADAPTIVE ADVERSARY STRATEGY**:
  At each epoch `t`, observes the ENTIRE prior wire transcript `hist : History h B t`
  (all `t` previously emitted wire ciphertexts!) and adaptively chooses the next slot's
  input `Option (MsgLe B)` (chaff or ANY secret-length message `0 ≤ |m| ≤ B`).
-/
abbrev AdaptiveStrategy (h B : Nat) := (t : Nat) → History h B t → Option (MsgLe B)

/-- Extract the `t`-epoch prefix (`t ≤ T`) of a `T`-epoch wire transcript `y`. -/
def transcriptPrefix {w T : Nat} (y : Fin (w * T) → Bool) (t : Nat) (ht : t ≤ T) :
    Fin (w * t) → Bool :=
  fun i => y ⟨i.val, prefix_index_lt ht i⟩

/-- Extract the `s`-th wire frame (`s : Fin T`) from a `T`-epoch wire transcript `y`. -/
def slotFrame {w T : Nat} (y : Fin (w * T) → Bool) (s : Fin T) : Fin w → Bool :=
  fun i => y ⟨w * s.val + i.val, slot_index_lt s i⟩

/--
  Execute `t` adaptive epochs (`t ≤ T`) using the stateful `BitKeyCursor` over a flat
  `N`-bit QKD reservoir `kStream` and independent `T`-slot local QRNG `rAll`, returning
  the updated stateful `BitKeyCursor` and the `t`-slot wire transcript.
-/
def runAdaptiveCursorAux {h B N T : Nat} (Adv : AdaptiveStrategy h B)
    (kStream : Fin N → Bool) (rAll : Fin ((1 + h + B) * T) → Bool) :
    (t : Nat) → (ht : t ≤ T) → Nat × History h B t
  | 0, _ => (0, fun i => Fin.elim0 i)
  | t + 1, ht =>
    let (pos, hist) := runAdaptiveCursorAux Adv kStream rAll t (by omega)
    let x := Adv t hist
    let r_t : Fin (1 + h + B) → Bool := slotFrame rAll ⟨t, by omega⟩
    let ct_t := elasticEncryptFlat (sliceAtCursor kStream pos) r_t x
    let hist' : History h B (t + 1) := fun idx =>
      if hlt : idx.val < (1 + h + B) * t then
        hist ⟨idx.val, hlt⟩
      else
        ct_t ⟨idx.val - (1 + h + B) * t, by
          have hi : idx.val < (1 + h + B) * t + (1 + h + B) :=
            Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_succ (1 + h + B) t)
          omega⟩
    (pos + elasticEncConsume h x, hist')

/-- Full `T`-slot adaptive wire transcript produced from `(kStream, rAll)`. -/
def runAdaptiveTranscript {h B N T : Nat} (Adv : AdaptiveStrategy h B)
    (z : Fin ((1 + h + B) * T + N) → Bool) : History h B T :=
  (runAdaptiveCursorAux Adv (qPrefix z) (kSuffix z) T (Nat.le_refl T)).2

/-- Final stateful `BitKeyCursor` position after executing `T` adaptive slots (clamped to `N`). -/
def runAdaptiveFinalCursor {h B N T : Nat} (Adv : AdaptiveStrategy h B)
    (z : Fin ((1 + h + B) * T + N) → Bool) : BitKeyCursor N :=
  let finalPos := (runAdaptiveCursorAux Adv (qPrefix z) (kSuffix z) T (Nat.le_refl T)).1
  (BitKeyCursor.init N).advanceClamped finalPos

/-- Deterministic cursor offset at epoch `t ≤ T` along a fixed target transcript `y`. -/
def cursorPosOfTranscript {h B T : Nat} (Adv : AdaptiveStrategy h B)
    (y : History h B T) : (t : Nat) → (ht : t ≤ T) → Nat
  | 0, _ => 0
  | t + 1, ht =>
    cursorPosOfTranscript Adv y t (by omega) +
      elasticEncConsume h (Adv t (transcriptPrefix y t (by omega)))

/--
  Reservoir budget invariant: along every wire transcript `y`, the stateful cursor's total
  consumed shared QKD bits across all `T` adaptive epochs never exceeds the `N`-bit reservoir.
-/
def WithinBudget (h B N T : Nat) (Adv : AdaptiveStrategy h B) : Prop :=
  ∀ y : History h B T, cursorPosOfTranscript Adv y T (Nat.le_refl T) ≤ N

/-- Non-vacuity witness #1: pure 1-bit chaff across `T ≤ N` epochs always satisfies `WithinBudget`
    (e.g., 1 PA block of `65,536` bits covers `65,536` idle epochs!). -/
theorem withinBudget_of_allChaff (h B N T : Nat) (hTN : T ≤ N) :
    WithinBudget h B N T (fun _ _ => none) := by
  intro y
  have hpos : ∀ (t : Nat) (ht : t ≤ T),
      cursorPosOfTranscript (h := h) (B := B) (fun _ _ => none) y t ht = t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      unfold cursorPosOfTranscript elasticEncConsume
      rw [ih (by omega)]
  rw [hpos T (Nat.le_refl T)]
  exact hTN

/-- Non-vacuity witness #2: ANY adaptive strategy (even worst-case full-`B` real traffic on
    every slot!) satisfies `WithinBudget` whenever `(1 + h + B) * T ≤ N`. -/
theorem withinBudget_of_worstCase (h B N T : Nat)
    (hcap : (1 + h + B) * T ≤ N) (Adv : AdaptiveStrategy h B) :
    WithinBudget h B N T Adv := by
  intro y
  have hle : ∀ (t : Nat) (ht : t ≤ T),
      cursorPosOfTranscript Adv y t ht ≤ (1 + h + B) * t := by
    intro t
    induction t with
    | zero => intro _; simp [cursorPosOfTranscript]
    | succ t ih =>
      intro ht
      unfold cursorPosOfTranscript
      have h1 := ih (by omega)
      have h2 := elasticEncConsume_le h (Adv t (transcriptPrefix y t (by omega)))
      rw [Nat.mul_succ]
      omega
  exact Nat.le_trans (hle T (Nat.le_refl T)) hcap

/-! ### Part 2: Exact Preimage Bijection & Adaptive Cursor Uniformity Proof -/

private theorem cursorPos_mono {h B T : Nat} (Adv : AdaptiveStrategy h B) (y : History h B T) :
    ∀ {t₁ t₂ : Nat} (h1 : t₁ ≤ T) (h2 : t₂ ≤ T), t₁ ≤ t₂ →
      cursorPosOfTranscript Adv y t₁ h1 ≤ cursorPosOfTranscript Adv y t₂ h2 := by
  intro t₁ t₂ h1 h2 hle
  induction t₂ with
  | zero =>
    have ht1 : t₁ = 0 := by omega
    subst ht1; exact Nat.le_refl _
  | succ t₂ ih =>
    by_cases heq : t₁ = t₂ + 1
    · subst heq; exact Nat.le_refl _
    · have hle' : t₁ ≤ t₂ := by omega
      have hrec := ih (by omega) hle'
      change cursorPosOfTranscript Adv y t₁ h1 ≤
        cursorPosOfTranscript Adv y t₂ (by omega) +
          elasticEncConsume h (Adv t₂ (transcriptPrefix y t₂ (by omega)))
      omega

private theorem cursorPos_strict_step {h B T : Nat} (Adv : AdaptiveStrategy h B) (y : History h B T)
    {s₁ s₂ : Fin T} (hlt : s₁.val < s₂.val) :
    cursorPosOfTranscript Adv y s₁.val (by omega) +
      elasticEncConsume h (Adv s₁.val (transcriptPrefix y s₁.val (by omega))) ≤
      cursorPosOfTranscript Adv y s₂.val (by omega) := by
  have hstep : cursorPosOfTranscript Adv y (s₁.val + 1) (by omega) =
      cursorPosOfTranscript Adv y s₁.val (by omega) +
        elasticEncConsume h (Adv s₁.val (transcriptPrefix y s₁.val (by omega))) := rfl
  rw [← hstep]
  exact cursorPos_mono Adv y (by omega) (by omega) (by omega)

/-- Uniqueness of `(slot, offset)` covering any consumed reservoir index `j < pos_T(y)`. -/
private theorem cursor_slot_unique {h B T : Nat} (Adv : AdaptiveStrategy h B) (y : History h B T)
    {s₁ s₂ : Fin T} {i₁ i₂ : Fin (1 + h + B)}
    (hc₁ : i₁.val < elasticEncConsume h (Adv s₁.val (transcriptPrefix y s₁.val (by omega))))
    (hc₂ : i₂.val < elasticEncConsume h (Adv s₂.val (transcriptPrefix y s₂.val (by omega))))
    (heq : cursorPosOfTranscript Adv y s₁.val (by omega) + i₁.val =
           cursorPosOfTranscript Adv y s₂.val (by omega) + i₂.val) :
    s₁ = s₂ ∧ i₁ = i₂ := by
  by_cases hlt : s₁.val < s₂.val
  · have hstep := cursorPos_strict_step Adv y hlt
    omega
  · by_cases hgt : s₂.val < s₁.val
    · have hstep := cursorPos_strict_step Adv y hgt
      omega
    · have hs : s₁ = s₂ := Fin.ext (by omega)
      subst hs
      have hi : i₁ = i₂ := Fin.ext (by omega)
      exact ⟨rfl, hi⟩

/-- Find the unique `(slot, offset)` consuming reservoir bit `j < cursorPosOfTranscript Adv y t ht`. -/
private def findCursorSlot {h B T : Nat} (Adv : AdaptiveStrategy h B) (y : History h B T) :
    (t : Nat) → (ht : t ≤ T) → (j : Nat) → j < cursorPosOfTranscript Adv y t ht →
    { p : Fin T × Fin (1 + h + B) //
        p.1.val < t ∧
        p.2.val < elasticEncConsume h (Adv p.1.val (transcriptPrefix y p.1.val (by omega))) ∧
        cursorPosOfTranscript Adv y p.1.val (by omega) + p.2.val = j }
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | t + 1, ht, j, hj =>
    let prevPos := cursorPosOfTranscript Adv y t (by omega)
    if hlt : j < prevPos then
      let res := findCursorSlot Adv y t (by omega) j hlt
      ⟨res.val, by omega, res.property.2.1, res.property.2.2⟩
    else
      let x := Adv t (transcriptPrefix y t (by omega))
      let off := j - prevPos
      have hoff_c : off < elasticEncConsume h x := by
        unfold cursorPosOfTranscript at hj
        dsimp only [prevPos, x, off] at *
        omega
      have hoff_w : off < 1 + h + B :=
        Nat.lt_of_lt_of_le hoff_c (elasticEncConsume_le h x)
      ⟨(⟨t, by omega⟩, ⟨off, hoff_w⟩), Nat.lt_succ_self t, hoff_c, by dsimp only [off, prevPos]; omega⟩

private theorem findCursorSlot_eq_of_spec {h B T : Nat} (Adv : AdaptiveStrategy h B)
    (y : History h B T) (j : Nat) (hj : j < cursorPosOfTranscript Adv y T (Nat.le_refl T))
    (s : Fin T) (i : Fin (1 + h + B))
    (hc : i.val < elasticEncConsume h (Adv s.val (transcriptPrefix y s.val (by omega))))
    (hsum : cursorPosOfTranscript Adv y s.val (by omega) + i.val = j) :
    (findCursorSlot Adv y T (Nat.le_refl T) j hj).val = (s, i) := by
  let res := findCursorSlot Adv y T (Nat.le_refl T) j hj
  have huniq := cursor_slot_unique Adv y res.property.2.1 hc (by rw [res.property.2.2, hsum])
  exact Prod.ext huniq.1 huniq.2

/-- Exact characterization of when `(kStream, rAll)` generates target transcript `y`! -/
private theorem runAdaptiveAux_eq_prefix_iff {h B N T : Nat} (Adv : AdaptiveStrategy h B)
    (kStream : Fin N → Bool) (rAll : Fin ((1 + h + B) * T) → Bool) (y : History h B T) :
    ∀ (t : Nat) (ht : t ≤ T),
      (runAdaptiveCursorAux Adv kStream rAll t ht =
        (cursorPosOfTranscript Adv y t ht, transcriptPrefix y t ht)) ↔
      (∀ (s : Fin T), s.val < t →
        elasticEncryptFlat
          (sliceAtCursor kStream (cursorPosOfTranscript Adv y s.val (by omega)))
          (slotFrame rAll s)
          (Adv s.val (transcriptPrefix y s.val (by omega))) =
        slotFrame y s) := by
  intro t
  induction t with
  | zero =>
    intro ht
    constructor
    · intro _ s hs; omega
    · intro _
      unfold runAdaptiveCursorAux cursorPosOfTranscript
      congr 1
      funext i; exact Fin.elim0 i
  | succ t ih =>
    intro ht
    have hih := ih (by omega)
    constructor
    · intro heq
      -- Extract prefix equality and last-slot equality from `runAdaptiveCursorAux ... (t+1)`
      have hpre_eq : (runAdaptiveCursorAux Adv kStream rAll t (by omega)).2 =
          transcriptPrefix y t (by omega) := by
        have h2 := congrArg Prod.snd heq
        funext i
        have hi := congrFun h2 ⟨i.val, by
          have := i.isLt; rw [Nat.mul_succ]; omega⟩
        unfold runAdaptiveCursorAux at hi
        dsimp only at hi
        have hlt : i.val < (1 + h + B) * t := i.isLt
        simp only [hlt, ↓reduceDIte] at hi
        exact hi
      have hpos_eq : (runAdaptiveCursorAux Adv kStream rAll t (by omega)).1 =
          cursorPosOfTranscript Adv y t (by omega) := by
        have h1 := congrArg Prod.fst heq
        unfold runAdaptiveCursorAux cursorPosOfTranscript at h1
        dsimp only at h1
        rw [hpre_eq] at h1
        omega
      have hpair : runAdaptiveCursorAux Adv kStream rAll t (by omega) =
          (cursorPosOfTranscript Adv y t (by omega), transcriptPrefix y t (by omega)) :=
        Prod.ext hpos_eq hpre_eq
      have hprev := hih.mp hpair
      have hlast :
          elasticEncryptFlat
            (sliceAtCursor kStream (cursorPosOfTranscript Adv y t (by omega)))
            (slotFrame rAll ⟨t, by omega⟩)
            (Adv t (transcriptPrefix y t (by omega))) =
          slotFrame y ⟨t, by omega⟩ := by
        have h2 := congrArg Prod.snd heq
        funext j
        have hj := congrFun h2 ⟨(1 + h + B) * t + j.val, by
          rw [Nat.mul_succ]; have := j.isLt; omega⟩
        unfold runAdaptiveCursorAux at hj
        dsimp only at hj
        have hnotlt : ¬ ((1 + h + B) * t + j.val < (1 + h + B) * t) := by omega
        simp only [hnotlt, ↓reduceDIte] at hj
        rw [hpos_eq, hpre_eq] at hj
        have hjfin : (⟨(1 + h + B) * t + j.val - (1 + h + B) * t, by
          have := j.isLt; omega⟩ : Fin (1 + h + B)) = j := Fin.ext (by simp)
        rw [hjfin] at hj
        exact hj
      intro s hs
      by_cases hst : s.val < t
      · exact hprev s hst
      · have hs_eq : s = ⟨t, by omega⟩ := Fin.ext (by simp only; omega)
        rw [hs_eq]
        exact hlast
    · intro hall
      have hprev : runAdaptiveCursorAux Adv kStream rAll t (by omega) =
          (cursorPosOfTranscript Adv y t (by omega), transcriptPrefix y t (by omega)) :=
        hih.mpr (fun s hs => hall s (by omega))
      have hlast := hall ⟨t, by omega⟩ (Nat.lt_succ_self t)
      unfold runAdaptiveCursorAux cursorPosOfTranscript
      rw [hprev]
      dsimp only
      apply Prod.ext
      · rfl
      · funext idx
        by_cases hlt : idx.val < (1 + h + B) * t
        · simp only [hlt, ↓reduceDIte]
          rfl
        · simp only [hlt, ↓reduceDIte]
          rw [hlast]
          unfold slotFrame transcriptPrefix
          congr 1
          apply Fin.ext
          simp only
          omega

private theorem runAdaptiveTranscript_eq_iff {h B N T : Nat} (Adv : AdaptiveStrategy h B)
    (z : Fin ((1 + h + B) * T + N) → Bool) (y : History h B T) :
    runAdaptiveTranscript Adv z = y ↔
      ∀ (s : Fin T),
        elasticEncryptFlat
          (sliceAtCursor (qPrefix z) (cursorPosOfTranscript Adv y s.val (by omega)))
          (slotFrame (kSuffix z) s)
          (Adv s.val (transcriptPrefix y s.val (by omega))) =
        slotFrame y s := by
  have htr_id : transcriptPrefix y T (Nat.le_refl T) = y := by
    funext i; rfl
  constructor
  · intro hrun
    have haux : runAdaptiveCursorAux Adv (qPrefix z) (kSuffix z) T (Nat.le_refl T) =
        (cursorPosOfTranscript Adv y T (Nat.le_refl T), transcriptPrefix y T (Nat.le_refl T)) := by
      -- Prove by induction on `t` that if final transcript equals `y`, every prefix & cursor matches!
      have hrec : ∀ (t : Nat) (ht : t ≤ T),
          (runAdaptiveCursorAux Adv (qPrefix z) (kSuffix z) t ht).2 = transcriptPrefix y t ht →
          (runAdaptiveCursorAux Adv (qPrefix z) (kSuffix z) t ht).1 = cursorPosOfTranscript Adv y t ht := by
        intro t
        induction t with
        | zero => intro _ _; rfl
        | succ t iht =>
          intro ht h2
          have hpre : (runAdaptiveCursorAux Adv (qPrefix z) (kSuffix z) t (by omega)).2 =
              transcriptPrefix y t (by omega) := by
            funext i
            have hi := congrFun h2 ⟨i.val, by have := i.isLt; rw [Nat.mul_succ]; omega⟩
            unfold runAdaptiveCursorAux at hi
            dsimp only at hi
            have hlt : i.val < (1 + h + B) * t := i.isLt
            simp only [hlt, ↓reduceDIte] at hi
            exact hi
          have hpos := iht (by omega) hpre
          unfold runAdaptiveCursorAux cursorPosOfTranscript
          dsimp only
          rw [hpos, hpre]
      apply Prod.ext
      · exact hrec T (Nat.le_refl T) (by rw [htr_id]; exact hrun)
      · rw [htr_id]; exact hrun
    have hall := (runAdaptiveAux_eq_prefix_iff Adv (qPrefix z) (kSuffix z) y T (Nat.le_refl T)).mp haux
    intro s; exact hall s s.isLt
  · intro hall
    have haux := (runAdaptiveAux_eq_prefix_iff Adv (qPrefix z) (kSuffix z) y T (Nat.le_refl T)).mpr
      (fun s _ => hall s)
    unfold runAdaptiveTranscript
    rw [haux, htr_id]

private theorem cursorPos_add_lt_posT {h B T : Nat} (Adv : AdaptiveStrategy h B)
    (y : History h B T) (s : Fin T) (i : Fin (1 + h + B))
    (hc : i.val < elasticEncConsume h (Adv s.val (transcriptPrefix y s.val (by omega)))) :
    cursorPosOfTranscript Adv y s.val (by omega) + i.val <
      cursorPosOfTranscript Adv y T (Nat.le_refl T) := by
  have hstep : cursorPosOfTranscript Adv y (s.val + 1) (by omega) ≤
      cursorPosOfTranscript Adv y T (Nat.le_refl T) :=
    cursorPos_mono Adv y (by omega) (Nat.le_refl T) s.isLt
  have hdef : cursorPosOfTranscript Adv y (s.val + 1) (by omega) =
      cursorPosOfTranscript Adv y s.val (by omega) +
        elasticEncConsume h (Adv s.val (transcriptPrefix y s.val (by omega))) := rfl
  omega

/--
  **EXACT PREIMAGE COUNT THEOREM FOR STATEFUL ADAPTIVE CURSOR**:
  For ANY adaptive strategy `Adv` staying within the `N`-bit reservoir (`WithinBudget`),
  and ANY target `T`-slot wire transcript `y : History h B T`, the exact number of
  `(kStream, rAll) ∈ {0, 1}^N × {0, 1}^{(1+h+B)*T}` pairs generating `y` is **EXACTLY `2^N`**
  (completely independent of `y` and `Adv`!), proved via an explicit constructive bijection!
-/
private theorem adaptive_preimage_count {h B N T : Nat} (Adv : AdaptiveStrategy h B)
    (hbud : WithinBudget h B N T Adv) (y : History h B T) :
    ((allVecs ((1 + h + B) * T + N)).filter (fun z => decide (runAdaptiveTranscript Adv z = y))).length =
      2 ^ N := by
  let w := 1 + h + B
  have hw : 0 < w := by omega
  let posT := cursorPosOfTranscript Adv y T (Nat.le_refl T)
  have hposT_le : posT ≤ N := hbud y
  -- Constructive bijection: `mkPreimage u` maps free bits `u : Fin N → Bool` to `(kStream, rAll)`
  let mkRBit : (Fin N → Bool) → Fin T → Fin w → Bool := fun u s i =>
    let x := Adv s.val (transcriptPrefix y s.val (by omega))
    if hc : i.val < elasticEncConsume h x then
      u ⟨cursorPosOfTranscript Adv y s.val (by omega) + i.val,
        Nat.lt_of_lt_of_le (cursorPos_add_lt_posT Adv y s i hc) hposT_le⟩
    else
      xor (slotFrame y s i) (elasticPlain x i)
  let slotTarget : Fin T × Fin w → Bool := fun p =>
    xor (slotFrame y p.1 p.2)
        (elasticPlain (Adv p.1.val (transcriptPrefix y p.1.val (Nat.le_of_lt p.1.isLt))) p.2)
  let mkPreimage : (Fin N → Bool) → (Fin (w * T + N) → Bool) := fun u idx =>
    if hN : idx.val < N then
      -- Reservoir bit `kStream[idx.val]`
      if hlt : idx.val < posT then
        slotTarget (findCursorSlot Adv y T (Nat.le_refl T) idx.val hlt).val
      else
        u ⟨idx.val, hN⟩
    else
      -- Local QRNG bit `rAll[idx.val - N]` at slot `s`, coord `i`
      let rIdx := idx.val - N
      have hrIdx : rIdx < w * T := by have := idx.isLt; omega
      let s : Fin T := ⟨rIdx / w, Nat.div_lt_of_lt_mul hrIdx⟩
      let i : Fin w := ⟨rIdx % w, Nat.mod_lt rIdx hw⟩
      mkRBit u s i
  -- Inverse map: `extractFree z` recovers the `N` free bits from any preimage `z`
  let extractFree : (Fin (w * T + N) → Bool) → (Fin N → Bool) := fun z j =>
    if hlt : j.val < posT then
      let res := findCursorSlot Adv y T (Nat.le_refl T) j.val hlt
      let s := res.val.1
      let i := res.val.2
      slotFrame (kSuffix z) s i
    else
      qPrefix z j
  -- Helper: `(w * s + i) / w = s` and `(w * s + i) % w = i`
  have hdiv_slot : ∀ (s : Fin T) (i : Fin w), (w * s.val + i.val) / w = s.val := by
    intro s i
    rw [Nat.mul_add_div hw, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
  have hmod_slot : ∀ (s : Fin T) (i : Fin w), (w * s.val + i.val) % w = i.val := by
    intro s i
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  -- Helper: reading `slotFrame (kSuffix (mkPreimage u)) s i` simplifies cleanly to `mkRBit u s i`
  have hmk_rAll : ∀ (u : Fin N → Bool) (s : Fin T) (i : Fin w),
      slotFrame (kSuffix (mkPreimage u)) s i = mkRBit u s i := by
    intro u s i
    unfold slotFrame kSuffix
    dsimp only [mkPreimage]
    have hnotN : ¬ (N + (w * s.val + i.val) < N) := by omega
    simp only [hnotN, ↓reduceDIte]
    have hsub : N + (w * s.val + i.val) - N = w * s.val + i.val := by omega
    have hs_eq : (⟨(N + (w * s.val + i.val) - N) / w,
      Nat.div_lt_of_lt_mul (by have := slot_index_lt s i; omega)⟩ : Fin T) = s := by
      apply Fin.ext; simp only [hsub]; exact hdiv_slot s i
    have hi_eq : (⟨(N + (w * s.val + i.val) - N) % w,
      Nat.mod_lt _ hw⟩ : Fin w) = i := by
      apply Fin.ext; simp only [hsub]; exact hmod_slot s i
    rw [hs_eq, hi_eq]
  -- (1) `mkPreimage u` ALWAYS generates target transcript `y`
  have hmk_matches : ∀ u : Fin N → Bool, runAdaptiveTranscript Adv (mkPreimage u) = y := by
    intro u
    rw [runAdaptiveTranscript_eq_iff]
    intro s
    let x := Adv s.val (transcriptPrefix y s.val (by omega))
    rw [elasticEncryptFlat_eq_otp_blend]
    funext i
    unfold otpEncrypt xorVec blendMask
    rw [sharedKeySelector_eq_lt_consume]
    by_cases hc : i.val < elasticEncConsume h x
    · have hdec : decide (i.val < elasticEncConsume h (Adv s.val (transcriptPrefix y s.val (by omega)))) = true :=
        decide_eq_true hc
      rw [hdec]
      simp only [↓reduceIte]
      -- Reads `sliceAtCursor (qPrefix (mkPreimage u)) (pos_s) i`
      have hj_posT : cursorPosOfTranscript Adv y s.val (by omega) + i.val < posT :=
        cursorPos_add_lt_posT Adv y s i hc
      have hj_N : cursorPosOfTranscript Adv y s.val (by omega) + i.val < N :=
        Nat.lt_of_lt_of_le hj_posT hposT_le
      have hread : sliceAtCursor (qPrefix (mkPreimage u)) (cursorPosOfTranscript Adv y s.val (by omega)) i =
          xor (slotFrame y s i) (elasticPlain x i) := by
        unfold sliceAtCursor readReservoirBit qPrefix
        simp only [hj_N, ↓reduceDIte]
        dsimp only [mkPreimage]
        simp only [hj_N, hj_posT, ↓reduceDIte]
        have hfind := findCursorSlot_eq_of_spec Adv y
          (cursorPosOfTranscript Adv y s.val (by omega) + i.val) hj_posT s i hc rfl
        exact congrArg slotTarget hfind
      rw [hread]
      cases slotFrame y s i <;> cases elasticPlain x i <;> rfl
    · have hdec : decide (i.val < elasticEncConsume h (Adv s.val (transcriptPrefix y s.val (by omega)))) = false :=
        decide_eq_false hc
      rw [hdec]
      simp only [Bool.false_eq_true, ↓reduceIte]
      -- Reads `slotFrame (kSuffix (mkPreimage u)) s i`
      rw [hmk_rAll]
      dsimp only [mkRBit]
      rw [dite_eq_right_of_eq_false (eq_false hc)]
      cases slotFrame y s i <;> cases elasticPlain x i <;> rfl
  -- (2) Left inverse: `extractFree (mkPreimage u) = u`
  have hleft : ∀ u : Fin N → Bool, extractFree (mkPreimage u) = u := by
    intro u
    funext j
    dsimp only [extractFree]
    by_cases hlt : j.val < posT
    · simp only [hlt, ↓reduceDIte]
      let res := findCursorSlot Adv y T (Nat.le_refl T) j.val hlt
      let s := res.val.1
      let i := res.val.2
      rw [hmk_rAll]
      dsimp only [mkRBit]
      have hc : i.val < elasticEncConsume h (Adv s.val (transcriptPrefix y s.val (by omega))) :=
        res.property.2.1
      rw [dite_eq_left_of_eq_true (eq_true hc)]
      congr 1
      apply Fin.ext
      exact res.property.2.2
    · simp only [hlt, ↓reduceDIte]
      unfold qPrefix
      dsimp only [mkPreimage]
      have hjN : j.val < N := j.isLt
      simp only [hjN, hlt, ↓reduceDIte]
  -- (3) Right inverse on preimages: `runAdaptiveTranscript Adv z = y → mkPreimage (extractFree z) = z`
  have hright : ∀ z : Fin (w * T + N) → Bool,
      runAdaptiveTranscript Adv z = y → mkPreimage (extractFree z) = z := by
    intro z hz
    have hall := (runAdaptiveTranscript_eq_iff Adv z y).mp hz
    funext idx
    dsimp only [mkPreimage]
    by_cases hN : idx.val < N
    · simp only [hN, ↓reduceDIte]
      by_cases hlt : idx.val < posT
      · simp only [hlt, ↓reduceDIte]
        let res := findCursorSlot Adv y T (Nat.le_refl T) idx.val hlt
        let s := res.val.1
        let i := res.val.2
        have hslot := hall s
        rw [elasticEncryptFlat_eq_otp_blend] at hslot
        have hi := congrFun hslot i
        unfold otpEncrypt xorVec blendMask at hi
        rw [sharedKeySelector_eq_lt_consume] at hi
        have hc : i.val < elasticEncConsume h (Adv s.val (transcriptPrefix y s.val (by omega))) :=
          res.property.2.1
        simp only [hc, decide_true, ↓reduceIte] at hi
        unfold sliceAtCursor readReservoirBit qPrefix at hi
        have hsum : cursorPosOfTranscript Adv y s.val (by omega) + i.val = idx.val :=
          res.property.2.2
        simp only [hsum, hN, ↓reduceDIte] at hi
        have hidx_eq : (⟨idx.val, by omega⟩ : Fin (w * T + N)) = idx := Fin.ext rfl
        rw [hidx_eq] at hi
        dsimp only [slotTarget]
        rw [← hi]
        cases z idx <;> cases elasticPlain (Adv s.val (transcriptPrefix y s.val (by omega))) i <;> rfl
      · simp only [hlt, ↓reduceDIte]
        dsimp only [extractFree]
        simp only [hlt, ↓reduceDIte]
        unfold qPrefix
        congr 1
    · simp only [hN, ↓reduceDIte]
      let rIdx := idx.val - N
      have hrIdx : rIdx < w * T := by have := idx.isLt; omega
      let s : Fin T := ⟨rIdx / w, Nat.div_lt_of_lt_mul hrIdx⟩
      let i : Fin w := ⟨rIdx % w, Nat.mod_lt rIdx hw⟩
      have hrecomb : w * s.val + i.val = rIdx := Nat.div_add_mod rIdx w
      have hidx_recomb : (⟨N + (w * s.val + i.val), by omega⟩ : Fin (w * T + N)) = idx := by
        apply Fin.ext; simp only [hrecomb, rIdx]; omega
      change mkRBit (extractFree z) s i = z idx
      dsimp only [mkRBit]
      by_cases hc : i.val < elasticEncConsume h (Adv s.val (transcriptPrefix y s.val (by omega)))
      · rw [dite_eq_left_of_eq_true (eq_true hc)]
        dsimp only [extractFree]
        have hj_posT : cursorPosOfTranscript Adv y s.val (by omega) + i.val < posT :=
          cursorPos_add_lt_posT Adv y s i hc
        simp only [hj_posT, ↓reduceDIte]
        have hfind := findCursorSlot_eq_of_spec Adv y
          (cursorPosOfTranscript Adv y s.val (by omega) + i.val) hj_posT s i hc rfl
        have h1 : (findCursorSlot Adv y T (Nat.le_refl T)
          (cursorPosOfTranscript Adv y s.val (by omega) + i.val) hj_posT).val.1 = s :=
          congrArg Prod.fst hfind
        have h2 : (findCursorSlot Adv y T (Nat.le_refl T)
          (cursorPosOfTranscript Adv y s.val (by omega) + i.val) hj_posT).val.2 = i :=
          congrArg Prod.snd hfind
        rw [h1, h2]
        unfold slotFrame kSuffix
        rw [hidx_recomb]
      · rw [dite_eq_right_of_eq_false (eq_false hc)]
        have hslot := hall s
        rw [elasticEncryptFlat_eq_otp_blend] at hslot
        have hi := congrFun hslot i
        unfold otpEncrypt xorVec blendMask at hi
        rw [sharedKeySelector_eq_lt_consume] at hi
        simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at hi
        unfold slotFrame kSuffix at hi
        rw [hidx_recomb] at hi
        unfold slotFrame
        rw [← hi]
        cases z idx <;> cases elasticPlain (Adv s.val (transcriptPrefix y s.val (by omega))) i <;> rfl
  -- Conclude cardinality `= 2 ^ N` via double injection with `allVecs N`
  let filt := (allVecs (w * T + N)).filter (fun z => decide (runAdaptiveTranscript Adv z = y))
  have hle1 : (allVecs N).length ≤ filt.length := by
    apply length_le_of_inj_mem (allVecs N) filt mkPreimage (allVecs_nodup N)
    · intro u₁ _ u₂ _ hEq
      have := congrArg extractFree hEq
      rwa [hleft, hleft] at this
    · intro u _
      exact List.mem_filter.mpr ⟨mem_allVecs _, decide_eq_true (hmk_matches u)⟩
  have hle2 : filt.length ≤ (allVecs N).length := by
    apply length_le_of_inj_mem filt (allVecs N) extractFree
      (List.Pairwise.filter _ (allVecs_nodup (w * T + N)))
    · intro z₁ hz₁ z₂ hz₂ hEq
      have hm1 := of_decide_eq_true (List.mem_filter.mp hz₁).2
      have hm2 := of_decide_eq_true (List.mem_filter.mp hz₂).2
      rw [← hright z₁ hm1, ← hright z₂ hm2, hEq]
    · intro z _; exact mem_allVecs _
  rw [allVecs_length] at hle1 hle2
  exact Nat.le_antisymm hle2 hle1

/--
  **EXACT UNIFORMITY OF STATEFUL ADAPTIVE-CURSOR TRANSCRIPT**:
  Under a uniform `N`-bit QKD reservoir and independent uniform local QRNG, ANY adaptive
  strategy `Adv` obeying `WithinBudget` induces the **EXACT** uniform distribution on
  `History h B T`!
-/
theorem stateful_adaptive_cursor_uniform_transcript {h B N T : Nat}
    (Adv : AdaptiveStrategy h B) (hbud : WithinBudget h B N T Adv)
    (y : History h B T) :
    (pushforward (runAdaptiveTranscript (N := N) (T := T) Adv)
      (prodBitDist (uniformDist N) (uniformDist ((1 + h + B) * T)))).prob y =
    (uniformDist ((1 + h + B) * T)).prob y := by
  let wT := (1 + h + B) * T
  change sumQ (((allVecs (wT + N)).filter (fun z => decide (runAdaptiveTranscript Adv z = y))).map
    (fun z => (uniformDist N).prob (qPrefix z) * (uniformDist wT).prob (kSuffix z))) =
    (1 : Q) / Q.ofNat (2 ^ wT)
  have hconst :
      (((allVecs (wT + N)).filter (fun z => decide (runAdaptiveTranscript Adv z = y))).map
        (fun z => (uniformDist N).prob (qPrefix z) * (uniformDist wT).prob (kSuffix z))) =
      (((allVecs (wT + N)).filter (fun z => decide (runAdaptiveTranscript Adv z = y))).map
        (fun _ => ((1 : Q) / Q.ofNat (2 ^ N)) * ((1 : Q) / Q.ofNat (2 ^ wT)))) := by
    apply List.map_congr_left
    intro _ _; rfl
  rw [hconst, sumQ_map_const, adaptive_preimage_count Adv hbud y]
  have hne : Q.ofNat (2 ^ N) ≠ (0 : Q) := Q.ofNat_ne_zero (Nat.two_pow_pos N)
  change Q.ofNat (2 ^ N) * (((1 : Q) * Q.inv (Q.ofNat (2 ^ N))) * ((1 : Q) * Q.inv (Q.ofNat (2 ^ wT)))) =
         (1 : Q) * Q.inv (Q.ofNat (2 ^ wT))
  rw [Q.one_mul, ← Q.mul_assoc, Q.mul_inv_cancel hne, Q.one_mul]

/--
  **MULTI-BLOCK PA RESERVOIR STATISTICAL DISTANCE**:
  Concatenating `R` independent privacy-amplified QKD blocks (`blockSize` bits each) via
  `meshJointDist R K_blk` where each block satisfies `tvDist (K_blk r) U ≤ epsPA` produces a
  flat `(blockSize * R)`-bit reservoir within TV distance `≤ R * epsPA` of uniform!
-/
theorem multiBlockReservoir_close_to_uniform (R blockSize : Nat)
    (K_blk : Fin R → BitDist blockSize) (epsPA : Q)
    (hblk : ∀ r : Fin R, tvDist (K_blk r) (uniformDist blockSize) ≤ epsPA) :
    tvDist (meshJointDist R K_blk) (uniformDist (blockSize * R)) ≤ Q.ofNat R * epsPA := by
  rw [tvDist_congr_right _ (uniformDist (blockSize * R))
        (meshJointDist R (fun _ => uniformDist blockSize))
        (fun z => (meshJointDist_uniform_prob R z).symm)]
  have hsub := tvDist_meshJointDist_le R K_blk (fun _ => uniformDist blockSize)
  have hsum : sumFinQ R (fun r => tvDist (K_blk r) (uniformDist blockSize)) ≤
      sumFinQ R (fun _ => epsPA) := sumFinQ_le _ _ hblk
  rw [sumFinQ_const] at hsum
  exact Q.le_trans hsub hsum

/--
  **FLAGSHIP THEOREM 1A — STATEFUL ADAPTIVE-CURSOR EXACT INDISTINGUISHABILITY (`Δ_TV = 0`)**:
  For a uniform multi-block QKD reservoir of `blockSize * R` bits sliced dynamically by our
  stateful `BitKeyCursor` across `T` epochs, ANY two adaptive strategies `Adv₁, Adv₂`
  (including arbitrary secret-length adaptive traffic vs. pure 1-bit chaff!) induce the
  **EXACT SAME uniform distribution** on the entire `T`-slot wire transcript (`Δ_TV = 0`) —
  **ZERO adaptive cursor-offset leakage!**
-/
theorem stateful_adaptive_cursor_exact_indist {h B : Nat} (R blockSize T : Nat)
    (Adv₁ Adv₂ : AdaptiveStrategy h B)
    (hbud₁ : WithinBudget h B (blockSize * R) T Adv₁)
    (hbud₂ : WithinBudget h B (blockSize * R) T Adv₂) :
    let U_res := uniformDist (blockSize * R)
    let U_loc := uniformDist ((1 + h + B) * T)
    tvDist
      (pushforward (runAdaptiveTranscript (N := blockSize * R) (T := T) Adv₁)
        (prodBitDist U_res U_loc))
      (pushforward (runAdaptiveTranscript (N := blockSize * R) (T := T) Adv₂)
        (prodBitDist U_res U_loc)) = 0 := by
  dsimp only
  let U_wire := uniformDist ((1 + h + B) * T)
  rw [tvDist_congr_left _ U_wire _
        (stateful_adaptive_cursor_uniform_transcript Adv₁ hbud₁),
      tvDist_congr_right U_wire _ U_wire
        (stateful_adaptive_cursor_uniform_transcript Adv₂ hbud₂),
      tvDist_self]

/--
  **FLAGSHIP THEOREM 1B — STATEFUL ADAPTIVE-CURSOR MULTI-BLOCK PA BOUND (`≤ 2 * R * epsPA`)**:
  When `R` independent privacy-amplified QKD blocks (`blockSize` bits each) each satisfy
  `tvDist (K_blk r) (uniformDist blockSize) ≤ epsPA` and are concatenated into a single flat
  key reservoir (`meshJointDist R K_blk`) sliced dynamically by the stateful `BitKeyCursor`
  across `T` adaptive epochs (even when messages straddle PA block boundaries!):
  ANY two budget-respecting adaptive strategies `Adv₁, Adv₂` induce `T`-slot wire transcripts
  within TV distance **`≤ 2 * R * epsPA`** — scaling strictly with PA blocks consumed **`R`**,
  NOT total epochs **`T`**!
-/
theorem stateful_adaptive_cursor_block_bound {h B : Nat} (R blockSize T : Nat)
    (K_blk : Fin R → BitDist blockSize) (epsPA : Q)
    (hblk : ∀ r : Fin R, tvDist (K_blk r) (uniformDist blockSize) ≤ epsPA)
    (Adv₁ Adv₂ : AdaptiveStrategy h B)
    (hbud₁ : WithinBudget h B (blockSize * R) T Adv₁)
    (hbud₂ : WithinBudget h B (blockSize * R) T Adv₂) :
    let K_res := meshJointDist R K_blk
    let U_loc := uniformDist ((1 + h + B) * T)
    tvDist
      (pushforward (runAdaptiveTranscript (N := blockSize * R) (T := T) Adv₁)
        (prodBitDist K_res U_loc))
      (pushforward (runAdaptiveTranscript (N := blockSize * R) (T := T) Adv₂)
        (prodBitDist K_res U_loc)) ≤
      (2 : Q) * Q.ofNat R * epsPA := by
  dsimp only
  let K_res := meshJointDist R K_blk
  let U_res := uniformDist (blockSize * R)
  let U_loc := uniformDist ((1 + h + B) * T)
  let U_wire := uniformDist ((1 + h + B) * T)
  have hres : tvDist K_res U_res ≤ Q.ofNat R * epsPA :=
    multiBlockReservoir_close_to_uniform R blockSize K_blk epsPA hblk
  have hclose : ∀ (Adv : AdaptiveStrategy h B), WithinBudget h B (blockSize * R) T Adv →
      tvDist (pushforward (runAdaptiveTranscript (N := blockSize * R) (T := T) Adv)
               (prodBitDist K_res U_loc)) U_wire ≤ Q.ofNat R * epsPA := by
    intro Adv hbud
    rw [tvDist_congr_right _ U_wire
          (pushforward (runAdaptiveTranscript (N := blockSize * R) (T := T) Adv)
            (prodBitDist U_res U_loc))
          (fun y => (stateful_adaptive_cursor_uniform_transcript Adv hbud y).symm)]
    have hdp := tvDist_data_processing
      (runAdaptiveTranscript (N := blockSize * R) (T := T) Adv)
      (prodBitDist K_res U_loc) (prodBitDist U_res U_loc)
    rw [tvDist_prodBitDist_right_indep] at hdp
    exact Q.le_trans hdp hres
  have htri := tvDist_triangle
    (pushforward (runAdaptiveTranscript (N := blockSize * R) (T := T) Adv₁) (prodBitDist K_res U_loc))
    U_wire
    (pushforward (runAdaptiveTranscript (N := blockSize * R) (T := T) Adv₂) (prodBitDist K_res U_loc))
  have h1 := hclose Adv₁ hbud₁
  have h2 : tvDist U_wire
      (pushforward (runAdaptiveTranscript (N := blockSize * R) (T := T) Adv₂) (prodBitDist K_res U_loc)) ≤
      Q.ofNat R * epsPA := by
    rw [tvDist_symm]; exact hclose Adv₂ hbud₂
  have h2eq : Q.ofNat R * epsPA + Q.ofNat R * epsPA = (2 : Q) * Q.ofNat R * epsPA := by
    have htwo : (2 : Q) = 1 + 1 := by decide
    rw [htwo, Q.right_distrib, Q.right_distrib, Q.one_mul]
  exact Q.le_trans htri (h2eq ▸ Q.add_le_add h1 h2)

/--
  **STRICT TIGHTENING OVER EPOCH-WISE COMPOSITION (`block_bound_strictly_tighter_than_epoch_bound`)**:
  Whenever fewer PA blocks are consumed than total wire epochs (`R < T`) and `epsPA > 0`,
  the stateful multi-block bound `2 * R * epsPA` is STRICTLY TIGHTER than naive per-epoch
  composition `2 * T * epsPA`!
-/
theorem block_bound_strictly_tighter_than_epoch_bound
    (R T : Nat) (epsPA : Q) (hRT : R < T) (heps : (0 : Q) < epsPA) :
    (2 : Q) * Q.ofNat R * epsPA < (2 : Q) * Q.ofNat T * epsPA := by
  have hRltT : Q.ofNat R < Q.ofNat T := by
    change (R : Int) * 1 < (T : Int) * 1
    omega
  have h2pos : (0 : Q) < (2 : Q) := by decide
  have h2lt : (2 : Q) * Q.ofNat R < (2 : Q) * Q.ofNat T :=
    Q.mul_lt_mul_of_pos_left hRltT h2pos
  exact Q.mul_lt_mul_of_pos_right h2lt heps

/-- Concrete witness: 1 PA block of `65,536` bits covers `65,536` idle 1-bit chaff epochs,
    tightening the TV distance bound by `65,536×` (`> 60,000×`)! -/
theorem verified_65536_chaff_block_tightening (h B : Nat) (epsPA : Q) (heps : (0 : Q) < epsPA) :
    WithinBudget h B (65536 * 1) 65536 (fun _ _ => none) ∧
    (2 : Q) * Q.ofNat 1 * epsPA < (2 : Q) * Q.ofNat 65536 * epsPA ∧
    Q.ofNat 60000 * ((2 : Q) * Q.ofNat 1 * epsPA) < (2 : Q) * Q.ofNat 65536 * epsPA := by
  refine ⟨withinBudget_of_allChaff h B (65536 * 1) 65536 (by decide),
          block_bound_strictly_tighter_than_epoch_bound 1 65536 epsPA (by decide) heps, ?_⟩
  have hmul_eq : Q.ofNat 60000 * ((2 : Q) * Q.ofNat 1 * epsPA) =
      (2 : Q) * Q.ofNat 60000 * epsPA := by
    rw [Q.ofNat_one, Q.mul_one, ← Q.mul_assoc, Q.mul_comm (Q.ofNat 60000) (2 : Q)]
  rw [hmul_eq]
  exact block_bound_strictly_tighter_than_epoch_bound 60000 65536 epsPA (by decide) heps

/-! ### Part 3: Active-Adversary Hard Blackout Resynchronization Wastage Bound -/

/-- Sum of a `Fin k → Nat` function. -/
def sumFinNat : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumFinNat k (fun i => f ⟨i.val, by omega⟩) + f ⟨k, by omega⟩

/--
  **BLACKOUT RESYNCHRONIZATION WASTAGE & ZERO-REUSE BOUND (`blackout_resync_wastage_bound`)**:
  Suppose an active adversary forces `k` unrecoverable hard blackouts across fixed-stride
  ETSI QKD-014 key slabs of size `E_cap` bits each, where slab `s` had consumed `used s ≤ E_cap`
  bits prior to blackout `s` (discarding tail `E_cap - used s` bits upon resync to slab `s + 1`).
  Then:
    1. Total wasted tail bits across all `k` blackouts is **`≤ k * E_cap`**;
    2. Total consumed + wasted bits equals **`k * E_cap`**;
    3. Key indices across distinct slabs `s₁ ≠ s₂` are **strictly disjoint** (zero key reuse)!
-/
theorem blackout_resync_wastage_bound (k E_cap : Nat) (used : Fin k → Nat)
    (hused : ∀ s : Fin k, used s ≤ E_cap) :
    sumFinNat k (fun s => E_cap - used s) ≤ k * E_cap ∧
    sumFinNat k used + sumFinNat k (fun s => E_cap - used s) = k * E_cap ∧
    (∀ (s₁ s₂ : Fin k) (off₁ off₂ : Nat),
      s₁ ≠ s₂ → off₁ < used s₁ → off₂ < used s₂ →
      s₁.val * E_cap + off₁ ≠ s₂.val * E_cap + off₂) := by
  have hsum_eq : ∀ (m : Nat) (u : Fin m → Nat), (∀ s, u s ≤ E_cap) →
      sumFinNat m u + sumFinNat m (fun s => E_cap - u s) = m * E_cap := by
    intro m
    induction m with
    | zero => intro _ _; simp [sumFinNat]
    | succ m ih =>
      intro u hu
      unfold sumFinNat
      dsimp only
      have hrec := ih (fun i => u ⟨i.val, by omega⟩) (fun i => hu ⟨i.val, by omega⟩)
      have hlast := hu ⟨m, by omega⟩
      rw [Nat.succ_mul]
      omega
  have htot := hsum_eq k used hused
  refine ⟨by omega, htot, ?_⟩
  intro s₁ s₂ off₁ off₂ hne ho₁ ho₂
  have h1 : off₁ < E_cap := Nat.lt_of_lt_of_le ho₁ (hused s₁)
  have h2 : off₂ < E_cap := Nat.lt_of_lt_of_le ho₂ (hused s₂)
  have hne_val : s₁.val ≠ s₂.val := fun hv => hne (Fin.ext hv)
  exact epoch_resync_disjoint_slices E_cap s₁.val s₂.val off₁ off₂ h1 h2 hne_val

/-! ### Part 4: Dual-Fallback PQ-Hybrid Everlasting Traffic-Hiding (`HybridElastic`) -/

/-- Unflatten a flat `(1 + h + B)`-bit wire vector back into an `ElasticFrame h B`. -/
def unflattenElastic {h B : Nat} (v : Fin (1 + h + B) → Bool) : ElasticFrame h B where
  flagBit  := v ⟨0, by omega⟩
  lenBits  := fun i => v ⟨1 + i.val, by omega⟩
  bodyBits := fun i => v ⟨1 + h + i.val, by omega⟩

theorem unflatten_flatten_elastic {h B : Nat} (f : ElasticFrame h B) :
    unflattenElastic (flattenElastic f) = f := by
  cases f with | mk fb lb bb =>
  unfold unflattenElastic flattenElastic
  dsimp only
  congr 1
  · funext i
    have h0 : ¬ (1 + i.val = 0) := by omega
    have h1 : 1 + i.val < 1 + h := by omega
    simp only [h0, h1, ↓reduceDIte]
    congr 1; apply Fin.ext; simp
  · funext i
    have h0 : ¬ (1 + h + i.val = 0) := by omega
    have h1 : ¬ (1 + h + i.val < 1 + h) := by omega
    simp only [h0, h1, ↓reduceDIte]
    congr 1; apply Fin.ext; simp

/--
  **PQ-HYBRID ELASTIC ENCRYPTOR (`hybridElasticEncryptFlat`)**:
  XORs a free shared post-quantum / computational keystream `sPqc : Fin (1 + h + B) → Bool`
  (e.g., ML-KEM-1024 + ChaCha20) onto `elasticEncryptFlat kShared rLocal x`:
      `wire_hybrid = elasticEncryptFlat(kShared, rLocal, x) ⊕ sPqc`.
  Burns **0 extra shared QKD bits**!
-/
def hybridElasticEncryptFlat {h B : Nat}
    (kShared rLocal sPqc : Fin (1 + h + B) → Bool)
    (x : Option (MsgLe B)) : Fin (1 + h + B) → Bool :=
  xorVec (elasticEncryptFlat kShared rLocal x) sPqc

/--
  **PQ-HYBRID ELASTIC DECRYPTOR (`hybridElasticDecryptFlat`)**:
  Given shared QKD key `kShared` and shared PQC keystream `sPqc`, un-XORs `sPqc` first and
  runs exact `elasticDecrypt` (never needs Alice's local QRNG `rLocal`).
-/
def hybridElasticDecryptFlat {h B : Nat}
    (kShared sPqc : Fin (1 + h + B) → Bool)
    (ct : Fin (1 + h + B) → Bool) : Option (MsgLe B) :=
  let unmasked := unflattenElastic (xorVec ct sPqc)
  let kFlag := kShared ⟨0, by omega⟩
  let kLen : Fin h → Bool := fun i => kShared ⟨1 + i.val, by omega⟩
  let kBody : Fin B → Bool := fun i => kShared ⟨1 + h + i.val, by omega⟩
  elasticDecrypt kFlag kLen kBody unmasked

/--
  **HYBRID THEOREM 1 — EXACT LOSSLESS ROUNDTRIP (`hybrid_elastic_roundtrip`)**:
  For ANY capacity `B < 2^h`, ANY shared QKD key `kShared`, ANY local QRNG `rLocal`,
  ANY shared PQC keystream `sPqc`, and ANY input `x : Option (MsgLe B)`:
      `hybridElasticDecryptFlat kShared sPqc (hybridElasticEncryptFlat kShared rLocal sPqc x) = x`!
-/
theorem hybrid_elastic_roundtrip {h B : Nat} (hcap : B < 2 ^ h)
    (kShared rLocal sPqc : Fin (1 + h + B) → Bool)
    (x : Option (MsgLe B)) :
    hybridElasticDecryptFlat kShared sPqc (hybridElasticEncryptFlat kShared rLocal sPqc x) = x := by
  unfold hybridElasticDecryptFlat hybridElasticEncryptFlat
  rw [xorVec_cancel_right]
  unfold elasticEncryptFlat
  dsimp only
  rw [unflatten_flatten_elastic]
  exact elastic_opaque_roundtrip hcap _ _ _ _ _ x

/-- Shared QKD encryption bits consumed by `HybridElastic` on input `x` (0 extra bits for PQC!). -/
def hybridElasticQkdEncBits (h : Nat) {B : Nat} (x : Option (MsgLe B)) : Nat :=
  elasticEncConsume h x

/--
  **HYBRID THEOREM 2 — ZERO EXTRA QKD BITS ON CHAFF (`hybrid_chaff_zero_extra_qkd_bits`)**:
  1. Shared QKD encryption bits consumed on chaff equals **`1`** (identical to non-hybrid);
  2. **Semantic 1-bit isolation**: flipping ALL unused QKD key bits `1 .. h+B` (keeping ONLY
     bit `0` fixed) leaves `hybridElasticEncryptFlat` **100% bit-for-bit identical** on chaff!
-/
theorem hybrid_chaff_zero_extra_qkd_bits (h B : Nat)
    (k₁ k₂ rLocal sPqc : Fin (1 + h + B) → Bool)
    (hbit0 : k₁ ⟨0, by omega⟩ = k₂ ⟨0, by omega⟩) :
    hybridElasticQkdEncBits h (none : Option (MsgLe B)) = 1 ∧
    hybridElasticQkdEncBits h (none : Option (MsgLe B)) =
      elasticEncConsume h (none : Option (MsgLe B)) ∧
    hybridElasticEncryptFlat k₁ rLocal sPqc none =
      hybridElasticEncryptFlat k₂ rLocal sPqc none := by
  refine ⟨rfl, rfl, ?_⟩
  unfold hybridElasticEncryptFlat elasticEncryptFlat
  simp only [elasticEncrypt, hbit0]

/--
  **HYBRID THEOREM 3 — EVERLASTING IT FALLBACK (`hybrid_elastic_it_fallback`)**:
  Even if the PQC cipher / KEM is **100% BROKEN** (arbitrary fixed/adversary-known/Eve-chosen
  `sPqc : Fin (1 + h + B) → Bool`!), as long as the shared QKD key has
  `tvDist K_qkd (uniformDist (1 + h + B)) ≤ epsPA` and local QRNG is uniform:
      `tvDist (HybridWire(x₁)) (HybridWire(x₂)) ≤ 2 * epsPA`
  (and **EXACT `0`** for ideal QKD keys)!
  **Everlasting IT traffic-hiding survives total cryptanalytic or quantum break of PQC!**
-/
theorem hybrid_elastic_it_fallback {h B : Nat}
    (sPqc : Fin (1 + h + B) → Bool)
    (K_qkd : BitDist (1 + h + B)) (epsPA : Q)
    (hkey : tvDist K_qkd (uniformDist (1 + h + B)) ≤ epsPA)
    (x₁ x₂ : Option (MsgLe B)) :
    tvDist
      (pushforward (fun z => hybridElasticEncryptFlat (qPrefix z) (kSuffix z) sPqc x₁)
        (prodBitDist K_qkd (uniformDist (1 + h + B))))
      (pushforward (fun z => hybridElasticEncryptFlat (qPrefix z) (kSuffix z) sPqc x₂)
        (prodBitDist K_qkd (uniformDist (1 + h + B)))) ≤
      (2 : Q) * epsPA := by
  let U := uniformDist (1 + h + B)
  let post : (Fin (1 + h + B) → Bool) → (Fin (1 + h + B) → Bool) := fun v => xorVec v sPqc
  have hcomp₁ : ∀ ct,
      (pushforward (fun z => hybridElasticEncryptFlat (qPrefix z) (kSuffix z) sPqc x₁)
        (prodBitDist K_qkd U)).prob ct =
      (pushforward post
        (pushforward (fun z => elasticEncryptFlat (qPrefix z) (kSuffix z) x₁)
          (prodBitDist K_qkd U))).prob ct :=
    fun ct => pushforward_comp_prob
      (fun z => elasticEncryptFlat (qPrefix z) (kSuffix z) x₁) post (prodBitDist K_qkd U) ct
  have hcomp₂ : ∀ ct,
      (pushforward (fun z => hybridElasticEncryptFlat (qPrefix z) (kSuffix z) sPqc x₂)
        (prodBitDist K_qkd U)).prob ct =
      (pushforward post
        (pushforward (fun z => elasticEncryptFlat (qPrefix z) (kSuffix z) x₂)
          (prodBitDist K_qkd U))).prob ct :=
    fun ct => pushforward_comp_prob
      (fun z => elasticEncryptFlat (qPrefix z) (kSuffix z) x₂) post (prodBitDist K_qkd U) ct
  rw [tvDist_congr_left _ _ _ hcomp₁, tvDist_congr_right _ _ _ hcomp₂]
  exact Q.le_trans (tvDist_data_processing post _ _)
    (elastic_encrypt_shared_local_imperfect_indist K_qkd epsPA hkey x₁ x₂)

/-- Exact `Δ_TV = 0` corollary of IT fallback for ideal QKD keys under ANY fixed/broken `sPqc`. -/
theorem hybrid_elastic_it_fallback_exact {h B : Nat}
    (sPqc : Fin (1 + h + B) → Bool) (x₁ x₂ : Option (MsgLe B)) :
    tvDist
      (pushforward (fun z => hybridElasticEncryptFlat (qPrefix z) (kSuffix z) sPqc x₁)
        (prodBitDist (uniformDist (1 + h + B)) (uniformDist (1 + h + B))))
      (pushforward (fun z => hybridElasticEncryptFlat (qPrefix z) (kSuffix z) sPqc x₂)
        (prodBitDist (uniformDist (1 + h + B)) (uniformDist (1 + h + B)))) = 0 := by
  have hle := hybrid_elastic_it_fallback sPqc (uniformDist (1 + h + B)) 0
    (by rw [tvDist_self]; exact Q.le_refl 0) x₁ x₂
  rw [Q.mul_zero] at hle
  exact Q.le_antisymm hle (tvDist_nonneg _ _)

/--
  **HYBRID THEOREM 4 — COMPUTATIONAL / PQC FALLBACK (`hybrid_elastic_pqc_fallback`)**:
  Conversely, even if **BOTH** the QKD key `kQkd` **AND** the local QRNG `rLoc` are
  **100% known or adversarially chosen by Eve** (total Trojan-horse optical hardware
  compromise!), if the shared PQC keystream `S_pqc` satisfies
  `tvDist S_pqc (uniformDist (1 + h + B)) ≤ epsPQC`:
      `tvDist (HybridWire(x₁)) (HybridWire(x₂)) ≤ 2 * epsPQC`
  (and **EXACT `0`** for an ideal stream)!
  **Traffic-hiding survives total compromise of QKD & local QRNG hardware!**
-/
theorem hybrid_elastic_pqc_fallback {h B : Nat}
    (kQkd rLoc : Fin (1 + h + B) → Bool)
    (S_pqc : BitDist (1 + h + B)) (epsPQC : Q)
    (hpqc : tvDist S_pqc (uniformDist (1 + h + B)) ≤ epsPQC)
    (x₁ x₂ : Option (MsgLe B)) :
    tvDist
      (pushforward (fun s => hybridElasticEncryptFlat kQkd rLoc s x₁) S_pqc)
      (pushforward (fun s => hybridElasticEncryptFlat kQkd rLoc s x₂) S_pqc) ≤
      (2 : Q) * epsPQC := by
  let w := 1 + h + B
  let U := uniformDist w
  have hclose : ∀ x : Option (MsgLe B),
      tvDist (pushforward (fun s => hybridElasticEncryptFlat kQkd rLoc s x) S_pqc) U ≤ epsPQC := by
    intro x
    let e := elasticEncryptFlat kQkd rLoc x
    have hf_eq : (fun s => hybridElasticEncryptFlat kQkd rLoc s x) = (fun s => otpEncrypt s e) := by
      funext s
      rfl
    have hunif : ∀ ct, U.prob ct =
        (pushforward (fun s => hybridElasticEncryptFlat kQkd rLoc s x) U).prob ct := by
      intro ct
      rw [hf_eq]
      symm
      change sumQ (((allVecs w).filter (fun s => decide (otpEncrypt s e = ct))).map
        (fun _ => (1 : Q) / Q.ofNat (2 ^ w))) = (1 : Q) / Q.ofNat (2 ^ w)
      rw [sumQ_map_const]
      have hc := otp_key_count_eq_one e ct
      unfold otpKeyCount at hc
      rw [hc, Q.ofNat_one, Q.one_mul]
    rw [tvDist_congr_right _ U
          (pushforward (fun s => hybridElasticEncryptFlat kQkd rLoc s x) U) hunif]
    exact Q.le_trans (tvDist_data_processing _ S_pqc U) hpqc
  have htri := tvDist_triangle
    (pushforward (fun s => hybridElasticEncryptFlat kQkd rLoc s x₁) S_pqc) U
    (pushforward (fun s => hybridElasticEncryptFlat kQkd rLoc s x₂) S_pqc)
  have h1 := hclose x₁
  have h2 : tvDist U (pushforward (fun s => hybridElasticEncryptFlat kQkd rLoc s x₂) S_pqc) ≤ epsPQC := by
    rw [tvDist_symm]; exact hclose x₂
  have h2e : epsPQC + epsPQC = (2 : Q) * epsPQC := by
    have htwo : (2 : Q) = 1 + 1 := by decide
    rw [htwo, Q.right_distrib, Q.one_mul]
  exact Q.le_trans htri (h2e ▸ Q.add_le_add h1 h2)

/-- Exact `Δ_TV = 0` corollary of PQC fallback for ideal PQC keystream under ANY compromised `(kQkd, rLoc)`. -/
theorem hybrid_elastic_pqc_fallback_exact {h B : Nat}
    (kQkd rLoc : Fin (1 + h + B) → Bool) (x₁ x₂ : Option (MsgLe B)) :
    tvDist
      (pushforward (fun s => hybridElasticEncryptFlat kQkd rLoc s x₁) (uniformDist (1 + h + B)))
      (pushforward (fun s => hybridElasticEncryptFlat kQkd rLoc s x₂) (uniformDist (1 + h + B))) = 0 := by
  have hle := hybrid_elastic_pqc_fallback kQkd rLoc (uniformDist (1 + h + B)) 0
    (by rw [tvDist_self]; exact Q.le_refl 0) x₁ x₂
  rw [Q.mul_zero] at hle
  exact Q.le_antisymm hle (tvDist_nonneg _ _)

end StatefulCursor
end VerifiedQKD
