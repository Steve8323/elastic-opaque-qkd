/-
  VerifiedQKD.VerifiedCodegen
  BIT-EXACT MACHINE-WORD REFINEMENT PROOFS LINKING `CodegenIR` TO `FastMersenne`
  (Pure Lean 4, Zero Mathlib, Zero `sorry`, Zero Custom Axioms, Zero `native_decide`).

  Imports `VerifiedQKD.CodegenIR` (IR, Leakage Trace Operational Semantics,
  `ct_noninterference`, verified ASTs, Mesh Header & Elastic Body CT proofs) and
  `VerifiedQKD.FastMersenne` to prove end-to-end bit-exact refinement for:
    - `ir_ct_cond_sub_m127_correct` (exact `(s + 1) >> 127` branchless reduction, zero overflow)
    - `ir_m127_add_correct`         (exact `(a + b) % M127`, zero overflow)
    - `ir_m127_mul_correct`         (4-product 64x64->128 + Mersenne fold = `(a * b) % M127`)
    - `ir_m127_fma_eq_mersenne127Fma` & `ir_m127_fma_correct` (= `FastMersenne.mersenne127Fma`)
    - `ir_m61_fma_eq_mersenne61Fma`   & `ir_m61_fma_correct`  (= `FastMersenne.mersenne61Fma`)
-/
import VerifiedQKD.CodegenIR
import VerifiedQKD.FastMersenne

namespace VerifiedQKD
namespace VerifiedCodegen

open VerifiedQKD.FastMersenne

theorem U128Limbs.toNat_m127Const : U128Limbs.m127Const.toNat = M127 := by
  decide

/-! ### 1. Exactness of `ir_ct_cond_sub_m127` & `ir_m127_add` -/

theorem ctCondSubM127Limbs_correct (s : U128Limbs) (hs : s.toNat < 2 * M127) :
    (ctCondSubM127Limbs s).toNat = s.toNat % M127 ∧ (ctCondSubM127Limbs s).toNat < M127 := by
  unfold ctCondSubM127Limbs
  dsimp only
  have hM127 : M127 = 2 ^ 127 - 1 := rfl
  have hM_pos : 0 < M127 := by decide
  have hs_plus1_lt : s.toNat + 1 < 2 ^ 128 := by omega
  have h1_toNat : ({ lo := 1, hi := 0 } : U128Limbs).toNat = 1 := by decide
  have hsp1 : (s.add { lo := 1, hi := 0 }).toNat = s.toNat + 1 := by
    rw [U128Limbs.toNat_add, h1_toNat, Nat.mod_eq_of_lt hs_plus1_lt]
  have hshr : ((s.add { lo := 1, hi := 0 }).shr 127).toNat = (s.toNat + 1) / 2 ^ 127 := by
    rw [U128Limbs.toNat_shr, hsp1]
  have hge_toNat : ((s.add { lo := 1, hi := 0 }).shr 127).lo.toNat = (s.toNat + 1) / 2 ^ 127 := by
    rw [U128Limbs.lo_toNat, hshr]
    have hlt2 : (s.toNat + 1) / 2 ^ 127 < 2 ^ 64 := by omega
    exact Nat.mod_eq_of_lt hlt2
  by_cases hge : s.toNat ≥ M127
  · have hdiv1 : (s.toNat + 1) / 2 ^ 127 = 1 := by omega
    have hlo1 : ((s.add { lo := 1, hi := 0 }).shr 127).lo = 1 :=
      u64_eq_of_toNat_eq (by rw [hge_toNat, hdiv1]; rfl)
    rw [hlo1, ctMask128Op_one, U128Limbs.land_allOnes]
    have hsub : (s.sub U128Limbs.m127Const).toNat = s.toNat - M127 := by
      rw [U128Limbs.toNat_sub_of_le (by rw [U128Limbs.toNat_m127Const]; omega),
          U128Limbs.toNat_m127Const]
    rw [hsub]
    have hmod : mersenneCondSub M127 s.toNat = s.toNat % M127 :=
      mersenneCondSub_eq_mod hM_pos hs
    unfold mersenneCondSub at hmod
    simp only [hge, ↓reduceIte] at hmod
    exact ⟨hmod, by omega⟩
  · have hdiv0 : (s.toNat + 1) / 2 ^ 127 = 0 := by omega
    have hlo0 : ((s.add { lo := 1, hi := 0 }).shr 127).lo = 0 :=
      u64_eq_of_toNat_eq (by rw [hge_toNat, hdiv0]; rfl)
    rw [hlo0, ctMask128Op_zero, U128Limbs.land_zero]
    have hsub : (s.sub U128Limbs.zero).toNat = s.toNat := by
      rw [U128Limbs.toNat_sub_of_le (by rw [U128Limbs.toNat_zero]; omega),
          U128Limbs.toNat_zero, Nat.sub_zero]
    rw [hsub]
    exact ⟨(Nat.mod_eq_of_lt (by omega)).symm, by omega⟩

theorem ir_ct_cond_sub_m127_correct (s : U128Limbs) (hs : s.toNat < 2 * M127) :
    let st := CTState.empty.setVar "s" (.v128 s)
    let res := evalProgLeak ir_ct_cond_sub_m127 st
    res.1 = .v128 (ctCondSubM127Limbs s) ∧
    res.1.as128.toNat = s.toNat % M127 ∧
    res.1.as128.toNat < M127 ∧
    res.2 = [] := by
  dsimp only
  have hval : evalProgLeak ir_ct_cond_sub_m127 (CTState.empty.setVar "s" (.v128 s)) =
      (.v128 (ctCondSubM127Limbs s), []) := by
    simp [ir_ct_cond_sub_m127, evalProgLeak, evalStmtsLeak_cons_assign, evalStmtsLeak_nil,
          evalExpr, CTState.setVar, CTVal.as64, CTVal.as128, ctCondSubM127Limbs, U128Limbs.m127Const]
  rw [hval]
  have ⟨hmod, hlt⟩ := ctCondSubM127Limbs_correct s hs
  exact ⟨rfl, hmod, hlt, rfl⟩

theorem ir_m127_add_correct (a b : U128Limbs) (ha : a.toNat < M127) (hb : b.toNat < M127) :
    let st := (CTState.empty.setVar "a" (.v128 a)).setVar "b" (.v128 b)
    let res := evalProgLeak ir_m127_add st
    res.1.as128.toNat = (a.toNat + b.toNat) % M127 ∧
    res.1.as128.toNat < M127 ∧
    res.2 = [] := by
  dsimp only
  have hval : evalProgLeak ir_m127_add ((CTState.empty.setVar "a" (.v128 a)).setVar "b" (.v128 b)) =
      (.v128 (ctCondSubM127Limbs (a.add b)), []) := by
    simp [ir_m127_add, evalProgLeak, evalStmtsLeak_cons_assign, evalStmtsLeak_nil,
          evalExpr, CTState.setVar, CTVal.as64, CTVal.as128, ctCondSubM127Limbs, U128Limbs.m127Const]
  rw [hval]
  have hsum_lt128 : a.toNat + b.toNat < 2 ^ 128 := by
    have : 2 * M127 < 2 ^ 128 := by decide
    omega
  have hs_eq : (a.add b).toNat = a.toNat + b.toNat := by
    rw [U128Limbs.toNat_add, Nat.mod_eq_of_lt hsum_lt128]
  have ⟨hmod, hlt⟩ := ctCondSubM127Limbs_correct (a.add b) (by omega)
  rw [hs_eq] at hmod
  exact ⟨hmod, hlt, rfl⟩

/-! ### 2. Exactness of 4-Product `ir_m127_fma` & `ir_m127_mul` (Refining `FastMersenne.mersenne127Fma`) -/

private theorem nat_two_mul_or_bit (k b : Nat) (hb : b ≤ 1) :
    (2 * k) ||| b = 2 * k + b := by
  have hcases : b = 0 ∨ b = 1 := by omega
  rcases hcases with rfl | rfl
  · simp
  · apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp [Nat.testBit_zero]
    | succ j =>
      rw [Nat.testBit_or]
      have h1 : Nat.testBit 1 (j + 1) = false := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hlt : 1 < 2 ^ (j + 1) := by
          have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [Nat.div_eq_of_lt hlt]
        rfl
      have h2 : Nat.testBit (2 * k + 1) (j + 1) = Nat.testBit (2 * k) (j + 1) := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have hdiv : (2 * k + 1) / 2 = (2 * k) / 2 := by omega
        rw [hdiv]
      rw [h1, Bool.or_false, h2]

private theorem u128_shl1_or_bit (hi128 : U128Limbs) (bit : UInt64)
    (hhi : hi128.toNat < 2 ^ 126) (hbit : bit.toNat ≤ 1) :
    ((hi128.shl 1).lor (U128Limbs.zext64 bit)).toNat = 2 * hi128.toNat + bit.toNat := by
  let x := hi128.shl 1
  have hx_toNat : x.toNat = 2 * hi128.toNat := by
    show (hi128.shl 1).toNat = 2 * hi128.toNat
    rw [U128Limbs.toNat_shl]
    have h1 : 1 % 128 = 1 := rfl
    rw [h1, Nat.pow_one, Nat.mul_comm]
    exact Nat.mod_eq_of_lt (by omega)
  have hx_lo_even : x.lo.toNat % 2 = 0 := by
    rw [U128Limbs.lo_toNat, hx_toNat]
    have hpow : (2 ^ 64 : Nat) = 2 * 2 ^ 63 := by decide
    omega
  have hx_lo_eq : x.lo.toNat = 2 * (x.lo.toNat / 2) := by omega
  have hlor_lo : (x.lo ||| bit).toNat = x.lo.toNat + bit.toNat := by
    rw [UInt64.toNat_or, hx_lo_eq, nat_two_mul_or_bit _ _ hbit]
  have hlor_hi : (x.hi ||| (0 : UInt64)).toNat = x.hi.toNat := by
    simp
  change (x.lo ||| bit).toNat + 2 ^ 64 * (x.hi ||| (0 : UInt64)).toNat = 2 * hi128.toNat + bit.toNat
  rw [hlor_lo, hlor_hi]
  have hx_decomp : x.lo.toNat + 2 ^ 64 * x.hi.toNat = 2 * hi128.toNat := hx_toNat
  omega

private theorem u64_and_mask63 (x : UInt64) :
    (x &&& (0x7FFFFFFFFFFFFFFF : UInt64)).toNat = x.toNat % 2 ^ 63 := by
  rw [UInt64.toNat_and]
  have hm : (0x7FFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 63 - 1 := by decide
  rw [hm]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 63

theorem m127FmaLimbs_eq_mersenne127Fma (w r acc : U128Limbs)
    (hw : w.toNat < M127) (hr : r.toNat < M127) (hacc : acc.toNat < M127) :
    (m127FmaLimbs w r acc).toNat = mersenne127Fma w.toNat r.toNat acc.toNat ∧
    (m127FmaLimbs w r acc).toNat = (w.toNat + r.toNat * acc.toNat) % M127 ∧
    (m127FmaLimbs w r acc).toNat < M127 := by
  unfold m127FmaLimbs
  dsimp only
  have hr0_lt : r.lo.toNat < 2 ^ 64 := r.lo.toNat_lt
  have ha0_lt : acc.lo.toNat < 2 ^ 64 := acc.lo.toNat_lt
  have hw0_lt : w.lo.toNat < 2 ^ 64 := w.lo.toNat_lt
  have hr1_lt : r.hi.toNat < 2 ^ 63 := by
    have : r.lo.toNat + 2 ^ 64 * r.hi.toNat < 2 ^ 127 - 1 := hr
    omega
  have ha1_lt : acc.hi.toNat < 2 ^ 63 := by
    have : acc.lo.toNat + 2 ^ 64 * acc.hi.toNat < 2 ^ 127 - 1 := hacc
    omega
  have hw1_lt : w.hi.toNat < 2 ^ 63 := by
    have : w.lo.toNat + 2 ^ 64 * w.hi.toNat < 2 ^ 127 - 1 := hw
    omega
  let p00 := U128Limbs.mul64x64 r.lo acc.lo
  let t0  := p00.add (U128Limbs.zext64 w.lo)
  have ht0_bound : r.lo.toNat * acc.lo.toNat + w.lo.toNat < 2 ^ 128 := by
    have hmul : r.lo.toNat * acc.lo.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have htop : (2 ^ 64 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) < 2 ^ 128 := by decide
    omega
  have ht0_eq : t0.toNat = r.lo.toNat * acc.lo.toNat + w.lo.toNat := by
    show (p00.add (U128Limbs.zext64 w.lo)).toNat = _
    rw [U128Limbs.toNat_add, U128Limbs.toNat_mul64x64, U128Limbs.toNat_zext64]
    exact Nat.mod_eq_of_lt ht0_bound
  have hc0_lt : t0.hi.toNat < 2 ^ 64 := t0.hi.toNat_lt
  let p01 := U128Limbs.mul64x64 r.lo acc.hi
  let m1a := p01.add (U128Limbs.zext64 t0.hi)
  let m1  := m1a.add (U128Limbs.zext64 w.hi)
  have hp01_le : r.lo.toNat * acc.hi.toNat ≤ (2 ^ 64 - 1) * (2 ^ 63 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hm1a_bound : r.lo.toNat * acc.hi.toNat + t0.hi.toNat < 2 ^ 128 := by
    have htop : (2 ^ 64 - 1) * (2 ^ 63 - 1) + (2 ^ 64 - 1) < 2 ^ 128 := by decide
    omega
  have hm1a_eq : m1a.toNat = r.lo.toNat * acc.hi.toNat + t0.hi.toNat := by
    show (p01.add (U128Limbs.zext64 t0.hi)).toNat = _
    rw [U128Limbs.toNat_add, U128Limbs.toNat_mul64x64, U128Limbs.toNat_zext64]
    exact Nat.mod_eq_of_lt hm1a_bound
  have hm1_bound : r.lo.toNat * acc.hi.toNat + t0.hi.toNat + w.hi.toNat < 2 ^ 127 := by
    have htop : (2 ^ 64 - 1) * (2 ^ 63 - 1) + (2 ^ 64 - 1) + (2 ^ 63 - 1) < 2 ^ 127 := by decide
    omega
  have hm1_eq : m1.toNat = r.lo.toNat * acc.hi.toNat + t0.hi.toNat + w.hi.toNat := by
    show (m1a.add (U128Limbs.zext64 w.hi)).toNat = _
    rw [U128Limbs.toNat_add, hm1a_eq, U128Limbs.toNat_zext64]
    exact Nat.mod_eq_of_lt (by omega)
  have hm1_hi_lt : m1.hi.toNat < 2 ^ 63 := by
    have : m1.lo.toNat + 2 ^ 64 * m1.hi.toNat = m1.toNat := rfl
    omega
  let p10 := U128Limbs.mul64x64 r.hi acc.lo
  let m2  := p10.add (U128Limbs.zext64 m1.lo)
  have hp10_le : r.hi.toNat * acc.lo.toNat ≤ (2 ^ 63 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hm2_bound : r.hi.toNat * acc.lo.toNat + m1.lo.toNat < 2 ^ 127 := by
    have hm1lo_lt : m1.lo.toNat < 2 ^ 64 := m1.lo.toNat_lt
    have htop : (2 ^ 63 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) < 2 ^ 127 := by decide
    omega
  have hm2_eq : m2.toNat = r.hi.toNat * acc.lo.toNat + m1.lo.toNat := by
    show (p10.add (U128Limbs.zext64 m1.lo)).toNat = _
    rw [U128Limbs.toNat_add, U128Limbs.toNat_mul64x64, U128Limbs.toNat_zext64]
    exact Nat.mod_eq_of_lt (by omega)
  have hm2_hi_lt : m2.hi.toNat < 2 ^ 63 := by
    have : m2.lo.toNat + 2 ^ 64 * m2.hi.toNat = m2.toNat := rfl
    omega
  let p11    := U128Limbs.mul64x64 r.hi acc.hi
  let hi128a := p11.add (U128Limbs.zext64 m1.hi)
  let hi128  := hi128a.add (U128Limbs.zext64 m2.hi)
  have hp11_le : r.hi.toNat * acc.hi.toNat ≤ (2 ^ 63 - 1) * (2 ^ 63 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hhi128a_bound : r.hi.toNat * acc.hi.toNat + m1.hi.toNat < 2 ^ 126 := by
    have htop : (2 ^ 63 - 1) * (2 ^ 63 - 1) + (2 ^ 63 - 1) < 2 ^ 126 := by decide
    omega
  have hhi128a_eq : hi128a.toNat = r.hi.toNat * acc.hi.toNat + m1.hi.toNat := by
    show (p11.add (U128Limbs.zext64 m1.hi)).toNat = _
    rw [U128Limbs.toNat_add, U128Limbs.toNat_mul64x64, U128Limbs.toNat_zext64]
    exact Nat.mod_eq_of_lt (by omega)
  have hhi128_bound : r.hi.toNat * acc.hi.toNat + m1.hi.toNat + m2.hi.toNat < 2 ^ 126 := by
    have htop : (2 ^ 63 - 1) * (2 ^ 63 - 1) + (2 ^ 63 - 1) + (2 ^ 63 - 1) < 2 ^ 126 := by decide
    omega
  have hhi128_eq : hi128.toNat = r.hi.toNat * acc.hi.toNat + m1.hi.toNat + m2.hi.toNat := by
    show (hi128a.add (U128Limbs.zext64 m2.hi)).toNat = _
    rw [U128Limbs.toNat_add, hhi128a_eq, U128Limbs.toNat_zext64]
    exact Nat.mod_eq_of_lt (by omega)
  have h256 :
      t0.lo.toNat + 2 ^ 64 * m2.lo.toNat + 2 ^ 128 * hi128.toNat =
        w.toNat + r.toNat * acc.toNat := by
    have h_t0 : t0.lo.toNat + 2 ^ 64 * t0.hi.toNat = r.lo.toNat * acc.lo.toNat + w.lo.toNat := ht0_eq
    have h_m1 : m1.lo.toNat + 2 ^ 64 * m1.hi.toNat =
        r.lo.toNat * acc.hi.toNat + t0.hi.toNat + w.hi.toNat := hm1_eq
    have h_m2 : m2.lo.toNat + 2 ^ 64 * m2.hi.toNat =
        r.hi.toNat * acc.lo.toNat + m1.lo.toNat := hm2_eq
    have h_hi : hi128.toNat = r.hi.toNat * acc.hi.toNat + m1.hi.toNat + m2.hi.toNat := hhi128_eq
    unfold U128Limbs.toNat
    have hpow : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by decide
    rw [hpow]
    calc
      t0.lo.toNat + 2 ^ 64 * m2.lo.toNat + 2 ^ 64 * 2 ^ 64 * hi128.toNat
          = t0.lo.toNat + 2 ^ 64 * (m2.lo.toNat + 2 ^ 64 * m2.hi.toNat)
              + 2 ^ 64 * 2 ^ 64 * m1.hi.toNat + 2 ^ 64 * 2 ^ 64 * (r.hi.toNat * acc.hi.toNat) := by
            rw [h_hi]; grind
      _ = t0.lo.toNat + 2 ^ 64 * (r.hi.toNat * acc.lo.toNat)
              + 2 ^ 64 * (m1.lo.toNat + 2 ^ 64 * m1.hi.toNat)
              + 2 ^ 64 * 2 ^ 64 * (r.hi.toNat * acc.hi.toNat) := by
            rw [h_m2]; grind
      _ = (t0.lo.toNat + 2 ^ 64 * t0.hi.toNat) + 2 ^ 64 * w.hi.toNat
              + 2 ^ 64 * (r.lo.toNat * acc.hi.toNat) + 2 ^ 64 * (r.hi.toNat * acc.lo.toNat)
              + 2 ^ 64 * 2 ^ 64 * (r.hi.toNat * acc.hi.toNat) := by
            rw [h_m1]; grind
      _ = (w.lo.toNat + 2 ^ 64 * w.hi.toNat) +
            (r.lo.toNat + 2 ^ 64 * r.hi.toNat) * (acc.lo.toNat + 2 ^ 64 * acc.hi.toNat) := by
            rw [h_t0]; grind
  let lo127 : U128Limbs := { lo := t0.lo, hi := m2.lo &&& (0x7FFFFFFFFFFFFFFF : UInt64) }
  let hi127 := (hi128.shl 1).lor (U128Limbs.zext64 (m2.lo >>> (63 : UInt64)))
  have hlo127_eq : lo127.toNat = t0.lo.toNat + 2 ^ 64 * (m2.lo.toNat % 2 ^ 63) := by
    show t0.lo.toNat + 2 ^ 64 * (m2.lo &&& (0x7FFFFFFFFFFFFFFF : UInt64)).toNat = _
    rw [u64_and_mask63]
  have hlo127_lt : lo127.toNat < base127 := by
    have ht0lo_lt : t0.lo.toNat < 2 ^ 64 := t0.lo.toNat_lt
    have hm2mod_lt : m2.lo.toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
    have hB : base127 = 2 ^ 127 := rfl
    omega
  have hbit_le : (m2.lo >>> (63 : UInt64)).toNat ≤ 1 := by
    rw [u64_shr63_toNat]
    have hm2lo_lt : m2.lo.toNat < 2 ^ 64 := m2.lo.toNat_lt
    omega
  have hhi127_eq : hi127.toNat = 2 * hi128.toNat + m2.lo.toNat / 2 ^ 63 := by
    rw [u128_shl1_or_bit hi128 (m2.lo >>> (63 : UInt64)) (by omega) hbit_le, u64_shr63_toNat]
  have hsplit : lo127.toNat + base127 * hi127.toNat = w.toNat + r.toNat * acc.toNat := by
    rw [hlo127_eq, hhi127_eq, ← h256]
    have hdm : m2.lo.toNat = m2.lo.toNat % 2 ^ 63 + 2 ^ 63 * (m2.lo.toNat / 2 ^ 63) := by
      have := Nat.mod_add_div m2.lo.toNat (2 ^ 63)
      omega
    have hB : base127 = 2 ^ 127 := rfl
    have hp1 : (2 ^ 128 : Nat) = 2 ^ 127 * 2 := by decide
    have hp2 : (2 ^ 64 : Nat) * 2 ^ 63 = 2 ^ 127 := by decide
    rw [hB]
    grind
  have hlo_mod : lo127.toNat = (w.toNat + r.toNat * acc.toNat) % base127 := by
    rw [← hsplit, Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo127_lt]
  have hhi_div : hi127.toNat = (w.toNat + r.toNat * acc.toNat) / base127 := by
    rw [← hsplit, Nat.mul_comm, Nat.add_mul_div_right _ _ (by decide : 0 < base127),
        Nat.div_eq_of_lt hlo127_lt, Nat.zero_add]
  have hs_lt_2M : lo127.toNat + hi127.toNat < 2 * M127 := by
    have hprod : r.toNat * acc.toNat ≤ (M127 - 1) * (M127 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hupper : (M127 - 1) + (M127 - 1) * (M127 - 1) < (M127 - 1) * base127 := by decide
    have ht_lt : w.toNat + r.toNat * acc.toNat < (M127 - 1) * base127 := by omega
    have hdiv_lt : hi127.toNat < M127 - 1 := by
      rw [hhi_div]
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < base127)).mpr ht_lt
    have hBM : base127 = M127 + 1 := by decide
    omega
  have hs_eq : (lo127.add hi127).toNat = lo127.toNat + hi127.toNat := by
    rw [U128Limbs.toNat_add]
    have h2M_lt : 2 * M127 < 2 ^ 128 := by decide
    exact Nat.mod_eq_of_lt (by omega)
  have ⟨hcond_mod, hcond_lt⟩ := ctCondSubM127Limbs_correct (lo127.add hi127) (by omega)
  have hfma_exact := mersenne127_fma_exact w.toNat r.toNat acc.toNat hw hr hacc
  have hfinal_mod : (ctCondSubM127Limbs (lo127.add hi127)).toNat =
      (w.toNat + r.toNat * acc.toNat) % M127 := by
    rw [hcond_mod, hs_eq, hlo_mod, hhi_div]
    exact mersenne_split_mod 127 (w.toNat + r.toNat * acc.toNat) (by omega)
  exact ⟨by rw [hfinal_mod, hfma_exact], hfinal_mod, hcond_lt⟩

theorem ir_m127_fma_eq_mersenne127Fma (w r acc : U128Limbs)
    (hw : w.toNat < M127) (hr : r.toNat < M127) (hacc : acc.toNat < M127) :
    let st := ((CTState.empty.setVar "w" (.v128 w)).setVar "r" (.v128 r)).setVar "acc" (.v128 acc)
    let res := evalProgLeak ir_m127_fma st
    res.1.as128.toNat = mersenne127Fma w.toNat r.toNat acc.toNat ∧
    res.1.as128.toNat = (w.toNat + r.toNat * acc.toNat) % M127 ∧
    res.1.as128.toNat < M127 ∧
    res.2 = [] := by
  dsimp only
  have hval : evalProgLeak ir_m127_fma
      (((CTState.empty.setVar "w" (.v128 w)).setVar "r" (.v128 r)).setVar "acc" (.v128 acc)) =
      (.v128 (m127FmaLimbs w r acc), []) := by
    simp [ir_m127_fma, evalProgLeak, evalStmtsLeak_cons_assign, evalStmtsLeak_nil,
          evalExpr, CTState.setVar, CTVal.as64, CTVal.as128, m127FmaLimbs,
          ctCondSubM127Limbs, U128Limbs.m127Const]
  rw [hval]
  have ⟨h1, h2, h3⟩ := m127FmaLimbs_eq_mersenne127Fma w r acc hw hr hacc
  exact ⟨h1, h2, h3, rfl⟩

theorem ir_m127_fma_correct (w r acc : U128Limbs)
    (hw : w.toNat < M127) (hr : r.toNat < M127) (hacc : acc.toNat < M127) :
    let st := ((CTState.empty.setVar "w" (.v128 w)).setVar "r" (.v128 r)).setVar "acc" (.v128 acc)
    (evalProgResult ir_m127_fma st).as128.toNat = (w.toNat + r.toNat * acc.toNat) % M127 :=
  (ir_m127_fma_eq_mersenne127Fma w r acc hw hr hacc).2.1

private theorem u128_add_zero (x : U128Limbs) : x.add (U128Limbs.zext64 0) = x := by
  apply U128Limbs.ext_toNat
  rw [U128Limbs.toNat_add, U128Limbs.toNat_zext64]
  change (x.toNat + 0) % 2 ^ 128 = x.toNat
  rw [Nat.add_zero, Nat.mod_eq_of_lt x.toNat_lt]

theorem m127MulLimbs_eq_fma_zero (a b : U128Limbs) :
    m127MulLimbs a b = m127FmaLimbs U128Limbs.zero a b := by
  unfold m127MulLimbs m127FmaLimbs U128Limbs.zero
  simp only [u128_add_zero]

theorem ir_m127_mul_correct (a b : U128Limbs) (ha : a.toNat < M127) (hb : b.toNat < M127) :
    let st := (CTState.empty.setVar "a" (.v128 a)).setVar "b" (.v128 b)
    let res := evalProgLeak ir_m127_mul st
    res.1.as128.toNat = (a.toNat * b.toNat) % M127 ∧
    res.1.as128.toNat < M127 ∧
    res.2 = [] := by
  dsimp only
  have hval : evalProgLeak ir_m127_mul ((CTState.empty.setVar "a" (.v128 a)).setVar "b" (.v128 b)) =
      (.v128 (m127MulLimbs a b), []) := by
    simp [ir_m127_mul, evalProgLeak, evalStmtsLeak_cons_assign, evalStmtsLeak_nil,
          evalExpr, CTState.setVar, CTVal.as64, CTVal.as128, m127MulLimbs,
          ctCondSubM127Limbs, U128Limbs.m127Const]
  rw [hval, m127MulLimbs_eq_fma_zero]
  have h0 : U128Limbs.zero.toNat < M127 := by decide
  have ⟨_, hmod, hlt⟩ := m127FmaLimbs_eq_mersenne127Fma U128Limbs.zero a b h0 ha hb
  rw [U128Limbs.toNat_zero, Nat.zero_add] at hmod
  exact ⟨hmod, hlt, rfl⟩

/-! ### 3. Exactness of `ir_m61_fma` (Refining `FastMersenne.mersenne61Fma`) -/

theorem ir_m61_fma_eq_mersenne61Fma (w r acc : UInt64)
    (hw : w.toNat < M61) (hr : r.toNat < M61) (hacc : acc.toNat < M61) :
    let st := ((CTState.empty.setVar "w" (.v64 w)).setVar "r" (.v64 r)).setVar "acc" (.v64 acc)
    let res := evalProgLeak ir_m61_fma st
    res.1.as64.toNat = mersenne61Fma w.toNat r.toNat acc.toNat ∧
    res.1.as64.toNat = (w.toNat + r.toNat * acc.toNat) % M61 ∧
    res.1.as64.toNat < M61 ∧
    res.2 = [] := by
  dsimp only
  have hval : evalProgLeak ir_m61_fma
      (((CTState.empty.setVar "w" (.v64 w)).setVar "r" (.v64 r)).setVar "acc" (.v64 acc)) =
      (.v64 (m61FmaU64 w r acc), []) := by
    simp [ir_m61_fma, evalProgLeak, evalStmtsLeak_cons_assign, evalStmtsLeak_nil,
          evalExpr, CTState.setVar, CTVal.as64, CTVal.as128, m61FmaU64]
  rw [hval]
  unfold m61FmaU64
  dsimp only
  have hM61 : M61 = 2 ^ 61 - 1 := rfl
  have hB61 : base61 = 2 ^ 61 := rfl
  have hprod : r.toNat * acc.toNat ≤ (M61 - 1) * (M61 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have ht_upper : (M61 - 1) + (M61 - 1) * (M61 - 1) < (M61 - 1) * base61 := by decide
  have ht_lt_mul : w.toNat + r.toNat * acc.toNat < (M61 - 1) * base61 := by omega
  have ht_lt128 : w.toNat + r.toNat * acc.toNat < 2 ^ 128 := by
    have : (M61 - 1) * base61 < 2 ^ 128 := by decide
    omega
  let t := (U128Limbs.zext64 w).add (U128Limbs.mul64x64 r acc)
  have ht_eq : t.toNat = w.toNat + r.toNat * acc.toNat := by
    show ((U128Limbs.zext64 w).add (U128Limbs.mul64x64 r acc)).toNat = _
    rw [U128Limbs.toNat_add, U128Limbs.toNat_zext64, U128Limbs.toNat_mul64x64,
        Nat.mod_eq_of_lt ht_lt128]
  have hlo_eq : (t.lo &&& (0x1FFFFFFFFFFFFFFF : UInt64)).toNat = t.toNat % base61 := by
    rw [UInt64.toNat_and]
    have hm : (0x1FFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 61 - 1 := by decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod, U128Limbs.lo_toNat, hB61]
    have hdiv64 : (2 ^ 64 : Nat) = 2 ^ 61 * 2 ^ 3 := by decide
    rw [hdiv64, Nat.mod_mul_right_mod]
  have hhi_lt : t.toNat / base61 < M61 - 1 := by
    rw [ht_eq]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < base61)).mpr ht_lt_mul
  have hhi_eq : (t.shr 61).lo.toNat = t.toNat / base61 := by
    rw [U128Limbs.lo_toNat, U128Limbs.toNat_shr]
    have h61 : 61 % 128 = 61 := rfl
    rw [h61, ← hB61]
    have hlt64 : t.toNat / base61 < 2 ^ 64 := by
      have : M61 - 1 < 2 ^ 64 := by decide
      omega
    exact Nat.mod_eq_of_lt hlt64
  let lo := t.lo &&& (0x1FFFFFFFFFFFFFFF : UInt64)
  let hi := (t.shr 61).lo
  let s  := lo + hi
  have hlo_le : lo.toNat ≤ M61 := by
    rw [hlo_eq]
    have hlt := Nat.mod_lt t.toNat (by decide : 0 < base61)
    omega
  have hs_lt_2M : lo.toNat + hi.toNat < 2 * M61 := by
    have : hi.toNat < M61 - 1 := by rw [hhi_eq]; exact hhi_lt
    have hMge : 4 ≤ M61 := by decide
    omega
  have hs_eq : s.toNat = lo.toNat + hi.toNat := by
    show (lo + hi).toNat = _
    rw [UInt64.toNat_add]
    have h2M_lt64 : 2 * M61 < 2 ^ 64 := by decide
    exact Nat.mod_eq_of_lt (by omega)
  have hsp1_eq : (s + 1).toNat = s.toNat + 1 := by
    rw [UInt64.toNat_add]
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h2M_lt64 : 2 * M61 < 2 ^ 64 := by decide
    rw [h1]
    exact Nat.mod_eq_of_lt (by omega)
  have hge_toNat : ((s + 1) >>> (61 : UInt64)).toNat = (s.toNat + 1) / 2 ^ 61 := by
    rw [u64_shr_toNat, hsp1_eq]
    rfl
  have hM61_u64 : (0x1FFFFFFFFFFFFFFF : UInt64).toNat = M61 := by decide
  have hres_eq : (s - ((0x1FFFFFFFFFFFFFFF : UInt64) &&& ctMask64Op ((s + 1) >>> (61 : UInt64)))).toNat =
      mersenneCondSub M61 s.toNat := by
    by_cases hge : s.toNat ≥ M61
    · have hdiv1 : (s.toNat + 1) / 2 ^ 61 = 1 := by omega
      have hge1 : (s + 1) >>> (61 : UInt64) = 1 :=
        u64_eq_of_toNat_eq (by rw [hge_toNat, hdiv1]; rfl)
      rw [hge1, ctMask64Op_one]
      have hand : (0x1FFFFFFFFFFFFFFF : UInt64) &&& (0xFFFFFFFFFFFFFFFF : UInt64) = 0x1FFFFFFFFFFFFFFF := by
        decide
      rw [hand]
      have hsub : (s - (0x1FFFFFFFFFFFFFFF : UInt64)).toNat = s.toNat - M61 := by
        rw [u64_sub_toNat_of_le (by rw [hM61_u64]; omega), hM61_u64]
      rw [hsub]
      unfold mersenneCondSub
      simp [hge]
    · have hdiv0 : (s.toNat + 1) / 2 ^ 61 = 0 := by omega
      have hge0 : (s + 1) >>> (61 : UInt64) = 0 :=
        u64_eq_of_toNat_eq (by rw [hge_toNat, hdiv0]; rfl)
      rw [hge0, ctMask64Op_zero]
      have hand : (0x1FFFFFFFFFFFFFFF : UInt64) &&& (0 : UInt64) = 0 := by decide
      rw [hand]
      have hsub : (s - (0 : UInt64)).toNat = s.toNat := by simp
      rw [hsub]
      unfold mersenneCondSub
      simp [hge]
  have hfma_val : mersenneCondSub M61 s.toNat = mersenne61Fma w.toNat r.toNat acc.toNat := by
    unfold mersenne61Fma
    rw [hs_eq, hlo_eq, hhi_eq, ht_eq]
  have hfma_exact := mersenne61_fma_exact w.toNat r.toNat acc.toNat hw hr hacc
  have hlt_M61 : (w.toNat + r.toNat * acc.toNat) % M61 < M61 :=
    Nat.mod_lt _ (by decide : 0 < M61)
  have hmain : (s - ((0x1FFFFFFFFFFFFFFF : UInt64) &&& ctMask64Op ((s + 1) >>> (61 : UInt64)))).toNat =
      mersenne61Fma w.toNat r.toNat acc.toNat := by
    rw [hres_eq, hfma_val]
  dsimp only [CTVal.as64]
  refine ⟨hmain, by rw [hmain, hfma_exact], by rw [hmain, hfma_exact]; exact hlt_M61, rfl⟩

theorem ir_m61_fma_correct (w r acc : UInt64)
    (hw : w.toNat < M61) (hr : r.toNat < M61) (hacc : acc.toNat < M61) :
    let st := ((CTState.empty.setVar "w" (.v64 w)).setVar "r" (.v64 r)).setVar "acc" (.v64 acc)
    (evalProgResult ir_m61_fma st).as64.toNat = (w.toNat + r.toNat * acc.toNat) % M61 :=
  (ir_m61_fma_eq_mersenne61Fma w r acc hw hr hacc).2.1

end VerifiedCodegen
end VerifiedQKD
