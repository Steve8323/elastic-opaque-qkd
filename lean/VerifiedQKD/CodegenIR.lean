/-
  VerifiedQKD.CodegenIR
  SELF-CONTAINED CONSTANT-TIME SSA/IMPERATIVE IR, LEAKAGE TRACE OPERATIONAL SEMANTICS,
  STATIC TAINT NON-INTERFERENCE, AND VERIFIED IR PROGRAM ASTs
  (Pure Lean 4, Zero Imports, Zero Mathlib, Zero `sorry`, Zero Custom Axioms).

  Imported by BOTH:
    - `VerifiedQKD.VerifiedCodegen` (proves bit-exact refinement of `ir_m127_fma` & `ir_m61_fma`
      to `FastMersenne.mersenne127Fma` / `FastMersenne.mersenne61Fma`, plus overflow-free M127 add/mul)
    - `VerifiedQKD.CEmitter` (`lake exe qkd_codegen`, emitting `c_engine/verified_generated_m127.h`
      directly from `allVerifiedProgs` without colliding with `Engine.lean`'s `_root_.main`).
-/

namespace VerifiedQKD
namespace VerifiedCodegen

/-! ### Part 0: Core `UInt64` Exact-Arithmetic Helpers -/

theorem u64_eq_of_toNat_eq {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem u64_sub_toNat_of_le {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [UInt64.toNat_sub]
  have ha : a.toNat < 2 ^ 64 := a.toNat_lt
  have hb : b.toNat < 2 ^ 64 := b.toNat_lt
  have heq : 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem u64_shr_toNat (x k : UInt64) :
    (x >>> k).toNat = x.toNat / 2 ^ (k.toNat % 64) := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

theorem u64_shl_toNat (x k : UInt64) :
    (x <<< k).toNat = (x.toNat * 2 ^ (k.toNat % 64)) % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem u64_and_allOnes (x : UInt64) : x &&& (0xFFFFFFFFFFFFFFFF : UInt64) = x := by
  apply UInt64.eq_of_toBitVec_eq
  change x.toBitVec &&& BitVec.allOnes 64 = x.toBitVec
  exact BitVec.and_allOnes

theorem u64_allOnes_or (x : UInt64) : (0xFFFFFFFFFFFFFFFF : UInt64) ||| x = 0xFFFFFFFFFFFFFFFF := by
  apply UInt64.eq_of_toBitVec_eq
  change BitVec.allOnes 64 ||| x.toBitVec = BitVec.allOnes 64
  exact BitVec.allOnes_or

theorem u64_shr63_toNat (x : UInt64) : (x >>> (63 : UInt64)).toNat = x.toNat / 2 ^ 63 := by
  rw [u64_shr_toNat]
  rfl

/-! ### Part 1: Machine-Word 128-Bit Limb-Pairs (`U128Limbs`) & Exact Arithmetic Lemmas -/

/-- Exact 128-bit unsigned machine word represented as a `(lo, hi)` pair of `UInt64` limbs. -/
structure U128Limbs where
  lo : UInt64
  hi : UInt64
  deriving DecidableEq, Repr, BEq

/-- Mathematical `Nat` value of a 128-bit limb-pair: `lo + 2^64 * hi`. -/
def U128Limbs.toNat (x : U128Limbs) : Nat :=
  x.lo.toNat + 2 ^ 64 * x.hi.toNat

/-- Construct a `U128Limbs` from a natural number (wrapping modulo `2^128`). -/
def U128Limbs.ofNat (n : Nat) : U128Limbs :=
  { lo := UInt64.ofNat (n % 2 ^ 64)
    hi := UInt64.ofNat ((n / 2 ^ 64) % 2 ^ 64) }

def U128Limbs.zero : U128Limbs := { lo := 0, hi := 0 }
def U128Limbs.allOnes : U128Limbs := { lo := 0xFFFFFFFFFFFFFFFF, hi := 0xFFFFFFFFFFFFFFFF }
def U128Limbs.m127Const : U128Limbs := { lo := 0xFFFFFFFFFFFFFFFF, hi := 0x7FFFFFFFFFFFFFFF }

theorem U128Limbs.toNat_lt (x : U128Limbs) : x.toNat < 2 ^ 128 := by
  unfold U128Limbs.toNat
  have hlo : x.lo.toNat < 2 ^ 64 := x.lo.toNat_lt
  have hhi : x.hi.toNat < 2 ^ 64 := x.hi.toNat_lt
  omega

theorem U128Limbs.toNat_ofNat (n : Nat) : (U128Limbs.ofNat n).toNat = n % 2 ^ 128 := by
  unfold U128Limbs.ofNat U128Limbs.toNat
  dsimp only
  have hlo : (UInt64.ofNat (n % 2 ^ 64)).toNat = n % 2 ^ 64 := by
    change (BitVec.ofNat 64 (n % 2 ^ 64)).toNat = n % 2 ^ 64
    rw [BitVec.toNat_ofNat, Nat.mod_mod]
  have hhi : (UInt64.ofNat ((n / 2 ^ 64) % 2 ^ 64)).toNat = (n / 2 ^ 64) % 2 ^ 64 := by
    change (BitVec.ofNat 64 ((n / 2 ^ 64) % 2 ^ 64)).toNat = (n / 2 ^ 64) % 2 ^ 64
    rw [BitVec.toNat_ofNat, Nat.mod_mod]
  rw [hlo, hhi]
  have hpow : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by decide
  rw [hpow, Nat.mod_mul]

theorem U128Limbs.ext_toNat {a b : U128Limbs} (h : a.toNat = b.toNat) : a = b := by
  cases a with | mk alo ahi =>
  cases b with | mk blo bhi =>
  unfold U128Limbs.toNat at h
  dsimp only at h
  have halo : alo.toNat < 2 ^ 64 := alo.toNat_lt
  have hblo : blo.toNat < 2 ^ 64 := blo.toNat_lt
  have hlo : alo.toNat = blo.toNat := by omega
  have hhi : ahi.toNat = bhi.toNat := by omega
  have hlo' : alo = blo := u64_eq_of_toNat_eq hlo
  have hhi' : ahi = bhi := u64_eq_of_toNat_eq hhi
  subst hlo'; subst hhi'; rfl

theorem U128Limbs.ofNat_toNat (x : U128Limbs) : U128Limbs.ofNat x.toNat = x := by
  apply U128Limbs.ext_toNat
  rw [U128Limbs.toNat_ofNat, Nat.mod_eq_of_lt x.toNat_lt]

theorem U128Limbs.toNat_zero : U128Limbs.zero.toNat = 0 := by
  decide

theorem U128Limbs.lo_toNat (x : U128Limbs) : x.lo.toNat = x.toNat % 2 ^ 64 := by
  unfold U128Limbs.toNat
  have hlo : x.lo.toNat < 2 ^ 64 := x.lo.toNat_lt
  omega

theorem U128Limbs.hi_toNat (x : U128Limbs) : x.hi.toNat = x.toNat / 2 ^ 64 := by
  unfold U128Limbs.toNat
  have hlo : x.lo.toNat < 2 ^ 64 := x.lo.toNat_lt
  omega

/-- Exact 128-bit modular operations on `U128Limbs` (1-to-1 with C11 `__uint128_t`). -/
def U128Limbs.add (a b : U128Limbs) : U128Limbs :=
  U128Limbs.ofNat (a.toNat + b.toNat)

def U128Limbs.sub (a b : U128Limbs) : U128Limbs :=
  U128Limbs.ofNat (a.toNat + (2 ^ 128 - b.toNat))

def U128Limbs.mul64x64 (a b : UInt64) : U128Limbs :=
  U128Limbs.ofNat (a.toNat * b.toNat)

def U128Limbs.zext64 (a : UInt64) : U128Limbs :=
  { lo := a, hi := 0 }

def U128Limbs.shl (a : U128Limbs) (k : Nat) : U128Limbs :=
  U128Limbs.ofNat (a.toNat * 2 ^ (k % 128))

def U128Limbs.shr (a : U128Limbs) (k : Nat) : U128Limbs :=
  U128Limbs.ofNat (a.toNat / 2 ^ (k % 128))

def U128Limbs.land (a b : U128Limbs) : U128Limbs :=
  { lo := a.lo &&& b.lo, hi := a.hi &&& b.hi }

def U128Limbs.lor (a b : U128Limbs) : U128Limbs :=
  { lo := a.lo ||| b.lo, hi := a.hi ||| b.hi }

def U128Limbs.lxor (a b : U128Limbs) : U128Limbs :=
  { lo := a.lo ^^^ b.lo, hi := a.hi ^^^ b.hi }

def U128Limbs.lnot (a : U128Limbs) : U128Limbs :=
  { lo := ~~~a.lo, hi := ~~~a.hi }

theorem U128Limbs.toNat_add (a b : U128Limbs) :
    (a.add b).toNat = (a.toNat + b.toNat) % 2 ^ 128 :=
  U128Limbs.toNat_ofNat _

theorem U128Limbs.toNat_sub_of_le {a b : U128Limbs} (h : b.toNat ≤ a.toNat) :
    (a.sub b).toNat = a.toNat - b.toNat := by
  unfold U128Limbs.sub
  rw [U128Limbs.toNat_ofNat]
  have ha : a.toNat < 2 ^ 128 := a.toNat_lt
  have hb : b.toNat < 2 ^ 128 := b.toNat_lt
  have heq : a.toNat + (2 ^ 128 - b.toNat) = (a.toNat - b.toNat) + 2 ^ 128 := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem U128Limbs.toNat_mul64x64 (a b : UInt64) :
    (U128Limbs.mul64x64 a b).toNat = a.toNat * b.toNat := by
  unfold U128Limbs.mul64x64
  rw [U128Limbs.toNat_ofNat]
  have ha : a.toNat < 2 ^ 64 := a.toNat_lt
  have hb : b.toNat < 2 ^ 64 := b.toNat_lt
  have hlt : a.toNat * b.toNat < 2 ^ 128 := by
    have h1 : a.toNat * b.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (2 ^ 64 - 1) * (2 ^ 64 - 1) < 2 ^ 128 := by decide
    exact Nat.lt_of_le_of_lt h1 h2
  exact Nat.mod_eq_of_lt hlt

theorem U128Limbs.toNat_zext64 (a : UInt64) : (U128Limbs.zext64 a).toNat = a.toNat := by
  simp [U128Limbs.zext64, U128Limbs.toNat]

theorem U128Limbs.toNat_shl (a : U128Limbs) (k : Nat) :
    (a.shl k).toNat = (a.toNat * 2 ^ (k % 128)) % 2 ^ 128 :=
  U128Limbs.toNat_ofNat _

theorem U128Limbs.toNat_shr (a : U128Limbs) (k : Nat) :
    (a.shr k).toNat = a.toNat / 2 ^ (k % 128) := by
  unfold U128Limbs.shr
  rw [U128Limbs.toNat_ofNat]
  have ha : a.toNat < 2 ^ 128 := a.toNat_lt
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)

theorem U128Limbs.land_zero (a : U128Limbs) : a.land U128Limbs.zero = U128Limbs.zero := by
  simp [U128Limbs.land, U128Limbs.zero]

theorem U128Limbs.land_allOnes (a : U128Limbs) : a.land U128Limbs.allOnes = a := by
  cases a with | mk lo hi =>
  simp [U128Limbs.land, U128Limbs.allOnes, u64_and_allOnes]

/-! ### Part 2: Exact Constant-Time 64-Bit Bitmask Primitives & Correctness Proofs -/

def ctLt64Op (a b : UInt64) : UInt64 :=
  (a ^^^ ((a ^^^ b) ||| ((a - b) ^^^ b))) >>> 63

def ctGe64Op (a b : UInt64) : UInt64 :=
  (1 : UInt64) ^^^ ctLt64Op a b

def ctEqZero64Op (x : UInt64) : UInt64 :=
  ((x ||| ((0 : UInt64) - x)) >>> 63) ^^^ (1 : UInt64)

def ctMask64Op (bit : UInt64) : UInt64 :=
  (0 : UInt64) - (bit &&& (1 : UInt64))

def ctSelect64Op (mask whenOne whenZero : UInt64) : UInt64 :=
  (whenOne &&& mask) ||| (whenZero &&& (~~~mask))

def ctMask128Op (bit : UInt64) : U128Limbs :=
  let m := ctMask64Op bit
  { lo := m, hi := m }

def ctSelect128Op (mask whenOne whenZero : U128Limbs) : U128Limbs :=
  (whenOne.land mask).lor (whenZero.land mask.lnot)

private theorem nat_div_pow63_xor (x y : Nat) :
    (x ^^^ y) / 2 ^ 63 = (x / 2 ^ 63) ^^^ (y / 2 ^ 63) := by
  have h1 : (x ^^^ y) >>> 63 = (x >>> 63) ^^^ (y >>> 63) := Nat.shiftRight_xor_distrib
  simpa [Nat.shiftRight_eq_div_pow] using h1

private theorem nat_div_pow63_or (x y : Nat) :
    (x ||| y) / 2 ^ 63 = (x / 2 ^ 63) ||| (y / 2 ^ 63) := by
  have h1 : (x ||| y) >>> 63 = (x >>> 63) ||| (y >>> 63) := Nat.shiftRight_or_distrib
  simpa [Nat.shiftRight_eq_div_pow] using h1

/-- **EXACTNESS OF BRANCHLESS `ctLt64Op`**: exact for ALL `2^128` pairs `(a, b : UInt64)`! -/
theorem ctLt64Op_exact (a b : UInt64) :
    ctLt64Op a b = if a.toNat < b.toNat then (1 : UInt64) else (0 : UInt64) := by
  apply u64_eq_of_toNat_eq
  unfold ctLt64Op
  rw [u64_shr63_toNat]
  rw [UInt64.toNat_xor, UInt64.toNat_or, UInt64.toNat_xor, UInt64.toNat_xor]
  have ha : a.toNat < 2 ^ 64 := a.toNat_lt
  have hb : b.toNat < 2 ^ 64 := b.toNat_lt
  have hsub : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := UInt64.toNat_sub a b
  rw [nat_div_pow63_xor, nat_div_pow63_or, nat_div_pow63_xor, nat_div_pow63_xor]
  by_cases ha_hi : a.toNat < 2 ^ 63 <;> by_cases hb_hi : b.toNat < 2 ^ 63 <;>
    by_cases hlt : a.toNat < b.toNat
  · have hA : a.toNat / 2 ^ 63 = 0 := by omega
    have hB : b.toNat / 2 ^ 63 = 0 := by omega
    have hD : (a - b).toNat / 2 ^ 63 = 1 := by omega
    simp [hA, hB, hD, hlt]
  · have hA : a.toNat / 2 ^ 63 = 0 := by omega
    have hB : b.toNat / 2 ^ 63 = 0 := by omega
    have hD : (a - b).toNat / 2 ^ 63 = 0 := by omega
    simp [hA, hB, hD, hlt]
  · have hA : a.toNat / 2 ^ 63 = 0 := by omega
    have hB : b.toNat / 2 ^ 63 = 1 := by omega
    have hD_cases : (a - b).toNat / 2 ^ 63 = 0 ∨ (a - b).toNat / 2 ^ 63 = 1 := by omega
    rcases hD_cases with hD | hD <;> simp [hA, hB, hD, hlt]
  · omega
  · omega
  · have hA : a.toNat / 2 ^ 63 = 1 := by omega
    have hB : b.toNat / 2 ^ 63 = 0 := by omega
    have hD_cases : (a - b).toNat / 2 ^ 63 = 0 ∨ (a - b).toNat / 2 ^ 63 = 1 := by omega
    rcases hD_cases with hD | hD <;> simp [hA, hB, hD, hlt]
  · have hA : a.toNat / 2 ^ 63 = 1 := by omega
    have hB : b.toNat / 2 ^ 63 = 1 := by omega
    have hD : (a - b).toNat / 2 ^ 63 = 1 := by omega
    simp [hA, hB, hD, hlt]
  · have hA : a.toNat / 2 ^ 63 = 1 := by omega
    have hB : b.toNat / 2 ^ 63 = 1 := by omega
    have hD : (a - b).toNat / 2 ^ 63 = 0 := by omega
    simp [hA, hB, hD, hlt]

theorem ctGe64Op_exact (a b : UInt64) :
    ctGe64Op a b = if b.toNat ≤ a.toNat then (1 : UInt64) else (0 : UInt64) := by
  unfold ctGe64Op
  rw [ctLt64Op_exact]
  by_cases h : a.toNat < b.toNat
  · have hge : ¬ (b.toNat ≤ a.toNat) := by omega
    simp [h, hge]
  · have hge : b.toNat ≤ a.toNat := by omega
    simp [h, hge]

theorem ctEqZero64Op_exact (x : UInt64) :
    ctEqZero64Op x = if x = 0 then (1 : UInt64) else (0 : UInt64) := by
  apply u64_eq_of_toNat_eq
  unfold ctEqZero64Op
  rw [UInt64.toNat_xor, u64_shr63_toNat, UInt64.toNat_or, nat_div_pow63_or]
  have hx : x.toNat < 2 ^ 64 := x.toNat_lt
  have hneg_eq : ((0 : UInt64) - x).toNat = (2 ^ 64 - x.toNat) % 2 ^ 64 := by
    rw [UInt64.toNat_sub]; simp
  by_cases h0 : x = 0
  · subst h0; simp
  · have hx_pos : 0 < x.toNat := by
      have : x.toNat ≠ 0 := fun hz => h0 (u64_eq_of_toNat_eq hz)
      omega
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h0' : (0 : UInt64).toNat = 0 := rfl
    by_cases hx_hi : x.toNat < 2 ^ 63
    · have hX : x.toNat / 2 ^ 63 = 0 := by omega
      have hN : ((0 : UInt64) - x).toNat / 2 ^ 63 = 1 := by omega
      rw [hX, hN, h1]; simp [h0, h0']
    · have hX : x.toNat / 2 ^ 63 = 1 := by omega
      have hN_cases : ((0 : UInt64) - x).toNat / 2 ^ 63 = 0 ∨
                      ((0 : UInt64) - x).toNat / 2 ^ 63 = 1 := by omega
      rcases hN_cases with hN | hN <;> (rw [hX, hN, h1]; simp [h0, h0'])

theorem ctMask64Op_zero : ctMask64Op 0 = 0 := by decide
theorem ctMask64Op_one : ctMask64Op 1 = 0xFFFFFFFFFFFFFFFF := by decide

theorem ctMask64Op_bit (b : UInt64) :
    ctMask64Op b = if (b &&& 1) = 1 then (0xFFFFFFFFFFFFFFFF : UInt64) else (0 : UInt64) := by
  unfold ctMask64Op
  have hlt : (b &&& 1).toNat < 2 := by
    rw [UInt64.toNat_and]
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [h1]
    have hmod : b.toNat &&& 1 = b.toNat % 2 := Nat.and_one_is_mod b.toNat
    omega
  have hcases : (b &&& 1) = 0 ∨ (b &&& 1) = 1 := by
    have : (b &&& 1).toNat = 0 ∨ (b &&& 1).toNat = 1 := by omega
    rcases this with h0 | h1
    · left; exact u64_eq_of_toNat_eq h0
    · right; exact u64_eq_of_toNat_eq h1
  rcases hcases with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

theorem ctSelect64Op_zero (a b : UInt64) : ctSelect64Op 0 a b = b := by
  unfold ctSelect64Op
  apply UInt64.eq_of_toBitVec_eq
  change (a.toBitVec &&& 0#64) ||| (b.toBitVec &&& ~~~0#64) = b.toBitVec
  have hnot : ~~~(0#64) = BitVec.allOnes 64 := by decide
  rw [hnot, BitVec.and_zero, BitVec.and_allOnes, BitVec.zero_or]

theorem ctSelect64Op_allOnes (a b : UInt64) : ctSelect64Op 0xFFFFFFFFFFFFFFFF a b = a := by
  unfold ctSelect64Op
  apply UInt64.eq_of_toBitVec_eq
  change (a.toBitVec &&& BitVec.allOnes 64) ||| (b.toBitVec &&& ~~~(BitVec.allOnes 64)) = a.toBitVec
  have hnot : ~~~(BitVec.allOnes 64) = 0#64 := by decide
  rw [hnot, BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero]

theorem ctMask128Op_zero : ctMask128Op 0 = U128Limbs.zero := by decide
theorem ctMask128Op_one : ctMask128Op 1 = U128Limbs.allOnes := by decide

/-! ### Part 3: Typed Constant-Time SSA/Imperative IR (`CTExpr`, `CTStmt`, `CTProg`) -/

inductive SecLabel where
  | pub
  | secret
  deriving DecidableEq, Repr, BEq

def SecLabel.join : SecLabel → SecLabel → SecLabel
  | .pub, .pub => .pub
  | _, _       => .secret

inductive CTType where
  | u64
  | u128
  deriving DecidableEq, Repr, BEq

inductive CTVal where
  | v64  (x : UInt64)
  | v128 (x : U128Limbs)
  deriving DecidableEq, Repr, BEq

def CTVal.as64 : CTVal → UInt64
  | .v64 x  => x
  | .v128 x => x.lo

def CTVal.as128 : CTVal → U128Limbs
  | .v64 x  => U128Limbs.zext64 x
  | .v128 x => x

inductive CTExpr where
  | var       (name : String)
  | const64   (v : UInt64)
  | const128  (lo hi : UInt64)
  | add64     (a b : CTExpr)
  | sub64     (a b : CTExpr)
  | and64     (a b : CTExpr)
  | or64      (a b : CTExpr)
  | xor64     (a b : CTExpr)
  | not64     (a : CTExpr)
  | shl64     (a : CTExpr) (k : Nat)
  | shr64     (a : CTExpr) (k : Nat)
  | shl64Var  (a s : CTExpr)
  | ctLt64     (a b : CTExpr)
  | ctGe64     (a b : CTExpr)
  | ctEqZero64 (a : CTExpr)
  | ctMask64   (bit : CTExpr)
  | ctSelect64 (mask a b : CTExpr)
  | mul64x64  (a b : CTExpr)
  | zext128   (a : CTExpr)
  | pack128   (lo hi : CTExpr)
  | lo64      (x : CTExpr)
  | hi64      (x : CTExpr)
  | add128     (a b : CTExpr)
  | sub128     (a b : CTExpr)
  | and128     (a b : CTExpr)
  | or128      (a b : CTExpr)
  | xor128     (a b : CTExpr)
  | not128     (a : CTExpr)
  | shl128     (a : CTExpr) (k : Nat)
  | shr128     (a : CTExpr) (k : Nat)
  | ctMask128  (bit64 : CTExpr)
  | ctSelect128 (mask a b : CTExpr)
  deriving Repr

inductive CTStmt where
  | assign   (dst : String) (rhs : CTExpr)
  | load     (dst : String) (arr : String) (idx : CTExpr)
  | store    (arr : String) (idx : CTExpr) (val : CTExpr)
  | ifBranch (cond : CTExpr) (thenBranch elseBranch : List CTStmt)
  | forRange (iterVar : String) (bound : CTExpr) (body : List CTStmt)
  deriving Repr

structure CTParam where
  name  : String
  ty    : CTType
  label : SecLabel
  deriving DecidableEq, Repr

structure CTProg where
  fnName        : String
  params        : List CTParam
  retVar        : String
  retTy         : CTType
  body          : List CTStmt
  docComment    : String := ""
  provenTheorem : String := ""
  deriving Repr

/-! ### Part 4: Formal Leakage Trace Operational Semantics (`LeakEvent`, `evalProgLeak`) -/

inductive LeakEvent where
  | branch    (taken : Bool)
  | memRead   (arr : String) (idx : Nat)
  | memWrite  (arr : String) (idx : Nat)
  | loopBound (iters : Nat)
  deriving DecidableEq, Repr, BEq

structure CTState where
  vars : String → CTVal
  mem  : String → Nat → UInt64

def CTState.empty : CTState :=
  { vars := fun _ => .v64 0, mem := fun _ _ => 0 }

def CTState.setVar (st : CTState) (x : String) (v : CTVal) : CTState :=
  { st with vars := fun y => if y = x then v else st.vars y }

def CTState.setMem (st : CTState) (arr : String) (idx : Nat) (v : UInt64) : CTState :=
  { st with mem := fun a i => if a = arr ∧ i = idx then v else st.mem a i }

def evalExpr (st : CTState) : CTExpr → CTVal
  | .var x          => st.vars x
  | .const64 v      => .v64 v
  | .const128 lo hi => .v128 { lo := lo, hi := hi }
  | .add64 a b      => .v64 ((evalExpr st a).as64 + (evalExpr st b).as64)
  | .sub64 a b      => .v64 ((evalExpr st a).as64 - (evalExpr st b).as64)
  | .and64 a b      => .v64 ((evalExpr st a).as64 &&& (evalExpr st b).as64)
  | .or64 a b       => .v64 ((evalExpr st a).as64 ||| (evalExpr st b).as64)
  | .xor64 a b      => .v64 ((evalExpr st a).as64 ^^^ (evalExpr st b).as64)
  | .not64 a        => .v64 (~~~((evalExpr st a).as64))
  | .shl64 a k      => .v64 ((evalExpr st a).as64 <<< UInt64.ofNat (k % 64))
  | .shr64 a k      => .v64 ((evalExpr st a).as64 >>> UInt64.ofNat (k % 64))
  | .shl64Var a s   => .v64 ((evalExpr st a).as64 <<< ((evalExpr st s).as64 &&& 63))
  | .ctLt64 a b     => .v64 (ctLt64Op (evalExpr st a).as64 (evalExpr st b).as64)
  | .ctGe64 a b     => .v64 (ctGe64Op (evalExpr st a).as64 (evalExpr st b).as64)
  | .ctEqZero64 a   => .v64 (ctEqZero64Op (evalExpr st a).as64)
  | .ctMask64 b     => .v64 (ctMask64Op (evalExpr st b).as64)
  | .ctSelect64 m a b => .v64 (ctSelect64Op (evalExpr st m).as64 (evalExpr st a).as64 (evalExpr st b).as64)
  | .mul64x64 a b   => .v128 (U128Limbs.mul64x64 (evalExpr st a).as64 (evalExpr st b).as64)
  | .zext128 a      => .v128 (U128Limbs.zext64 (evalExpr st a).as64)
  | .pack128 lo hi  => .v128 { lo := (evalExpr st lo).as64, hi := (evalExpr st hi).as64 }
  | .lo64 x         => .v64 (evalExpr st x).as128.lo
  | .hi64 x         => .v64 (evalExpr st x).as128.hi
  | .add128 a b     => .v128 ((evalExpr st a).as128.add (evalExpr st b).as128)
  | .sub128 a b     => .v128 ((evalExpr st a).as128.sub (evalExpr st b).as128)
  | .and128 a b     => .v128 ((evalExpr st a).as128.land (evalExpr st b).as128)
  | .or128 a b      => .v128 ((evalExpr st a).as128.lor (evalExpr st b).as128)
  | .xor128 a b     => .v128 ((evalExpr st a).as128.lxor (evalExpr st b).as128)
  | .not128 a       => .v128 ((evalExpr st a).as128.lnot)
  | .shl128 a k     => .v128 ((evalExpr st a).as128.shl k)
  | .shr128 a k     => .v128 ((evalExpr st a).as128.shr k)
  | .ctMask128 b    => .v128 (ctMask128Op (evalExpr st b).as64)
  | .ctSelect128 m a b => .v128 (ctSelect128Op (evalExpr st m).as128 (evalExpr st a).as128 (evalExpr st b).as128)

mutual
  def evalStmtLeak (st : CTState) : CTStmt → CTState × List LeakEvent
    | .assign dst rhs =>
      (st.setVar dst (evalExpr st rhs), [])
    | .load dst arr idx =>
      let i := (evalExpr st idx).as64.toNat
      (st.setVar dst (.v64 (st.mem arr i)), [.memRead arr i])
    | .store arr idx val =>
      let i := (evalExpr st idx).as64.toNat
      let v := (evalExpr st val).as64
      (st.setMem arr i v, [.memWrite arr i])
    | .ifBranch cond th el =>
      let taken := (evalExpr st cond).as64 != 0
      let (st', tr) := if taken then evalStmtsLeak st th else evalStmtsLeak st el
      (st', .branch taken :: tr)
    | .forRange iterVar bound body =>
      let n := (evalExpr st bound).as64.toNat
      let (st', tr) := evalLoopLeak iterVar body 0 n st
      (st', .loopBound n :: tr)

  def evalStmtsLeak (st : CTState) : List CTStmt → CTState × List LeakEvent
    | [] => (st, [])
    | s :: ss =>
      let (st1, tr1) := evalStmtLeak st s
      let (st2, tr2) := evalStmtsLeak st1 ss
      (st2, tr1 ++ tr2)

  def evalLoopLeak (iterVar : String) (body : List CTStmt) (cur : Nat) :
      Nat → CTState → CTState × List LeakEvent
    | 0, st => (st, [])
    | rem + 1, st =>
      let st0 := st.setVar iterVar (.v64 (UInt64.ofNat cur))
      let (st1, tr1) := evalStmtsLeak st0 body
      let (st2, tr2) := evalLoopLeak iterVar body (cur + 1) rem st1
      (st2, tr1 ++ tr2)
end

def evalProgLeak (prog : CTProg) (st : CTState) : CTVal × List LeakEvent :=
  let (st', tr) := evalStmtsLeak st prog.body
  (st'.vars prog.retVar, tr)

def evalProgResult (prog : CTProg) (st : CTState) : CTVal :=
  (evalProgLeak prog st).1

theorem evalStmtsLeak_nil (st : CTState) :
    evalStmtsLeak st [] = (st, []) := by
  simp [evalStmtsLeak]

theorem evalStmtsLeak_cons_assign (st : CTState) (dst : String) (rhs : CTExpr) (ss : List CTStmt) :
    evalStmtsLeak st (.assign dst rhs :: ss) = evalStmtsLeak (st.setVar dst (evalExpr st rhs)) ss := by
  simp [evalStmtsLeak, evalStmtLeak]

/-! ### Part 5: Fast List-Backed Decidable Static Taint Checker (`checkCTProg`) & Non-Interference -/

abbrev TaintEnv := List (String × SecLabel)

def TaintEnv.get : TaintEnv → String → SecLabel
  | [], _             => .secret
  | (k, lbl) :: rest, x => if x = k then lbl else TaintEnv.get rest x

def TaintEnv.set (Γ : TaintEnv) (x : String) (lbl : SecLabel) : TaintEnv :=
  (x, lbl) :: Γ

def TaintEnv.join (Γ₁ Γ₂ : TaintEnv) : TaintEnv :=
  Γ₁.filterMap fun (k, _) =>
    if TaintEnv.get Γ₁ k = .pub ∧ TaintEnv.get Γ₂ k = .pub then some (k, .pub) else none

def initTaintEnv (params : List CTParam) : TaintEnv :=
  params.foldl (fun Γ p => Γ.set p.name p.label) []

def pubEq (Γ : TaintEnv) (st₁ st₂ : CTState) : Prop :=
  ∀ x : String, TaintEnv.get Γ x = .pub → st₁.vars x = st₂.vars x

def taintExpr (Γ : TaintEnv) : CTExpr → SecLabel
  | .var x             => TaintEnv.get Γ x
  | .const64 _         => .pub
  | .const128 _ _      => .pub
  | .add64 a b         => (taintExpr Γ a).join (taintExpr Γ b)
  | .sub64 a b         => (taintExpr Γ a).join (taintExpr Γ b)
  | .and64 a b         => (taintExpr Γ a).join (taintExpr Γ b)
  | .or64 a b          => (taintExpr Γ a).join (taintExpr Γ b)
  | .xor64 a b         => (taintExpr Γ a).join (taintExpr Γ b)
  | .not64 a           => taintExpr Γ a
  | .shl64 a _         => taintExpr Γ a
  | .shr64 a _         => taintExpr Γ a
  | .shl64Var a s      => (taintExpr Γ a).join (taintExpr Γ s)
  | .ctLt64 a b        => (taintExpr Γ a).join (taintExpr Γ b)
  | .ctGe64 a b        => (taintExpr Γ a).join (taintExpr Γ b)
  | .ctEqZero64 a      => taintExpr Γ a
  | .ctMask64 b        => taintExpr Γ b
  | .ctSelect64 m a b  => ((taintExpr Γ m).join (taintExpr Γ a)).join (taintExpr Γ b)
  | .mul64x64 a b      => (taintExpr Γ a).join (taintExpr Γ b)
  | .zext128 a         => taintExpr Γ a
  | .pack128 lo hi     => (taintExpr Γ lo).join (taintExpr Γ hi)
  | .lo64 x            => taintExpr Γ x
  | .hi64 x            => taintExpr Γ x
  | .add128 a b        => (taintExpr Γ a).join (taintExpr Γ b)
  | .sub128 a b        => (taintExpr Γ a).join (taintExpr Γ b)
  | .and128 a b        => (taintExpr Γ a).join (taintExpr Γ b)
  | .or128 a b         => (taintExpr Γ a).join (taintExpr Γ b)
  | .xor128 a b        => (taintExpr Γ a).join (taintExpr Γ b)
  | .not128 a          => taintExpr Γ a
  | .shl128 a _        => taintExpr Γ a
  | .shr128 a _        => taintExpr Γ a
  | .ctMask128 b       => taintExpr Γ b
  | .ctSelect128 m a b => ((taintExpr Γ m).join (taintExpr Γ a)).join (taintExpr Γ b)

mutual
  def assignedVarsStmt : CTStmt → List String
    | .assign dst _       => [dst]
    | .load dst _ _       => [dst]
    | .store _ _ _        => []
    | .ifBranch _ th el   => assignedVarsStmts th ++ assignedVarsStmts el
    | .forRange iv _ body => iv :: assignedVarsStmts body

  def assignedVarsStmts : List CTStmt → List String
    | []      => []
    | s :: ss => assignedVarsStmt s ++ assignedVarsStmts ss
end

def taintAssignedSecret (Γ : TaintEnv) (vars : List String) : TaintEnv :=
  (vars.map fun v => (v, SecLabel.secret)) ++ Γ

mutual
  def checkCTStmt (Γ : TaintEnv) : CTStmt → Option TaintEnv
    | .assign dst rhs =>
      some (Γ.set dst (taintExpr Γ rhs))
    | .load dst _ idx =>
      if taintExpr Γ idx = .pub then
        some (Γ.set dst .secret)
      else
        none
    | .store _ idx _ =>
      if taintExpr Γ idx = .pub then
        some Γ
      else
        none
    | .ifBranch cond th el =>
      if taintExpr Γ cond = .pub then
        match checkCTStmts Γ th, checkCTStmts Γ el with
        | some Γ1, some Γ2 => some (TaintEnv.join Γ1 Γ2)
        | _, _ => none
      else
        none
    | .forRange iterVar bound body =>
      if taintExpr Γ bound = .pub then
        let Γ_body_in := (taintAssignedSecret Γ (assignedVarsStmts body)).set iterVar .pub
        match checkCTStmts Γ_body_in body with
        | some _ => some (taintAssignedSecret Γ (iterVar :: assignedVarsStmts body))
        | none   => none
      else
        none

  def checkCTStmts (Γ : TaintEnv) : List CTStmt → Option TaintEnv
    | [] => some Γ
    | s :: ss =>
      match checkCTStmt Γ s with
      | some Γ' => checkCTStmts Γ' ss
      | none    => none
end

def checkCTProg (prog : CTProg) : Bool :=
  (checkCTStmts (initTaintEnv prog.params) prog.body).isSome

private theorem checkCTStmts_cons_assign (Γ : TaintEnv) (dst : String) (rhs : CTExpr) (ss : List CTStmt) :
    checkCTStmts Γ (.assign dst rhs :: ss) = checkCTStmts (Γ.set dst (taintExpr Γ rhs)) ss := by
  simp [checkCTStmts, checkCTStmt]

private theorem join_eq_pub_iff (a b : SecLabel) :
    a.join b = .pub ↔ a = .pub ∧ b = .pub := by
  cases a <;> cases b <;> simp [SecLabel.join]

private theorem taintEnv_get_set (Γ : TaintEnv) (x y : String) (lbl : SecLabel) :
    TaintEnv.get (Γ.set x lbl) y = if y = x then lbl else TaintEnv.get Γ y := rfl

private theorem taintEnv_get_join_pub (Γ₁ Γ₂ : TaintEnv) (x : String)
    (h : TaintEnv.get (TaintEnv.join Γ₁ Γ₂) x = .pub) :
    TaintEnv.get Γ₁ x = .pub ∧ TaintEnv.get Γ₂ x = .pub := by
  unfold TaintEnv.join at h
  suffices ∀ (L : TaintEnv),
      TaintEnv.get (L.filterMap fun (k, _) =>
        if TaintEnv.get Γ₁ k = .pub ∧ TaintEnv.get Γ₂ k = .pub then some (k, .pub) else none) x = .pub →
      TaintEnv.get Γ₁ x = .pub ∧ TaintEnv.get Γ₂ x = .pub from this Γ₁ h
  intro L
  induction L with
  | nil => intro h0; simp [TaintEnv.get] at h0
  | cons hd tl ih =>
    rcases hd with ⟨k, _⟩
    simp only [List.filterMap_cons]
    by_cases hk : TaintEnv.get Γ₁ k = .pub ∧ TaintEnv.get Γ₂ k = .pub
    · simp only [hk, and_self, ↓reduceIte, TaintEnv.get]
      by_cases hxk : x = k
      · subst hxk; intro _; exact hk
      · simp only [hxk, ↓reduceIte]; exact ih
    · simp only [hk, ↓reduceIte]
      exact ih

private theorem taintAssignedSecret_eq_pub {Γ : TaintEnv} {vs : List String} {x : String}
    (h : TaintEnv.get (taintAssignedSecret Γ vs) x = .pub) :
    TaintEnv.get Γ x = .pub ∧ x ∉ vs := by
  induction vs with
  | nil => exact ⟨h, by simp⟩
  | cons v rest ih =>
    simp only [taintAssignedSecret, List.map_cons, List.cons_append, TaintEnv.get] at h
    by_cases hxv : x = v
    · subst hxv
      simp only [↓reduceIte] at h
      exact absurd h (by decide)
    · simp only [hxv, ↓reduceIte] at h
      have ⟨hΓ, hnot⟩ := ih h
      exact ⟨hΓ, by simp [hxv, hnot]⟩

private theorem taintAssignedSecret_pub_of_not_mem {Γ : TaintEnv} {vs : List String} {x : String}
    (hpub : TaintEnv.get Γ x = .pub) (hnot : x ∉ vs) :
    TaintEnv.get (taintAssignedSecret Γ vs) x = .pub := by
  induction vs with
  | nil => exact hpub
  | cons v rest ih =>
    simp only [List.mem_cons, not_or] at hnot
    simp only [taintAssignedSecret, List.map_cons, List.cons_append, TaintEnv.get, hnot.1, ↓reduceIte]
    exact ih hnot.2

theorem evalExpr_pubEq {Γ : TaintEnv} {st₁ st₂ : CTState}
    (hpub : pubEq Γ st₁ st₂) (e : CTExpr) (he : taintExpr Γ e = .pub) :
    evalExpr st₁ e = evalExpr st₂ e := by
  induction e with
  | var x => exact hpub x he
  | const64 _ => rfl
  | const128 _ _ => rfl
  | not64 a ih => simp only [evalExpr, taintExpr] at he ⊢; rw [ih he]
  | shl64 a _ ih => simp only [evalExpr, taintExpr] at he ⊢; rw [ih he]
  | shr64 a _ ih => simp only [evalExpr, taintExpr] at he ⊢; rw [ih he]
  | ctEqZero64 a ih => simp only [evalExpr, taintExpr] at he ⊢; rw [ih he]
  | ctMask64 a ih => simp only [evalExpr, taintExpr] at he ⊢; rw [ih he]
  | zext128 a ih => simp only [evalExpr, taintExpr] at he ⊢; rw [ih he]
  | lo64 a ih => simp only [evalExpr, taintExpr] at he ⊢; rw [ih he]
  | hi64 a ih => simp only [evalExpr, taintExpr] at he ⊢; rw [ih he]
  | not128 a ih => simp only [evalExpr, taintExpr] at he ⊢; rw [ih he]
  | shl128 a _ ih => simp only [evalExpr, taintExpr] at he ⊢; rw [ih he]
  | shr128 a _ ih => simp only [evalExpr, taintExpr] at he ⊢; rw [ih he]
  | ctMask128 a ih => simp only [evalExpr, taintExpr] at he ⊢; rw [ih he]
  | add64 a b iha ihb =>
    simp only [taintExpr, join_eq_pub_iff] at he
    simp only [evalExpr, iha he.1, ihb he.2]
  | sub64 a b iha ihb =>
    simp only [taintExpr, join_eq_pub_iff] at he
    simp only [evalExpr, iha he.1, ihb he.2]
  | and64 a b iha ihb =>
    simp only [taintExpr, join_eq_pub_iff] at he
    simp only [evalExpr, iha he.1, ihb he.2]
  | or64 a b iha ihb =>
    simp only [taintExpr, join_eq_pub_iff] at he
    simp only [evalExpr, iha he.1, ihb he.2]
  | xor64 a b iha ihb =>
    simp only [taintExpr, join_eq_pub_iff] at he
    simp only [evalExpr, iha he.1, ihb he.2]
  | shl64Var a b iha ihb =>
    simp only [taintExpr, join_eq_pub_iff] at he
    simp only [evalExpr, iha he.1, ihb he.2]
  | ctLt64 a b iha ihb =>
    simp only [taintExpr, join_eq_pub_iff] at he
    simp only [evalExpr, iha he.1, ihb he.2]
  | ctGe64 a b iha ihb =>
    simp only [taintExpr, join_eq_pub_iff] at he
    simp only [evalExpr, iha he.1, ihb he.2]
  | mul64x64 a b iha ihb =>
    simp only [taintExpr, join_eq_pub_iff] at he
    simp only [evalExpr, iha he.1, ihb he.2]
  | pack128 a b iha ihb =>
    simp only [taintExpr, join_eq_pub_iff] at he
    simp only [evalExpr, iha he.1, ihb he.2]
  | add128 a b iha ihb =>
    simp only [taintExpr, join_eq_pub_iff] at he
    simp only [evalExpr, iha he.1, ihb he.2]
  | sub128 a b iha ihb =>
    simp only [taintExpr, join_eq_pub_iff] at he
    simp only [evalExpr, iha he.1, ihb he.2]
  | and128 a b iha ihb =>
    simp only [taintExpr, join_eq_pub_iff] at he
    simp only [evalExpr, iha he.1, ihb he.2]
  | or128 a b iha ihb =>
    simp only [taintExpr, join_eq_pub_iff] at he
    simp only [evalExpr, iha he.1, ihb he.2]
  | xor128 a b iha ihb =>
    simp only [taintExpr, join_eq_pub_iff] at he
    simp only [evalExpr, iha he.1, ihb he.2]
  | ctSelect64 m a b ihm iha ihb =>
    simp only [taintExpr, join_eq_pub_iff] at he
    simp only [evalExpr, ihm he.1.1, iha he.1.2, ihb he.2]
  | ctSelect128 m a b ihm iha ihb =>
    simp only [taintExpr, join_eq_pub_iff] at he
    simp only [evalExpr, ihm he.1.1, iha he.1.2, ihb he.2]

mutual
  private theorem evalStmtLeak_unmodified (st : CTState) (s : CTStmt) (x : String)
      (hnot : x ∉ assignedVarsStmt s) :
      (evalStmtLeak st s).1.vars x = st.vars x := by
    cases s with
    | assign dst rhs =>
      simp only [assignedVarsStmt, List.mem_singleton] at hnot
      simp [evalStmtLeak, CTState.setVar, hnot]
    | load dst arr idx =>
      simp only [assignedVarsStmt, List.mem_singleton] at hnot
      simp [evalStmtLeak, CTState.setVar, hnot]
    | store arr idx val =>
      simp [evalStmtLeak, CTState.setMem]
    | ifBranch cond th el =>
      simp only [assignedVarsStmt, List.mem_append, not_or] at hnot
      simp only [evalStmtLeak]
      by_cases htaken : ((evalExpr st cond).as64 != 0) = true
      · simp only [htaken, ↓reduceIte]
        exact evalStmtsLeak_unmodified st th x hnot.1
      · simp only [htaken, Bool.false_eq_true, ↓reduceIte]
        exact evalStmtsLeak_unmodified st el x hnot.2
    | forRange iv bound body =>
      simp only [assignedVarsStmt, List.mem_cons, not_or] at hnot
      simp only [evalStmtLeak]
      exact evalLoopLeak_unmodified iv body 0 ((evalExpr st bound).as64.toNat) st x hnot.1 hnot.2

  private theorem evalStmtsLeak_unmodified (st : CTState) (ss : List CTStmt) (x : String)
      (hnot : x ∉ assignedVarsStmts ss) :
      (evalStmtsLeak st ss).1.vars x = st.vars x := by
    cases ss with
    | nil => simp [evalStmtsLeak]
    | cons s rest =>
      simp only [assignedVarsStmts, List.mem_append, not_or] at hnot
      simp only [evalStmtsLeak]
      rw [evalStmtsLeak_unmodified _ rest x hnot.2]
      exact evalStmtLeak_unmodified st s x hnot.1

  private theorem evalLoopLeak_unmodified (iv : String) (body : List CTStmt) (cur : Nat) :
      ∀ (rem : Nat) (st : CTState) (x : String),
        x ≠ iv → x ∉ assignedVarsStmts body →
        (evalLoopLeak iv body cur rem st).1.vars x = st.vars x
    | 0, st, x, _, _ => by simp [evalLoopLeak]
    | rem + 1, st, x, hne, hnot => by
      simp only [evalLoopLeak]
      rw [evalLoopLeak_unmodified iv body (cur + 1) rem _ x hne hnot]
      rw [evalStmtsLeak_unmodified _ body x hnot]
      simp [CTState.setVar, hne]
end

private theorem pubEq_mono {Γ₁ Γ₂ : TaintEnv} {st₁ st₂ : CTState}
    (hle : ∀ x, TaintEnv.get Γ₂ x = .pub → TaintEnv.get Γ₁ x = .pub) (h : pubEq Γ₁ st₁ st₂) :
    pubEq Γ₂ st₁ st₂ :=
  fun x hx => h x (hle x hx)

mutual
  theorem ct_noninterference_stmt {Γ Γ' : TaintEnv} {s : CTStmt}
      (hct : checkCTStmt Γ s = some Γ') {st₁ st₂ : CTState} (hpub : pubEq Γ st₁ st₂) :
      pubEq Γ' (evalStmtLeak st₁ s).1 (evalStmtLeak st₂ s).1 ∧
      (evalStmtLeak st₁ s).2 = (evalStmtLeak st₂ s).2 := by
    cases s with
    | assign dst rhs =>
      simp only [checkCTStmt, Option.some.injEq] at hct
      subst hct
      refine ⟨?_, by simp [evalStmtLeak]⟩
      intro x hx
      rw [taintEnv_get_set] at hx
      simp only [evalStmtLeak, CTState.setVar]
      by_cases hxd : x = dst
      · subst hxd
        simp only [↓reduceIte] at hx ⊢
        exact evalExpr_pubEq hpub rhs hx
      · simp only [hxd, ↓reduceIte] at hx ⊢
        exact hpub x hx
    | load dst arr idx =>
      simp only [checkCTStmt] at hct
      by_cases hidx : taintExpr Γ idx = .pub
      · simp only [hidx, ↓reduceIte, Option.some.injEq] at hct
        subst hct
        have hidx_eq : evalExpr st₁ idx = evalExpr st₂ idx := evalExpr_pubEq hpub idx hidx
        refine ⟨?_, by simp [evalStmtLeak, hidx_eq]⟩
        intro x hx
        rw [taintEnv_get_set] at hx
        by_cases hxd : x = dst
        · subst hxd; simp at hx
        · simp only [hxd, ↓reduceIte] at hx
          simp only [evalStmtLeak, CTState.setVar, hxd, ↓reduceIte]
          exact hpub x hx
      · simp [hidx] at hct
    | store arr idx val =>
      simp only [checkCTStmt] at hct
      by_cases hidx : taintExpr Γ idx = .pub
      · simp only [hidx, ↓reduceIte, Option.some.injEq] at hct
        subst hct
        have hidx_eq : evalExpr st₁ idx = evalExpr st₂ idx := evalExpr_pubEq hpub idx hidx
        refine ⟨?_, by simp [evalStmtLeak, hidx_eq]⟩
        intro x hx
        simp only [evalStmtLeak, CTState.setMem]
        exact hpub x hx
      · simp [hidx] at hct
    | ifBranch cond th el =>
      simp only [checkCTStmt] at hct
      by_cases hc : taintExpr Γ cond = .pub
      · simp only [hc, ↓reduceIte] at hct
        cases hth : checkCTStmts Γ th with
        | none => simp [hth] at hct
        | some Γ1 =>
          cases hel : checkCTStmts Γ el with
          | none => simp [hth, hel] at hct
          | some Γ2 =>
            simp only [hth, hel, Option.some.injEq] at hct
            subst hct
            have hc_eq : evalExpr st₁ cond = evalExpr st₂ cond := evalExpr_pubEq hpub cond hc
            simp only [evalStmtLeak, hc_eq]
            by_cases htaken : ((evalExpr st₂ cond).as64 != 0) = true
            · simp only [htaken, ↓reduceIte]
              have ⟨hp, ht⟩ := ct_noninterference_stmts hth hpub
              refine ⟨pubEq_mono (fun x hx => (taintEnv_get_join_pub Γ1 Γ2 x hx).1) hp, by rw [ht]⟩
            · simp only [htaken, Bool.false_eq_true, ↓reduceIte]
              have ⟨hp, ht⟩ := ct_noninterference_stmts hel hpub
              refine ⟨pubEq_mono (fun x hx => (taintEnv_get_join_pub Γ1 Γ2 x hx).2) hp, by rw [ht]⟩
      · simp [hc] at hct
    | forRange iv bound body =>
      simp only [checkCTStmt] at hct
      by_cases hb : taintExpr Γ bound = .pub
      · simp only [hb, ↓reduceIte] at hct
        let Γ_in := (taintAssignedSecret Γ (assignedVarsStmts body)).set iv .pub
        cases hbody : checkCTStmts Γ_in body with
        | none => simp [Γ_in, hbody] at hct
        | some Γ_body_out =>
          simp only [Γ_in, hbody, Option.some.injEq] at hct
          subst hct
          have hbound_eq : evalExpr st₁ bound = evalExpr st₂ bound := evalExpr_pubEq hpub bound hb
          let Γ_inv := taintAssignedSecret Γ (iv :: assignedVarsStmts body)
          have hpub_inv : pubEq Γ_inv st₁ st₂ :=
            pubEq_mono (fun x hx => (taintAssignedSecret_eq_pub hx).1) hpub
          have ⟨hpub_after, htr_eq⟩ := ct_noninterference_loop (Γ := Γ) hbody 0
            ((evalExpr st₂ bound).as64.toNat) hpub_inv
          simp only [evalStmtLeak, hbound_eq]
          exact ⟨hpub_after, by rw [htr_eq]⟩
      · simp [hb] at hct
  termination_by (sizeOf s, 0)

  theorem ct_noninterference_stmts {Γ Γ' : TaintEnv} {ss : List CTStmt}
      (hct : checkCTStmts Γ ss = some Γ') {st₁ st₂ : CTState} (hpub : pubEq Γ st₁ st₂) :
      pubEq Γ' (evalStmtsLeak st₁ ss).1 (evalStmtsLeak st₂ ss).1 ∧
      (evalStmtsLeak st₁ ss).2 = (evalStmtsLeak st₂ ss).2 := by
    cases ss with
    | nil =>
      simp only [checkCTStmts, Option.some.injEq] at hct
      subst hct
      exact ⟨by simp [evalStmtsLeak]; exact hpub, by simp [evalStmtsLeak]⟩
    | cons s rest =>
      simp only [checkCTStmts] at hct
      cases hs : checkCTStmt Γ s with
      | none => simp [hs] at hct
      | some Γ1 =>
        simp only [hs] at hct
        have ⟨hp1, ht1⟩ := ct_noninterference_stmt hs hpub
        have ⟨hp2, ht2⟩ := ct_noninterference_stmts hct hp1
        simp only [evalStmtsLeak]
        exact ⟨hp2, by rw [ht1, ht2]⟩
  termination_by (sizeOf ss, 0)

  private theorem ct_noninterference_loop {Γ Γ_out : TaintEnv} {iv : String} {body : List CTStmt}
      (hbody : checkCTStmts ((taintAssignedSecret Γ (assignedVarsStmts body)).set iv .pub) body = some Γ_out)
      (cur : Nat) :
      ∀ (rem : Nat) {st₁ st₂ : CTState},
        pubEq (taintAssignedSecret Γ (iv :: assignedVarsStmts body)) st₁ st₂ →
        pubEq (taintAssignedSecret Γ (iv :: assignedVarsStmts body))
          (evalLoopLeak iv body cur rem st₁).1 (evalLoopLeak iv body cur rem st₂).1 ∧
        (evalLoopLeak iv body cur rem st₁).2 = (evalLoopLeak iv body cur rem st₂).2
    | 0, st₁, st₂, hpub => by simp [evalLoopLeak]; exact hpub
    | rem + 1, st₁, st₂, hpub => by
      let st₁0 := st₁.setVar iv (.v64 (UInt64.ofNat cur))
      let st₂0 := st₂.setVar iv (.v64 (UInt64.ofNat cur))
      have hpub0 : pubEq ((taintAssignedSecret Γ (assignedVarsStmts body)).set iv .pub) st₁0 st₂0 := by
        intro x hx
        rw [taintEnv_get_set] at hx
        simp only [st₁0, st₂0, CTState.setVar]
        by_cases hxiv : x = iv
        · subst hxiv; simp
        · simp only [hxiv, ↓reduceIte] at hx ⊢
          have ⟨hΓx, hnot_body⟩ := taintAssignedSecret_eq_pub hx
          apply hpub x
          apply taintAssignedSecret_pub_of_not_mem hΓx
          simp [hxiv, hnot_body]
      have ⟨_, htr1⟩ := ct_noninterference_stmts hbody hpub0
      have hpub1 : pubEq (taintAssignedSecret Γ (iv :: assignedVarsStmts body))
          (evalStmtsLeak st₁0 body).1 (evalStmtsLeak st₂0 body).1 := by
        intro x hx
        have ⟨_, hnot⟩ := taintAssignedSecret_eq_pub hx
        simp only [List.mem_cons, not_or] at hnot
        rw [evalStmtsLeak_unmodified st₁0 body x hnot.2,
            evalStmtsLeak_unmodified st₂0 body x hnot.2]
        simp only [st₁0, st₂0, CTState.setVar, hnot.1, ↓reduceIte]
        exact hpub x hx
      have ⟨hpub2, htr2⟩ := ct_noninterference_loop hbody (cur + 1) rem hpub1
      simp only [evalLoopLeak]
      exact ⟨hpub2, by rw [htr1, htr2]⟩
  termination_by rem _ _ _ => (sizeOf body, rem + 1)
end

/-- **CONSTANT-TIME NON-INTERFERENCE THEOREM (`ct_noninterference`)**. -/
theorem ct_noninterference (prog : CTProg)
    (hct : checkCTProg prog = true)
    (st₁ st₂ : CTState)
    (hpub : pubEq (initTaintEnv prog.params) st₁ st₂) :
    (evalProgLeak prog st₁).2 = (evalProgLeak prog st₂).2 := by
  unfold checkCTProg at hct
  cases hres : checkCTStmts (initTaintEnv prog.params) prog.body with
  | none => simp [hres] at hct
  | some Γ' =>
    unfold evalProgLeak
    exact (ct_noninterference_stmts hres hpub).2

def leakyBranchProg : CTProg :=
  { fnName := "leaky_branch_example"
    params := [{ name := "is_real", ty := .u64, label := .secret }]
    retVar := "out"
    retTy  := .u64
    body   := [.ifBranch (.var "is_real") [.assign "out" (.const64 1)] [.assign "out" (.const64 0)]] }

theorem leaky_branch_rejected : checkCTProg leakyBranchProg = false := by decide

def leakyMemProg : CTProg :=
  { fnName := "leaky_mem_example"
    params := [{ name := "secret_idx", ty := .u64, label := .secret }]
    retVar := "out"
    retTy  := .u64
    body   := [.load "out" "sbox" (.var "secret_idx")] }

theorem leaky_mem_rejected : checkCTProg leakyMemProg = false := by decide

/-! ### Part 6: Verified Constant-Time IR Programs (Emitted Directly to C11 by `CEmitter`) -/

def ir_ct_eq_zero_u64 : CTProg :=
  { fnName := "qkd_gen_ct_eq_zero_u64"
    params := [{ name := "x", ty := .u64, label := .secret }]
    retVar := "res"
    retTy  := .u64
    docComment := "Branchless constant-time equality-to-zero test (returns 1 if x == 0 else 0)."
    provenTheorem := "VerifiedQKD.VerifiedCodegen.ctEqZero64Op_exact"
    body := [.assign "res" (.ctEqZero64 (.var "x"))] }

theorem ir_ct_eq_zero_u64_ct : checkCTProg ir_ct_eq_zero_u64 = true := by decide

def ir_ct_ge_u64 : CTProg :=
  { fnName := "qkd_gen_ct_ge_u64"
    params := [
      { name := "a", ty := .u64, label := .secret },
      { name := "b", ty := .u64, label := .secret }
    ]
    retVar := "res"
    retTy  := .u64
    docComment := "Branchless constant-time unsigned >= comparison (returns 1 if a >= b else 0)."
    provenTheorem := "VerifiedQKD.VerifiedCodegen.ctGe64Op_exact"
    body := [.assign "res" (.ctGe64 (.var "a") (.var "b"))] }

theorem ir_ct_ge_u64_ct : checkCTProg ir_ct_ge_u64 = true := by decide

def ir_ct_cond_sub_m127 : CTProg :=
  { fnName := "qkd_gen_ct_cond_sub_m127"
    params := [{ name := "s", ty := .u128, label := .secret }]
    retVar := "res"
    retTy  := .u128
    docComment := "Branchless constant-time reduction mod (2^127 - 1) for s < 2 * M127 via (s + 1) >> 127."
    provenTheorem := "VerifiedQKD.VerifiedCodegen.ir_ct_cond_sub_m127_correct"
    body := [
      .assign "s_plus_1" (.add128 (.var "s") (.const128 1 0)),
      .assign "ge"       (.lo64 (.shr128 (.var "s_plus_1") 127)),
      .assign "mask"     (.ctMask128 (.var "ge")),
      .assign "m127"     (.const128 0xFFFFFFFFFFFFFFFF 0x7FFFFFFFFFFFFFFF),
      .assign "sub_val"  (.and128 (.var "m127") (.var "mask")),
      .assign "res"      (.sub128 (.var "s") (.var "sub_val"))
    ] }

theorem ir_ct_cond_sub_m127_ct : checkCTProg ir_ct_cond_sub_m127 = true := by decide

def ctCondSubM127Limbs (s : U128Limbs) : U128Limbs :=
  let s_plus_1 := s.add { lo := 1, hi := 0 }
  let ge       := (s_plus_1.shr 127).lo
  let mask     := ctMask128Op ge
  let sub_val  := U128Limbs.m127Const.land mask
  s.sub sub_val

def ir_m127_add : CTProg :=
  { fnName := "qkd_gen_m127_add"
    params := [
      { name := "a", ty := .u128, label := .secret },
      { name := "b", ty := .u128, label := .secret }
    ]
    retVar := "res"
    retTy  := .u128
    docComment := "Branchless constant-time addition modulo M127 = 2^127 - 1 for a, b < M127."
    provenTheorem := "VerifiedQKD.VerifiedCodegen.ir_m127_add_correct"
    body := [
      .assign "s"        (.add128 (.var "a") (.var "b")),
      .assign "s_plus_1" (.add128 (.var "s") (.const128 1 0)),
      .assign "ge"       (.lo64 (.shr128 (.var "s_plus_1") 127)),
      .assign "mask"     (.ctMask128 (.var "ge")),
      .assign "m127"     (.const128 0xFFFFFFFFFFFFFFFF 0x7FFFFFFFFFFFFFFF),
      .assign "sub_val"  (.and128 (.var "m127") (.var "mask")),
      .assign "res"      (.sub128 (.var "s") (.var "sub_val"))
    ] }

theorem ir_m127_add_ct : checkCTProg ir_m127_add = true := by decide

def ir_m127_fma : CTProg :=
  { fnName := "qkd_gen_m127_fma"
    params := [
      { name := "w",   ty := .u128, label := .secret },
      { name := "r",   ty := .u128, label := .secret },
      { name := "acc", ty := .u128, label := .secret }
    ]
    retVar := "res"
    retTy  := .u128
    docComment := "Verified zero-division branchless FMA mod (2^127 - 1): (w + r * acc) mod M127."
    provenTheorem := "VerifiedQKD.VerifiedCodegen.ir_m127_fma_eq_mersenne127Fma"
    body := [
      .assign "r0"       (.lo64 (.var "r")),
      .assign "r1"       (.hi64 (.var "r")),
      .assign "a0"       (.lo64 (.var "acc")),
      .assign "a1"       (.hi64 (.var "acc")),
      .assign "w0"       (.lo64 (.var "w")),
      .assign "w1"       (.hi64 (.var "w")),
      .assign "p00"      (.mul64x64 (.var "r0") (.var "a0")),
      .assign "t0"       (.add128 (.var "p00") (.zext128 (.var "w0"))),
      .assign "limb0"    (.lo64 (.var "t0")),
      .assign "c0"       (.hi64 (.var "t0")),
      .assign "p01"      (.mul64x64 (.var "r0") (.var "a1")),
      .assign "m1a"      (.add128 (.var "p01") (.zext128 (.var "c0"))),
      .assign "m1"       (.add128 (.var "m1a") (.zext128 (.var "w1"))),
      .assign "m1_lo"    (.lo64 (.var "m1")),
      .assign "m1_hi"    (.hi64 (.var "m1")),
      .assign "p10"      (.mul64x64 (.var "r1") (.var "a0")),
      .assign "m2"       (.add128 (.var "p10") (.zext128 (.var "m1_lo"))),
      .assign "limb1"    (.lo64 (.var "m2")),
      .assign "m2_hi"    (.hi64 (.var "m2")),
      .assign "p11"      (.mul64x64 (.var "r1") (.var "a1")),
      .assign "hi128a"   (.add128 (.var "p11") (.zext128 (.var "m1_hi"))),
      .assign "hi128"    (.add128 (.var "hi128a") (.zext128 (.var "m2_hi"))),
      .assign "lo_hi"    (.and64 (.var "limb1") (.const64 0x7FFFFFFFFFFFFFFF)),
      .assign "lo127"    (.pack128 (.var "limb0") (.var "lo_hi")),
      .assign "hi_bit"   (.shr64 (.var "limb1") 63),
      .assign "hi127"    (.or128 (.shl128 (.var "hi128") 1) (.zext128 (.var "hi_bit"))),
      .assign "s"        (.add128 (.var "lo127") (.var "hi127")),
      .assign "s_plus_1" (.add128 (.var "s") (.const128 1 0)),
      .assign "ge"       (.lo64 (.shr128 (.var "s_plus_1") 127)),
      .assign "mask"     (.ctMask128 (.var "ge")),
      .assign "m127"     (.const128 0xFFFFFFFFFFFFFFFF 0x7FFFFFFFFFFFFFFF),
      .assign "sub_val"  (.and128 (.var "m127") (.var "mask")),
      .assign "res"      (.sub128 (.var "s") (.var "sub_val"))
    ] }

theorem ir_m127_fma_ct : checkCTProg ir_m127_fma = true := by
  simp only [checkCTProg, ir_m127_fma, initTaintEnv, List.foldl_cons, List.foldl_nil,
             checkCTStmts_cons_assign]
  simp [checkCTStmts]

def m127FmaLimbs (w r acc : U128Limbs) : U128Limbs :=
  let r0 := r.lo; let r1 := r.hi
  let a0 := acc.lo; let a1 := acc.hi
  let w0 := w.lo; let w1 := w.hi
  let p00 := U128Limbs.mul64x64 r0 a0
  let t0 := p00.add (U128Limbs.zext64 w0)
  let limb0 := t0.lo; let c0 := t0.hi
  let p01 := U128Limbs.mul64x64 r0 a1
  let m1a := p01.add (U128Limbs.zext64 c0)
  let m1 := m1a.add (U128Limbs.zext64 w1)
  let m1_lo := m1.lo; let m1_hi := m1.hi
  let p10 := U128Limbs.mul64x64 r1 a0
  let m2 := p10.add (U128Limbs.zext64 m1_lo)
  let limb1 := m2.lo; let m2_hi := m2.hi
  let p11 := U128Limbs.mul64x64 r1 a1
  let hi128a := p11.add (U128Limbs.zext64 m1_hi)
  let hi128 := hi128a.add (U128Limbs.zext64 m2_hi)
  let lo_hi := limb1 &&& (0x7FFFFFFFFFFFFFFF : UInt64)
  let lo127 : U128Limbs := { lo := limb0, hi := lo_hi }
  let hi_bit := limb1 >>> (63 : UInt64)
  let hi127 := (hi128.shl 1).lor (U128Limbs.zext64 hi_bit)
  let s := lo127.add hi127
  ctCondSubM127Limbs s

def ir_m127_mul : CTProg :=
  { fnName := "qkd_gen_m127_mul"
    params := [
      { name := "a", ty := .u128, label := .secret },
      { name := "b", ty := .u128, label := .secret }
    ]
    retVar := "res"
    retTy  := .u128
    docComment := "Verified zero-division branchless multiply mod (2^127 - 1): (a * b) mod M127."
    provenTheorem := "VerifiedQKD.VerifiedCodegen.ir_m127_mul_correct"
    body := [
      .assign "a0"       (.lo64 (.var "a")),
      .assign "a1"       (.hi64 (.var "a")),
      .assign "b0"       (.lo64 (.var "b")),
      .assign "b1"       (.hi64 (.var "b")),
      .assign "t0"       (.mul64x64 (.var "a0") (.var "b0")),
      .assign "limb0"    (.lo64 (.var "t0")),
      .assign "c0"       (.hi64 (.var "t0")),
      .assign "p01"      (.mul64x64 (.var "a0") (.var "b1")),
      .assign "m1"       (.add128 (.var "p01") (.zext128 (.var "c0"))),
      .assign "m1_lo"    (.lo64 (.var "m1")),
      .assign "m1_hi"    (.hi64 (.var "m1")),
      .assign "p10"      (.mul64x64 (.var "a1") (.var "b0")),
      .assign "m2"       (.add128 (.var "p10") (.zext128 (.var "m1_lo"))),
      .assign "limb1"    (.lo64 (.var "m2")),
      .assign "m2_hi"    (.hi64 (.var "m2")),
      .assign "p11"      (.mul64x64 (.var "a1") (.var "b1")),
      .assign "hi128a"   (.add128 (.var "p11") (.zext128 (.var "m1_hi"))),
      .assign "hi128"    (.add128 (.var "hi128a") (.zext128 (.var "m2_hi"))),
      .assign "lo_hi"    (.and64 (.var "limb1") (.const64 0x7FFFFFFFFFFFFFFF)),
      .assign "lo127"    (.pack128 (.var "limb0") (.var "lo_hi")),
      .assign "hi_bit"   (.shr64 (.var "limb1") 63),
      .assign "hi127"    (.or128 (.shl128 (.var "hi128") 1) (.zext128 (.var "hi_bit"))),
      .assign "s"        (.add128 (.var "lo127") (.var "hi127")),
      .assign "s_plus_1" (.add128 (.var "s") (.const128 1 0)),
      .assign "ge"       (.lo64 (.shr128 (.var "s_plus_1") 127)),
      .assign "mask"     (.ctMask128 (.var "ge")),
      .assign "m127"     (.const128 0xFFFFFFFFFFFFFFFF 0x7FFFFFFFFFFFFFFF),
      .assign "sub_val"  (.and128 (.var "m127") (.var "mask")),
      .assign "res"      (.sub128 (.var "s") (.var "sub_val"))
    ] }

theorem ir_m127_mul_ct : checkCTProg ir_m127_mul = true := by
  simp only [checkCTProg, ir_m127_mul, initTaintEnv, List.foldl_cons, List.foldl_nil,
             checkCTStmts_cons_assign]
  simp [checkCTStmts]

def m127MulLimbs (a b : U128Limbs) : U128Limbs :=
  let a0 := a.lo; let a1 := a.hi
  let b0 := b.lo; let b1 := b.hi
  let t0 := U128Limbs.mul64x64 a0 b0
  let limb0 := t0.lo; let c0 := t0.hi
  let p01 := U128Limbs.mul64x64 a0 b1
  let m1 := p01.add (U128Limbs.zext64 c0)
  let m1_lo := m1.lo; let m1_hi := m1.hi
  let p10 := U128Limbs.mul64x64 a1 b0
  let m2 := p10.add (U128Limbs.zext64 m1_lo)
  let limb1 := m2.lo; let m2_hi := m2.hi
  let p11 := U128Limbs.mul64x64 a1 b1
  let hi128a := p11.add (U128Limbs.zext64 m1_hi)
  let hi128 := hi128a.add (U128Limbs.zext64 m2_hi)
  let lo_hi := limb1 &&& (0x7FFFFFFFFFFFFFFF : UInt64)
  let lo127 : U128Limbs := { lo := limb0, hi := lo_hi }
  let hi_bit := limb1 >>> (63 : UInt64)
  let hi127 := (hi128.shl 1).lor (U128Limbs.zext64 hi_bit)
  let s := lo127.add hi127
  ctCondSubM127Limbs s

def ir_m61_fma : CTProg :=
  { fnName := "qkd_gen_m61_fma"
    params := [
      { name := "w",   ty := .u64, label := .secret },
      { name := "r",   ty := .u64, label := .secret },
      { name := "acc", ty := .u64, label := .secret }
    ]
    retVar := "res"
    retTy  := .u64
    docComment := "Verified zero-division branchless FMA mod (2^61 - 1): (w + r * acc) mod M61."
    provenTheorem := "VerifiedQKD.VerifiedCodegen.ir_m61_fma_eq_mersenne61Fma"
    body := [
      .assign "prod"     (.mul64x64 (.var "r") (.var "acc")),
      .assign "t"        (.add128 (.zext128 (.var "w")) (.var "prod")),
      .assign "lo"       (.and64 (.lo64 (.var "t")) (.const64 0x1FFFFFFFFFFFFFFF)),
      .assign "hi"       (.lo64 (.shr128 (.var "t") 61)),
      .assign "s"        (.add64 (.var "lo") (.var "hi")),
      .assign "ge"       (.shr64 (.add64 (.var "s") (.const64 1)) 61),
      .assign "mask"     (.ctMask64 (.var "ge")),
      .assign "sub_val"  (.and64 (.const64 0x1FFFFFFFFFFFFFFF) (.var "mask")),
      .assign "res"      (.sub64 (.var "s") (.var "sub_val"))
    ] }

theorem ir_m61_fma_ct : checkCTProg ir_m61_fma = true := by decide

def m61FmaU64 (w r acc : UInt64) : UInt64 :=
  let prod := U128Limbs.mul64x64 r acc
  let t    := (U128Limbs.zext64 w).add prod
  let lo   := t.lo &&& (0x1FFFFFFFFFFFFFFF : UInt64)
  let hi   := (t.shr 61).lo
  let s    := lo + hi
  let ge   := (s + 1) >>> (61 : UInt64)
  let mask := ctMask64Op ge
  let sub_val := (0x1FFFFFFFFFFFFFFF : UInt64) &&& mask
  s - sub_val

/-! ### Part 7: 32-Bit Multi-Hop Mesh Header & Elastic Body Selection CT Programs + Proofs -/

def packMeshHeader32 (isReal nextHopId ttl msgLen : UInt64) : UInt64 :=
  (isReal &&& 1) |||
  ((nextHopId &&& 0x7F) <<< (1 : UInt64)) |||
  ((ttl &&& 0xF) <<< (8 : UInt64)) |||
  ((msgLen &&& 0xFFFFF) <<< (12 : UInt64))

def ir_mesh_header_mask_ct : CTProg :=
  { fnName := "qkd_gen_mesh_header_mask_ct"
    params := [
      { name := "is_real",     ty := .u64, label := .secret },
      { name := "next_hop_id", ty := .u64, label := .secret },
      { name := "ttl",         ty := .u64, label := .secret },
      { name := "safe_len",    ty := .u64, label := .secret },
      { name := "k_hdr",       ty := .u64, label := .secret },
      { name := "r_hdr",       ty := .u64, label := .secret }
    ]
    retVar := "hdr_ct"
    retTy  := .u64
    docComment := "Constant-time 32-bit Multi-Hop Mesh Header encryption (1 shared QKD bit on chaff, 32 bits on real)."
    provenTheorem := "VerifiedQKD.VerifiedCodegen.ir_mesh_header_mask_ct_chaff"
    body := [
      .assign "real_bit"  (.and64 (.var "is_real") (.const64 1)),
      .assign "real_mask" (.ctMask64 (.var "real_bit")),
      .assign "nh_part"   (.shl64 (.and64 (.var "next_hop_id") (.const64 0x7F)) 1),
      .assign "ttl_part"  (.shl64 (.and64 (.var "ttl") (.const64 0xF)) 8),
      .assign "len_part"  (.shl64 (.and64 (.var "safe_len") (.const64 0xFFFFF)) 12),
      .assign "hdr_p1"    (.or64 (.var "real_bit") (.var "nh_part")),
      .assign "hdr_p2"    (.or64 (.var "hdr_p1") (.var "ttl_part")),
      .assign "hdr_plain" (.or64 (.var "hdr_p2") (.var "len_part")),
      .assign "hdr_real"  (.and64 (.xor64 (.var "hdr_plain") (.var "k_hdr")) (.const64 0xFFFFFFFF)),
      .assign "hdr_chaff" (.or64 (.and64 (.var "k_hdr") (.const64 1))
                                 (.and64 (.var "r_hdr") (.const64 0xFFFFFFFE))),
      .assign "hdr_ct"    (.ctSelect64 (.var "real_mask") (.var "hdr_real") (.var "hdr_chaff"))
    ] }

theorem ir_mesh_header_mask_ct_ct : checkCTProg ir_mesh_header_mask_ct = true := by decide

def meshHeaderMaskU64 (isReal nextHopId ttl safeLen kHdr rHdr : UInt64) : UInt64 :=
  let realBit := isReal &&& 1
  let realMask := ctMask64Op realBit
  let hdrPlain := packMeshHeader32 isReal nextHopId ttl safeLen
  let hdrReal := (hdrPlain ^^^ kHdr) &&& 0xFFFFFFFF
  let hdrChaff := (kHdr &&& 1) ||| (rHdr &&& 0xFFFFFFFE)
  ctSelect64Op realMask hdrReal hdrChaff

def mkMeshHeaderMaskState (isReal nextHopId ttl safeLen kHdr rHdr : UInt64) : CTState :=
  let s1 := CTState.empty.setVar "is_real" (.v64 isReal)
  let s2 := s1.setVar "next_hop_id" (.v64 nextHopId)
  let s3 := s2.setVar "ttl" (.v64 ttl)
  let s4 := s3.setVar "safe_len" (.v64 safeLen)
  let s5 := s4.setVar "k_hdr" (.v64 kHdr)
  s5.setVar "r_hdr" (.v64 rHdr)

private theorem eval_ir_mesh_header_mask_ct (isReal nextHopId ttl safeLen kHdr rHdr : UInt64) :
    evalProgLeak ir_mesh_header_mask_ct (mkMeshHeaderMaskState isReal nextHopId ttl safeLen kHdr rHdr) =
      (.v64 (meshHeaderMaskU64 isReal nextHopId ttl safeLen kHdr rHdr), []) := by
  simp [ir_mesh_header_mask_ct, mkMeshHeaderMaskState, evalProgLeak, evalStmtsLeak_cons_assign,
        evalStmtsLeak_nil, evalExpr, CTState.setVar, CTVal.as64, meshHeaderMaskU64, packMeshHeader32]

theorem ir_mesh_header_mask_ct_chaff
    (isReal nextHopId ttl safeLen kHdr rHdr : UInt64)
    (hchaff : (isReal &&& 1) = 0) :
    let res := evalProgLeak ir_mesh_header_mask_ct (mkMeshHeaderMaskState isReal nextHopId ttl safeLen kHdr rHdr)
    res.1 = .v64 ((kHdr &&& 1) ||| (rHdr &&& 0xFFFFFFFE)) ∧ res.2 = [] := by
  dsimp only
  rw [eval_ir_mesh_header_mask_ct]
  unfold meshHeaderMaskU64
  dsimp only
  rw [hchaff, ctMask64Op_zero, ctSelect64Op_zero]
  exact ⟨rfl, rfl⟩

theorem ir_mesh_header_mask_ct_real
    (isReal nextHopId ttl safeLen kHdr rHdr : UInt64)
    (hreal : (isReal &&& 1) = 1) :
    let res := evalProgLeak ir_mesh_header_mask_ct (mkMeshHeaderMaskState isReal nextHopId ttl safeLen kHdr rHdr)
    res.1 = .v64 ((packMeshHeader32 isReal nextHopId ttl safeLen ^^^ kHdr) &&& 0xFFFFFFFF) ∧
    res.2 = [] := by
  dsimp only
  rw [eval_ir_mesh_header_mask_ct]
  unfold meshHeaderMaskU64
  dsimp only
  rw [hreal, ctMask64Op_one, ctSelect64Op_allOnes]
  exact ⟨rfl, rfl⟩

def ir_mesh_header_unmask_ct : CTProg :=
  { fnName := "qkd_gen_mesh_header_unmask_ct"
    params := [
      { name := "hdr_ct", ty := .u64, label := .secret },
      { name := "k_hdr",  ty := .u64, label := .secret },
      { name := "tag_ok", ty := .u64, label := .secret }
    ]
    retVar := "hdr_out"
    retTy  := .u64
    docComment := "Constant-time 32-bit Multi-Hop Mesh Header decryption gated by tag_ok and is_real."
    provenTheorem := "VerifiedQKD.VerifiedCodegen.ir_mesh_header_roundtrip"
    body := [
      .assign "ok_bit"    (.and64 (.var "tag_ok") (.const64 1)),
      .assign "hdr_dec"   (.and64 (.xor64 (.var "hdr_ct") (.var "k_hdr")) (.const64 0xFFFFFFFF)),
      .assign "real_bit"  (.and64 (.and64 (.var "hdr_dec") (.const64 1)) (.var "ok_bit")),
      .assign "real_mask" (.ctMask64 (.var "real_bit")),
      .assign "hdr_out"   (.and64 (.var "hdr_dec") (.var "real_mask"))
    ] }

theorem ir_mesh_header_unmask_ct_ct : checkCTProg ir_mesh_header_unmask_ct = true := by decide

def meshHeaderUnmaskU64 (hdrCt kHdr tagOk : UInt64) : UInt64 :=
  let okBit := tagOk &&& 1
  let hdrDec := (hdrCt ^^^ kHdr) &&& 0xFFFFFFFF
  let realBit := (hdrDec &&& 1) &&& okBit
  let realMask := ctMask64Op realBit
  hdrDec &&& realMask

private theorem packMeshHeader32_lt_pow32 (isReal nextHopId ttl msgLen : UInt64) :
    (packMeshHeader32 isReal nextHopId ttl msgLen).toNat < 2 ^ 32 := by
  unfold packMeshHeader32
  have h1 : (isReal &&& 1).toNat < 2 ^ 32 := by
    rw [UInt64.toNat_and]
    have hm : (1 : UInt64).toNat = 2 ^ 1 - 1 := rfl
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
    have : isReal.toNat % 2 ^ 1 < 2 ^ 1 := Nat.mod_lt _ (by decide)
    omega
  have h2 : ((nextHopId &&& 0x7F) <<< (1 : UInt64)).toNat < 2 ^ 32 := by
    rw [u64_shl_toNat, UInt64.toNat_and]
    have hm : (0x7F : UInt64).toNat = 2 ^ 7 - 1 := rfl
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
    have : nextHopId.toNat % 2 ^ 7 < 2 ^ 7 := Nat.mod_lt _ (by decide)
    have hsh : ((1 : UInt64).toNat % 64) = 1 := rfl
    rw [hsh]
    have hlt64 : (nextHopId.toNat % 2 ^ 7) * 2 ^ 1 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt64]
    omega
  have h3 : ((ttl &&& 0xF) <<< (8 : UInt64)).toNat < 2 ^ 32 := by
    rw [u64_shl_toNat, UInt64.toNat_and]
    have hm : (0xF : UInt64).toNat = 2 ^ 4 - 1 := rfl
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
    have : ttl.toNat % 2 ^ 4 < 2 ^ 4 := Nat.mod_lt _ (by decide)
    have hsh : ((8 : UInt64).toNat % 64) = 8 := rfl
    rw [hsh]
    have hlt64 : (ttl.toNat % 2 ^ 4) * 2 ^ 8 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt64]
    omega
  have h4 : ((msgLen &&& 0xFFFFF) <<< (12 : UInt64)).toNat < 2 ^ 32 := by
    rw [u64_shl_toNat, UInt64.toNat_and]
    have hm : (0xFFFFF : UInt64).toNat = 2 ^ 20 - 1 := rfl
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
    have : msgLen.toNat % 2 ^ 20 < 2 ^ 20 := Nat.mod_lt _ (by decide)
    have hsh : ((12 : UInt64).toNat % 64) = 12 := rfl
    rw [hsh]
    have hlt64 : (msgLen.toNat % 2 ^ 20) * 2 ^ 12 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt64]
    omega
  rw [UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or]
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow h1 h2) h3) h4

private theorem packMeshHeader32_and_low32 (isReal nextHopId ttl msgLen : UInt64) :
    packMeshHeader32 isReal nextHopId ttl msgLen &&& 0xFFFFFFFF =
      packMeshHeader32 isReal nextHopId ttl msgLen := by
  apply u64_eq_of_toNat_eq
  rw [UInt64.toNat_and]
  have hm : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (packMeshHeader32_lt_pow32 isReal nextHopId ttl msgLen)

private theorem packMeshHeader32_bit0 (isReal nextHopId ttl msgLen : UInt64) :
    packMeshHeader32 isReal nextHopId ttl msgLen &&& 1 = isReal &&& 1 := by
  apply u64_eq_of_toNat_eq
  unfold packMeshHeader32
  rw [UInt64.toNat_and, UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or]
  have hm : (1 : UInt64).toNat = 1 := rfl
  rw [hm, UInt64.toNat_and]
  have hb1 : ((nextHopId &&& 0x7F) <<< (1 : UInt64)).toNat &&& 1 = 0 := by
    rw [u64_shl_toNat]
    have hsh : ((1 : UInt64).toNat % 64) = 1 := rfl
    rw [hsh, Nat.and_one_is_mod]
    have : (2 ^ 64 : Nat) = 2 * 2 ^ 63 := by decide
    omega
  have hb2 : ((ttl &&& 0xF) <<< (8 : UInt64)).toNat &&& 1 = 0 := by
    rw [u64_shl_toNat]
    have hsh : ((8 : UInt64).toNat % 64) = 8 := rfl
    rw [hsh, Nat.and_one_is_mod]
    have : (2 ^ 64 : Nat) = 2 * 2 ^ 63 := by decide
    have : (2 ^ 8 : Nat) = 2 * 128 := by decide
    omega
  have hb3 : ((msgLen &&& 0xFFFFF) <<< (12 : UInt64)).toNat &&& 1 = 0 := by
    rw [u64_shl_toNat]
    have hsh : ((12 : UInt64).toNat % 64) = 12 := rfl
    rw [hsh, Nat.and_one_is_mod]
    have : (2 ^ 64 : Nat) = 2 * 2 ^ 63 := by decide
    have : (2 ^ 12 : Nat) = 2 * 2048 := by decide
    omega
  rw [Nat.and_or_distrib_right, Nat.and_or_distrib_right, Nat.and_or_distrib_right,
      hb1, hb2, hb3, Nat.or_zero, Nat.or_zero, Nat.or_zero, hm, Nat.and_assoc]
  simp

theorem ir_mesh_header_roundtrip
    (isReal nextHopId ttl safeLen kHdr rHdr tagOk : UInt64) :
    let ct := meshHeaderMaskU64 isReal nextHopId ttl safeLen kHdr rHdr
    let stDec := ((CTState.empty.setVar "hdr_ct" (.v64 ct)).setVar "k_hdr" (.v64 kHdr)).setVar "tag_ok" (.v64 tagOk)
    let res := evalProgLeak ir_mesh_header_unmask_ct stDec
    res.2 = [] ∧
    ((tagOk &&& 1) = 0 → res.1 = .v64 0) ∧
    ((tagOk &&& 1) = 1 → (isReal &&& 1) = 0 → res.1 = .v64 0) ∧
    ((tagOk &&& 1) = 1 → (isReal &&& 1) = 1 →
      res.1 = .v64 (packMeshHeader32 isReal nextHopId ttl safeLen)) := by
  dsimp only
  let ct := meshHeaderMaskU64 isReal nextHopId ttl safeLen kHdr rHdr
  let stDec := ((CTState.empty.setVar "hdr_ct" (.v64 ct)).setVar "k_hdr" (.v64 kHdr)).setVar "tag_ok" (.v64 tagOk)
  have hval : evalProgLeak ir_mesh_header_unmask_ct stDec =
      (.v64 (meshHeaderUnmaskU64 ct kHdr tagOk), []) := by
    simp [ir_mesh_header_unmask_ct, stDec, evalProgLeak, evalStmtsLeak_cons_assign, evalStmtsLeak_nil,
          evalExpr, CTState.setVar, CTVal.as64, meshHeaderUnmaskU64]
  change (evalProgLeak ir_mesh_header_unmask_ct stDec).2 = [] ∧ _
  rw [hval]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro hbad
    unfold meshHeaderUnmaskU64
    simp only [hbad]
    have h0 : (((ct ^^^ kHdr) &&& 0xFFFFFFFF) &&& 1) &&& 0 = 0 := by simp
    rw [h0, ctMask64Op_zero]
    simp
  · intro hok hchaff
    dsimp only [ct]
    unfold meshHeaderUnmaskU64 meshHeaderMaskU64
    simp only [hok, hchaff, ctMask64Op_zero, ctSelect64Op_zero]
    have hbit0 : ((((kHdr &&& 1) ||| (rHdr &&& 0xFFFFFFFE)) ^^^ kHdr) &&& 0xFFFFFFFF) &&& 1 = 0 := by
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      change (((((kHdr.toBitVec &&& (1 : UInt64).toBitVec) |||
                 (rHdr.toBitVec &&& (0xFFFFFFFE : UInt64).toBitVec)) ^^^ kHdr.toBitVec) &&&
                 (0xFFFFFFFF : UInt64).toBitVec) &&& (1 : UInt64).toBitVec).getLsbD i =
             (0 : UInt64).toBitVec.getLsbD i
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_or]
      cases i with
      | zero =>
        cases hk : kHdr.toBitVec.getLsbD 0 <;> simp
      | succ j =>
        simp
    rw [hbit0]
    have h01 : (0 : UInt64) &&& 1 = 0 := by decide
    rw [h01, ctMask64Op_zero]
    simp
  · intro hok hreal
    dsimp only [ct]
    unfold meshHeaderUnmaskU64 meshHeaderMaskU64
    simp only [hok, hreal, ctMask64Op_one, ctSelect64Op_allOnes]
    let p := packMeshHeader32 isReal nextHopId ttl safeLen
    have hdec : (((p ^^^ kHdr) &&& 0xFFFFFFFF) ^^^ kHdr) &&& 0xFFFFFFFF = p := by
      have hp32 : p &&& 0xFFFFFFFF = p := packMeshHeader32_and_low32 isReal nextHopId ttl safeLen
      apply UInt64.eq_of_toBitVec_eq
      have hhp : p.toBitVec &&& (0xFFFFFFFF : UInt64).toBitVec = p.toBitVec := congrArg UInt64.toBitVec hp32
      change (((p.toBitVec ^^^ kHdr.toBitVec) &&& (0xFFFFFFFF : UInt64).toBitVec) ^^^ kHdr.toBitVec) &&&
             (0xFFFFFFFF : UInt64).toBitVec = p.toBitVec
      apply BitVec.eq_of_getLsbD_eq
      intro i
      have hpi := congrArg (fun v => v.getLsbD i) hhp
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor] at hpi ⊢
      cases hmask : ((0xFFFFFFFF : UInt64).toBitVec).getLsbD i <;>
        cases hp_b : p.toBitVec.getLsbD i <;>
        cases hk_b : kHdr.toBitVec.getLsbD i <;> simp_all
    rw [hdec]
    have hp0 : p &&& 1 = 1 := by
      show packMeshHeader32 isReal nextHopId ttl safeLen &&& 1 = 1
      rw [packMeshHeader32_bit0, hreal]
    rw [hp0]
    have h11 : (1 : UInt64) &&& 1 = 1 := by decide
    rw [h11, ctMask64Op_one, u64_and_allOnes]

def ir_elastic_byte_select_ct : CTProg :=
  { fnName := "qkd_gen_elastic_byte_select_ct"
    params := [
      { name := "idx",       ty := .u64, label := .pub },
      { name := "eff_len",   ty := .u64, label := .secret },
      { name := "real_mask", ty := .u64, label := .secret },
      { name := "msg_byte",  ty := .u64, label := .secret },
      { name := "key_byte",  ty := .u64, label := .secret },
      { name := "qrng_byte", ty := .u64, label := .secret }
    ]
    retVar := "out_byte"
    retTy  := .u64
    docComment := "Constant-time elastic body byte encryption: OTP when real & idx < eff_len, else free local QRNG."
    provenTheorem := "VerifiedQKD.VerifiedCodegen.ir_elastic_byte_select_ct_correct"
    body := [
      .assign "lt_bit"    (.ctLt64 (.var "idx") (.var "eff_len")),
      .assign "lt_mask"   (.ctMask64 (.var "lt_bit")),
      .assign "use_key"   (.and64 (.var "lt_mask") (.var "real_mask")),
      .assign "enc_byte"  (.and64 (.xor64 (.var "msg_byte") (.var "key_byte")) (.const64 0xFF)),
      .assign "rand_byte" (.and64 (.var "qrng_byte") (.const64 0xFF)),
      .assign "out_byte"  (.ctSelect64 (.var "use_key") (.var "enc_byte") (.var "rand_byte"))
    ] }

theorem ir_elastic_byte_select_ct_ct : checkCTProg ir_elastic_byte_select_ct = true := by decide

def mkElasticByteSelectState (idx effLen realMask msgByte keyByte qrngByte : UInt64) : CTState :=
  let s1 := CTState.empty.setVar "idx" (.v64 idx)
  let s2 := s1.setVar "eff_len" (.v64 effLen)
  let s3 := s2.setVar "real_mask" (.v64 realMask)
  let s4 := s3.setVar "msg_byte" (.v64 msgByte)
  let s5 := s4.setVar "key_byte" (.v64 keyByte)
  s5.setVar "qrng_byte" (.v64 qrngByte)

theorem ir_elastic_byte_select_ct_correct
    (idx effLen realMask msgByte keyByte qrngByte : UInt64)
    (hrm : realMask = 0 ∨ realMask = 0xFFFFFFFFFFFFFFFF) :
    let res := evalProgLeak ir_elastic_byte_select_ct
      (mkElasticByteSelectState idx effLen realMask msgByte keyByte qrngByte)
    res.2 = [] ∧
    res.1 = .v64 (if realMask = 0xFFFFFFFFFFFFFFFF ∧ idx.toNat < effLen.toNat
                  then (msgByte ^^^ keyByte) &&& 0xFF
                  else qrngByte &&& 0xFF) := by
  dsimp only
  have hval : evalProgLeak ir_elastic_byte_select_ct
      (mkElasticByteSelectState idx effLen realMask msgByte keyByte qrngByte) =
      (.v64 (ctSelect64Op (ctMask64Op (ctLt64Op idx effLen) &&& realMask)
              ((msgByte ^^^ keyByte) &&& 0xFF) (qrngByte &&& 0xFF)), []) := by
    simp [ir_elastic_byte_select_ct, mkElasticByteSelectState, evalProgLeak,
          evalStmtsLeak_cons_assign, evalStmtsLeak_nil, evalExpr, CTState.setVar, CTVal.as64]
  rw [hval, ctLt64Op_exact]
  refine ⟨rfl, ?_⟩
  rcases hrm with rfl | rfl
  · by_cases hlt : idx.toNat < effLen.toNat
    · simp only [hlt, ↓reduceIte, ctMask64Op_one]
      have h0 : (0xFFFFFFFFFFFFFFFF : UInt64) &&& 0 = 0 := by decide
      rw [h0, ctSelect64Op_zero]
      simp
    · simp only [hlt, ↓reduceIte, ctMask64Op_zero]
      have h0 : (0 : UInt64) &&& 0 = 0 := by decide
      rw [h0, ctSelect64Op_zero]
      simp
  · by_cases hlt : idx.toNat < effLen.toNat
    · simp only [hlt, ↓reduceIte, ctMask64Op_one]
      have h1 : (0xFFFFFFFFFFFFFFFF : UInt64) &&& 0xFFFFFFFFFFFFFFFF = 0xFFFFFFFFFFFFFFFF := by decide
      rw [h1, ctSelect64Op_allOnes]
      simp
    · simp only [hlt, ↓reduceIte, ctMask64Op_zero]
      have h0 : (0 : UInt64) &&& 0xFFFFFFFFFFFFFFFF = 0 := by decide
      rw [h0, ctSelect64Op_zero]
      simp

def ir_elastic_byte_decrypt_ct : CTProg :=
  { fnName := "qkd_gen_elastic_byte_decrypt_ct"
    params := [
      { name := "idx",       ty := .u64, label := .pub },
      { name := "eff_len",   ty := .u64, label := .secret },
      { name := "real_mask", ty := .u64, label := .secret },
      { name := "ct_byte",   ty := .u64, label := .secret },
      { name := "key_byte",  ty := .u64, label := .secret }
    ]
    retVar := "out_byte"
    retTy  := .u64
    docComment := "Constant-time elastic body byte decryption: (ct ^ key) when real & idx < eff_len, else 0."
    provenTheorem := "VerifiedQKD.VerifiedCodegen.ir_elastic_byte_decrypt_ct_correct"
    body := [
      .assign "lt_bit"   (.ctLt64 (.var "idx") (.var "eff_len")),
      .assign "lt_mask"  (.ctMask64 (.var "lt_bit")),
      .assign "use_key"  (.and64 (.var "lt_mask") (.var "real_mask")),
      .assign "pt_raw"   (.and64 (.xor64 (.var "ct_byte") (.var "key_byte")) (.const64 0xFF)),
      .assign "out_byte" (.and64 (.var "pt_raw") (.var "use_key"))
    ] }

theorem ir_elastic_byte_decrypt_ct_ct : checkCTProg ir_elastic_byte_decrypt_ct = true := by decide

def mkElasticByteDecryptState (idx effLen realMask ctByte keyByte : UInt64) : CTState :=
  let s1 := CTState.empty.setVar "idx" (.v64 idx)
  let s2 := s1.setVar "eff_len" (.v64 effLen)
  let s3 := s2.setVar "real_mask" (.v64 realMask)
  let s4 := s3.setVar "ct_byte" (.v64 ctByte)
  s4.setVar "key_byte" (.v64 keyByte)

theorem ir_elastic_byte_decrypt_ct_correct
    (idx effLen realMask ctByte keyByte : UInt64)
    (hrm : realMask = 0 ∨ realMask = 0xFFFFFFFFFFFFFFFF) :
    let res := evalProgLeak ir_elastic_byte_decrypt_ct
      (mkElasticByteDecryptState idx effLen realMask ctByte keyByte)
    res.2 = [] ∧
    res.1 = .v64 (if realMask = 0xFFFFFFFFFFFFFFFF ∧ idx.toNat < effLen.toNat
                  then (ctByte ^^^ keyByte) &&& 0xFF
                  else 0) := by
  dsimp only
  have hval : evalProgLeak ir_elastic_byte_decrypt_ct
      (mkElasticByteDecryptState idx effLen realMask ctByte keyByte) =
      (.v64 (((ctByte ^^^ keyByte) &&& 0xFF) &&& (ctMask64Op (ctLt64Op idx effLen) &&& realMask)), []) := by
    simp [ir_elastic_byte_decrypt_ct, mkElasticByteDecryptState, evalProgLeak,
          evalStmtsLeak_cons_assign, evalStmtsLeak_nil, evalExpr, CTState.setVar, CTVal.as64]
  rw [hval, ctLt64Op_exact]
  refine ⟨rfl, ?_⟩
  rcases hrm with rfl | rfl
  · by_cases hlt : idx.toNat < effLen.toNat
    · simp only [hlt, ↓reduceIte, ctMask64Op_one]
      have h0 : (0xFFFFFFFFFFFFFFFF : UInt64) &&& 0 = 0 := by decide
      rw [h0]; simp
    · simp only [hlt, ↓reduceIte, ctMask64Op_zero]
      simp
  · by_cases hlt : idx.toNat < effLen.toNat
    · simp only [hlt, ↓reduceIte, ctMask64Op_one]
      have h1 : (0xFFFFFFFFFFFFFFFF : UInt64) &&& 0xFFFFFFFFFFFFFFFF = 0xFFFFFFFFFFFFFFFF := by decide
      rw [h1, u64_and_allOnes]
      simp
    · simp only [hlt, ↓reduceIte, ctMask64Op_zero]
      have h0 : (0 : UInt64) &&& 0xFFFFFFFFFFFFFFFF = 0 := by decide
      rw [h0]; simp

def ir_elastic_word64_mask_ct : CTProg :=
  { fnName := "qkd_gen_elastic_word64_mask_ct"
    params := [
      { name := "idx",       ty := .u64, label := .pub },
      { name := "eff_len",   ty := .u64, label := .secret },
      { name := "real_mask", ty := .u64, label := .secret }
    ]
    retVar := "wmask"
    retTy  := .u64
    docComment := "Constant-time 8-byte word mask for high-throughput elastic body encrypt/decrypt."
    provenTheorem := "VerifiedQKD.VerifiedCodegen.ir_elastic_word64_mask_ct_correct"
    body := [
      .assign "has_more"   (.ctLt64 (.var "idx") (.var "eff_len")),
      .assign "more_mask"  (.ctMask64 (.var "has_more")),
      .assign "rem"        (.and64 (.sub64 (.var "eff_len") (.var "idx")) (.var "more_mask")),
      .assign "full_mask"  (.ctMask64 (.ctGe64 (.var "rem") (.const64 8))),
      .assign "part_shift" (.shl64 (.and64 (.var "rem") (.const64 7)) 3),
      .assign "part_mask"  (.sub64 (.shl64Var (.const64 1) (.var "part_shift")) (.const64 1)),
      .assign "wmask"      (.and64 (.or64 (.var "full_mask") (.var "part_mask")) (.var "real_mask"))
    ] }

theorem ir_elastic_word64_mask_ct_ct : checkCTProg ir_elastic_word64_mask_ct = true := by decide

def mkWord64MaskState (idx effLen realMask : UInt64) : CTState :=
  let s1 := CTState.empty.setVar "idx" (.v64 idx)
  let s2 := s1.setVar "eff_len" (.v64 effLen)
  s2.setVar "real_mask" (.v64 realMask)

theorem ir_elastic_word64_mask_ct_correct
    (idx effLen realMask : UInt64)
    (_hrm : realMask = 0 ∨ realMask = 0xFFFFFFFFFFFFFFFF) :
    let res := evalProgLeak ir_elastic_word64_mask_ct (mkWord64MaskState idx effLen realMask)
    res.2 = [] ∧
    (realMask = 0 → res.1 = .v64 0) ∧
    (effLen.toNat ≤ idx.toNat → res.1 = .v64 0) ∧
    (realMask = 0xFFFFFFFFFFFFFFFF → idx.toNat + 8 ≤ effLen.toNat →
      res.1 = .v64 0xFFFFFFFFFFFFFFFF) ∧
    (realMask = 0xFFFFFFFFFFFFFFFF → idx.toNat < effLen.toNat → effLen.toNat < idx.toNat + 8 →
      res.1.as64.toNat = 2 ^ (8 * (effLen.toNat - idx.toNat)) - 1) := by
  dsimp only
  let rem := (effLen - idx) &&& ctMask64Op (ctLt64Op idx effLen)
  let fullMask := ctMask64Op (ctGe64Op rem 8)
  let partShift := (rem &&& 7) <<< (3 : UInt64)
  let partMask := ((1 : UInt64) <<< (partShift &&& 63)) - 1
  let wmask := (fullMask ||| partMask) &&& realMask
  have hval : evalProgLeak ir_elastic_word64_mask_ct (mkWord64MaskState idx effLen realMask) =
      (.v64 wmask, []) := by
    simp [ir_elastic_word64_mask_ct, mkWord64MaskState, evalProgLeak,
          evalStmtsLeak_cons_assign, evalStmtsLeak_nil, evalExpr, CTState.setVar, CTVal.as64,
          wmask, fullMask, partMask, partShift, rem]
  rw [hval]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro hr0; subst hr0; simp [wmask]
  · intro hle
    have hnotlt : ¬ (idx.toNat < effLen.toNat) := by omega
    have hrem0 : rem = 0 := by
      simp [rem, ctLt64Op_exact, hnotlt, ctMask64Op_zero]
    have hfull0 : fullMask = 0 := by
      simp [fullMask, hrem0, ctGe64Op_exact, ctMask64Op_zero]
    have hpart0 : partMask = 0 := by
      simp [partMask, partShift, hrem0]
    simp [wmask, hfull0, hpart0]
  · intro hr1 h8
    have hlt : idx.toNat < effLen.toNat := by omega
    have hrem_eq : rem = effLen - idx := by
      simp only [rem, ctLt64Op_exact, hlt, ↓reduceIte, ctMask64Op_one, u64_and_allOnes]
    have hrem_ge8 : 8 ≤ rem.toNat := by
      rw [hrem_eq, u64_sub_toNat_of_le (by omega)]
      omega
    have hfull1 : fullMask = 0xFFFFFFFFFFFFFFFF := by
      show ctMask64Op (ctGe64Op rem 8) = 0xFFFFFFFFFFFFFFFF
      rw [ctGe64Op_exact]
      have h8n : (8 : UInt64).toNat = 8 := rfl
      rw [h8n]
      simp [hrem_ge8, ctMask64Op_one]
    simp [wmask, hfull1, hr1, u64_allOnes_or]
  · intro hr1 hlt hlt8
    have hrem_eq : rem = effLen - idx := by
      simp only [rem, ctLt64Op_exact, hlt, ↓reduceIte, ctMask64Op_one, u64_and_allOnes]
    have hrem_toNat : rem.toNat = effLen.toNat - idx.toNat := by
      rw [hrem_eq, u64_sub_toNat_of_le (by omega)]
    have hrem_lt8 : rem.toNat < 8 := by omega
    have hnotge8 : ¬ (8 ≤ rem.toNat) := by omega
    have hfull0 : fullMask = 0 := by
      show ctMask64Op (ctGe64Op rem 8) = 0
      rw [ctGe64Op_exact]
      have h8n : (8 : UInt64).toNat = 8 := rfl
      rw [h8n]
      simp [hnotge8, ctMask64Op_zero]
    have hrem_and7 : (rem &&& 7).toNat = rem.toNat := by
      rw [UInt64.toNat_and]
      have h7 : (7 : UInt64).toNat = 2 ^ 3 - 1 := rfl
      rw [h7, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have hps_toNat : partShift.toNat = 8 * rem.toNat := by
      show ((rem &&& 7) <<< (3 : UInt64)).toNat = _
      rw [u64_shl_toNat, hrem_and7]
      have hsh : ((3 : UInt64).toNat % 64) = 3 := rfl
      rw [hsh]
      have hlt64 : rem.toNat * 2 ^ 3 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt64]; omega
    have hps_and63 : (partShift &&& 63).toNat = 8 * rem.toNat := by
      rw [UInt64.toNat_and]
      have h63 : (63 : UInt64).toNat = 2 ^ 6 - 1 := rfl
      rw [h63, Nat.and_two_pow_sub_one_eq_mod, hps_toNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hsh1_toNat : ((1 : UInt64) <<< (partShift &&& 63)).toNat = 2 ^ (8 * rem.toNat) := by
      rw [u64_shl_toNat, hps_and63]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [h1, Nat.one_mul]
      have hm : (8 * rem.toNat) % 64 = 8 * rem.toNat := Nat.mod_eq_of_lt (by omega)
      rw [hm]
      have hpow_lt : 2 ^ (8 * rem.toNat) < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
      exact Nat.mod_eq_of_lt hpow_lt
    have hpm_toNat : partMask.toNat = 2 ^ (8 * rem.toNat) - 1 := by
      show (((1 : UInt64) <<< (partShift &&& 63)) - 1).toNat = _
      have hge1 : (1 : UInt64).toNat ≤ ((1 : UInt64) <<< (partShift &&& 63)).toNat := by
        rw [hsh1_toNat]
        exact Nat.one_le_two_pow
      rw [u64_sub_toNat_of_le hge1, hsh1_toNat]; rfl
    have hwmask_eq : wmask = partMask := by
      simp only [wmask, hfull0, hr1]
      apply UInt64.eq_of_toBitVec_eq
      change (0#64 ||| partMask.toBitVec) &&& BitVec.allOnes 64 = partMask.toBitVec
      rw [BitVec.zero_or, BitVec.and_allOnes]
    change wmask.toNat = 2 ^ (8 * (effLen.toNat - idx.toNat)) - 1
    rw [hwmask_eq, hpm_toNat, hrem_toNat]

/-! ### Part 8: Per-Hop Mesh AAD Word Packing (`epoch_id, edge_id, hop_idx, slot_seq`) -/

def meshAadWord0 (epochId edgeId : Nat) : Nat :=
  epochId + 2 ^ 64 * edgeId

def meshAadWord1 (slotSeq hopIdx : Nat) : Nat :=
  slotSeq + 2 ^ 64 * hopIdx

theorem meshAadWord0_lt_M127 (epochId edgeId : Nat)
    (he : epochId < 2 ^ 64) (hedge : edgeId < 2 ^ 32) :
    meshAadWord0 epochId edgeId < 2 ^ 127 - 1 := by
  unfold meshAadWord0
  omega

theorem meshAadWord1_lt_M127 (slotSeq hopIdx : Nat)
    (hs : slotSeq < 2 ^ 64) (hhop : hopIdx < 2 ^ 16) :
    meshAadWord1 slotSeq hopIdx < 2 ^ 127 - 1 := by
  unfold meshAadWord1
  omega

theorem meshAad_pack_injective
    (ep₁ ep₂ sq₁ sq₂ : Nat) (ed₁ ed₂ hp₁ hp₂ : Nat)
    (hep₁ : ep₁ < 2 ^ 64) (hep₂ : ep₂ < 2 ^ 64)
    (hsq₁ : sq₁ < 2 ^ 64) (hsq₂ : sq₂ < 2 ^ 64)
    (h0 : meshAadWord0 ep₁ ed₁ = meshAadWord0 ep₂ ed₂)
    (h1 : meshAadWord1 sq₁ hp₁ = meshAadWord1 sq₂ hp₂) :
    ep₁ = ep₂ ∧ ed₁ = ed₂ ∧ hp₁ = hp₂ ∧ sq₁ = sq₂ := by
  unfold meshAadWord0 at h0
  unfold meshAadWord1 at h1
  omega

/-- Complete catalog of all formally proved Constant-Time IR programs emitted by `CEmitter`. -/
def allVerifiedProgs : List CTProg := [
  ir_ct_eq_zero_u64,
  ir_ct_ge_u64,
  ir_ct_cond_sub_m127,
  ir_m127_add,
  ir_m127_mul,
  ir_m127_fma,
  ir_m61_fma,
  ir_mesh_header_mask_ct,
  ir_mesh_header_unmask_ct,
  ir_elastic_byte_select_ct,
  ir_elastic_byte_decrypt_ct,
  ir_elastic_word64_mask_ct
]

theorem allVerifiedProgs_all_ct : allVerifiedProgs.all checkCTProg = true := by
  simp [allVerifiedProgs, ir_ct_eq_zero_u64_ct, ir_ct_ge_u64_ct,
        ir_ct_cond_sub_m127_ct, ir_m127_add_ct, ir_m127_mul_ct,
        ir_m127_fma_ct, ir_m61_fma_ct, ir_mesh_header_mask_ct_ct,
        ir_mesh_header_unmask_ct_ct, ir_elastic_byte_select_ct_ct,
        ir_elastic_byte_decrypt_ct_ct, ir_elastic_word64_mask_ct_ct]

end VerifiedCodegen
end VerifiedQKD
