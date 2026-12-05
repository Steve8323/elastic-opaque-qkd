/-
  VerifiedQKD.MiniCSound
  MECHANIZED `MiniC` OPERATIONAL SEMANTICS, LEAKAGE-TRACE SEMANTICS & COMPILER SOUNDNESS
  (Shrinking the `CEmitter` TCB — Pure Lean 4.36.0, Zero Mathlib, Zero `sorry`,
  Zero Custom Axioms, Zero `native_decide`).

  Formalizes the strict C11 target subset (`uint64_t`, `__uint128_t`, explicit shifts/masks,
  128-bit limb packing via `((__uint128_t)hi << 64) | ((__uint128_t)lo)`, high-limb extraction
  via `(uint64_t)((__uint128_t)x >> 64)`, and compiler-barrier CT primitives):
    1. **Typed `MiniC` AST** (`MCType`, `MCUnOp`, `MCBinOp`, `MCTernOp`, `MCExpr`, `MCStmt`,
       `MCParam`, `MCFunc`) + deterministic C11 pretty-printer `renderMiniCFunc`.
    2. **Big-Step Operational & Leakage-Trace Semantics** (`evalMCExpr`, `evalMCStmts`,
       `evalMCStmtsLeak`, `evalMCFunc`, `evalMCFuncLeak`) with bit-exact proofs of C11
       128-bit shift/OR limb packing (`c11_pack128_eq`), high-64 extraction (`c11_hi64_eq`),
       and 128-bit mask replication (`c11_ctMask128_eq`).
    3. **Verified Compiler `compileToMiniC : CTProg → MCFunc`** structurally mirroring
       `CEmitter.lean` (including first-declaration vs reassignment tracking) with
       machine-checked soundness proofs:
       - `compileToMiniC_preserves_semantics`: For EVERY straight-line `CTProg`,
         `evalMCFunc (compileToMiniC prog) env = evalProg prog env` bit-for-bit!
       - `compileToMiniC_preserves_ct`: For EVERY straight-line `CTProg` with
         `checkCTProg prog = true`, `(evalMCFuncLeak (compileToMiniC prog) env).2 = []`!
       - `compileToMiniC_ct_noninterference`: General `MiniC` leakage non-interference
         for arbitrary `checkCTProg`-verified programs (even with public loops/branches).
       - `allVerifiedProgs_miniC_sound_and_ct`: Certifies ALL `12` exported kernels in
         `allVerifiedProgs` are straight-line, well-typed, CT-verified, semantically
         preserved in `MiniC`, and zero-leakage in `MiniC`!
       - `miniC_leaky_branch_emits_event`: Concrete non-vacuity witness showing that a
         secret-dependent branch compiled to `MiniC` emits distinct `.branch` events!

  Note: Intentionally does NOT import `CEmitter.lean` (which defines `_root_.main`) so
  `VerifiedQKD.lean` can import `MiniCSound` cleanly alongside `Engine.lean`.
-/
import VerifiedQKD.CodegenIR

namespace VerifiedQKD
namespace MiniCSound

open VerifiedQKD.VerifiedCodegen

/-! ### Part 1: C11 Machine-Level Bit-Exactness Lemmas (`__uint128_t` Shifts & Casts) -/

/-- Exact C11 compiler-barrier identity (`__asm__ volatile("" : "+r"(x))` preserves value). -/
def c11Barrier64 (x : UInt64) : UInt64 := x

/-- Exact C11 128-bit limb packing: `((((__uint128_t)hi) << 64) | ((__uint128_t)lo))`. -/
def c11Pack128 (lo hi : UInt64) : U128Limbs :=
  ((U128Limbs.zext64 hi).shl 64).lor (U128Limbs.zext64 lo)

/-- Exact C11 high-64 extraction: `(uint64_t)(((__uint128_t)x) >> 64)`. -/
def c11Hi64 (x : U128Limbs) : UInt64 :=
  (x.shr 64).lo

/-- Exact C11 compiler-barrier constant-time primitives matching `verified_generated_m127.h`. -/
def c11CtLt64 (a b : UInt64) : UInt64 :=
  c11Barrier64 ((a ^^^ ((a ^^^ b) ||| ((a - b) ^^^ b))) >>> (63 : UInt64))

def c11CtGe64 (a b : UInt64) : UInt64 :=
  (1 : UInt64) ^^^ c11CtLt64 a b

def c11CtEqZero64 (x : UInt64) : UInt64 :=
  c11Barrier64 (((x ||| ((0 : UInt64) - x)) >>> (63 : UInt64)) ^^^ (1 : UInt64))

def c11CtMask64 (bit : UInt64) : UInt64 :=
  c11Barrier64 ((0 : UInt64) - (bit &&& (1 : UInt64)))

def c11CtSelect64 (mask whenOne whenZero : UInt64) : UInt64 :=
  (whenOne &&& mask) ||| (whenZero &&& (~~~mask))

def c11CtMask128 (bit : UInt64) : U128Limbs :=
  let m64 := c11CtMask64 bit
  c11Pack128 m64 m64

def c11CtSelect128 (mask whenOne whenZero : U128Limbs) : U128Limbs :=
  (whenOne.land mask).lor (whenZero.land mask.lnot)

/--
  **BIT-EXACT C11 128-BIT PACKING LEMMA (`c11_pack128_eq`)**:
  Proves C11's `(((__uint128_t)hi << 64) | ((__uint128_t)lo))` equals `{ lo := lo, hi := hi }`
  for ALL `2^128` pairs `(lo, hi : UInt64)`!
-/
theorem c11_pack128_eq (lo hi : UInt64) :
    c11Pack128 lo hi = { lo := lo, hi := hi } := by
  unfold c11Pack128 U128Limbs.lor U128Limbs.zext64
  have hshl_nat : ((U128Limbs.zext64 hi).shl 64).toNat = hi.toNat * 2 ^ 64 := by
    rw [U128Limbs.toNat_shl, U128Limbs.toNat_zext64]
    have h64 : 64 % 128 = 64 := rfl
    rw [h64]
    have hhi : hi.toNat < 2 ^ 64 := hi.toNat_lt
    have hlt : hi.toNat * 2 ^ 64 < 2 ^ 128 := by
      have hpow : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by decide
      rw [hpow]
      exact Nat.mul_lt_mul_of_pos_right hhi (by decide)
    exact Nat.mod_eq_of_lt hlt
  have hshl_lo : ((U128Limbs.zext64 hi).shl 64).lo = 0 := by
    apply u64_eq_of_toNat_eq
    rw [U128Limbs.lo_toNat, hshl_nat, Nat.mul_mod_left]
    rfl
  have hshl_hi : ((U128Limbs.zext64 hi).shl 64).hi = hi := by
    apply u64_eq_of_toNat_eq
    rw [U128Limbs.hi_toNat, hshl_nat, Nat.mul_div_cancel _ (by decide)]
  change ({ lo := ((U128Limbs.zext64 hi).shl 64).lo ||| lo,
            hi := ((U128Limbs.zext64 hi).shl 64).hi ||| (0 : UInt64) } : U128Limbs) =
         { lo := lo, hi := hi }
  rw [hshl_lo, hshl_hi]
  simp

/--
  **BIT-EXACT C11 HIGH-64 EXTRACTION LEMMA (`c11_hi64_eq`)**:
  Proves C11's `(uint64_t)((__uint128_t)x >> 64)` equals `x.hi` for ALL `2^128` values `x`!
-/
theorem c11_hi64_eq (x : U128Limbs) : c11Hi64 x = x.hi := by
  unfold c11Hi64
  apply u64_eq_of_toNat_eq
  rw [U128Limbs.lo_toNat, U128Limbs.toNat_shr]
  have h64 : 64 % 128 = 64 := rfl
  rw [h64, ← U128Limbs.hi_toNat]
  exact Nat.mod_eq_of_lt x.hi.toNat_lt

/-- Bit-exactness of C11's `qkd_ct_mask_u128` (`((__uint128_t)m64 << 64) | m64`). -/
theorem c11_ctMask128_eq (bit : UInt64) : c11CtMask128 bit = ctMask128Op bit := by
  unfold c11CtMask128 c11CtMask64 c11Barrier64 ctMask128Op ctMask64Op
  exact c11_pack128_eq _ _

/-! ### Part 2: Typed `MiniC` Abstract Syntax Tree (`MCExpr`, `MCStmt`, `MCFunc`) -/

inductive MCType where
  | uint64_t
  | uint128_t
  deriving DecidableEq, Repr, BEq

inductive MCUnOp where
  | bitNot64
  | bitNot128
  | zext64to128
  | trunc128to64
  | hi64of128
  | shl64Imm  (k : Nat)
  | shr64Imm  (k : Nat)
  | shl128Imm (k : Nat)
  | shr128Imm (k : Nat)
  | ctEqZero64
  | ctMask64
  | ctMask128
  deriving DecidableEq, Repr, BEq

inductive MCBinOp where
  | add64
  | sub64
  | and64
  | or64
  | xor64
  | shl64Var
  | ctLt64
  | ctGe64
  | mul64x64
  | pack128
  | add128
  | sub128
  | and128
  | or128
  | xor128
  deriving DecidableEq, Repr, BEq

inductive MCTernOp where
  | ctSelect64
  | ctSelect128
  deriving DecidableEq, Repr, BEq

inductive MCExpr where
  | var    (name : String)
  | lit64  (v : UInt64)
  | lit128 (lo hi : UInt64)
  | unop   (op : MCUnOp) (a : MCExpr)
  | binop  (op : MCBinOp) (a b : MCExpr)
  | ternop (op : MCTernOp) (m a b : MCExpr)
  deriving Repr

inductive MCStmt where
  | declAssign (ty : MCType) (dst : String) (rhs : MCExpr)
  | reassign   (dst : String) (rhs : MCExpr)
  | arrLoad    (ty : Option MCType) (dst arr : String) (idx : MCExpr)
  | arrStore   (arr : String) (idx val : MCExpr)
  | ifElse     (cond : MCExpr) (thenBody elseBody : List MCStmt)
  | forLoop    (iterVar : String) (bound : MCExpr) (body : List MCStmt)
  deriving Repr

structure MCParam where
  name : String
  ty   : MCType
  deriving DecidableEq, Repr

structure MCFunc where
  name   : String
  params : List MCParam
  retTy  : MCType
  body   : List MCStmt
  retVar : String
  deriving Repr

/-! ### Part 3: Big-Step Operational & Leakage-Trace Semantics of `MiniC` -/

/-- Observable microarchitectural leakage events emitted by executing `MiniC` statements. -/
inductive MCLeakEvent where
  | branch    (taken : Bool)
  | memRead   (arr : String) (idx : Nat)
  | memWrite  (arr : String) (idx : Nat)
  | loopBound (iters : Nat)
  deriving DecidableEq, Repr, BEq

/-- Lift IR `LeakEvent` bijectively to `MCLeakEvent`. -/
def liftLeakEvent : LeakEvent → MCLeakEvent
  | .branch b     => .branch b
  | .memRead a i  => .memRead a i
  | .memWrite a i => .memWrite a i
  | .loopBound n  => .loopBound n

/-- Big-step C11 expression semantics for `MiniC` over exact `UInt64` and `__uint128_t` (`U128Limbs`). -/
def evalMCExpr (env : CTState) : MCExpr → CTVal
  | .var x            => env.vars x
  | .lit64 v          => .v64 v
  | .lit128 lo hi     => .v128 (c11Pack128 lo hi)
  | .unop op a =>
    let va := evalMCExpr env a
    match op with
    | .bitNot64     => .v64 (~~~va.as64)
    | .bitNot128    => .v128 va.as128.lnot
    | .zext64to128  => .v128 (U128Limbs.zext64 va.as64)
    | .trunc128to64 => .v64 va.as128.lo
    | .hi64of128    => .v64 (c11Hi64 va.as128)
    | .shl64Imm k   => .v64 (va.as64 <<< UInt64.ofNat (k % 64))
    | .shr64Imm k   => .v64 (va.as64 >>> UInt64.ofNat (k % 64))
    | .shl128Imm k  => .v128 (va.as128.shl k)
    | .shr128Imm k  => .v128 (va.as128.shr k)
    | .ctEqZero64   => .v64 (c11CtEqZero64 va.as64)
    | .ctMask64     => .v64 (c11CtMask64 va.as64)
    | .ctMask128    => .v128 (c11CtMask128 va.as64)
  | .binop op a b =>
    let va := evalMCExpr env a
    let vb := evalMCExpr env b
    match op with
    | .add64    => .v64 (va.as64 + vb.as64)
    | .sub64    => .v64 (va.as64 - vb.as64)
    | .and64    => .v64 (va.as64 &&& vb.as64)
    | .or64     => .v64 (va.as64 ||| vb.as64)
    | .xor64    => .v64 (va.as64 ^^^ vb.as64)
    | .shl64Var => .v64 (va.as64 <<< (vb.as64 &&& 63))
    | .ctLt64   => .v64 (c11CtLt64 va.as64 vb.as64)
    | .ctGe64   => .v64 (c11CtGe64 va.as64 vb.as64)
    | .mul64x64 => .v128 (U128Limbs.mul64x64 va.as64 vb.as64)
    | .pack128  => .v128 (c11Pack128 va.as64 vb.as64)
    | .add128   => .v128 (va.as128.add vb.as128)
    | .sub128   => .v128 (va.as128.sub vb.as128)
    | .and128   => .v128 (va.as128.land vb.as128)
    | .or128    => .v128 (va.as128.lor vb.as128)
    | .xor128   => .v128 (va.as128.lxor vb.as128)
  | .ternop op m a b =>
    let vm := evalMCExpr env m
    let va := evalMCExpr env a
    let vb := evalMCExpr env b
    match op with
    | .ctSelect64  => .v64 (c11CtSelect64 vm.as64 va.as64 vb.as64)
    | .ctSelect128 => .v128 (c11CtSelect128 vm.as128 va.as128 vb.as128)

mutual
  def evalMCStmtLeak (env : CTState) : MCStmt → CTState × List MCLeakEvent
    | .declAssign _ dst rhs =>
      (env.setVar dst (evalMCExpr env rhs), [])
    | .reassign dst rhs =>
      (env.setVar dst (evalMCExpr env rhs), [])
    | .arrLoad _ dst arr idx =>
      let i := (evalMCExpr env idx).as64.toNat
      (env.setVar dst (.v64 (env.mem arr i)), [.memRead arr i])
    | .arrStore arr idx val =>
      let i := (evalMCExpr env idx).as64.toNat
      let v := (evalMCExpr env val).as64
      (env.setMem arr i v, [.memWrite arr i])
    | .ifElse cond th el =>
      let taken := (evalMCExpr env cond).as64 != 0
      let (env', tr) := if taken then evalMCStmtsLeak env th else evalMCStmtsLeak env el
      (env', .branch taken :: tr)
    | .forLoop iv bound body =>
      let n := (evalMCExpr env bound).as64.toNat
      let (env', tr) := evalMCLoopLeak iv body 0 n env
      (env', .loopBound n :: tr)

  def evalMCStmtsLeak (env : CTState) : List MCStmt → CTState × List MCLeakEvent
    | [] => (env, [])
    | s :: ss =>
      let (env1, tr1) := evalMCStmtLeak env s
      let (env2, tr2) := evalMCStmtsLeak env1 ss
      (env2, tr1 ++ tr2)

  def evalMCLoopLeak (iv : String) (body : List MCStmt) (cur : Nat) :
      Nat → CTState → CTState × List MCLeakEvent
    | 0, env => (env, [])
    | rem + 1, env =>
      let env0 := env.setVar iv (.v64 (UInt64.ofNat cur))
      let (env1, tr1) := evalMCStmtsLeak env0 body
      let (env2, tr2) := evalMCLoopLeak iv body (cur + 1) rem env1
      (env2, tr1 ++ tr2)
end

/-- Pure big-step `MiniC` statement evaluator (state component of `evalMCStmtsLeak`). -/
def evalMCStmts (env : CTState) (ss : List MCStmt) : CTState :=
  (evalMCStmtsLeak env ss).1

/-- Big-step `MiniC` function evaluator returning `(returnValue, leakageTrace)`. -/
def evalMCFuncLeak (fn : MCFunc) (env : CTState) : CTVal × List MCLeakEvent :=
  let (env', tr) := evalMCStmtsLeak env fn.body
  (env'.vars fn.retVar, tr)

/-- Pure big-step `MiniC` function return-value evaluator. -/
def evalMCFunc (fn : MCFunc) (env : CTState) : CTVal :=
  (evalMCFuncLeak fn env).1

/-- Pure `CTProg` return-value evaluator (alias of `VerifiedCodegen.evalProgResult`). -/
def evalProg (prog : CTProg) (env : CTState) : CTVal :=
  evalProgResult prog env

/-! ### Part 4: Static Straight-Line & Type Safety Checkers + `compileToMiniC` + Pretty-Printer -/

/-- Check whether a single `CTStmt` is straight-line (pure register assignment, zero control flow/memory). -/
def isStraightLineStmt : CTStmt → Bool
  | .assign _ _ => true
  | _           => false

/-- Check whether a `CTProg` body is purely straight-line (assignments only). -/
def isStraightLine (prog : CTProg) : Bool :=
  prog.body.all isStraightLineStmt

/-- Compile `CTType` to `MCType`. -/
def compileType : CTType → MCType
  | .u64  => .uint64_t
  | .u128 => .uint128_t

/-- Infer C11 machine type of an IR expression (mirroring `CEmitter.inferExprType`). -/
def inferMCType (env : List (String × CTType)) : CTExpr → CTType
  | .var x =>
    match env.find? (fun p => p.1 == x) with
    | some (_, ty) => ty
    | none         => .u64
  | .const64 _         => .u64
  | .const128 _ _      => .u128
  | .add64 _ _         => .u64
  | .sub64 _ _         => .u64
  | .and64 _ _         => .u64
  | .or64 _ _          => .u64
  | .xor64 _ _         => .u64
  | .not64 _           => .u64
  | .shl64 _ _         => .u64
  | .shr64 _ _         => .u64
  | .shl64Var _ _      => .u64
  | .ctLt64 _ _        => .u64
  | .ctGe64 _ _        => .u64
  | .ctEqZero64 _      => .u64
  | .ctMask64 _        => .u64
  | .ctSelect64 _ _ _  => .u64
  | .mul64x64 _ _      => .u128
  | .zext128 _         => .u128
  | .pack128 _ _       => .u128
  | .lo64 _            => .u64
  | .hi64 _            => .u64
  | .add128 _ _        => .u128
  | .sub128 _ _        => .u128
  | .and128 _ _        => .u128
  | .or128 _ _         => .u128
  | .xor128 _ _        => .u128
  | .not128 _          => .u128
  | .shl128 _ _        => .u128
  | .shr128 _ _        => .u128
  | .ctMask128 _       => .u128
  | .ctSelect128 _ _ _ => .u128

/-- Strict static type checker for `CTExpr` (mirroring `CEmitter.checkExprType`). -/
def checkMCExprType (env : List (String × CTType)) : CTExpr → Option CTType
  | .var x => (env.find? (fun p => p.1 == x)).map Prod.snd
  | .const64 _ => some .u64
  | .const128 _ _ => some .u128
  | .add64 a b | .sub64 a b | .and64 a b | .or64 a b | .xor64 a b
  | .shl64Var a b | .ctLt64 a b | .ctGe64 a b =>
    match checkMCExprType env a, checkMCExprType env b with
    | some .u64, some .u64 => some .u64
    | _, _ => none
  | .not64 a | .shl64 a _ | .shr64 a _ | .ctEqZero64 a | .ctMask64 a =>
    match checkMCExprType env a with
    | some .u64 => some .u64
    | _ => none
  | .ctSelect64 m a b =>
    match checkMCExprType env m, checkMCExprType env a, checkMCExprType env b with
    | some .u64, some .u64, some .u64 => some .u64
    | _, _, _ => none
  | .mul64x64 a b | .pack128 a b =>
    match checkMCExprType env a, checkMCExprType env b with
    | some .u64, some .u64 => some .u128
    | _, _ => none
  | .zext128 a | .ctMask128 a =>
    match checkMCExprType env a with
    | some .u64 => some .u128
    | _ => none
  | .lo64 x | .hi64 x =>
    match checkMCExprType env x with
    | some .u128 => some .u64
    | _ => none
  | .add128 a b | .sub128 a b | .and128 a b | .or128 a b | .xor128 a b =>
    match checkMCExprType env a, checkMCExprType env b with
    | some .u128, some .u128 => some .u128
    | _, _ => none
  | .not128 a | .shl128 a _ | .shr128 a _ =>
    match checkMCExprType env a with
    | some .u128 => some .u128
    | _ => none
  | .ctSelect128 m a b =>
    match checkMCExprType env m, checkMCExprType env a, checkMCExprType env b with
    | some .u128, some .u128, some .u128 => some .u128
    | _, _, _ => none

mutual
  def checkMCStmtTyped (env : List (String × CTType)) : CTStmt → Option (List (String × CTType))
    | .assign dst rhs => do
      let ty ← checkMCExprType env rhs
      match env.find? (fun p => p.1 == dst) with
      | some (_, prevTy) => if prevTy == ty then some env else none
      | none             => some ((dst, ty) :: env)
    | .load _ _ _ => none
    | .store _ _ _ => none
    | .ifBranch cond th el => do
      let cty ← checkMCExprType env cond
      if cty != .u64 then none
      let _ ← checkMCStmtsTyped env th
      let _ ← checkMCStmtsTyped env el
      some env
    | .forRange iv bound body => do
      let bty ← checkMCExprType env bound
      if bty != .u64 then none
      if env.any (fun p => p.1 == iv) then none
      let _ ← checkMCStmtsTyped ((iv, .u64) :: env) body
      some env

  def checkMCStmtsTyped (env : List (String × CTType)) : List CTStmt → Option (List (String × CTType))
    | [] => some env
    | s :: ss => do
      let env1 ← checkMCStmtTyped env s
      checkMCStmtsTyped env1 ss
end

/-- Strict static type & scope safety check for `CTProg` (matches `CEmitter.checkTypedProg`). -/
def checkMCTypedProg (prog : CTProg) : Bool :=
  let initEnv := prog.params.map fun p => (p.name, p.ty)
  match checkMCStmtsTyped initEnv prog.body with
  | none => false
  | some finalEnv =>
    match finalEnv.find? (fun p => p.1 == prog.retVar) with
    | some (_, ty) => ty == prog.retTy
    | none         => false

/-- Compile `CTExpr` directly into typed `MCExpr` (1-to-1 structural mirror of `CEmitter.emitExpr`). -/
def compileExpr : CTExpr → MCExpr
  | .var x             => .var x
  | .const64 v         => .lit64 v
  | .const128 lo hi    => .lit128 lo hi
  | .add64 a b         => .binop .add64 (compileExpr a) (compileExpr b)
  | .sub64 a b         => .binop .sub64 (compileExpr a) (compileExpr b)
  | .and64 a b         => .binop .and64 (compileExpr a) (compileExpr b)
  | .or64 a b          => .binop .or64 (compileExpr a) (compileExpr b)
  | .xor64 a b         => .binop .xor64 (compileExpr a) (compileExpr b)
  | .not64 a           => .unop .bitNot64 (compileExpr a)
  | .shl64 a k         => .unop (.shl64Imm k) (compileExpr a)
  | .shr64 a k         => .unop (.shr64Imm k) (compileExpr a)
  | .shl64Var a s      => .binop .shl64Var (compileExpr a) (compileExpr s)
  | .ctLt64 a b        => .binop .ctLt64 (compileExpr a) (compileExpr b)
  | .ctGe64 a b        => .binop .ctGe64 (compileExpr a) (compileExpr b)
  | .ctEqZero64 a      => .unop .ctEqZero64 (compileExpr a)
  | .ctMask64 b        => .unop .ctMask64 (compileExpr b)
  | .ctSelect64 m a b  => .ternop .ctSelect64 (compileExpr m) (compileExpr a) (compileExpr b)
  | .mul64x64 a b      => .binop .mul64x64 (compileExpr a) (compileExpr b)
  | .zext128 a         => .unop .zext64to128 (compileExpr a)
  | .pack128 lo hi     => .binop .pack128 (compileExpr lo) (compileExpr hi)
  | .lo64 x            => .unop .trunc128to64 (compileExpr x)
  | .hi64 x            => .unop .hi64of128 (compileExpr x)
  | .add128 a b        => .binop .add128 (compileExpr a) (compileExpr b)
  | .sub128 a b        => .binop .sub128 (compileExpr a) (compileExpr b)
  | .and128 a b        => .binop .and128 (compileExpr a) (compileExpr b)
  | .or128 a b         => .binop .or128 (compileExpr a) (compileExpr b)
  | .xor128 a b        => .binop .xor128 (compileExpr a) (compileExpr b)
  | .not128 a          => .unop .bitNot128 (compileExpr a)
  | .shl128 a k        => .unop (.shl128Imm k) (compileExpr a)
  | .shr128 a k        => .unop (.shr128Imm k) (compileExpr a)
  | .ctMask128 b       => .unop .ctMask128 (compileExpr b)
  | .ctSelect128 m a b => .ternop .ctSelect128 (compileExpr m) (compileExpr a) (compileExpr b)

mutual
  /-- Compile a single `CTStmt` into `MCStmt`, tracking declared variable types identically to `CEmitter.emitStmt`. -/
  def compileStmt (tyEnv : List (String × CTType)) :
      CTStmt → List (String × CTType) × MCStmt
    | .assign dst rhs =>
      let ty := inferMCType tyEnv rhs
      let rhsMC := compileExpr rhs
      if tyEnv.any (fun p => p.1 == dst) then
        (tyEnv, .reassign dst rhsMC)
      else
        ((dst, ty) :: tyEnv, .declAssign (compileType ty) dst rhsMC)
    | .load dst arr idx =>
      if tyEnv.any (fun p => p.1 == dst) then
        (tyEnv, .arrLoad none dst arr (compileExpr idx))
      else
        ((dst, .u64) :: tyEnv, .arrLoad (some .uint64_t) dst arr (compileExpr idx))
    | .store arr idx val =>
      (tyEnv, .arrStore arr (compileExpr idx) (compileExpr val))
    | .ifBranch cond th el =>
      let (_, thMC) := compileStmts tyEnv th
      let (_, elMC) := compileStmts tyEnv el
      (tyEnv, .ifElse (compileExpr cond) thMC elMC)
    | .forRange iv bound body =>
      let (_, bodyMC) := compileStmts ((iv, .u64) :: tyEnv) body
      (tyEnv, .forLoop iv (compileExpr bound) bodyMC)

  def compileStmts (tyEnv : List (String × CTType)) :
      List CTStmt → List (String × CTType) × List MCStmt
    | [] => (tyEnv, [])
    | s :: ss =>
      let (tyEnv1, s1) := compileStmt tyEnv s
      let (tyEnv2, ss1) := compileStmts tyEnv1 ss
      (tyEnv2, s1 :: ss1)
end

/-- Compile a `CTProg` into a typed `MCFunc` AST (structurally mirroring `CEmitter.emitProg`). -/
def compileToMiniC (prog : CTProg) : MCFunc :=
  let initTyEnv := prog.params.map fun p => (p.name, p.ty)
  let (_, bodyMC) := compileStmts initTyEnv prog.body
  { name   := prog.fnName
    params := prog.params.map fun p => { name := p.name, ty := compileType p.ty }
    retTy  := compileType prog.retTy
    body   := bodyMC
    retVar := prog.retVar }

/-! ### Part 4b: Deterministic C11 Pretty-Printer `renderMiniCFunc : MCFunc → String` -/

private def natToHexMC : Nat → Nat → String → String
  | 0, _, acc => acc
  | _ + 1, 0, acc => if acc.isEmpty then "0" else acc
  | fuel + 1, n, acc =>
    let d := n % 16
    let ch : Char :=
      if d < 10 then Char.ofNat (48 + d)
      else Char.ofNat (65 + (d - 10))
    natToHexMC fuel (n / 16) (String.singleton ch ++ acc)

private def hexU64MC (v : UInt64) : String :=
  if v.toNat == 0 then "0ULL"
  else s!"0x{natToHexMC 16 v.toNat ""}ULL"

def renderMCType : MCType → String
  | .uint64_t  => "uint64_t"
  | .uint128_t => "__uint128_t"

def renderMCExpr : MCExpr → String
  | .var x => x
  | .lit64 v => hexU64MC v
  | .lit128 lo hi =>
    if hi.toNat == 0 then
      s!"((__uint128_t){hexU64MC lo})"
    else
      s!"((((__uint128_t){hexU64MC hi}) << 64) | ((__uint128_t){hexU64MC lo}))"
  | .unop op a =>
    let sa := renderMCExpr a
    match op with
    | .bitNot64     => s!"((uint64_t)(~({sa})))"
    | .bitNot128    => s!"((__uint128_t)(~({sa})))"
    | .zext64to128  => s!"((__uint128_t)({sa}))"
    | .trunc128to64 => s!"((uint64_t)({sa}))"
    | .hi64of128    => s!"((uint64_t)(((__uint128_t)({sa})) >> 64))"
    | .shl64Imm k   => s!"(((uint64_t)({sa})) << {k % 64}U)"
    | .shr64Imm k   => s!"(((uint64_t)({sa})) >> {k % 64}U)"
    | .shl128Imm k  => s!"(((__uint128_t)({sa})) << {k % 128}U)"
    | .shr128Imm k  => s!"(((__uint128_t)({sa})) >> {k % 128}U)"
    | .ctEqZero64   => s!"qkd_ct_eq_zero_u64({sa})"
    | .ctMask64     => s!"qkd_ct_mask_u64({sa})"
    | .ctMask128    => s!"qkd_ct_mask_u128({sa})"
  | .binop op a b =>
    let sa := renderMCExpr a
    let sb := renderMCExpr b
    match op with
    | .add64    => s!"((uint64_t)({sa} + {sb}))"
    | .sub64    => s!"((uint64_t)({sa} - {sb}))"
    | .and64    => s!"((uint64_t)({sa} & {sb}))"
    | .or64     => s!"((uint64_t)({sa} | {sb}))"
    | .xor64    => s!"((uint64_t)({sa} ^ {sb}))"
    | .shl64Var => s!"(((uint64_t)({sa})) << (((uint64_t)({sb})) & 63ULL))"
    | .ctLt64   => s!"qkd_ct_lt_u64({sa}, {sb})"
    | .ctGe64   => s!"qkd_ct_ge_u64({sa}, {sb})"
    | .mul64x64 => s!"(((__uint128_t)({sa})) * ((__uint128_t)({sb})))"
    | .pack128  => s!"((((__uint128_t)({sb})) << 64) | ((__uint128_t)({sa})))"
    | .add128   => s!"((__uint128_t)({sa} + {sb}))"
    | .sub128   => s!"((__uint128_t)({sa} - {sb}))"
    | .and128   => s!"((__uint128_t)({sa} & {sb}))"
    | .or128    => s!"((__uint128_t)({sa} | {sb}))"
    | .xor128   => s!"((__uint128_t)({sa} ^ {sb}))"
  | .ternop op m a b =>
    let sm := renderMCExpr m
    let sa := renderMCExpr a
    let sb := renderMCExpr b
    match op with
    | .ctSelect64  => s!"qkd_ct_select_u64({sm}, {sa}, {sb})"
    | .ctSelect128 => s!"qkd_ct_select_u128({sm}, {sa}, {sb})"

private def indentMC (depth : Nat) : String :=
  String.ofList (List.replicate (depth * 4) ' ')

mutual
  def renderMCStmt (depth : Nat) : MCStmt → String
    | .declAssign ty dst rhs =>
      s!"{indentMC depth}{renderMCType ty} {dst} = {renderMCExpr rhs};\n"
    | .reassign dst rhs =>
      s!"{indentMC depth}{dst} = {renderMCExpr rhs};\n"
    | .arrLoad tyOpt dst arr idx =>
      match tyOpt with
      | some ty => s!"{indentMC depth}{renderMCType ty} {dst} = {arr}[{renderMCExpr idx}];\n"
      | none    => s!"{indentMC depth}{dst} = {arr}[{renderMCExpr idx}];\n"
    | .arrStore arr idx val =>
      s!"{indentMC depth}{arr}[{renderMCExpr idx}] = {renderMCExpr val};\n"
    | .ifElse cond th el =>
      let ind := indentMC depth
      s!"{ind}if ({renderMCExpr cond}) \{\n{renderMCStmts (depth + 1) th}{ind}} else \{\n{renderMCStmts (depth + 1) el}{ind}}\n"
    | .forLoop iv bound body =>
      let ind := indentMC depth
      s!"{ind}const uint64_t __qkd_bound_{iv} = {renderMCExpr bound};\n" ++
      s!"{ind}for (uint64_t {iv} = 0ULL; {iv} < __qkd_bound_{iv}; ++{iv}) \{\n{renderMCStmts (depth + 1) body}{ind}}\n"

  def renderMCStmts (depth : Nat) : List MCStmt → String
    | []      => ""
    | s :: ss => renderMCStmt depth s ++ renderMCStmts depth ss
end

/-- Deterministically render a `MCFunc` as a `static inline` C11 function matching `CEmitter.emitProg`. -/
def renderMiniCFunc (fn : MCFunc) : String :=
  let paramSig :=
    String.intercalate ", " (fn.params.map fun p => s!"{renderMCType p.ty} {p.name}")
  s!"static inline {renderMCType fn.retTy} {fn.name}({paramSig}) \{\n" ++
  renderMCStmts 1 fn.body ++
  s!"    return {fn.retVar};\n" ++
  s!"}\n"

/-! ### Part 5: Mechanized Compiler Soundness & Leakage-Preservation Proofs -/

/--
  **EXPRESSION COMPILER SOUNDNESS (`compileExpr_preserves_semantics`)**:
  For EVERY state `env` and EVERY `CTExpr` `e`, evaluating `compileExpr e` in `MiniC`
  produces the **EXACT** bit-for-bit `CTVal` of `evalExpr env e` (including C11 128-bit
  `<< 64 | lo` packing, `>> 64` high-limb extraction, and compiler-barrier CT primitives)!
-/
theorem compileExpr_preserves_semantics (env : CTState) (e : CTExpr) :
    evalMCExpr env (compileExpr e) = evalExpr env e := by
  induction e with
  | var _ => rfl
  | const64 _ => rfl
  | const128 lo hi =>
    simp only [compileExpr, evalMCExpr, evalExpr, c11_pack128_eq]
  | add64 a b iha ihb => simp only [compileExpr, evalMCExpr, evalExpr, iha, ihb]
  | sub64 a b iha ihb => simp only [compileExpr, evalMCExpr, evalExpr, iha, ihb]
  | and64 a b iha ihb => simp only [compileExpr, evalMCExpr, evalExpr, iha, ihb]
  | or64 a b iha ihb => simp only [compileExpr, evalMCExpr, evalExpr, iha, ihb]
  | xor64 a b iha ihb => simp only [compileExpr, evalMCExpr, evalExpr, iha, ihb]
  | not64 a iha => simp only [compileExpr, evalMCExpr, evalExpr, iha]
  | shl64 a k iha => simp only [compileExpr, evalMCExpr, evalExpr, iha]
  | shr64 a k iha => simp only [compileExpr, evalMCExpr, evalExpr, iha]
  | shl64Var a s iha ihs => simp only [compileExpr, evalMCExpr, evalExpr, iha, ihs]
  | ctLt64 a b iha ihb =>
    simp only [compileExpr, evalMCExpr, evalExpr, iha, ihb, c11CtLt64, c11Barrier64, ctLt64Op]
  | ctGe64 a b iha ihb =>
    simp only [compileExpr, evalMCExpr, evalExpr, iha, ihb, c11CtGe64, c11CtLt64, c11Barrier64,
               ctGe64Op, ctLt64Op]
  | ctEqZero64 a iha =>
    simp only [compileExpr, evalMCExpr, evalExpr, iha, c11CtEqZero64, c11Barrier64, ctEqZero64Op]
  | ctMask64 b ihb =>
    simp only [compileExpr, evalMCExpr, evalExpr, ihb, c11CtMask64, c11Barrier64, ctMask64Op]
  | ctSelect64 m a b ihm iha ihb =>
    simp only [compileExpr, evalMCExpr, evalExpr, ihm, iha, ihb, c11CtSelect64, ctSelect64Op]
  | mul64x64 a b iha ihb => simp only [compileExpr, evalMCExpr, evalExpr, iha, ihb]
  | zext128 a iha => simp only [compileExpr, evalMCExpr, evalExpr, iha]
  | pack128 lo hi ihlo ihhi =>
    simp only [compileExpr, evalMCExpr, evalExpr, ihlo, ihhi, c11_pack128_eq]
  | lo64 x ihx => simp only [compileExpr, evalMCExpr, evalExpr, ihx]
  | hi64 x ihx => simp only [compileExpr, evalMCExpr, evalExpr, ihx, c11_hi64_eq]
  | add128 a b iha ihb => simp only [compileExpr, evalMCExpr, evalExpr, iha, ihb]
  | sub128 a b iha ihb => simp only [compileExpr, evalMCExpr, evalExpr, iha, ihb]
  | and128 a b iha ihb => simp only [compileExpr, evalMCExpr, evalExpr, iha, ihb]
  | or128 a b iha ihb => simp only [compileExpr, evalMCExpr, evalExpr, iha, ihb]
  | xor128 a b iha ihb => simp only [compileExpr, evalMCExpr, evalExpr, iha, ihb]
  | not128 a iha => simp only [compileExpr, evalMCExpr, evalExpr, iha]
  | shl128 a k iha => simp only [compileExpr, evalMCExpr, evalExpr, iha]
  | shr128 a k iha => simp only [compileExpr, evalMCExpr, evalExpr, iha]
  | ctMask128 b ihb =>
    simp only [compileExpr, evalMCExpr, evalExpr, ihb, c11_ctMask128_eq]
  | ctSelect128 m a b ihm iha ihb =>
    simp only [compileExpr, evalMCExpr, evalExpr, ihm, iha, ihb, c11CtSelect128, ctSelect128Op]

mutual
  /-- Full statement-level simulation: `compileStmt` preserves BOTH final state AND leakage trace! -/
  theorem compileStmt_preserves_leak (tyEnv : List (String × CTType)) (s : CTStmt) (env : CTState) :
      evalMCStmtLeak env (compileStmt tyEnv s).2 =
        ((evalStmtLeak env s).1, (evalStmtLeak env s).2.map liftLeakEvent) := by
    cases s with
    | assign dst rhs =>
      unfold compileStmt
      dsimp only
      split
      · simp only [evalMCStmtLeak, evalStmtLeak, compileExpr_preserves_semantics, List.map_nil]
      · simp only [evalMCStmtLeak, evalStmtLeak, compileExpr_preserves_semantics, List.map_nil]
    | load dst arr idx =>
      unfold compileStmt
      split
      · simp only [evalMCStmtLeak, evalStmtLeak, compileExpr_preserves_semantics, List.map_cons,
                   List.map_nil, liftLeakEvent]
      · simp only [evalMCStmtLeak, evalStmtLeak, compileExpr_preserves_semantics, List.map_cons,
                   List.map_nil, liftLeakEvent]
    | store arr idx val =>
      simp only [compileStmt, evalMCStmtLeak, evalStmtLeak, compileExpr_preserves_semantics,
                 List.map_cons, List.map_nil, liftLeakEvent]
    | ifBranch cond th el =>
      simp only [compileStmt, evalMCStmtLeak, evalStmtLeak, compileExpr_preserves_semantics]
      by_cases htaken : ((evalExpr env cond).as64 != 0) = true
      · simp only [htaken, ↓reduceIte]
        have hth := compileStmts_preserves_leak tyEnv th env
        rw [hth]
        rfl
      · simp only [htaken, Bool.false_eq_true, ↓reduceIte]
        have hel := compileStmts_preserves_leak tyEnv el env
        rw [hel]
        rfl
    | forRange iv bound body =>
      simp only [compileStmt, evalMCStmtLeak, evalStmtLeak, compileExpr_preserves_semantics]
      have hloop := compileLoop_preserves_leak ((iv, .u64) :: tyEnv) iv body 0
        ((evalExpr env bound).as64.toNat) env
      rw [hloop]
      rfl

  theorem compileStmts_preserves_leak (tyEnv : List (String × CTType)) (ss : List CTStmt) (env : CTState) :
      evalMCStmtsLeak env (compileStmts tyEnv ss).2 =
        ((evalStmtsLeak env ss).1, (evalStmtsLeak env ss).2.map liftLeakEvent) := by
    cases ss with
    | nil =>
      simp only [compileStmts, evalMCStmtsLeak, evalStmtsLeak, List.map_nil]
    | cons s rest =>
      simp only [compileStmts, evalMCStmtsLeak, evalStmtsLeak]
      have hs := compileStmt_preserves_leak tyEnv s env
      rw [hs]
      have hrest := compileStmts_preserves_leak (compileStmt tyEnv s).1 rest (evalStmtLeak env s).1
      rw [hrest]
      simp only [List.map_append]

  theorem compileLoop_preserves_leak (tyEnv : List (String × CTType)) (iv : String)
      (body : List CTStmt) (cur : Nat) :
      ∀ (rem : Nat) (env : CTState),
        evalMCLoopLeak iv (compileStmts tyEnv body).2 cur rem env =
          ((evalLoopLeak iv body cur rem env).1,
           (evalLoopLeak iv body cur rem env).2.map liftLeakEvent)
    | 0, env => by
      simp only [evalMCLoopLeak, evalLoopLeak, List.map_nil]
    | rem + 1, env => by
      simp only [evalMCLoopLeak, evalLoopLeak]
      let env0 := env.setVar iv (.v64 (UInt64.ofNat cur))
      have hb := compileStmts_preserves_leak tyEnv body env0
      rw [hb]
      have hrec := compileLoop_preserves_leak tyEnv iv body (cur + 1) rem (evalStmtsLeak env0 body).1
      rw [hrec]
      simp only [List.map_append]
      rfl
end

/-- Full function-level simulation: `compileToMiniC` preserves BOTH value AND lifted leakage trace! -/
theorem compileToMiniC_preserves_leak (prog : CTProg) (env : CTState) :
    evalMCFuncLeak (compileToMiniC prog) env =
      ((evalProgLeak prog env).1, (evalProgLeak prog env).2.map liftLeakEvent) := by
  unfold evalMCFuncLeak compileToMiniC evalProgLeak
  dsimp only
  rw [compileStmts_preserves_leak]

private theorem straightLine_stmts_zero_leak :
    ∀ (ss : List CTStmt) (env : CTState),
      ss.all isStraightLineStmt = true → (evalStmtsLeak env ss).2 = []
  | [], _, _ => by simp [evalStmtsLeak]
  | s :: ss, env, hsl => by
    simp only [List.all_cons, Bool.and_eq_true] at hsl
    cases s with
    | assign dst rhs =>
      simp only [evalStmtsLeak, evalStmtLeak, List.nil_append]
      exact straightLine_stmts_zero_leak ss (env.setVar dst (evalExpr env rhs)) hsl.2
    | load _ _ _ => simp [isStraightLineStmt] at hsl
    | store _ _ _ => simp [isStraightLineStmt] at hsl
    | ifBranch _ _ _ => simp [isStraightLineStmt] at hsl
    | forRange _ _ _ => simp [isStraightLineStmt] at hsl

/--
  **FLAGSHIP THEOREM 2A — `MiniC` COMPILER SEMANTIC SOUNDNESS (`compileToMiniC_preserves_semantics`)**:
  For EVERY straight-line `CTProg` (`isStraightLine prog = true`) and EVERY machine state `env`:
      `evalMCFunc (compileToMiniC prog) env = evalProg prog env` bit-for-bit!
-/
theorem compileToMiniC_preserves_semantics (prog : CTProg)
    (_hsl : isStraightLine prog = true) (env : CTState) :
    evalMCFunc (compileToMiniC prog) env = evalProg prog env := by
  unfold evalMCFunc evalProg evalProgResult
  rw [compileToMiniC_preserves_leak]

/--
  **FLAGSHIP THEOREM 2B — `MiniC` ZERO-LEAKAGE CONSTANT-TIME PRESERVATION (`compileToMiniC_preserves_ct`)**:
  For EVERY straight-line `CTProg` (`isStraightLine prog = true`) passing `checkCTProg prog = true`
  and EVERY machine state `env`:
      `(evalMCFuncLeak (compileToMiniC prog) env).2 = []`
  — ZERO branch, loop-bound, or memory-index leakage events in `MiniC` semantics!
-/
theorem compileToMiniC_preserves_ct (prog : CTProg)
    (hsl : isStraightLine prog = true)
    (_hct : checkCTProg prog = true)
    (env : CTState) :
    (evalMCFuncLeak (compileToMiniC prog) env).2 = [] := by
  rw [compileToMiniC_preserves_leak]
  unfold evalProgLeak
  dsimp only
  rw [straightLine_stmts_zero_leak prog.body env hsl]
  rfl

/--
  **GENERAL `MiniC` CONSTANT-TIME NON-INTERFERENCE (`compileToMiniC_ct_noninterference`)**:
  Even for non-straight-line `CTProg`s (e.g., containing public-bounded loops or branches),
  any `CTProg` passing `checkCTProg prog = true` compiles to a `MiniC` function whose
  leakage trace is strictly identical across any two secret-varying states agreeing on public
  parameters!
-/
theorem compileToMiniC_ct_noninterference (prog : CTProg)
    (hct : checkCTProg prog = true)
    (env₁ env₂ : CTState)
    (hpub : pubEq (initTaintEnv prog.params) env₁ env₂) :
    (evalMCFuncLeak (compileToMiniC prog) env₁).2 =
      (evalMCFuncLeak (compileToMiniC prog) env₂).2 := by
  rw [compileToMiniC_preserves_leak, compileToMiniC_preserves_leak]
  dsimp only
  rw [ct_noninterference prog hct env₁ env₂ hpub]

/-! ### Part 6: Full Certification of All 12 Exported Kernels in `allVerifiedProgs` + Non-Vacuity -/

private theorem allVerifiedProgs_all_straightLine :
    allVerifiedProgs.all isStraightLine = true := by
  decide

private theorem allVerifiedProgs_all_typed :
    allVerifiedProgs.all checkMCTypedProg = true := by
  decide

/--
  **FLAGSHIP THEOREM 2C — ALL 12 EXPORTED KERNELS CERTIFIED IN `MiniC`
  (`allVerifiedProgs_miniC_sound_and_ct`)**:
  Certifies simultaneously that `allVerifiedProgs` has exact length `12` and EVERY exported
  kernel `prog ∈ allVerifiedProgs`:
    1. is purely straight-line (`isStraightLine prog = true`),
    2. passes strict static C11 type & scope checking (`checkMCTypedProg prog = true`),
    3. passes static constant-time taint checking (`checkCTProg prog = true`),
    4. is bit-for-bit semantically preserved by `compileToMiniC` (`evalMCFunc = evalProg`), AND
    5. emits ZERO microarchitectural leakage events (`(evalMCFuncLeak ...).2 = []`) in `MiniC`!
-/
theorem allVerifiedProgs_miniC_sound_and_ct :
    allVerifiedProgs.length = 12 ∧
    ∀ prog ∈ allVerifiedProgs,
      isStraightLine prog = true ∧
      checkMCTypedProg prog = true ∧
      checkCTProg prog = true ∧
      (∀ env, evalMCFunc (compileToMiniC prog) env = evalProg prog env) ∧
      (∀ env, (evalMCFuncLeak (compileToMiniC prog) env).2 = []) := by
  refine ⟨rfl, ?_⟩
  intro prog hmem
  have hsl : isStraightLine prog = true :=
    List.all_eq_true.mp allVerifiedProgs_all_straightLine prog hmem
  have hty : checkMCTypedProg prog = true :=
    List.all_eq_true.mp allVerifiedProgs_all_typed prog hmem
  have hct : checkCTProg prog = true :=
    List.all_eq_true.mp allVerifiedProgs_all_ct prog hmem
  refine ⟨hsl, hty, hct,
    fun env => compileToMiniC_preserves_semantics prog hsl env,
    fun env => compileToMiniC_preserves_ct prog hsl hct env⟩

/--
  **NON-VACUITY NEGATIVE WITNESS (`miniC_leaky_branch_emits_event`)**:
  Proves `evalMCFuncLeak` genuinely tracks control-flow leakage: compiling `leakyBranchProg`
  (which branches on secret `is_real`) produces distinct non-empty leakage traces
  `[.branch true]` vs `[.branch false]` on secret inputs `1` vs `0`!
-/
theorem miniC_leaky_branch_emits_event :
    let fn := compileToMiniC leakyBranchProg
    let st1 := CTState.empty.setVar "is_real" (.v64 1)
    let st0 := CTState.empty.setVar "is_real" (.v64 0)
    (evalMCFuncLeak fn st1).2 = [.branch true] ∧
    (evalMCFuncLeak fn st0).2 = [.branch false] ∧
    (evalMCFuncLeak fn st1).2 ≠ (evalMCFuncLeak fn st0).2 := by
  dsimp only
  have h1 : (evalMCFuncLeak (compileToMiniC leakyBranchProg)
      (CTState.empty.setVar "is_real" (.v64 1))).2 = [.branch true] := by
    rw [compileToMiniC_preserves_leak]
    simp [leakyBranchProg, evalProgLeak, evalStmtsLeak, evalStmtLeak, evalExpr,
          CTState.setVar, CTVal.as64, liftLeakEvent]
  have h0 : (evalMCFuncLeak (compileToMiniC leakyBranchProg)
      (CTState.empty.setVar "is_real" (.v64 0))).2 = [.branch false] := by
    rw [compileToMiniC_preserves_leak]
    simp [leakyBranchProg, evalProgLeak, evalStmtsLeak, evalStmtLeak, evalExpr,
          CTState.setVar, CTVal.as64, liftLeakEvent]
  rw [h1, h0]
  exact ⟨rfl, rfl, by decide⟩

end MiniCSound
end VerifiedQKD
