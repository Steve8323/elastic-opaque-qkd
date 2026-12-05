/-
  VerifiedQKD.CEmitter (`lake exe qkd_codegen`)
  DETERMINISTIC C11 CONSTANT-TIME CODE GENERATOR FROM PROVED `CTProg` ASTs.

  Emits `c_engine/verified_generated_m127.h` directly from the formally verified IR
  programs in `VerifiedQKD.VerifiedCodegen.allVerifiedProgs`.
  Every emitted function:
    1. Passes `checkCTProg prog = true` (checked at both Lean proof time and emission time),
       inheriting `VerifiedQKD.VerifiedCodegen.ct_noninterference`.
    2. Uses exact C11 `uint64_t` and `__uint128_t` matching `UInt64` and `U128Limbs` bit-for-bit.
    3. Protects constant-time masks with `__asm__ volatile("" : "+r"(x))` compiler barriers
       so LLVM/GCC cannot synthesize secret-dependent branches at `-O3`.
    4. Carries explicit proof provenance comments citing the exact Lean 4 refinement theorem.
-/
import VerifiedQKD.CodegenIR

namespace VerifiedQKD
namespace CEmitter

open VerifiedQKD.VerifiedCodegen

/-- Format a `Nat` as uppercase hexadecimal without leading `0x`. -/
private def natToHexAux : Nat → Nat → String → String
  | 0, _, acc => acc
  | _ + 1, 0, acc => if acc.isEmpty then "0" else acc
  | fuel + 1, n, acc =>
    let d := n % 16
    let ch : Char :=
      if d < 10 then Char.ofNat (48 + d)
      else Char.ofNat (65 + (d - 10))
    natToHexAux fuel (n / 16) (String.singleton ch ++ acc)

def hexU64 (v : UInt64) : String :=
  if v.toNat == 0 then "0ULL"
  else s!"0x{natToHexAux 16 v.toNat ""}ULL"

def cTypeName : CTType → String
  | .u64  => "uint64_t"
  | .u128 => "__uint128_t"

def secLabelStr : SecLabel → String
  | .pub    => "public"
  | .secret => "secret"

/-- Infer C11 machine type of an IR expression given variable type bindings. -/
def inferExprType (env : List (String × CTType)) : CTExpr → CTType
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

/-- Strict static type checker for `CTExpr` (rejects implicit `u64`/`u128` coercions & undeclared vars). -/
def checkExprType (env : List (String × CTType)) : CTExpr → Option CTType
  | .var x => (env.find? (fun p => p.1 == x)).map Prod.snd
  | .const64 _ => some .u64
  | .const128 _ _ => some .u128
  | .add64 a b | .sub64 a b | .and64 a b | .or64 a b | .xor64 a b
  | .shl64Var a b | .ctLt64 a b | .ctGe64 a b =>
    match checkExprType env a, checkExprType env b with
    | some .u64, some .u64 => some .u64
    | _, _ => none
  | .not64 a | .shl64 a _ | .shr64 a _ | .ctEqZero64 a | .ctMask64 a =>
    match checkExprType env a with
    | some .u64 => some .u64
    | _ => none
  | .ctSelect64 m a b =>
    match checkExprType env m, checkExprType env a, checkExprType env b with
    | some .u64, some .u64, some .u64 => some .u64
    | _, _, _ => none
  | .mul64x64 a b | .pack128 a b =>
    match checkExprType env a, checkExprType env b with
    | some .u64, some .u64 => some .u128
    | _, _ => none
  | .zext128 a | .ctMask128 a =>
    match checkExprType env a with
    | some .u64 => some .u128
    | _ => none
  | .lo64 x | .hi64 x =>
    match checkExprType env x with
    | some .u128 => some .u64
    | _ => none
  | .add128 a b | .sub128 a b | .and128 a b | .or128 a b | .xor128 a b =>
    match checkExprType env a, checkExprType env b with
    | some .u128, some .u128 => some .u128
    | _, _ => none
  | .not128 a | .shl128 a _ | .shr128 a _ =>
    match checkExprType env a with
    | some .u128 => some .u128
    | _ => none
  | .ctSelect128 m a b =>
    match checkExprType env m, checkExprType env a, checkExprType env b with
    | some .u128, some .u128, some .u128 => some .u128
    | _, _, _ => none

mutual
  /-- Static well-typedness and scope checker for `CTStmt` (rejects mixed-width reassigns,
      undeclared array ops, and loop-variable shadowing). -/
  def checkStmtTyped (env : List (String × CTType)) : CTStmt → Option (List (String × CTType))
    | .assign dst rhs => do
      let ty ← checkExprType env rhs
      match env.find? (fun p => p.1 == dst) with
      | some (_, prevTy) => if prevTy == ty then some env else none
      | none             => some ((dst, ty) :: env)
    | .load _ _ _ => none
    | .store _ _ _ => none
    | .ifBranch cond th el => do
      let cty ← checkExprType env cond
      if cty != .u64 then none
      let _ ← checkStmtsTyped env th
      let _ ← checkStmtsTyped env el
      some env
    | .forRange iv bound body => do
      let bty ← checkExprType env bound
      if bty != .u64 then none
      if env.any (fun p => p.1 == iv) then none
      let _ ← checkStmtsTyped ((iv, .u64) :: env) body
      some env

  def checkStmtsTyped (env : List (String × CTType)) : List CTStmt → Option (List (String × CTType))
    | [] => some env
    | s :: ss => do
      let env1 ← checkStmtTyped env s
      checkStmtsTyped env1 ss
end

/-- Static emitter safety check: well-typed, well-scoped, and return variable matches `retTy`. -/
def checkTypedProg (prog : CTProg) : Bool :=
  let initEnv := prog.params.map fun p => (p.name, p.ty)
  match checkStmtsTyped initEnv prog.body with
  | none => false
  | some finalEnv =>
    match finalEnv.find? (fun p => p.1 == prog.retVar) with
    | some (_, ty) => ty == prog.retTy
    | none         => false

/-- Emit exact C11 expression matching `VerifiedCodegen.evalExpr` bit-for-bit. -/
def emitExpr : CTExpr → String
  | .var x             => x
  | .const64 v         => hexU64 v
  | .const128 lo hi    =>
    if hi.toNat == 0 then
      s!"((__uint128_t){hexU64 lo})"
    else
      s!"((((__uint128_t){hexU64 hi}) << 64) | ((__uint128_t){hexU64 lo}))"
  | .add64 a b         => s!"((uint64_t)({emitExpr a} + {emitExpr b}))"
  | .sub64 a b         => s!"((uint64_t)({emitExpr a} - {emitExpr b}))"
  | .and64 a b         => s!"((uint64_t)({emitExpr a} & {emitExpr b}))"
  | .or64 a b          => s!"((uint64_t)({emitExpr a} | {emitExpr b}))"
  | .xor64 a b         => s!"((uint64_t)({emitExpr a} ^ {emitExpr b}))"
  | .not64 a           => s!"((uint64_t)(~({emitExpr a})))"
  | .shl64 a k         => s!"(((uint64_t)({emitExpr a})) << {k % 64}U)"
  | .shr64 a k         => s!"(((uint64_t)({emitExpr a})) >> {k % 64}U)"
  | .shl64Var a s      => s!"(((uint64_t)({emitExpr a})) << (((uint64_t)({emitExpr s})) & 63ULL))"
  | .ctLt64 a b        => s!"qkd_ct_lt_u64({emitExpr a}, {emitExpr b})"
  | .ctGe64 a b        => s!"qkd_ct_ge_u64({emitExpr a}, {emitExpr b})"
  | .ctEqZero64 a      => s!"qkd_ct_eq_zero_u64({emitExpr a})"
  | .ctMask64 b        => s!"qkd_ct_mask_u64({emitExpr b})"
  | .ctSelect64 m a b  => s!"qkd_ct_select_u64({emitExpr m}, {emitExpr a}, {emitExpr b})"
  | .mul64x64 a b      => s!"(((__uint128_t)({emitExpr a})) * ((__uint128_t)({emitExpr b})))"
  | .zext128 a         => s!"((__uint128_t)({emitExpr a}))"
  | .pack128 lo hi     => s!"((((__uint128_t)({emitExpr hi})) << 64) | ((__uint128_t)({emitExpr lo})))"
  | .lo64 x            => s!"((uint64_t)({emitExpr x}))"
  | .hi64 x            => s!"((uint64_t)(((__uint128_t)({emitExpr x})) >> 64))"
  | .add128 a b        => s!"((__uint128_t)({emitExpr a} + {emitExpr b}))"
  | .sub128 a b        => s!"((__uint128_t)({emitExpr a} - {emitExpr b}))"
  | .and128 a b        => s!"((__uint128_t)({emitExpr a} & {emitExpr b}))"
  | .or128 a b         => s!"((__uint128_t)({emitExpr a} | {emitExpr b}))"
  | .xor128 a b        => s!"((__uint128_t)({emitExpr a} ^ {emitExpr b}))"
  | .not128 a          => s!"((__uint128_t)(~({emitExpr a})))"
  | .shl128 a k        => s!"(((__uint128_t)({emitExpr a})) << {k % 128}U)"
  | .shr128 a k        => s!"(((__uint128_t)({emitExpr a})) >> {k % 128}U)"
  | .ctMask128 b       => s!"qkd_ct_mask_u128({emitExpr b})"
  | .ctSelect128 m a b => s!"qkd_ct_select_u128({emitExpr m}, {emitExpr a}, {emitExpr b})"

private def indentStr (depth : Nat) : String :=
  String.ofList (List.replicate (depth * 4) ' ')

mutual
  def emitStmt (depth : Nat) (env : List (String × CTType)) :
      CTStmt → List (String × CTType) × String
    | .assign dst rhs =>
      let ind := indentStr depth
      let ty := inferExprType env rhs
      let rhsC := emitExpr rhs
      if env.any (fun p => p.1 == dst) then
        (env, s!"{ind}{dst} = {rhsC};\n")
      else
        ((dst, ty) :: env, s!"{ind}{cTypeName ty} {dst} = {rhsC};\n")
    | .load dst arr idx =>
      let ind := indentStr depth
      if env.any (fun p => p.1 == dst) then
        (env, s!"{ind}{dst} = {arr}[{emitExpr idx}];\n")
      else
        ((dst, .u64) :: env, s!"{ind}uint64_t {dst} = {arr}[{emitExpr idx}];\n")
    | .store arr idx val =>
      let ind := indentStr depth
      (env, s!"{ind}{arr}[{emitExpr idx}] = {emitExpr val};\n")
    | .ifBranch cond th el =>
      let ind := indentStr depth
      let (_, thStr) := emitStmts (depth + 1) env th
      let (_, elStr) := emitStmts (depth + 1) env el
      (env, s!"{ind}if ({emitExpr cond}) \{\n{thStr}{ind}} else \{\n{elStr}{ind}}\n")
    | .forRange iv bound body =>
      let ind := indentStr depth
      let env' := (iv, .u64) :: env
      let (_, bodyStr) := emitStmts (depth + 1) env' body
      (env, s!"{ind}const uint64_t __qkd_bound_{iv} = {emitExpr bound};\n" ++
            s!"{ind}for (uint64_t {iv} = 0ULL; {iv} < __qkd_bound_{iv}; ++{iv}) \{\n{bodyStr}{ind}}\n")

  def emitStmts (depth : Nat) (env : List (String × CTType)) :
      List CTStmt → List (String × CTType) × String
    | [] => (env, "")
    | s :: ss =>
      let (env1, s1) := emitStmt depth env s
      let (env2, s2) := emitStmts depth env1 ss
      (env2, s1 ++ s2)
end

/-- Emit a single verified `CTProg` as a `static inline` C11 function with proof provenance. -/
def emitProg (prog : CTProg) : Except String String := do
  if !checkCTProg prog then
    throw s!"SECURITY REFUSAL: program '{prog.fnName}' failed static Constant-Time check!"
  if !checkTypedProg prog then
    throw s!"TYPE/SCOPE REFUSAL: program '{prog.fnName}' failed static type & scope check!"
  let paramSig :=
    String.intercalate ", " (prog.params.map fun p => s!"{cTypeName p.ty} {p.name}")
  let labelDoc :=
    String.intercalate ", " (prog.params.map fun p => s!"{p.name}:{secLabelStr p.label}")
  let initEnv := prog.params.map fun p => (p.name, p.ty)
  let (_, bodyStr) := emitStmts 1 initEnv prog.body
  let out :=
    s!"/*\n" ++
    s!" * {prog.fnName} — {prog.docComment}\n" ++
    s!" *   CT Taint Labels : [{labelDoc}]\n" ++
    s!" *   CT Verification : checkCTProg = true & checkTypedProg = true -> ct_noninterference\n" ++
    s!" *   Refinement Proof: {prog.provenTheorem}\n" ++
    s!" */\n" ++
    s!"static inline {cTypeName prog.retTy} {prog.fnName}({paramSig}) \{\n" ++
    bodyStr ++
    s!"    return {prog.retVar};\n" ++
    s!"}\n"
  return out

private def headerPrologue : String :=
"/*\n" ++
" * verified_generated_m127.h — AUTO-GENERATED BY LEAN 4 VERIFIED CONSTANT-TIME CODEGEN\n" ++
" * Generated by: `lake exe qkd_codegen` (DO NOT EDIT BY HAND!)\n" ++
" *\n" ++
" * Verification Chain & Explicit TCB Boundary:\n" ++
" *   - Source IR & Proofs     : lean/VerifiedQKD/CodegenIR.lean & VerifiedCodegen.lean\n" ++
" *   - Deterministic Emitter  : lean/VerifiedQKD/CEmitter.lean (checked CT + well-typed)\n" ++
" *   - CT Non-Interference    : VerifiedQKD.VerifiedCodegen.ct_noninterference\n" ++
" *   - All-Progs CT Audit     : VerifiedQKD.VerifiedCodegen.allVerifiedProgs_all_ct\n" ++
" *   - M127 FMA Refinement    : VerifiedQKD.VerifiedCodegen.ir_m127_fma_eq_mersenne127Fma\n" ++
" *   - M61  FMA Refinement    : VerifiedQKD.VerifiedCodegen.ir_m61_fma_eq_mersenne61Fma\n" ++
" *   - Mesh Header CT Proofs  : VerifiedQKD.VerifiedCodegen.ir_mesh_header_roundtrip\n" ++
" *   - Elastic Body CT Proofs : VerifiedQKD.VerifiedCodegen.ir_elastic_byte_select_ct_correct\n" ++
" *   - Kernel Axioms          : propext, Classical.choice, Quot.sound ONLY (0 sorry, 0 custom axioms)\n" ++
" *   - TCB Scope              : Covers the 12 straight-line inner CT kernels below; CEmitter,\n" ++
" *                              clang -O3 (audited via otool -tv + Dudect), and outer C11 framing\n" ++
" *                              loops in verified_qkd_v3.c remain in the explicit TCB.\n" ++
" */\n" ++
"#ifndef VERIFIED_GENERATED_M127_H\n" ++
"#define VERIFIED_GENERATED_M127_H\n\n" ++
"#include <stdint.h>\n" ++
"#include <stddef.h>\n\n" ++
"/* ============================================================================\n" ++
" * Compiler-Barrier Constant-Time Machine Primitives\n" ++
" * Matches VerifiedQKD.VerifiedCodegen.{ctLt64Op, ctGe64Op, ctEqZero64Op,\n" ++
" *   ctMask64Op, ctSelect64Op, ctMask128Op, ctSelect128Op} bit-for-bit.\n" ++
" * ============================================================================ */\n\n" ++
"static inline uint64_t qkd_ct_barrier_u64(uint64_t x) {\n" ++
"    __asm__ volatile(\"\" : \"+r\"(x));\n" ++
"    return x;\n" ++
"}\n\n" ++
"static inline uint64_t qkd_ct_lt_u64(uint64_t a, uint64_t b) {\n" ++
"    return qkd_ct_barrier_u64((a ^ ((a ^ b) | ((a - b) ^ b))) >> 63U);\n" ++
"}\n\n" ++
"static inline uint64_t qkd_ct_ge_u64(uint64_t a, uint64_t b) {\n" ++
"    return 1ULL ^ qkd_ct_lt_u64(a, b);\n" ++
"}\n\n" ++
"static inline uint64_t qkd_ct_eq_zero_u64(uint64_t x) {\n" ++
"    return qkd_ct_barrier_u64(((x | (0ULL - x)) >> 63U) ^ 1ULL);\n" ++
"}\n\n" ++
"static inline uint64_t qkd_ct_mask_u64(uint64_t bit) {\n" ++
"    return qkd_ct_barrier_u64(0ULL - (bit & 1ULL));\n" ++
"}\n\n" ++
"static inline uint64_t qkd_ct_select_u64(uint64_t mask, uint64_t when_one, uint64_t when_zero) {\n" ++
"    return (when_one & mask) | (when_zero & ~mask);\n" ++
"}\n\n" ++
"static inline __uint128_t qkd_ct_mask_u128(uint64_t bit) {\n" ++
"    uint64_t m64 = qkd_ct_barrier_u64(0ULL - (bit & 1ULL));\n" ++
"    return (((__uint128_t)m64) << 64) | ((__uint128_t)m64);\n" ++
"}\n\n" ++
"static inline __uint128_t qkd_ct_select_u128(__uint128_t mask, __uint128_t when_one, __uint128_t when_zero) {\n" ++
"    return (when_one & mask) | (when_zero & ~mask);\n" ++
"}\n\n" ++
"/* ============================================================================\n" ++
" * Auto-Emitted Formally Verified Constant-Time Kernels\n" ++
" * ============================================================================ */\n\n"

private def headerEpilogue : String :=
"#endif /* VERIFIED_GENERATED_M127_H */\n"

/-- Deterministically generate the complete C11 header from `allVerifiedProgs`. -/
def generateVerifiedHeader : Except String String := do
  let mut parts : List String := [headerPrologue]
  for prog in allVerifiedProgs do
    let fnCode ← emitProg prog
    parts := parts ++ [fnCode ++ "\n"]
  parts := parts ++ [headerEpilogue]
  return String.join parts

end CEmitter
end VerifiedQKD

/-- CLI entrypoint for `lake exe qkd_codegen`:
    - No arguments: print deterministic C11 header to stdout.
    - `--write <path>`: write deterministic C11 header directly to `<path>`. -/
def main (args : List String) : IO UInt32 := do
  match VerifiedQKD.CEmitter.generateVerifiedHeader with
  | .error msg =>
    IO.eprintln s!"[qkd_codegen ERROR] {msg}"
    return 1
  | .ok code =>
    match args with
    | [] =>
      IO.print code
      return 0
    | ["--write", outPath] =>
      IO.FS.writeFile outPath code
      IO.println s!"[qkd_codegen] Wrote {code.length} bytes ({VerifiedQKD.VerifiedCodegen.allVerifiedProgs.length} verified CT functions) to {outPath}"
      return 0
    | _ =>
      IO.eprintln "Usage: qkd_codegen [--write <output_header_path>]"
      return 2
