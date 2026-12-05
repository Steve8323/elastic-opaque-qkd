/-
  VerifiedQKD.Arm64AuditMain (`lake exe qkd_arm64_audit`)
  CLI executable wrapper around the formally verified ARM64 constant-time verifier
  `VerifiedQKD.Arm64CTVerify`.

  Usage:
    otool -tv c_engine/libverified_qkd_v3.dylib | lake exe qkd_arm64_audit
    lake exe qkd_arm64_audit <disasm_file_path>
    lake exe qkd_arm64_audit --snippet [disasm_file_path | -]

  Exits 0 on PASS, 1 on FAIL, printing a deterministic JSON audit report to stdout.
-/
import VerifiedQKD.Arm64CTVerify

open VerifiedQKD.Arm64CTVerify

private partial def readStdinAll : IO String := do
  let stdin ← IO.getStdin
  let rec loop (acc : String) : IO String := do
    let line ← stdin.getLine
    if line.isEmpty then
      return acc
    else
      loop (acc ++ line)
  loop ""

def main (args : List String) : IO UInt32 := do
  let (isSnippet, inputPathOpt) :=
    match args with
    | []                     => (false, none)
    | ["-"]                  => (false, none)
    | ["--snippet"]          => (true, none)
    | ["--snippet", "-"]     => (true, none)
    | ["--snippet", p]       => (true, some p)
    | [p]                    => (false, some p)
    | _                      => (false, some "__INVALID__")
  if inputPathOpt == some "__INVALID__" then
    IO.eprintln "Usage: qkd_arm64_audit [--snippet] [path | -]"
    return 2
  let disasmText ←
    match inputPathOpt with
    | none   => readStdinAll
    | some p => IO.FS.readFile p
  let report :=
    if isSnippet then runSnippetAudit 0 disasmText
    else runFullDylibAudit disasmText
  IO.print report.toJson
  return if report.overallPass then 0 else 1
