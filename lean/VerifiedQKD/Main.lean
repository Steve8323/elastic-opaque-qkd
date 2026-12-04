/-
  VerifiedQKD.Main
  Executable verified runner for:
    1. The 100-photon / 50-lost-photon QKD witness (`"QKD!"`)
    2. The OpaqueFrame-QKD multi-category witness (`"NO"`, `"QKD!"`, `0x00000000`, and `chaff`
       all encoded into exact 33-bit optimal frames + 16-bit Carter–Wegman Toeplitz MACs)
  Emits deterministic JSON vectors for bit-for-bit Python cross-verification.
-/
import VerifiedQKD.EndToEnd
import VerifiedQKD.OpaqueFrame
import VerifiedQKD.CompactOpaque

open VerifiedQKD
open VerifiedQKD.LossyChannel
open VerifiedQKD.PrivacyAmplification
open VerifiedQKD.ReconciliationAndOTP
open VerifiedQKD.EndToEnd
open VerifiedQKD.OpaqueFrame
open VerifiedQKD.CompactOpaque

private def bitsToBitString {k : Nat} (v : Fin k → Bool) : String :=
  String.ofList ((List.finRange k).map fun i => if v i then '1' else '0')

private def bits32ToBytes (v : Fin 32 → Bool) : List UInt8 :=
  (List.range 4).map fun byteIdx =>
    (List.range 8).foldl (fun acc bitPos =>
      let idx := byteIdx * 8 + bitPos
      let bit : Nat := if h : idx < 32 then (if v ⟨idx, h⟩ then 1 else 0) else 0
      UInt8.ofNat (acc.toNat * 2 + bit)
    ) 0

private def bytesToAscii (bs : List UInt8) : String :=
  String.ofList (bs.map fun b => Char.ofNat b.toNat)

private def hexDigit (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def bytesToHex (bs : List UInt8) : String :=
  String.ofList (bs.flatMap fun b => [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)])

/-- Deterministic 33-bit key, 48-bit MAC seed, and 16-bit MAC pad for OpaqueFrame witness. -/
private def opaqueKey33 : Fin 33 → Bool :=
  fun i => (((i.val * 73 + 19) % 11) >= 5)

private def opaqueMacSeed48 : Fin (32 + 16) → Bool :=
  fun i => (((i.val * 41 + 7) % 9) >= 4)

private def opaqueMacPad16 : Fin 16 → Bool :=
  fun i => (((i.val * 17 + 3) % 7) >= 3)

def main : IO Unit := do
  let aliceVec : Fin 45 → Bool := fun i => (siftAlice demo100Slots)[i.val]'(by
    rw [demo100_siftAlice_len]; omega)
  let bobVec : Fin 45 → Bool := fun i => (siftBob demo100Slots)[i.val]'(by
    rw [demo100_siftBob_len]; omega)
  let tr := runProtocol aliceVec bobVec (xorVec aliceVec bobVec) demoToeplitzSeed msgQKD

  let sentMsg := bytesToAscii (bits32ToBytes msgQKD)
  let recMsg := bytesToAscii (bits32ToBytes tr.bobRecoveredMsg)
  let keyHex := bytesToHex (bits32ToBytes tr.aliceFinalKey)
  let ctHex := bytesToHex (bits32ToBytes tr.ciphertext)

  -- OpaqueFrame-QKD authenticated witnesses for 4 distinct categories
  let acNO    := authOpaqueEncrypt opaqueKey33 opaqueMacSeed48 opaqueMacPad16 catShortNO
  let acQKD   := authOpaqueEncrypt opaqueKey33 opaqueMacSeed48 opaqueMacPad16 catFullQKD
  let acZeros := authOpaqueEncrypt opaqueKey33 opaqueMacSeed48 opaqueMacPad16 catBinaryZeros
  let acChaff := authOpaqueEncrypt opaqueKey33 opaqueMacSeed48 opaqueMacPad16 catChaff

  -- 1-bit tamper check on acQKD (flip bit 0 of ciphertext)
  let tamperedCt : Fin 33 → Bool := fun i => if i.val == 0 then !(acQKD.ct i) else acQKD.ct i
  let tamperRejected : Bool :=
    match authOpaqueDecrypt opaqueKey33 opaqueMacSeed48 opaqueMacPad16 ⟨tamperedCt, acQKD.tag⟩ with
    | AuthDecryptResult.tampered => true
    | AuthDecryptResult.ok _ => false

  -- CompactOpaque-QKD (reusable 1-word Horner Poly-MAC over verified prime p = 65521)
  let polyR : Int := 27183
  let polyPad : Int := 41957
  let ccNO    := compactOpaqueEncrypt 65521 15 3 opaqueKey33 polyR polyPad catShortNO
  let ccQKD   := compactOpaqueEncrypt 65521 15 3 opaqueKey33 polyR polyPad catFullQKD
  let ccZeros := compactOpaqueEncrypt 65521 15 3 opaqueKey33 polyR polyPad catBinaryZeros
  let ccChaff := compactOpaqueEncrypt 65521 15 3 opaqueKey33 polyR polyPad catChaff
  let compactTamperRejected : Bool :=
    match compactOpaqueDecrypt 65521 15 3 opaqueKey33 polyR polyPad ⟨tamperedCt, ccQKD.tag⟩ with
    | AuthDecryptResult.tampered => true
    | AuthDecryptResult.ok _ => false

  IO.println "{"
  IO.println s!"  \"photons_sent\": {demo100Slots.length},"
  IO.println s!"  \"photons_lost\": {countLost demo100Slots},"
  IO.println s!"  \"photons_detected\": {countDetected demo100Slots},"
  IO.println s!"  \"sifted_bits\": {countSifted demo100Slots},"
  IO.println s!"  \"alice_sifted_bits\": \"{bitsToBitString aliceVec}\","
  IO.println s!"  \"toeplitz_seed_bits\": \"{bitsToBitString demoToeplitzSeed}\","
  IO.println s!"  \"final_key_bits\": \"{bitsToBitString tr.aliceFinalKey}\","
  IO.println s!"  \"final_key_hex\": \"{keyHex}\","
  IO.println s!"  \"ciphertext_hex\": \"{ctHex}\","
  IO.println s!"  \"sent_message\": \"{sentMsg}\","
  IO.println s!"  \"recovered_message\": \"{recMsg}\","
  IO.println s!"  \"exact_match\": {if sentMsg == recMsg then "true" else "false"},"
  IO.println "  \"opaque_frame_witness\": {"
  IO.println "    \"capacity_bits\": 32,"
  IO.println "    \"frame_bits\": 33,"
  IO.println "    \"mac_tag_bits\": 16,"
  IO.println s!"    \"enc_key_bits\": \"{bitsToBitString opaqueKey33}\","
  IO.println s!"    \"mac_seed_bits\": \"{bitsToBitString opaqueMacSeed48}\","
  IO.println s!"    \"mac_pad_bits\": \"{bitsToBitString opaqueMacPad16}\","
  IO.println s!"    \"ct_NO_bits\": \"{bitsToBitString acNO.ct}\","
  IO.println s!"    \"tag_NO_bits\": \"{bitsToBitString acNO.tag}\","
  IO.println s!"    \"ct_QKD_bits\": \"{bitsToBitString acQKD.ct}\","
  IO.println s!"    \"tag_QKD_bits\": \"{bitsToBitString acQKD.tag}\","
  IO.println s!"    \"ct_zeros_bits\": \"{bitsToBitString acZeros.ct}\","
  IO.println s!"    \"tag_zeros_bits\": \"{bitsToBitString acZeros.tag}\","
  IO.println s!"    \"ct_chaff_bits\": \"{bitsToBitString acChaff.ct}\","
  IO.println s!"    \"tag_chaff_bits\": \"{bitsToBitString acChaff.tag}\","
  IO.println s!"    \"tamper_1bit_rejected\": {if tamperRejected then "true" else "false"}"
  IO.println "  },"
  IO.println "  \"compact_opaque_witness\": {"
  IO.println "    \"prime\": 65521,"
  IO.println "    \"word_bits\": 15,"
  IO.println "    \"num_words\": 3,"
  IO.println s!"    \"poly_r\": {polyR},"
  IO.println s!"    \"poly_pad\": {polyPad},"
  IO.println s!"    \"tag_NO\": {ccNO.tag},"
  IO.println s!"    \"tag_QKD\": {ccQKD.tag},"
  IO.println s!"    \"tag_zeros\": {ccZeros.tag},"
  IO.println s!"    \"tag_chaff\": {ccChaff.tag},"
  IO.println s!"    \"tamper_1bit_rejected\": {if compactTamperRejected then "true" else "false"}"
  IO.println "  }"
  IO.println "}"
