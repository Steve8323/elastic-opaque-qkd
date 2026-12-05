/-
  VerifiedQKD.MeshOpaque
  INNOVATION #2: **`ElasticMesh-QKD`** — Formally Verified Multi-Hop Traffic-Hiding
  Trusted-Node QKD Mesh Network (Pure Lean 4.36.0, Zero Mathlib, Zero `sorry`,
  Zero Custom Axioms).

  **Threat Model (Standard ETSI Trusted-Node QKD Mesh Architecture)**:
    - External adversary: computationally unbounded **global passive & active link adversary**
      simultaneously observing and tampering with ALL directed optical/classical fiber links
      across `T` synchronous fixed-rate opaque epochs (zero link-rate, length, activity, or
      cross-link flow-correlation leakage).
    - Relay nodes: **honest/trusted intermediate QKD relays** (matching deployed ETSI QKD
      trusted-node networks such as Tokyo QKD, Beijing-Shanghai, and EuroQCI), which decrypt
      each hop cell to inspect routing metadata (`nextHopId`, `ttl`) and re-encrypt onto the
      next hop. Stack end-to-end OTP or onion encryption inside payloads if untrusted-relay
      confidentiality or sender/receiver anonymity against relays is required.
    - Scope notes: `mesh_multi_epoch_global_indistinguishability` and
      `mesh_global_wire_with_mac_indistinguishability` model pre-allocated per-epoch key slices
      (not reactive adaptive cursor slicing); `mesh_composable_security_bound` performs classical
      per-stage additive composition with i.i.d. Bernoulli QBER PE and exact-uniform `r`.

  Extends single-link `ElasticOpaque-QKD` to arbitrary directed multi-hop QKD mesh
  topologies:

    1. **Locked 32-Bit Mesh Wire Header & Lossless Per-Hop Elastic Framing**:
       - `MeshHeader`: bit `0` = `isReal`, bits `1..7` = `nextHopId` (`0..127`; `0` = local dest),
         bits `8..11` = `ttl` (`0..15`), bits `12..31` = `msgLen` (`0..1,048,575` B).
       - `decode_encode_meshHeader`, `encode_decode_meshHeader`, `mesh_hop_roundtrip`.
       - Chaff burns ONLY `1` shared QKD enc bit (+ `127`b M127 MAC = `128`b total/hop);
         Real burns `32 + 8*|m|` enc bits (+ `127`b MAC), filling padding with FREE local QRNG.

    2. **Global Multi-Link & Multi-Epoch Passive Adversary Indistinguishability**:
       - `mesh_global_wire_indistinguishability` & `mesh_global_wire_exact_indistinguishability`:
         Simultaneous observation of ALL `m` directed mesh links is within `2 · ∑_e ε_PA(e)`
         of uniform (EXACT `0.0`-bit flow-correlation & communication-graph leakage for ideal keys!).
       - `mesh_multi_epoch_global_indistinguishability`: Extends across `T` synchronous epochs
         with bound `2 · T · ∑_e ε_PA(e)` (EXACT `0.0` bits for ideal keys!).

    3. **Multi-Hop Elastic Network Kraft–Shannon Converse & Bottleneck Cut Survival**:
       - `mesh_deterministic_cut_lower_bound`: Any deterministic secret opaque cut burns
         `≥ ∑_{e ∈ cut} (C_e + 1)` shared QKD encryption bits/epoch.
       - `mesh_elastic_cut_cost` & `mesh_cut_elastic_kraft_converse`: Exact cut savings +
         online Kraft-Shannon optimality across every link in a network cut.
       - `mesh_bottleneck_survival_separation` & `verified_metro_5node_bottleneck_survival`:
         Concrete kernel-checked survival proof on the 5-node heterogeneous metro mesh
         (`20, 50, 85, 110, 140 km` SMF-28 Lim et al. PRA 2014 rates).

    4. **Active-Adversary Anti-Tagging, Cross-Edge Swap & Replay Resistance over `2^127 - 1`**:
       - `mesh_aad_pack_injective`: Injective 2-word packing of `(epochId, edgeId, hopIdx, slotSeq)`
         into `F_{2^127 - 1}` (`aad0 = epochId + 2^64 * edgeId`, `aad1 = slotSeq + 2^64 * hopIdx`).
       - `mesh_cross_edge_swap_rejected`, `mesh_cross_hop_tagging_rejected`, `mesh_replay_rejected`:
         Unconditional forgery probability `≤ (k + 2) / (2^127 - 1)` over certified prime `2^127 - 1`.

    5. **End-to-End Composable Multi-Hop Mesh Security Bound (`mesh_composable_security_bound`)**:
       - Finite-size triangle inequality across `m` directed edges and `T` epochs combining
         per-edge Chernoff QBER PE + global multi-link passive wire TV distance + multi-edge
         reusable-`r` M127 Mesh-AAD Poly-MAC forgery.
-/
import VerifiedQKD.ResilientElastic
import VerifiedQKD.FastMersenne
import VerifiedQKD.VerifiedCodegen

namespace VerifiedQKD
namespace MeshOpaque

open VerifiedQKD.Q
open VerifiedQKD.PrivacyAmplification
open VerifiedQKD.ReconciliationAndOTP
open VerifiedQKD.OpaqueFrame
open VerifiedQKD.CompactOpaque
open VerifiedQKD.LeftoverHash
open VerifiedQKD.FiniteKeyConcentration
open VerifiedQKD.ComposableSecurity
open VerifiedQKD.ElasticOpaque
open VerifiedQKD.MersennePrimes
open VerifiedQKD.FastMersenne
open VerifiedQKD.ResilientElastic
open VerifiedQKD.VerifiedCodegen

/-! ### Part 1: Multi-Hop QKD Network Model & Locked 32-Bit Mesh Wire Header -/

/-- A directed QKD optical fiber link in a multi-hop mesh network. -/
structure QKDLink where
  edgeId          : Nat
  src             : Nat
  dst             : Nat
  capBits         : Nat
  keyRatePerEpoch : Nat

/-- A directed multi-hop QKD mesh network. -/
structure QKDNetwork where
  numNodes : Nat
  links    : List QKDLink

/--
  Exact 32-bit little-endian Mesh Wire Header (locked with `VerifiedCodegen` & C11 v3 ABI):
    - bit `0`      : `isReal`    (`false` = CHAFF, `true` = REAL)
    - bits `1..7`  : `nextHopId` (`0..127`; `0` = local final destination)
    - bits `8..11` : `ttl`       (`0..15`)
    - bits `12..31`: `msgLen`    (`0..1,048,575` B)
-/
@[ext]
structure MeshHeader where
  isReal    : Bool
  nextHopId : Nat
  hNext     : nextHopId < 2 ^ 7
  ttl       : Nat
  hTtl      : ttl < 2 ^ 4
  msgLen    : Nat
  hLen      : msgLen < 2 ^ 20

/-- Pack a `MeshHeader` into its exact 32-bit unsigned integer wire representation. -/
def encodeMeshHeader (h : MeshHeader) : Nat :=
  (if h.isReal then 1 else 0) + 2 * h.nextHopId + 2 ^ 8 * h.ttl + 2 ^ 12 * h.msgLen

/-- Unpack any 32-bit unsigned integer into a `MeshHeader`. -/
def decodeMeshHeader (w : Nat) : MeshHeader where
  isReal    := decide (w % 2 = 1)
  nextHopId := (w / 2) % 2 ^ 7
  hNext     := Nat.mod_lt _ (by decide)
  ttl       := (w / 2 ^ 8) % 2 ^ 4
  hTtl      := Nat.mod_lt _ (by decide)
  msgLen    := (w / 2 ^ 12) % 2 ^ 20
  hLen      := Nat.mod_lt _ (by decide)

theorem encodeMeshHeader_lt_pow32 (h : MeshHeader) : encodeMeshHeader h < 2 ^ 32 := by
  unfold encodeMeshHeader
  have hN := h.hNext
  have hT := h.hTtl
  have hL := h.hLen
  cases h.isReal <;> simp <;> omega

/-- Exact round-trip proof: `decodeMeshHeader (encodeMeshHeader h) = h`. -/
theorem decode_encode_meshHeader (h : MeshHeader) :
    decodeMeshHeader (encodeMeshHeader h) = h := by
  apply MeshHeader.ext
  · unfold decodeMeshHeader encodeMeshHeader
    have hN := h.hNext
    have hT := h.hTtl
    have hL := h.hLen
    cases h.isReal <;> simp <;> omega
  · unfold decodeMeshHeader encodeMeshHeader
    have hN := h.hNext
    have hT := h.hTtl
    have hL := h.hLen
    cases h.isReal <;> simp <;> omega
  · unfold decodeMeshHeader encodeMeshHeader
    have hN := h.hNext
    have hT := h.hTtl
    have hL := h.hLen
    cases h.isReal <;> simp <;> omega
  · unfold decodeMeshHeader encodeMeshHeader
    have hN := h.hNext
    have hT := h.hTtl
    have hL := h.hLen
    cases h.isReal <;> simp <;> omega

/-- Inverse round-trip proof for every 32-bit word `w < 2^32`. -/
theorem encode_decode_meshHeader (w : Nat) (hw : w < 2 ^ 32) :
    encodeMeshHeader (decodeMeshHeader w) = w := by
  unfold encodeMeshHeader decodeMeshHeader
  dsimp only
  by_cases hodd : w % 2 = 1
  · simp only [hodd, decide_true, ↓reduceIte]
    omega
  · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte]
    omega

/-- Pack the 31 routing + length metadata bits `(nextHopId, ttl, msgLen)` into `Nat < 2^31`. -/
def encodeMeshMeta31 (nextHopId ttl msgLen : Nat) : Nat :=
  nextHopId + 2 ^ 7 * ttl + 2 ^ 11 * msgLen

theorem encodeMeshHeader_eq_meta31 (h : MeshHeader) :
    encodeMeshHeader h = (if h.isReal then 1 else 0) + 2 * encodeMeshMeta31 h.nextHopId h.ttl h.msgLen := by
  unfold encodeMeshHeader encodeMeshMeta31
  omega

/-- A real multi-hop cell payload with routing metadata and message bits of length `≤ B`. -/
@[ext]
structure MeshPayload (B : Nat) where
  nextHopId : Nat
  hNext     : nextHopId < 2 ^ 7
  ttl       : Nat
  hTtl      : ttl < 2 ^ 4
  msg       : MsgLe B

/-- Fixed-size `(32 + B)`-bit `ElasticMesh-QKD` hop wire cell (1b flag + 31b routing/len + B body). -/
structure MeshCell (B : Nat) where
  flagBit  : Bool
  metaBits : Fin 31 → Bool
  bodyBits : Fin B → Bool

/--
  **PER-HOP `ElasticMesh-QKD` ENCRYPTOR**:
    - On **CHAFF (`none`)**: consumes ONLY `kFlag` (**1 shared QKD encryption bit**)!
      All 31 header metadata bits and all `B` body bits come from FREE local QRNG!
    - On **REAL (`some p`)**: consumes `1 + 31 + |p.msg| = 32 + |p.msg|` shared QKD encryption bits;
      remaining `B - |p.msg|` body bits come from FREE local QRNG!
-/
def meshHopEncrypt {B : Nat}
    (kFlag : Bool) (kMeta : Fin 31 → Bool) (kBody : Fin B → Bool)
    (rMeta : Fin 31 → Bool) (rBody : Fin B → Bool)
    (x : Option (MeshPayload B)) : MeshCell B :=
  match x with
  | none =>
    { flagBit  := xor false kFlag
      metaBits := rMeta
      bodyBits := rBody }
  | some p =>
    let metaNat := encodeMeshMeta31 p.nextHopId p.ttl p.msg.bits.length
    let metaEnc := encodeNatBits 31 metaNat
    { flagBit  := xor true kFlag
      metaBits := fun i => xor (metaEnc i) (kMeta i)
      bodyBits := fun i =>
        if hi : i.val < p.msg.bits.length then
          xor (p.msg.bits[i.val]'hi) (kBody i)
        else
          rBody i }

/-- Per-hop `ElasticMesh-QKD` receiver (consumes 1 bit on chaff, `32 + |m|` bits on real). -/
def meshHopDecrypt {B : Nat}
    (kFlag : Bool) (kMeta : Fin 31 → Bool) (kBody : Fin B → Bool)
    (ct : MeshCell B) : Option (MeshPayload B) :=
  let isReal := xor ct.flagBit kFlag
  if !isReal then
    none
  else
    let metaVal := decodeNatBits (fun i => xor (ct.metaBits i) (kMeta i))
    let nh := metaVal % 2 ^ 7
    let tVal := (metaVal / 2 ^ 7) % 2 ^ 4
    let mLen := (metaVal / 2 ^ 11) % 2 ^ 20
    let safeLen := Nat.min mLen B
    have hsafe : safeLen ≤ B := Nat.min_le_right mLen B
    some {
      nextHopId := nh
      hNext     := Nat.mod_lt _ (by decide)
      ttl       := tVal
      hTtl      := Nat.mod_lt _ (by decide)
      msg       := ⟨List.ofFn (fun j : Fin safeLen => xor (ct.bodyBits ⟨j.val, by omega⟩) (kBody ⟨j.val, by omega⟩)),
                    by rw [List.length_ofFn]; exact hsafe⟩
    }

private theorem mesh_hop_roundtrip_aux {h B : Nat} (hh : 2 ^ 31 ≤ 2 ^ h) (hcap : B < 2 ^ 20)
    (kMeta : Fin h → Bool) (kBody : Fin B → Bool) (rBody : Fin B → Bool) (p : MeshPayload B) :
    let mNat := encodeMeshMeta31 p.nextHopId p.ttl p.msg.bits.length
    let metaVal := decodeNatBits (fun i : Fin h => xor (xor (encodeNatBits h mNat i) (kMeta i)) (kMeta i))
    let safeLen := Nat.min ((metaVal / 2 ^ 11) % 2 ^ 20) B
    ({ nextHopId := metaVal % 2 ^ 7
       hNext     := Nat.mod_lt _ (by decide)
       ttl       := (metaVal / 2 ^ 7) % 2 ^ 4
       hTtl      := Nat.mod_lt _ (by decide)
       msg       := ⟨List.ofFn (fun j : Fin safeLen =>
                       xor (if hi : j.val < p.msg.bits.length then
                              xor (p.msg.bits[j.val]'hi) (kBody ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.min_le_right _ B)⟩)
                            else rBody ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.min_le_right _ B)⟩)
                           (kBody ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.min_le_right _ B)⟩)),
                     by rw [List.length_ofFn]; exact Nat.min_le_right _ B⟩ } : MeshPayload B) = p := by
  dsimp only
  let mNat := encodeMeshMeta31 p.nextHopId p.ttl p.msg.bits.length
  have hN := p.hNext
  have hT := p.hTtl
  have hml := p.msg.hlen
  have hmeta_lt : mNat < 2 ^ h := by
    have h31 : mNat < 2 ^ 31 := by dsimp only [mNat]; unfold encodeMeshMeta31; omega
    omega
  have hxor : (fun i : Fin h => xor (xor (encodeNatBits h mNat i) (kMeta i)) (kMeta i)) =
      encodeNatBits h mNat := by
    funext i; cases encodeNatBits h mNat i <;> cases kMeta i <;> rfl
  have hdec : decodeNatBits (fun i : Fin h => xor (xor (encodeNatBits h mNat i) (kMeta i)) (kMeta i)) = mNat := by
    rw [hxor]
    exact decode_encode_natBits h mNat hmeta_lt
  have hnh : mNat % 2 ^ 7 = p.nextHopId := by dsimp only [mNat]; unfold encodeMeshMeta31; omega
  have httl : (mNat / 2 ^ 7) % 2 ^ 4 = p.ttl := by dsimp only [mNat]; unfold encodeMeshMeta31; omega
  have hlen : (mNat / 2 ^ 11) % 2 ^ 20 = p.msg.bits.length := by dsimp only [mNat]; unfold encodeMeshMeta31; omega
  have hmin : Nat.min p.msg.bits.length B = p.msg.bits.length := Nat.min_eq_left hml
  apply MeshPayload.ext
  · dsimp only; rw [hdec, hnh]
  · dsimp only; rw [hdec, httl]
  · dsimp only
    apply MsgLe.ext
    apply List.ext_getElem
    · rw [List.length_ofFn, hdec, hlen, hmin]
    · intro idx hi1 hi2
      rw [List.getElem_ofFn]
      simp only [hi2, ↓reduceDIte]
      cases p.msg.bits[idx]'hi2 <;> cases kBody ⟨idx, by omega⟩ <;> rfl

/--
  **EXACT PER-HOP BIT-LEVEL LOSSLESS RECOVERY (`mesh_hop_roundtrip`)**:
  For ANY abstract bit-capacity `B < 2^20` bits, ANY shared QKD key `(kFlag, kMeta, kBody)`,
  ANY local QRNG `(rMeta, rBody)`, and ANY input `x : Option (MeshPayload B)`:
      `meshHopDecrypt kFlag kMeta kBody (meshHopEncrypt kFlag kMeta kBody rMeta rBody x) = x`!
-/
theorem mesh_hop_roundtrip {B : Nat} (hcap : B < 2 ^ 20)
    (kFlag : Bool) (kMeta : Fin 31 → Bool) (kBody : Fin B → Bool)
    (rMeta : Fin 31 → Bool) (rBody : Fin B → Bool)
    (x : Option (MeshPayload B)) :
    meshHopDecrypt kFlag kMeta kBody (meshHopEncrypt kFlag kMeta kBody rMeta rBody x) = x := by
  cases x with
  | none =>
    unfold meshHopDecrypt meshHopEncrypt
    dsimp only
    simp
  | some p =>
    unfold meshHopDecrypt meshHopEncrypt
    dsimp only
    have hx : xor (xor true kFlag) kFlag = true := by cases kFlag <;> rfl
    simp only [hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact congrArg some (mesh_hop_roundtrip_aux (h := 31) (Nat.le_refl _) hcap kMeta kBody rBody p)

/-- Byte-granular multi-hop cell payload matching the exact C11/Python ABI (`capBytes < 2^20`, up to 1 MiB!). -/
@[ext]
structure MeshBytePayload (capBytes : Nat) where
  nextHopId : Nat
  hNext     : nextHopId < 2 ^ 7
  ttl       : Nat
  hTtl      : ttl < 2 ^ 4
  msgBytes  : Nat
  hBytes    : msgBytes ≤ capBytes
  bodyBits  : MsgLe (8 * capBytes)
  hBitLen   : bodyBits.bits.length = 8 * msgBytes

/-- Byte-granular per-hop `ElasticMesh-QKD` encryptor packing `msgBytes < 2^20` (bytes!) into the 20-bit header. -/
def meshHopByteEncrypt {capBytes : Nat}
    (kFlag : Bool) (kMeta : Fin 31 → Bool) (kBody : Fin (8 * capBytes) → Bool)
    (rMeta : Fin 31 → Bool) (rBody : Fin (8 * capBytes) → Bool)
    (x : Option (MeshBytePayload capBytes)) : MeshCell (8 * capBytes) :=
  match x with
  | none =>
    { flagBit := xor false kFlag, metaBits := rMeta, bodyBits := rBody }
  | some p =>
    let metaNat := encodeMeshMeta31 p.nextHopId p.ttl p.msgBytes
    let metaEnc := encodeNatBits 31 metaNat
    { flagBit  := xor true kFlag
      metaBits := fun i => xor (metaEnc i) (kMeta i)
      bodyBits := fun i =>
        if hi : i.val < p.bodyBits.bits.length then
          xor (p.bodyBits.bits[i.val]'hi) (kBody i)
        else
          rBody i }

/-- Byte-granular per-hop `ElasticMesh-QKD` decryptor matching the C11 `uint32_t msg_len` byte ABI up to 1,048,575 B. -/
def meshHopByteDecrypt {capBytes : Nat}
    (kFlag : Bool) (kMeta : Fin 31 → Bool) (kBody : Fin (8 * capBytes) → Bool)
    (ct : MeshCell (8 * capBytes)) : Option (MeshBytePayload capBytes) :=
  let isReal := xor ct.flagBit kFlag
  if !isReal then
    none
  else
    let metaVal := decodeNatBits (fun i => xor (ct.metaBits i) (kMeta i))
    let nh := metaVal % 2 ^ 7
    let tVal := (metaVal / 2 ^ 7) % 2 ^ 4
    let mBytes := Nat.min ((metaVal / 2 ^ 11) % 2 ^ 20) capBytes
    have hmBytes : mBytes ≤ capBytes := Nat.min_le_right _ _
    let recBits := List.ofFn (fun j : Fin (8 * mBytes) =>
      xor (ct.bodyBits ⟨j.val, by omega⟩) (kBody ⟨j.val, by omega⟩))
    some {
      nextHopId := nh
      hNext     := Nat.mod_lt _ (by decide)
      ttl       := tVal
      hTtl      := Nat.mod_lt _ (by decide)
      msgBytes  := mBytes
      hBytes    := hmBytes
      bodyBits  := ⟨recBits, by rw [List.length_ofFn]; omega⟩
      hBitLen   := by rw [List.length_ofFn]
    }

private theorem mesh_hop_byte_roundtrip_aux {h capBytes : Nat} (hh : 2 ^ 31 ≤ 2 ^ h) (hcap : capBytes < 2 ^ 20)
    (kMeta : Fin h → Bool) (kBody : Fin (8 * capBytes) → Bool) (rBody : Fin (8 * capBytes) → Bool)
    (p : MeshBytePayload capBytes) :
    let mNat := encodeMeshMeta31 p.nextHopId p.ttl p.msgBytes
    let metaVal := decodeNatBits (fun i : Fin h => xor (xor (encodeNatBits h mNat i) (kMeta i)) (kMeta i))
    let mBytes := Nat.min ((metaVal / 2 ^ 11) % 2 ^ 20) capBytes
    let recBits := List.ofFn (fun j : Fin (8 * mBytes) =>
      let jFin : Fin (8 * capBytes) := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.mul_le_mul_left 8 (Nat.min_le_right _ capBytes))⟩
      xor (if hi : j.val < p.bodyBits.bits.length then
              xor (p.bodyBits.bits[j.val]'hi) (kBody jFin)
            else rBody jFin)
          (kBody jFin))
    ({ nextHopId := metaVal % 2 ^ 7
       hNext     := Nat.mod_lt _ (by decide)
       ttl       := (metaVal / 2 ^ 7) % 2 ^ 4
       hTtl      := Nat.mod_lt _ (by decide)
       msgBytes  := mBytes
       hBytes    := Nat.min_le_right _ _
       bodyBits  := ⟨recBits, by rw [List.length_ofFn]; exact Nat.mul_le_mul_left 8 (Nat.min_le_right _ capBytes)⟩
       hBitLen   := by rw [List.length_ofFn] } : MeshBytePayload capBytes) = p := by
  dsimp only
  let mNat := encodeMeshMeta31 p.nextHopId p.ttl p.msgBytes
  have hN := p.hNext
  have hT := p.hTtl
  have hB := p.hBytes
  have hmeta_lt : mNat < 2 ^ h := by
    have h31 : mNat < 2 ^ 31 := by dsimp only [mNat]; unfold encodeMeshMeta31; omega
    omega
  have hxor : (fun i : Fin h => xor (xor (encodeNatBits h mNat i) (kMeta i)) (kMeta i)) =
      encodeNatBits h mNat := by
    funext i; cases encodeNatBits h mNat i <;> cases kMeta i <;> rfl
  have hdec : decodeNatBits (fun i : Fin h => xor (xor (encodeNatBits h mNat i) (kMeta i)) (kMeta i)) = mNat := by
    rw [hxor]; exact decode_encode_natBits h mNat hmeta_lt
  have hnh : mNat % 2 ^ 7 = p.nextHopId := by dsimp only [mNat]; unfold encodeMeshMeta31; omega
  have httl : (mNat / 2 ^ 7) % 2 ^ 4 = p.ttl := by dsimp only [mNat]; unfold encodeMeshMeta31; omega
  have hlen : (mNat / 2 ^ 11) % 2 ^ 20 = p.msgBytes := by dsimp only [mNat]; unfold encodeMeshMeta31; omega
  have hmin : Nat.min p.msgBytes capBytes = p.msgBytes := Nat.min_eq_left hB
  apply MeshBytePayload.ext
  · dsimp only; rw [hdec, hnh]
  · dsimp only; rw [hdec, httl]
  · dsimp only; rw [hdec, hlen, hmin]
  · dsimp only
    apply MsgLe.ext
    apply List.ext_getElem
    · rw [List.length_ofFn, hdec, hlen, hmin, p.hBitLen]
    · intro idx hi1 hi2
      rw [List.getElem_ofFn]
      simp only [hi2, ↓reduceDIte]
      have hidx : idx < 8 * capBytes := Nat.lt_of_lt_of_le hi2 p.bodyBits.hlen
      cases p.bodyBits.bits[idx]'hi2 <;> cases kBody ⟨idx, hidx⟩ <;> rfl

/--
  **EXACT BYTE-GRANULAR 1 MiB PER-HOP LOSSLESS RECOVERY (`mesh_hop_byte_roundtrip`)**:
  For ANY byte capacity `capBytes < 2^20` (up to `1,048,575` B, matching `QKD_V3_MESH_MAX_CAP_BYTES`
  in `verified_qkd_v3.h`), byte-granular `meshHopByteEncrypt` / `meshHopByteDecrypt` recovers every
  routing field and payload bit losslessly!
-/
theorem mesh_hop_byte_roundtrip {capBytes : Nat} (hcap : capBytes < 2 ^ 20)
    (kFlag : Bool) (kMeta : Fin 31 → Bool) (kBody : Fin (8 * capBytes) → Bool)
    (rMeta : Fin 31 → Bool) (rBody : Fin (8 * capBytes) → Bool)
    (x : Option (MeshBytePayload capBytes)) :
    meshHopByteDecrypt kFlag kMeta kBody
      (meshHopByteEncrypt kFlag kMeta kBody rMeta rBody x) = x := by
  cases x with
  | none =>
    unfold meshHopByteDecrypt meshHopByteEncrypt
    dsimp only; simp
  | some p =>
    unfold meshHopByteDecrypt meshHopByteEncrypt
    dsimp only
    have hx : xor (xor true kFlag) kFlag = true := by cases kFlag <;> rfl
    simp only [hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact congrArg some (mesh_hop_byte_roundtrip_aux (h := 31) (Nat.le_refl _) hcap kMeta kBody rBody p)

/-! ### Part 2: Global Multi-Link & Multi-Epoch Passive Adversary Indistinguishability -/

/-- Flatten a `MeshCell B` to a fixed `(32 + B)`-bit wire vector (`Fin (32 + B) → Bool`). -/
def flattenMeshCell {B : Nat} (c : MeshCell B) : Fin (32 + B) → Bool :=
  fun i =>
    if h0 : i.val = 0 then c.flagBit
    else if h1 : i.val < 32 then c.metaBits ⟨i.val - 1, by omega⟩
    else c.bodyBits ⟨i.val - 32, by omega⟩

/-- Plaintext `(32 + B)`-bit representation of `x : Option (MeshPayload B)` prior to XOR masking. -/
def meshPlain {B : Nat} (x : Option (MeshPayload B)) : Fin (32 + B) → Bool :=
  fun i =>
    match x with
    | none => false
    | some p =>
      if h0 : i.val = 0 then true
      else if h1 : i.val < 32 then
        encodeNatBits 31 (encodeMeshMeta31 p.nextHopId p.ttl p.msg.bits.length) ⟨i.val - 1, by omega⟩
      else if h2 : i.val - 32 < p.msg.bits.length then
        p.msg.bits[i.val - 32]'h2
      else false

/-- Exact shared-QKD coordinate selector: 1 bit for chaff, `32 + |p.msg|` bits for real! -/
def meshKeySelector {B : Nat} (x : Option (MeshPayload B)) : Fin (32 + B) → Bool :=
  fun i =>
    match x with
    | none => decide (i.val = 0)
    | some p =>
      if i.val < 32 then true
      else decide (i.val - 32 < p.msg.bits.length)

/-- Direct flat-vector invocation of `meshHopEncrypt` taking `(kShared, rLocal) : Fin (32 + B) → Bool`. -/
def meshHopEncryptFlat {B : Nat} (kShared rLocal : Fin (32 + B) → Bool)
    (x : Option (MeshPayload B)) : Fin (32 + B) → Bool :=
  let kFlag := kShared ⟨0, by omega⟩
  let kMeta : Fin 31 → Bool := fun i => kShared ⟨1 + i.val, by omega⟩
  let kBody : Fin B → Bool := fun i => kShared ⟨32 + i.val, by omega⟩
  let rMeta : Fin 31 → Bool := fun i => rLocal ⟨1 + i.val, by omega⟩
  let rBody : Fin B → Bool := fun i => rLocal ⟨32 + i.val, by omega⟩
  flattenMeshCell (meshHopEncrypt kFlag kMeta kBody rMeta rBody x)

theorem meshHopEncryptFlat_eq_otp_blend {B : Nat}
    (kShared rLocal : Fin (32 + B) → Bool) (x : Option (MeshPayload B)) :
    meshHopEncryptFlat kShared rLocal x =
      otpEncrypt (blendMask (meshKeySelector x) kShared rLocal) (meshPlain x) := by
  funext i
  cases x with
  | none =>
    unfold meshHopEncryptFlat flattenMeshCell meshHopEncrypt otpEncrypt xorVec blendMask meshKeySelector meshPlain
    dsimp only
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
      simp [hi]
    · by_cases h1 : i.val < 32
      · simp only [h0, h1, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, Bool.false_xor]
        congr 1; apply Fin.ext; simp only; omega
      · simp only [h0, h1, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, Bool.false_xor]
        congr 1; apply Fin.ext; simp only; omega
  | some p =>
    unfold meshHopEncryptFlat flattenMeshCell meshHopEncrypt otpEncrypt xorVec blendMask meshKeySelector meshPlain
    dsimp only
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
      simp [hi]
    · by_cases h1 : i.val < 32
      · simp only [h0, h1, ↓reduceIte, ↓reduceDIte]
        congr 1; congr 1; apply Fin.ext; simp only; omega
      · by_cases h2 : i.val - 32 < p.msg.bits.length
        · simp only [h0, h1, h2, decide_true, ↓reduceIte, ↓reduceDIte]
          congr 1; congr 1; apply Fin.ext; simp only; omega
        · simp only [h0, h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, Bool.false_xor]
          congr 1; apply Fin.ext; simp only; omega

/-- Single-link wire distribution induced by shared QKD key `K` and uniform local QRNG `U`. -/
def meshLinkWireDist {B : Nat} (K : BitDist (32 + B)) (x : Option (MeshPayload B)) : BitDist (32 + B) :=
  pushforward (fun z => meshHopEncryptFlat (qPrefix z) (kSuffix z) x)
    (prodBitDist K (uniformDist (32 + B)))

/-- Per-link wire distribution is within `epsPA` of `uniformDist (32 + B)` for ANY real/chaff input `x`! -/
theorem meshLinkWireDist_close_to_uniform {B : Nat}
    (K : BitDist (32 + B)) (epsPA : Q)
    (hkey : tvDist K (uniformDist (32 + B)) ≤ epsPA)
    (x : Option (MeshPayload B)) :
    tvDist (meshLinkWireDist K x) (uniformDist (32 + B)) ≤ epsPA := by
  let w := 32 + B
  let U := uniformDist w
  let fBlend : (Fin (w + w) → Bool) → (Fin w → Bool) :=
    fun z => blendMask (meshKeySelector x) (qPrefix z) (kSuffix z)
  let fOtp : (Fin w → Bool) → (Fin w → Bool) :=
    fun m => otpEncrypt m (meshPlain x)
  have hcomp : ∀ (D : BitDist (w + w)) (ct : Fin w → Bool),
      (pushforward (fun z => meshHopEncryptFlat (qPrefix z) (kSuffix z) x) D).prob ct =
      (pushforward fOtp (pushforward fBlend D)).prob ct := by
    intro D ct
    have hfn : (fun z => meshHopEncryptFlat (qPrefix z) (kSuffix z) x) = fun z => fOtp (fBlend z) := by
      funext z; exact meshHopEncryptFlat_eq_otp_blend (qPrefix z) (kSuffix z) x
    rw [hfn]
    change sumQ (((allVecs (w + w)).filter (fun z => decide (fOtp (fBlend z) = ct))).map D.prob) =
           sumQ (((allVecs w).filter (fun m => decide (fOtp m = ct))).map
             fun m => sumQ (((allVecs (w + w)).filter (fun z => decide (fBlend z = m))).map D.prob))
    let m0 := xorVec ct (meshPlain x)
    have hfOtp_iff : ∀ m, fOtp m = ct ↔ m = m0 := by
      intro m
      constructor
      · intro hm
        funext i
        have hi := congrFun hm i
        unfold fOtp otpEncrypt xorVec at hi
        unfold m0 xorVec
        cases hm_i : m i <;> cases hp_i : meshPlain x i <;> simp_all
      · intro hm
        subst hm
        funext i
        unfold fOtp otpEncrypt m0 xorVec
        cases hc_i : ct i <;> cases hp_i : meshPlain x i <;> rfl
    have hlhs :
        ((allVecs (w + w)).filter (fun z => decide (fOtp (fBlend z) = ct))) =
        ((allVecs (w + w)).filter (fun z => decide (fBlend z = m0))) := by
      congr 1; funext z; exact decide_eq_decide.mpr (hfOtp_iff (fBlend z))
    have hrhs_filt : ((allVecs w).filter (fun m => decide (fOtp m = ct))) = [m0] := by
      have hpred : (fun m => decide (fOtp m = ct)) = (fun m => decide (m = m0)) := by
        funext m; exact decide_eq_decide.mpr (hfOtp_iff m)
      rw [hpred]
      have hlen : ((allVecs w).filter (fun m => decide (m = m0))).length = 1 := by
        have h1 := otp_key_count_eq_one (zeroVec w) m0
        unfold otpKeyCount otpEncrypt at h1
        have hfeq : (fun m => decide (xorVec (zeroVec w) m = m0)) = (fun m => decide (m = m0)) := by
          funext m; apply decide_eq_decide.mpr
          have : xorVec (zeroVec w) m = m := by funext i; simp [xorVec, zeroVec]
          rw [this]
        rw [← hfeq]; exact h1
      have hmem : m0 ∈ (allVecs w).filter (fun m => decide (m = m0)) :=
        List.mem_filter.mpr ⟨mem_allVecs m0, decide_eq_true rfl⟩
      match hL : (allVecs w).filter (fun m => decide (m = m0)) with
      | [] => simp [hL] at hmem
      | [a] =>
        rw [hL] at hmem
        have ha : m0 = a := List.mem_singleton.mp hmem
        subst ha; rfl
      | _ :: _ :: _ => simp [hL] at hlen
    rw [hlhs, hrhs_filt]
    simp [sumQ, Q.add_zero]
  have hblend_close : tvDist (pushforward fBlend (prodBitDist K U)) U ≤ epsPA := by
    have hcongr_u : ∀ y, U.prob y = (pushforward fBlend (prodBitDist U U)).prob y :=
      fun y => (pushforward_blendMask_uniform (meshKeySelector x) y).symm
    rw [tvDist_congr_right _ U (pushforward fBlend (prodBitDist U U)) hcongr_u]
    have hdp := tvDist_data_processing fBlend (prodBitDist K U) (prodBitDist U U)
    rw [tvDist_prodBitDist_right_indep] at hdp
    exact Q.le_trans hdp hkey
  have hotp_u : ∀ ct, U.prob ct = (pushforward fOtp U).prob ct := by
    intro ct
    symm
    change sumQ (((allVecs w).filter (fun k => decide (otpEncrypt k (meshPlain x) = ct))).map
      (fun _ => (1 : Q) / ofNat (2 ^ w))) = (1 : Q) / ofNat (2 ^ w)
    rw [sumQ_map_const]
    have hc := otp_key_count_eq_one (meshPlain x) ct
    unfold otpKeyCount at hc
    rw [hc, Q.ofNat_one, Q.one_mul]
  unfold meshLinkWireDist
  rw [tvDist_symm _ U,
      tvDist_congr_right U _ (pushforward fOtp (pushforward fBlend (prodBitDist K U)))
        (hcomp (prodBitDist K U)),
      tvDist_symm U _,
      tvDist_congr_right _ U (pushforward fOtp U) hotp_u]
  exact Q.le_trans (tvDist_data_processing fOtp _ U) hblend_close

/-- Finite sum `∑_{e < m} f(e)` over `Fin m` matching the product-distribution recursion. -/
def sumFinQ : (m : Nat) → (Fin m → Q) → Q
  | 0, _ => 0
  | m + 1, f => sumFinQ m (fun i => f ⟨i.val, by omega⟩) + f ⟨m, by omega⟩

theorem sumFinQ_le {m : Nat} (f g : Fin m → Q) (h : ∀ e, f e ≤ g e) :
    sumFinQ m f ≤ sumFinQ m g := by
  induction m with
  | zero => exact Q.le_refl 0
  | succ m ih =>
    unfold sumFinQ
    exact Q.add_le_add (ih _ _ (fun i => h ⟨i.val, by omega⟩)) (h ⟨m, by omega⟩)

theorem sumFinQ_zero (m : Nat) : sumFinQ m (fun _ => (0 : Q)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sumFinQ, ih, Q.add_zero]

theorem sumFinQ_const (m : Nat) (c : Q) : sumFinQ m (fun _ => c) = Q.ofNat m * c := by
  induction m with
  | zero => simp [sumFinQ, Q.ofNat_zero, Q.zero_mul]
  | succ m ih =>
    unfold sumFinQ
    rw [ih, Q.ofNat_add, Q.ofNat_one, Q.right_distrib, Q.one_mul]

/--
  Independent joint distribution across ALL `m` directed mesh links simultaneously:
  `BitDist (w * m)` (since `w * (m + 1) = w * m + w` definitionally in Lean 4!).
-/
def meshJointDist {w : Nat} : (m : Nat) → (Fin m → BitDist w) → BitDist (w * m)
  | 0, _ => uniformDist 0
  | m + 1, ds =>
    prodBitDist (ds ⟨m, by omega⟩) (meshJointDist m (fun i => ds ⟨i.val, by omega⟩))

/-- The joint product of `m` independent uniform `w`-bit distributions is exact `uniformDist (w * m)`. -/
theorem meshJointDist_uniform_prob {w : Nat} :
    ∀ (m : Nat) (z : Fin (w * m) → Bool),
      (meshJointDist m (fun _ => uniformDist w)).prob z = (uniformDist (w * m)).prob z
  | 0, _ => rfl
  | m + 1, z => by
    change (uniformDist w).prob (qPrefix z) *
           (meshJointDist m (fun _ => uniformDist w)).prob (kSuffix z) =
           (1 : Q) / Q.ofNat (2 ^ (w * m + w))
    rw [meshJointDist_uniform_prob m (kSuffix z)]
    change ((1 : Q) / Q.ofNat (2 ^ w)) * ((1 : Q) / Q.ofNat (2 ^ (w * m))) =
           (1 : Q) / Q.ofNat (2 ^ (w * m + w))
    have h1 : Q.ofNat (2 ^ w) ≠ 0 := Q.ofNat_ne_zero (Nat.two_pow_pos w)
    have h2 : Q.ofNat (2 ^ (w * m)) ≠ 0 := Q.ofNat_ne_zero (Nat.two_pow_pos (w * m))
    rw [Q.div_mul_div 1 1 _ _ h1 h2, Q.one_mul, ← Q.ofNat_mul, Nat.mul_comm (2 ^ w), ← Nat.pow_add]

/-- Subadditivity of Total Variation Distance across `m` independent mesh links! -/
theorem tvDist_meshJointDist_le {w : Nat} :
    ∀ (m : Nat) (D₁ D₂ : Fin m → BitDist w),
      tvDist (meshJointDist m D₁) (meshJointDist m D₂) ≤
        sumFinQ m (fun e => tvDist (D₁ e) (D₂ e))
  | 0, _, _ => by
    unfold meshJointDist sumFinQ
    rw [tvDist_self]
    exact Q.le_refl 0
  | m + 1, D₁, D₂ => by
    unfold meshJointDist sumFinQ
    let J₁ := meshJointDist m (fun i => D₁ ⟨i.val, by omega⟩)
    let J₂ := meshJointDist m (fun i => D₂ ⟨i.val, by omega⟩)
    let last : Fin (m + 1) := ⟨m, by omega⟩
    have htri := tvDist_triangle
      (prodBitDist (D₁ last) J₁)
      (prodBitDist (D₁ last) J₂)
      (prodBitDist (D₂ last) J₂)
    rw [tvDist_prodBitDist_left_indep, tvDist_prodBitDist_right_indep] at htri
    have ih := tvDist_meshJointDist_le m (fun i => D₁ ⟨i.val, by omega⟩) (fun i => D₂ ⟨i.val, by omega⟩)
    exact Q.le_trans htri (Q.add_le_add ih (Q.le_refl _))

/-- Joint wire distribution observed simultaneously across ALL `m` directed links in one epoch. -/
def meshEpochWireDist {B : Nat} (m : Nat)
    (K : Fin m → BitDist (32 + B))
    (X : Fin m → Option (MeshPayload B)) : BitDist ((32 + B) * m) :=
  meshJointDist m (fun e => meshLinkWireDist (K e) (X e))

/--
  **GLOBAL MULTI-LINK PASSIVE ADVERSARY INDISTINGUISHABILITY (`mesh_global_wire_indistinguishability`)**:
  For ANY `m`-link directed mesh, ANY per-edge QKD key distributions `K e` within `epsPA e` of
  uniform (`tvDist (K e) U ≤ epsPA e`), independent local QRNG, and ANY two global mesh traffic
  matrices `X₁, X₂ : Fin m → Option (MeshPayload B)` (e.g., an active 4-hop sensitive flow vs
  100% idle chaff across all `m` links, or two completely different source-destination graphs!):
      `Δ_TV(MeshWire(X₁), MeshWire(X₂)) ≤ 2 · ∑_{e=0}^{m-1} ε_PA(e)`!
  Zero flow-correlation, zero hop-depth leakage, zero communication-graph leakage!
-/
theorem mesh_global_wire_indistinguishability {B : Nat} (m : Nat)
    (K : Fin m → BitDist (32 + B)) (epsPA : Fin m → Q)
    (hkeys : ∀ e, tvDist (K e) (uniformDist (32 + B)) ≤ epsPA e)
    (X₁ X₂ : Fin m → Option (MeshPayload B)) :
    tvDist (meshEpochWireDist m K X₁) (meshEpochWireDist m K X₂) ≤
      (2 : Q) * sumFinQ m epsPA := by
  let U_all := uniformDist ((32 + B) * m)
  have hclose : ∀ X : Fin m → Option (MeshPayload B),
      tvDist (meshEpochWireDist m K X) U_all ≤ sumFinQ m epsPA := by
    intro X
    rw [tvDist_congr_right _ U_all (meshJointDist m (fun _ => uniformDist (32 + B)))
      (fun z => (meshJointDist_uniform_prob m z).symm)]
    have hsub := tvDist_meshJointDist_le m
      (fun e => meshLinkWireDist (K e) (X e))
      (fun _ => uniformDist (32 + B))
    have hbound : sumFinQ m (fun e => tvDist (meshLinkWireDist (K e) (X e)) (uniformDist (32 + B))) ≤
        sumFinQ m epsPA :=
      sumFinQ_le _ _ (fun e => meshLinkWireDist_close_to_uniform (K e) (epsPA e) (hkeys e) (X e))
    exact Q.le_trans hsub hbound
  have htri := tvDist_triangle (meshEpochWireDist m K X₁) U_all (meshEpochWireDist m K X₂)
  have h1 := hclose X₁
  have h2 : tvDist U_all (meshEpochWireDist m K X₂) ≤ sumFinQ m epsPA := by
    rw [tvDist_symm]; exact hclose X₂
  have h2e : sumFinQ m epsPA + sumFinQ m epsPA = (2 : Q) * sumFinQ m epsPA := by
    have htwo : (2 : Q) = 1 + 1 := by decide
    rw [htwo, Q.right_distrib, Q.one_mul]
  exact Q.le_trans htri (h2e ▸ Q.add_le_add h1 h2)

/--
  **EXACT `0.0`-BIT GLOBAL PASSIVE ADVERSARY INDISTINGUISHABILITY**:
  With ideal uniform QKD keys on all `m` links, ANY two global traffic patterns `X₁, X₂`
  induce the **EXACT SAME** uniform joint distribution across all `m` directed links (`Δ_TV = 0`)!
-/
theorem mesh_global_wire_exact_indistinguishability {B : Nat} (m : Nat)
    (X₁ X₂ : Fin m → Option (MeshPayload B)) :
    tvDist (meshEpochWireDist m (fun _ => uniformDist (32 + B)) X₁)
           (meshEpochWireDist m (fun _ => uniformDist (32 + B)) X₂) = 0 := by
  have hle := mesh_global_wire_indistinguishability m
    (fun _ => uniformDist (32 + B)) (fun _ => (0 : Q))
    (fun _ => by rw [tvDist_self]; exact Q.le_refl 0) X₁ X₂
  rw [sumFinQ_zero, Q.mul_zero] at hle
  exact Q.le_antisymm hle (tvDist_nonneg _ _)

/-- Joint observation distribution across ALL `m` directed links and ALL `T` synchronous epochs! -/
def meshMultiEpochWireDist {B : Nat} (T m : Nat)
    (K : Fin T → Fin m → BitDist (32 + B))
    (X : Fin T → Fin m → Option (MeshPayload B)) : BitDist (((32 + B) * m) * T) :=
  meshJointDist T (fun t => meshEpochWireDist m (K t) (X t))

/--
  **MULTI-EPOCH GLOBAL MULTI-LINK PASSIVE INDISTINGUISHABILITY (`mesh_multi_epoch_global_indistinguishability`)**:
  Across `T` consecutive synchronous epochs and ALL `m` directed links, observing EVERY bit
  transmitted anywhere in the mesh yields TV distance `≤ 2 · T · ∑_{e=0}^{m-1} ε_PA(e)`
  between ANY two `T`-epoch multi-hop traffic histories `X₁, X₂` (and EXACT `0` for ideal keys)!
-/
theorem mesh_multi_epoch_global_indistinguishability {B : Nat} (T m : Nat)
    (K : Fin T → Fin m → BitDist (32 + B)) (epsPA : Fin m → Q)
    (hkeys : ∀ t e, tvDist (K t e) (uniformDist (32 + B)) ≤ epsPA e)
    (X₁ X₂ : Fin T → Fin m → Option (MeshPayload B)) :
    tvDist (meshMultiEpochWireDist T m K X₁) (meshMultiEpochWireDist T m K X₂) ≤
      Q.ofNat T * ((2 : Q) * sumFinQ m epsPA) := by
  have hsub := tvDist_meshJointDist_le T
    (fun t => meshEpochWireDist m (K t) (X₁ t))
    (fun t => meshEpochWireDist m (K t) (X₂ t))
  have hper : sumFinQ T (fun t => tvDist (meshEpochWireDist m (K t) (X₁ t)) (meshEpochWireDist m (K t) (X₂ t))) ≤
      sumFinQ T (fun _ => (2 : Q) * sumFinQ m epsPA) :=
    sumFinQ_le _ _ (fun t => mesh_global_wire_indistinguishability m (K t) epsPA (hkeys t) (X₁ t) (X₂ t))
  rw [sumFinQ_const] at hper
  exact Q.le_trans hsub hper

/-- Joint wire + MAC-tag distribution on a single directed link (`(32 + B)`-bit wire || `tMac`-bit tag).
    (`prodBitDist A B : BitDist (nB + nA)`, so `prodBitDist TagD WireD : BitDist ((32 + B) + tMac)`.) -/
def meshAuthLinkDist {B tMac : Nat}
    (K : BitDist (32 + B)) (TagD : BitDist tMac) (x : Option (MeshPayload B)) :
    BitDist ((32 + B) + tMac) :=
  prodBitDist TagD (meshLinkWireDist K x)

/-- Joint wire + MAC-tag distribution across ALL `m` directed links and ALL `T` epochs. -/
def meshMultiEpochAuthWireDist {B tMac : Nat} (T m : Nat)
    (K : Fin T → Fin m → BitDist (32 + B))
    (TagD : Fin T → Fin m → BitDist tMac)
    (X : Fin T → Fin m → Option (MeshPayload B)) : BitDist ((((32 + B) + tMac) * m) * T) :=
  meshJointDist T (fun t => meshJointDist m (fun e => meshAuthLinkDist (K t e) (TagD t e) (X t e)))

private theorem sumFinQ_mul_left (c : Q) :
    ∀ (n : Nat) (f : Fin n → Q), sumFinQ n (fun e => c * f e) = c * sumFinQ n f
  | 0, _ => by simp [sumFinQ, Q.mul_zero]
  | n + 1, f => by
    unfold sumFinQ
    rw [sumFinQ_mul_left c n (fun i => f ⟨i.val, by omega⟩), Q.left_distrib]

/--
  **GLOBAL MULTI-LINK + MULTI-EPOCH INDISTINGUISHABILITY INCLUDING MAC TAGS
  (`mesh_global_wire_with_mac_indistinguishability`)**:
  Models a global passive wire adversary observing BOTH every `(32 + B)`-bit ciphertext frame
  AND every `tMac`-bit authentication tag (e.g., `tMac = 127` for Mersenne-127 Poly-MAC, where
  each independent per-slot additive pad makes the tag within `ε_tag(e) = ε_pad(e) + 2^-127` of
  uniform over `{0,1}^127`, or exact `ε_pad(e)` for XOR pads) across ALL `m` directed links
  and ALL `T` pre-allocated epochs:
      `Δ_TV(AuthMeshWire(X₁), AuthMeshWire(X₂)) ≤ 2 · T · ∑_{e=0}^{m-1} (ε_PA(e) + ε_tag(e))`!
-/
theorem mesh_global_wire_with_mac_indistinguishability {B tMac : Nat} (T m : Nat)
    (K : Fin T → Fin m → BitDist (32 + B)) (epsPA : Fin m → Q)
    (hkeys : ∀ t e, tvDist (K t e) (uniformDist (32 + B)) ≤ epsPA e)
    (Tag₁ Tag₂ : Fin T → Fin m → BitDist tMac) (epsTag : Fin m → Q)
    (htag1 : ∀ t e, tvDist (Tag₁ t e) (uniformDist tMac) ≤ epsTag e)
    (htag2 : ∀ t e, tvDist (Tag₂ t e) (uniformDist tMac) ≤ epsTag e)
    (X₁ X₂ : Fin T → Fin m → Option (MeshPayload B)) :
    tvDist (meshMultiEpochAuthWireDist T m K Tag₁ X₁)
           (meshMultiEpochAuthWireDist T m K Tag₂ X₂) ≤
      Q.ofNat T * ((2 : Q) * sumFinQ m (fun e => epsPA e + epsTag e)) := by
  have hlink : ∀ (t : Fin T) (e : Fin m),
      tvDist (meshAuthLinkDist (K t e) (Tag₁ t e) (X₁ t e))
             (meshAuthLinkDist (K t e) (Tag₂ t e) (X₂ t e)) ≤
        (2 : Q) * (epsPA e + epsTag e) := by
    intro t e
    let U_w := uniformDist (32 + B)
    let U_t := uniformDist tMac
    have hclose : ∀ (TagD : BitDist tMac) (x : Option (MeshPayload B)),
        tvDist TagD U_t ≤ epsTag e →
        tvDist (meshAuthLinkDist (K t e) TagD x) (prodBitDist U_t U_w) ≤ epsPA e + epsTag e := by
      intro TagD x htd
      unfold meshAuthLinkDist
      have htri := tvDist_triangle
        (prodBitDist TagD (meshLinkWireDist (K t e) x))
        (prodBitDist TagD U_w)
        (prodBitDist U_t U_w)
      rw [tvDist_prodBitDist_left_indep, tvDist_prodBitDist_right_indep] at htri
      have hw := meshLinkWireDist_close_to_uniform (K t e) (epsPA e) (hkeys t e) x
      exact Q.le_trans htri (Q.add_le_add hw htd)
    have h1 := hclose (Tag₁ t e) (X₁ t e) (htag1 t e)
    have h2 : tvDist (prodBitDist U_t U_w) (meshAuthLinkDist (K t e) (Tag₂ t e) (X₂ t e)) ≤
        epsPA e + epsTag e := by
      rw [tvDist_symm]; exact hclose (Tag₂ t e) (X₂ t e) (htag2 t e)
    have htri := tvDist_triangle
      (meshAuthLinkDist (K t e) (Tag₁ t e) (X₁ t e))
      (prodBitDist U_t U_w)
      (meshAuthLinkDist (K t e) (Tag₂ t e) (X₂ t e))
    have htwo : (epsPA e + epsTag e) + (epsPA e + epsTag e) = (2 : Q) * (epsPA e + epsTag e) := by
      have h2eq : (2 : Q) = 1 + 1 := by decide
      rw [h2eq, Q.right_distrib, Q.one_mul]
    exact Q.le_trans htri (htwo ▸ Q.add_le_add h1 h2)
  have hepoch : ∀ t : Fin T,
      tvDist (meshJointDist m (fun e => meshAuthLinkDist (K t e) (Tag₁ t e) (X₁ t e)))
             (meshJointDist m (fun e => meshAuthLinkDist (K t e) (Tag₂ t e) (X₂ t e))) ≤
        (2 : Q) * sumFinQ m (fun e => epsPA e + epsTag e) := by
    intro t
    have hs := tvDist_meshJointDist_le m
      (fun e => meshAuthLinkDist (K t e) (Tag₁ t e) (X₁ t e))
      (fun e => meshAuthLinkDist (K t e) (Tag₂ t e) (X₂ t e))
    have hb := sumFinQ_le _ _ (fun e => hlink t e)
    rw [sumFinQ_mul_left (2 : Q) m (fun e => epsPA e + epsTag e)] at hb
    exact Q.le_trans hs hb
  unfold meshMultiEpochAuthWireDist
  have hsub := tvDist_meshJointDist_le T
    (fun t => meshJointDist m (fun e => meshAuthLinkDist (K t e) (Tag₁ t e) (X₁ t e)))
    (fun t => meshJointDist m (fun e => meshAuthLinkDist (K t e) (Tag₂ t e) (X₂ t e)))
  have hper := sumFinQ_le _ _ hepoch
  rw [sumFinQ_const] at hper
  exact Q.le_trans hsub hper

/-! ### Part 3: Multi-Hop Elastic Network Kraft–Shannon Converse & Bottleneck Cut Survival -/

/-- Total shared QKD bits burned per epoch across a network cut by Deterministic Opaque Mesh. -/
def meshDetCutKeyBits (t : Nat) (cut : List QKDLink) : Nat :=
  (cut.map fun e => e.capBits + 1 + t).sum

/-- Per-edge ElasticMesh QKD bits in one epoch (`none` = chaff: `1 + t`, `some ℓ` = real: `1 + h + ℓ + t`). -/
def meshElasticEdgeKeyBits (h t : Nat) : Option Nat → Nat
  | none => 1 + t
  | some ℓ => 1 + h + ℓ + t

/-- Total shared QKD bits burned across a network cut in one epoch by `ElasticMesh-QKD`. -/
def meshElasticCutKeyBits (h t : Nat) (cutTraffic : List (QKDLink × Option Nat)) : Nat :=
  (cutTraffic.map fun p => meshElasticEdgeKeyBits h t p.2).sum

/-- Exact QKD bits saved across a network cut by `ElasticMesh-QKD` over Deterministic Opaque Mesh. -/
def meshCutSavedBits (h : Nat) (cutTraffic : List (QKDLink × Option Nat)) : Nat :=
  (cutTraffic.map fun p =>
    match p.2 with
    | none => p.1.capBits
    | some ℓ => p.1.capBits - h - ℓ).sum

/--
  **DETERMINISTIC OPAQUE NETWORK-CUT LOWER BOUND (`mesh_deterministic_cut_lower_bound`)**:
  Suppose every link `e ∈ cut` runs ANY deterministic lossless perfectly-secret opaque cipher
  over `Option (MsgLe e.capBits)` with key-length `keyBits e` (`2 ^ (keyBits e)` keys).
  Then EVERY link must spend `≥ e.capBits + 1` shared QKD encryption bits per epoch, so the
  total shared QKD encryption key burned across the entire network cut MUST satisfy:
      `∑_{e ∈ cut} (e.capBits + 1) ≤ ∑_{e ∈ cut} keyBits(e)`!
-/
theorem mesh_deterministic_cut_lower_bound
    (cut : List QKDLink)
    (keyBits : QKDLink → Nat)
    (hSecret : ∀ e ∈ cut,
      ∃ (CT : Type) (enc : Fin (2 ^ keyBits e) → Option (MsgLe e.capBits) → CT)
        (dec : Fin (2 ^ keyBits e) → CT → Option (MsgLe e.capBits)) (c₀ : CT),
        (∀ k x, dec k (enc k x) = x) ∧
        (∀ x : Option (MsgLe e.capBits), ∃ k, enc k x = c₀)) :
    (cut.map fun e => e.capBits + 1).sum ≤ (cut.map keyBits).sum := by
  induction cut with
  | nil => simp
  | cons e rest ih =>
    have he := hSecret e (List.mem_cons_self ..)
    rcases he with ⟨CT, enc, dec, c₀, hdec, hsec⟩
    have hpow : 2 ^ (e.capBits + 1) ≤ 2 ^ keyBits e :=
      shannon_key_length_lower_bound enc dec hdec c₀ hsec
    have hle_e : e.capBits + 1 ≤ keyBits e := by
      by_cases hle : e.capBits + 1 ≤ keyBits e
      · exact hle
      · exfalso
        have hlt : keyBits e < e.capBits + 1 := by omega
        have hpow_lt : 2 ^ keyBits e < 2 ^ (e.capBits + 1) := Nat.pow_lt_pow_right (by omega) hlt
        omega
    have hrest := ih (fun e' he' => hSecret e' (List.mem_cons_of_mem e he'))
    simp only [List.map_cons, List.sum_cons]
    omega

/--
  **EXACT ELASTIC NETWORK-CUT KEY COST & SAVINGS (`mesh_elastic_cut_cost`)**:
  Across ANY network cut with arbitrary active/idle link traffic (`ℓ + h ≤ e.capBits` on active
  links), `ElasticMesh-QKD` burns ONLY active payload + compact headers + `1 + t` per chaff link,
  saving `e.capBits` QKD bits on every idle link and `e.capBits - h - ℓ` on every active link!
-/
theorem mesh_elastic_cut_cost (h t : Nat) (cutTraffic : List (QKDLink × Option Nat))
    (hfit : ∀ p ∈ cutTraffic, ∀ ℓ, p.2 = some ℓ → ℓ + h ≤ p.1.capBits) :
    meshElasticCutKeyBits h t cutTraffic + meshCutSavedBits h cutTraffic =
      meshDetCutKeyBits t (cutTraffic.map Prod.fst) := by
  induction cutTraffic with
  | nil => simp [meshElasticCutKeyBits, meshCutSavedBits, meshDetCutKeyBits]
  | cons p rest ih =>
    have hrest := ih (fun q hq => hfit q (List.mem_cons_of_mem p hq))
    have hp := hfit p (List.mem_cons_self ..)
    unfold meshElasticCutKeyBits meshCutSavedBits meshDetCutKeyBits at hrest ⊢
    simp only [List.map_cons, List.sum_cons] at hrest ⊢
    cases hopt : p.2 with
    | none =>
      dsimp only
      simp only [meshElasticEdgeKeyBits] at hrest ⊢
      omega
    | some ℓ =>
      have hle : ℓ + h ≤ p.1.capBits := hp ℓ hopt
      have hhead : (1 + h + ℓ + t) + (p.1.capBits - h - ℓ) = p.1.capBits + 1 + t := by omega
      dsimp only
      simp only [meshElasticEdgeKeyBits] at hrest ⊢
      calc (1 + h + ℓ + t + (rest.map fun p => match p.2 with | none => 1 + t | some ℓ => 1 + h + ℓ + t).sum) +
           ((p.1.capBits - h - ℓ) + (rest.map fun p => match p.2 with | none => p.1.capBits | some ℓ => p.1.capBits - h - ℓ).sum)
          = ((1 + h + ℓ + t) + (p.1.capBits - h - ℓ)) +
            ((rest.map fun p => match p.2 with | none => 1 + t | some ℓ => 1 + h + ℓ + t).sum +
             (rest.map fun p => match p.2 with | none => p.1.capBits | some ℓ => p.1.capBits - h - ℓ).sum) := by omega
        _ = (p.1.capBits + 1 + t) + ((rest.map Prod.fst).map fun e => e.capBits + 1 + t).sum := by rw [hhead, hrest]

/--
  **MULTI-HOP NETWORK-CUT ELASTIC KRAFT–SHANNON CONVERSE (`mesh_cut_elastic_kraft_converse`)**:
  If every directed link `e ∈ cut` runs ANY online prefix-free randomized zero-leakage hop cipher
  consuming `L_chaff e` shared QKD bits on chaff and `L_real e ℓ` shared QKD bits on `ℓ`-bit
  payloads, then EVERY link obeys the exact Elastic Kraft-Shannon inequality and the cut-wide
  Kraft sum is bounded by `|cut|`!
-/
theorem mesh_cut_elastic_kraft_converse
    (cut : List QKDLink)
    (L_chaff : QKDLink → Nat)
    (L_real : QKDLink → Nat → Nat)
    (hOnline : ∀ e ∈ cut,
      ∃ (C R : Type) (enc : Option (MsgLe e.capBits) → List Bool → R → C) (c₀ : C),
        (∀ x : Option (MsgLe e.capBits),
          ∃ k : List Bool, ∃ r : R,
            k.length = (match x with | none => L_chaff e | some m => L_real e m.bits.length) ∧
            enc x k r = c₀) ∧
        (∀ x₁ x₂ k₁ k₂ r₁ r₂,
          k₁.length = (match x₁ with | none => L_chaff e | some m => L_real e m.bits.length) →
          k₂.length = (match x₂ with | none => L_chaff e | some m => L_real e m.bits.length) →
          enc x₁ k₁ r₁ = c₀ → enc x₂ k₂ r₂ = c₀ → IsPrefix k₁ k₂ → x₁ = x₂)) :
    sumQ (cut.map fun e =>
      (1 : Q) / Q.ofNat (2 ^ L_chaff e) +
      sumQ ((List.range (e.capBits + 1)).map fun ℓ => (1 : Q) / Q.ofNat (2 ^ (L_real e ℓ - ℓ)))) ≤
    Q.ofNat cut.length := by
  induction cut with
  | nil => simp [sumQ, Q.ofNat_zero]; exact Q.le_refl 0
  | cons e rest ih =>
    rcases hOnline e (List.mem_cons_self ..) with ⟨C, R, enc, c₀, hreach, hon⟩
    have hEdge := (online_cipher_elastic_kraft_converse e.capBits (L_chaff e) (L_real e) enc c₀
      (fun x => by cases x with | none => exact hreach none | some m => exact hreach (some m))
      (fun x₁ x₂ k₁ k₂ r₁ r₂ h1 h2 =>
        hon x₁ x₂ k₁ k₂ r₁ r₂
          (by cases x₁ with | none => exact h1 | some m => exact h1)
          (by cases x₂ with | none => exact h2 | some m => exact h2))).2
    have hRest := ih (fun e' he' => hOnline e' (List.mem_cons_of_mem e he'))
    simp only [List.map_cons, sumQ, List.length_cons, Q.ofNat_add, Q.ofNat_one]
    rw [Q.add_comm (Q.ofNat rest.length) 1]
    exact Q.add_le_add hEdge hRest

/--
  **MULTI-HOP BOTTLENECK SURVIVAL SEPARATION THEOREM (`mesh_bottleneck_survival_separation`)**:
  On ANY multi-hop QKD mesh `net` running `T` epochs, if:
    1. Every link `e ∈ net.links` satisfies `elasticBits e ≤ T * e.keyRatePerEpoch`, AND
    2. At least one bottleneck link `e* ∈ net.links` satisfies `T * e*.keyRatePerEpoch < detBits e*`,
  then:
    - **`ElasticMesh-QKD` SURVIVES ON EVERY LINK** (non-negative key surplus across the entire mesh!),
    - **Deterministic Opaque Mesh STARVES** on the bottleneck link `e*` (strict negative key deficit!),
    - Strictly fewer QKD bits are burned on the bottleneck (`elasticBits e* < detBits e*`).
-/
theorem mesh_bottleneck_survival_separation
    (net : QKDNetwork) (T : Nat)
    (elasticBits detBits : QKDLink → Nat)
    (hElasticAll : ∀ e ∈ net.links, elasticBits e ≤ T * e.keyRatePerEpoch)
    (eStar : QKDLink) (heStar : eStar ∈ net.links)
    (hDetStarves : T * eStar.keyRatePerEpoch < detBits eStar) :
    (∀ e ∈ net.links, (0 : Q) ≤ Q.ofNat (T * e.keyRatePerEpoch) - Q.ofNat (elasticBits e)) ∧
    (Q.ofNat (T * eStar.keyRatePerEpoch) - Q.ofNat (detBits eStar) < 0) ∧
    (elasticBits eStar < detBits eStar) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    exact Q.sub_nonneg.mpr (Q.ofNat_le_ofNat (hElasticAll e he))
  · have hlt : Q.ofNat (T * eStar.keyRatePerEpoch) < Q.ofNat (detBits eStar) := by
      change (T * eStar.keyRatePerEpoch : Int) * 1 < (detBits eStar : Int) * 1
      omega
    have hpos : (0 : Q) < Q.ofNat (detBits eStar) - Q.ofNat (T * eStar.keyRatePerEpoch) :=
      Q.sub_pos.mpr hlt
    have hneg_eq : -(Q.ofNat (detBits eStar) - Q.ofNat (T * eStar.keyRatePerEpoch)) =
        Q.ofNat (T * eStar.keyRatePerEpoch) - Q.ofNat (detBits eStar) := by
      rw [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm, ← Q.sub_eq_add_neg]
    rw [← hneg_eq]
    have hle0 := Q.neg_nonpos_of_nonneg (Q.le_of_lt hpos)
    apply Q.lt_iff_le_and_ne.mpr
    refine ⟨hle0, ?_⟩
    intro heq
    have h0 : Q.ofNat (detBits eStar) - Q.ofNat (T * eStar.keyRatePerEpoch) = 0 := by
      have := congrArg Neg.neg heq
      rwa [Q.neg_neg, Q.neg_zero] at this
    exact (Q.lt_iff_le_and_ne.mp hpos).2 h0.symm
  · have h1 := hElasticAll eStar heStar
    omega

/--
  **CONCRETE KERNEL-CHECKED 5-NODE HETEROGENEOUS METRO QKD MESH BOTTLENECK WITNESS**:
  Parameters from Lim et al. (PRA 2014) finite-size 3-intensity decoy-state BB84 (SNSPD 1.25 GHz,
  SMF-28 `0.20 dB/km`, `eps_sec = 1e-10`), `4096 B` (`32,768` b) wire cells at `20` epochs/sec
  (`50 ms`/epoch) over `T = 40` epochs (`2.0 s`):
    - Edge 1 (`20 km`): `1,169,870` bits/epoch minted
    - Edge 2 (`50 km`):   `281,052` bits/epoch minted
    - Edge 3 (`85 km`):    `51,189` bits/epoch minted
    - Edge 4 (`110 km`):   `13,806` bits/epoch minted  <- STARVES under Deterministic (`32,927` b/epoch)!
    - Edge 5 (`140 km`):    `1,326` bits/epoch minted  <- SEVERE BOTTLENECK (`53,040` b over 40 epochs)!
  Deterministic Opaque Mesh demands **`1,317,207` bits** on Edge 5 (`24.8×` over physical capacity!),
  whereas `ElasticMesh-QKD` (even carrying 2 real messages totaling `160 B` + `38` chaff cells + `127`b `r`)
  burns ONLY **`6,589` bits** (`200×` reduction on bottleneck, **`8×` surplus**)!
-/
theorem verified_metro_5node_bottleneck_survival :
    let T := 40
    let detPerEpoch := 32768 + 32 + 127   -- 32,927 bits/epoch on EVERY link!
    let detTotal := 127 + T * detPerEpoch -- 1,317,207 bits over 40 epochs
    let elasticBottleneck := 127 + (32 + 128 * 8 + 127) + (32 + 32 * 8 + 127) + 38 * (1 + 127)
    -- (1) Edge 4 (110 km) & Edge 5 (140 km) BOTH starve under Deterministic Opaque Mesh!
    T * 13806 < detTotal ∧
    T * 1326 < detTotal ∧
    -- (2) ElasticMesh-QKD survives Edge 5 (140 km bottleneck) with >8x safety margin!
    elasticBottleneck = 6589 ∧
    8 * elasticBottleneck < T * 1326 ∧
    -- (3) >199x key reduction on the 140 km bottleneck link!
    199 * elasticBottleneck < detTotal := by
  decide

/-! ### Part 4: Active-Adversary Anti-Tagging, Cross-Edge Swap & Replay Resistance (`F_{2^127-1}`) -/

/-- Option-A packed M127 Mesh AAD word 0: `epochId + 2^64 * edgeId` (`< 2^96 < 2^127 - 1`). -/
def packMeshAad0 (epochId edgeId : Nat) : Nat :=
  epochId + 2 ^ 64 * edgeId

/-- Option-A packed M127 Mesh AAD word 1: `slotSeq + 2^64 * hopIdx` (`< 2^80 < 2^127 - 1`). -/
def packMeshAad1 (slotSeq hopIdx : Nat) : Nat :=
  slotSeq + 2 ^ 64 * hopIdx

/-- Full M127 Mesh-AAD word list prepended before 15-byte wire payload chunks (`2 + k` words). -/
def meshAadFrameWords (epochId edgeId hopIdx slotSeq : Nat) (payloadWords : List Int) : List Int :=
  ((packMeshAad0 epochId edgeId : Nat) : Int) ::
  ((packMeshAad1 slotSeq hopIdx : Nat) : Int) ::
  payloadWords

/-- Both packed AAD words are strictly below certified Mersenne prime `2^127 - 1` (zero wrap!). -/
theorem mesh_aad_pack_lt_m127 (epochId edgeId hopIdx slotSeq : Nat)
    (hEp : epochId < 2 ^ 64) (hEd : edgeId < 2 ^ 32)
    (hHp : hopIdx < 2 ^ 16) (hSl : slotSeq < 2 ^ 64) :
    packMeshAad0 epochId edgeId < 2 ^ 127 - 1 ∧
    packMeshAad1 slotSeq hopIdx < 2 ^ 127 - 1 := by
  unfold packMeshAad0 packMeshAad1
  constructor <;> omega

/--
  **EXACT INJECTIVITY OF M127 MESH AAD TUPLE PACKING (`mesh_aad_pack_injective`)**:
  Distinct `(epochId, edgeId, hopIdx, slotSeq)` tuples ALWAYS map to distinct pairs in `F_{2^127-1}²`!
-/
theorem mesh_aad_pack_injective
    (e₁ ed₁ h₁ s₁ e₂ ed₂ h₂ s₂ : Nat)
    (he₁ : e₁ < 2 ^ 64) (he₂ : e₂ < 2 ^ 64)
    (hs₁ : s₁ < 2 ^ 64) (hs₂ : s₂ < 2 ^ 64)
    (h0 : packMeshAad0 e₁ ed₁ = packMeshAad0 e₂ ed₂)
    (h1 : packMeshAad1 s₁ h₁ = packMeshAad1 s₂ h₂) :
    e₁ = e₂ ∧ ed₁ = ed₂ ∧ h₁ = h₂ ∧ s₁ = s₂ := by
  unfold packMeshAad0 at h0
  unfold packMeshAad1 at h1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/--
  **MASTER ACTIVE-ADVERSARY MESH AAD REJECTION THEOREM OVER CERTIFIED `2^127 - 1`**:
  Whenever ANY coordinate of `(epochId, edgeId, hopIdx, slotSeq)` differs between an authentic
  hop cell and an injected/replayed/swapped cell, the certified Mersenne-127 Poly-MAC rejects
  the forgery with unconditional probability `≤ (payloadWords.length + 2) / (2^127 - 1)`!
-/
theorem mesh_aad_mismatch_rejected
    (e₁ ed₁ h₁ s₁ e₂ ed₂ h₂ s₂ : Nat)
    (he₁ : e₁ < 2 ^ 64) (hed₁ : ed₁ < 2 ^ 32) (hh₁ : h₁ < 2 ^ 16) (hs₁ : s₁ < 2 ^ 64)
    (he₂ : e₂ < 2 ^ 64) (hed₂ : ed₂ < 2 ^ 32) (hh₂ : h₂ < 2 ^ 16) (hs₂ : s₂ < 2 ^ 64)
    (hne : e₁ ≠ e₂ ∨ ed₁ ≠ ed₂ ∨ h₁ ≠ h₂ ∨ s₁ ≠ s₂)
    (payload₁ payload₂ : List Int) (hlen : payload₂.length = payload₁.length)
    (tag₁ tag₂ : Int) (htag₂0 : 0 ≤ tag₂) (htag₂p : tag₂ < ((2 ^ 127 - 1 : Nat) : Int)) :
    Q.ofNat (polyForgeryCount (2 ^ 127 - 1)
      (meshAadFrameWords e₁ ed₁ h₁ s₁ payload₁)
      (meshAadFrameWords e₂ ed₂ h₂ s₂ payload₂) tag₁ tag₂) / Q.ofNat (2 ^ 127 - 1) ≤
      Q.ofNat (payload₁.length + 2) / Q.ofNat (2 ^ 127 - 1) := by
  have hlt1 := mesh_aad_pack_lt_m127 e₁ ed₁ h₁ s₁ he₁ hed₁ hh₁ hs₁
  have hlt2 := mesh_aad_pack_lt_m127 e₂ ed₂ h₂ s₂ he₂ hed₂ hh₂ hs₂
  have hne_pack : packMeshAad0 e₁ ed₁ ≠ packMeshAad0 e₂ ed₂ ∨
                  packMeshAad1 s₁ h₁ ≠ packMeshAad1 s₂ h₂ := by
    by_cases hp0 : packMeshAad0 e₁ ed₁ = packMeshAad0 e₂ ed₂
    · right
      intro hp1
      have hinj := mesh_aad_pack_injective e₁ ed₁ h₁ s₁ e₂ ed₂ h₂ s₂ he₁ he₂ hs₁ hs₂ hp0 hp1
      rcases hne with h | h | h | h
      · exact h hinj.1
      · exact h hinj.2.1
      · exact h hinj.2.2.1
      · exact h hinj.2.2.2
    · exact Or.inl hp0
  exact aad_replay_reorder_m127_rejected
    (packMeshAad0 e₁ ed₁) (packMeshAad1 s₁ h₁)
    (packMeshAad0 e₂ ed₂) (packMeshAad1 s₂ h₂)
    hlt1.1 hlt1.2 hlt2.1 hlt2.2 hne_pack
    payload₁ payload₂ hlen tag₁ tag₂ htag₂0 htag₂p

/--
  **ANTI-CROSS-EDGE CELL SWAP THEOREM (`mesh_cross_edge_swap_rejected`)**:
  Splicing an authentic wire cell from directed edge `ed₁` onto a different directed edge
  `ed₂ ≠ ed₁` (even at the exact same epoch, hop phase, and slot!) fails certified M127
  verification with unconditional probability `≤ (k + 2) / (2^127 - 1)`!
-/
theorem mesh_cross_edge_swap_rejected
    (epochId ed₁ ed₂ hopIdx slotSeq : Nat)
    (hEp : epochId < 2 ^ 64) (hed₁ : ed₁ < 2 ^ 32) (hed₂ : ed₂ < 2 ^ 32)
    (hHp : hopIdx < 2 ^ 16) (hSl : slotSeq < 2 ^ 64)
    (hne : ed₁ ≠ ed₂)
    (payload₁ payload₂ : List Int) (hlen : payload₂.length = payload₁.length)
    (tag₁ tag₂ : Int) (htag₂0 : 0 ≤ tag₂) (htag₂p : tag₂ < ((2 ^ 127 - 1 : Nat) : Int)) :
    Q.ofNat (polyForgeryCount (2 ^ 127 - 1)
      (meshAadFrameWords epochId ed₁ hopIdx slotSeq payload₁)
      (meshAadFrameWords epochId ed₂ hopIdx slotSeq payload₂) tag₁ tag₂) / Q.ofNat (2 ^ 127 - 1) ≤
      Q.ofNat (payload₁.length + 2) / Q.ofNat (2 ^ 127 - 1) :=
  mesh_aad_mismatch_rejected epochId ed₁ hopIdx slotSeq epochId ed₂ hopIdx slotSeq
    hEp hed₁ hHp hSl hEp hed₂ hHp hSl (Or.inr (Or.inl hne))
    payload₁ payload₂ hlen tag₁ tag₂ htag₂0 htag₂p

/--
  **ANTI-TAGGING / CROSS-HOP PHASE SPLICE THEOREM (`mesh_cross_hop_tagging_rejected`)**:
  Splicing a wire cell from phase `h₁` into phase `h₂ ≠ h₁` fails certified M127 verification
  with unconditional probability `≤ (k + 2) / (2^127 - 1)`!
-/
theorem mesh_cross_hop_tagging_rejected
    (epochId edgeId h₁ h₂ slotSeq : Nat)
    (hEp : epochId < 2 ^ 64) (hEd : edgeId < 2 ^ 32)
    (hh₁ : h₁ < 2 ^ 16) (hh₂ : h₂ < 2 ^ 16) (hSl : slotSeq < 2 ^ 64)
    (hne : h₁ ≠ h₂)
    (payload₁ payload₂ : List Int) (hlen : payload₂.length = payload₁.length)
    (tag₁ tag₂ : Int) (htag₂0 : 0 ≤ tag₂) (htag₂p : tag₂ < ((2 ^ 127 - 1 : Nat) : Int)) :
    Q.ofNat (polyForgeryCount (2 ^ 127 - 1)
      (meshAadFrameWords epochId edgeId h₁ slotSeq payload₁)
      (meshAadFrameWords epochId edgeId h₂ slotSeq payload₂) tag₁ tag₂) / Q.ofNat (2 ^ 127 - 1) ≤
      Q.ofNat (payload₁.length + 2) / Q.ofNat (2 ^ 127 - 1) :=
  mesh_aad_mismatch_rejected epochId edgeId h₁ slotSeq epochId edgeId h₂ slotSeq
    hEp hEd hh₁ hSl hEp hEd hh₂ hSl (Or.inr (Or.inr (Or.inl hne)))
    payload₁ payload₂ hlen tag₁ tag₂ htag₂0 htag₂p

/--
  **ANTI-REPLAY & ANTI-CROSS-EPOCH SPLICE THEOREM (`mesh_replay_rejected`)**:
  Replaying or reordering a wire cell across epochs (`e₁ ≠ e₂`) or slots (`s₁ ≠ s₂`) on any
  mesh edge fails certified M127 verification with unconditional probability `≤ (k + 2) / (2^127 - 1)`!
-/
theorem mesh_replay_rejected
    (e₁ e₂ edgeId hopIdx s₁ s₂ : Nat)
    (he₁ : e₁ < 2 ^ 64) (he₂ : e₂ < 2 ^ 64) (hEd : edgeId < 2 ^ 32)
    (hHp : hopIdx < 2 ^ 16) (hs₁ : s₁ < 2 ^ 64) (hs₂ : s₂ < 2 ^ 64)
    (hne : e₁ ≠ e₂ ∨ s₁ ≠ s₂)
    (payload₁ payload₂ : List Int) (hlen : payload₂.length = payload₁.length)
    (tag₁ tag₂ : Int) (htag₂0 : 0 ≤ tag₂) (htag₂p : tag₂ < ((2 ^ 127 - 1 : Nat) : Int)) :
    Q.ofNat (polyForgeryCount (2 ^ 127 - 1)
      (meshAadFrameWords e₁ edgeId hopIdx s₁ payload₁)
      (meshAadFrameWords e₂ edgeId hopIdx s₂ payload₂) tag₁ tag₂) / Q.ofNat (2 ^ 127 - 1) ≤
      Q.ofNat (payload₁.length + 2) / Q.ofNat (2 ^ 127 - 1) := by
  have hne' : e₁ ≠ e₂ ∨ edgeId ≠ edgeId ∨ hopIdx ≠ hopIdx ∨ s₁ ≠ s₂ := by
    rcases hne with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
  exact mesh_aad_mismatch_rejected e₁ edgeId hopIdx s₁ e₂ edgeId hopIdx s₂
    he₁ hEd hHp hs₁ he₂ hEd hHp hs₂ hne'
    payload₁ payload₂ hlen tag₁ tag₂ htag₂0 htag₂p

/-! ### Part 5: End-to-End Composable Multi-Hop Mesh Security Bound (`m` Edges × `T` Epochs) -/

/--
  **END-TO-END COMPOSABLE MULTI-HOP MESH SECURITY BOUND (`mesh_composable_security_bound`)**:
  Explicit finite-size composable security theorem across ALL `m` directed QKD links and ALL
  `T` synchronous epochs, unifying:
    1. Per-edge QBER Chernoff Parameter Estimation soundness (`∑_{e < m} ε_PE(e)`),
    2. Global `T`-epoch × `m`-link passive adversary wire indistinguishability
       (`≤ 2 · T · ∑_{e < m} ε_PA(e)` — ZERO flow-correlation or topology leakage!),
    3. Per-edge multi-frame reusable-`r` certified Mersenne-127 Mesh-AAD Poly-MAC unforgeability
       (`≤ ∑_{e < m} (N_e · (k + 2)) / (2^127 - 1)`),
    4. Additive composable total security bound via triangle inequality:
         `∑_e Pr[PE_fail(e)] + Δ_TV(MeshWire(X₁), MeshWire(X₂)) + ∑_e Pr[AnyForgery(e)]`
         `  ≤ ∑_e ε_PE(e) + 2 · T · ∑_e ε_PA(e) + ∑_e (N_e · (k + 2)) / (2^127 - 1)`!
-/
theorem mesh_composable_security_bound
    {B k : Nat} (T m : Nat)
    -- Per-edge QBER parameter estimation
    (pEve mu epsPE : Fin m → Q) (mCheck kThresh : Fin m → Nat)
    (hp0 : ∀ e, 0 ≤ pEve e) (hp1 : ∀ e, pEve e ≤ 1)
    (hmu0 : ∀ e, 0 < mu e) (hmu1 : ∀ e, mu e ≤ 1)
    (hPE : ∀ e, (((1 - pEve e) + pEve e * mu e) ^ mCheck e) / (mu e ^ kThresh e) ≤ epsPE e)
    -- Per-edge × per-epoch QKD key quality (`tvDist ≤ epsPA e`)
    (K : Fin T → Fin m → BitDist (32 + B)) (epsPA : Fin m → Q)
    (hkeys : ∀ t e, tvDist (K t e) (uniformDist (32 + B)) ≤ epsPA e)
    (X₁ X₂ : Fin T → Fin m → Option (MeshPayload B))
    -- Per-edge active forgery attempts over certified `2^127 - 1` (each `≤ k + 2` AAD+payload words)
    (attempts : Fin m → List FrameForgeryAttempt)
    (hvalid : ∀ e, ∀ a ∈ attempts e, ValidForgeryAttempt (2 ^ 127 - 1) (k + 2) a) :
    -- (1) Aggregate QBER parameter-estimation failure bound across all `m` directed edges
    sumFinQ m (fun e => qberAcceptProb (pEve e) (mCheck e) (kThresh e)) ≤ sumFinQ m epsPE ∧
    -- (2) Global `T`-epoch × `m`-link passive traffic-analysis indistinguishability
    tvDist (meshMultiEpochWireDist T m K X₁) (meshMultiEpochWireDist T m K X₂) ≤
      Q.ofNat T * ((2 : Q) * sumFinQ m epsPA) ∧
    -- (3) Aggregate multi-edge reusable-`r` M127 Mesh-AAD forgery bound
    sumFinQ m (fun e => Q.ofNat (anyFrameForgeryCount (2 ^ 127 - 1) (attempts e)) / Q.ofNat (2 ^ 127 - 1)) ≤
      sumFinQ m (fun e => Q.ofNat ((attempts e).length * (k + 2)) / Q.ofNat (2 ^ 127 - 1)) ∧
    -- (4) COMPOSABLE MULTI-HOP MESH TOTAL SECURITY BOUND (TRIANGLE INEQUALITY)
    sumFinQ m (fun e => qberAcceptProb (pEve e) (mCheck e) (kThresh e)) +
      tvDist (meshMultiEpochWireDist T m K X₁) (meshMultiEpochWireDist T m K X₂) +
      sumFinQ m (fun e => Q.ofNat (anyFrameForgeryCount (2 ^ 127 - 1) (attempts e)) / Q.ofNat (2 ^ 127 - 1)) ≤
      sumFinQ m epsPE +
        Q.ofNat T * ((2 : Q) * sumFinQ m epsPA) +
        sumFinQ m (fun e => Q.ofNat ((attempts e).length * (k + 2)) / Q.ofNat (2 ^ 127 - 1)) := by
  have h1 : sumFinQ m (fun e => qberAcceptProb (pEve e) (mCheck e) (kThresh e)) ≤ sumFinQ m epsPE :=
    sumFinQ_le _ _ (fun e => Q.le_trans (chernoff_qber_lower_tail (hp0 e) (hp1 e) (hmu0 e) (hmu1 e) (mCheck e) (kThresh e)) (hPE e))
  have h2 := mesh_multi_epoch_global_indistinguishability T m K epsPA hkeys X₁ X₂
  have h3 : sumFinQ m (fun e => Q.ofNat (anyFrameForgeryCount (2 ^ 127 - 1) (attempts e)) / Q.ofNat (2 ^ 127 - 1)) ≤
      sumFinQ m (fun e => Q.ofNat ((attempts e).length * (k + 2)) / Q.ofNat (2 ^ 127 - 1)) :=
    sumFinQ_le _ _ (fun e => multiframe_m127_unforgeable (attempts e) (hvalid e))
  exact ⟨h1, h2, h3, Q.add_le_add (Q.add_le_add h1 h2) h3⟩

/-! ### Part 6: Cross-Module Refinement & Constant-Time Integration with `VerifiedQKD.VerifiedCodegen` -/

/-- Helper: disjoint-bit bitwise OR equals addition (`a < 2^k → a ||| (b * 2^k) = a + b * 2^k`). -/
private theorem nat_or_mul_two_pow_eq_add (k a b : Nat) (ha : a < 2 ^ k) :
    a ||| (b * 2 ^ k) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hik : i < k
  · have hmul_bit : Nat.testBit (b * 2 ^ k) i = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hsplit : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hik)]
      rw [hsplit, ← Nat.mul_assoc, Nat.mul_comm b (2 ^ i), Nat.mul_assoc,
          Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
      have hge1 : 1 ≤ k - i := by omega
      have h2dvd : 2 ∣ 2 ^ (k - i) := by
        have : k - i = (k - i - 1) + 1 := by omega
        rw [this, Nat.pow_succ]
        exact Nat.dvd_mul_left 2 _
      rcases h2dvd with ⟨q, hq⟩
      rw [hq, ← Nat.mul_assoc]
      have hev : b * 2 * q = 2 * (b * q) := by rw [Nat.mul_comm b 2, Nat.mul_assoc]
      rw [hev, Nat.and_comm, Nat.and_one_is_mod, Nat.mul_mod_right]
      rfl
    have hsum_bit : Nat.testBit (a + b * 2 ^ k) i = Nat.testBit a i := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hsplit : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hik)]
      rw [hsplit, ← Nat.mul_assoc, Nat.mul_comm b (2 ^ i), Nat.mul_assoc,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
      have hge1 : 1 ≤ k - i := by omega
      have h2dvd : 2 ∣ 2 ^ (k - i) := by
        have : k - i = (k - i - 1) + 1 := by omega
        rw [this, Nat.pow_succ]
        exact Nat.dvd_mul_left 2 _
      rcases h2dvd with ⟨q, hq⟩
      rw [hq, ← Nat.mul_assoc]
      have hev : b * 2 * q = 2 * (b * q) := by rw [Nat.mul_comm b 2, Nat.mul_assoc]
      rw [hev, Nat.and_comm 1 (a / 2 ^ i + 2 * (b * q)), Nat.and_one_is_mod,
          Nat.and_comm 1 (a / 2 ^ i), Nat.and_one_is_mod, Nat.add_mul_mod_self_left]
    rw [hmul_bit, Bool.or_false, hsum_bit]
  · have ha_bit : Nat.testBit a i = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.div_eq_of_lt (by omega)]
      rfl
    have hsum_bit : Nat.testBit (a + b * 2 ^ k) i = Nat.testBit (b * 2 ^ k) i := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hsplit : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hsplit, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
          Nat.div_eq_of_lt ha, Nat.zero_add,
          Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
    rw [ha_bit, Bool.false_or, hsum_bit]

/-- Bit-exact equality between `MeshOpaque.encodeMeshHeader` and `VerifiedCodegen.packMeshHeader32`. -/
theorem packMeshHeader32_eq_encodeMeshHeader (h : MeshHeader) :
    (packMeshHeader32
      (if h.isReal then 1 else 0)
      (UInt64.ofNat h.nextHopId)
      (UInt64.ofNat h.ttl)
      (UInt64.ofNat h.msgLen)).toNat = encodeMeshHeader h := by
  have hN := h.hNext
  have hT := h.hTtl
  have hL := h.hLen
  unfold packMeshHeader32 encodeMeshHeader
  rw [UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or]
  have hf : ((if h.isReal then (1 : UInt64) else 0) &&& 1).toNat = if h.isReal then 1 else 0 := by
    cases h.isReal <;> decide
  have hofNat : ∀ n : Nat, n < 2 ^ 64 → (UInt64.ofNat n).toNat = n := by
    intro n hn
    change (BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hn
  have hnh : (((UInt64.ofNat h.nextHopId &&& 0x7F) <<< (1 : UInt64))).toNat = h.nextHopId * 2 ^ 1 := by
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_and]
    have hm : (0x7F : UInt64).toNat = 2 ^ 7 - 1 := rfl
    have hsh : ((1 : UInt64).toNat % 64) = 1 := rfl
    rw [hm, hsh, hofNat h.nextHopId (by omega), Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt hN, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have httl : (((UInt64.ofNat h.ttl &&& 0xF) <<< (8 : UInt64))).toNat = h.ttl * 2 ^ 8 := by
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_and]
    have hm : (0xF : UInt64).toNat = 2 ^ 4 - 1 := rfl
    have hsh : ((8 : UInt64).toNat % 64) = 8 := rfl
    rw [hm, hsh, hofNat h.ttl (by omega), Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt hT, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hml : (((UInt64.ofNat h.msgLen &&& 0xFFFFF) <<< (12 : UInt64))).toNat = h.msgLen * 2 ^ 12 := by
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_and]
    have hm : (0xFFFFF : UInt64).toNat = 2 ^ 20 - 1 := rfl
    have hsh : ((12 : UInt64).toNat % 64) = 12 := rfl
    rw [hm, hsh, hofNat h.msgLen (by omega), Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt hL, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [hf, hnh, httl, hml]
  have hbit_lt : (if h.isReal then 1 else 0) < 2 ^ 1 := by cases h.isReal <;> simp
  have hstep1 : (if h.isReal then 1 else 0) ||| (h.nextHopId * 2 ^ 1) =
      (if h.isReal then 1 else 0) + h.nextHopId * 2 ^ 1 :=
    nat_or_mul_two_pow_eq_add 1 _ _ hbit_lt
  rw [hstep1]
  have hstep2 : ((if h.isReal then 1 else 0) + h.nextHopId * 2 ^ 1) ||| (h.ttl * 2 ^ 8) =
      ((if h.isReal then 1 else 0) + h.nextHopId * 2 ^ 1) + h.ttl * 2 ^ 8 :=
    nat_or_mul_two_pow_eq_add 8 _ _ (by omega)
  rw [hstep2]
  have hstep3 : (((if h.isReal then 1 else 0) + h.nextHopId * 2 ^ 1) + h.ttl * 2 ^ 8) ||| (h.msgLen * 2 ^ 12) =
      (((if h.isReal then 1 else 0) + h.nextHopId * 2 ^ 1) + h.ttl * 2 ^ 8) + h.msgLen * 2 ^ 12 :=
    nat_or_mul_two_pow_eq_add 12 _ _ (by omega)
  rw [hstep3]
  omega

/-- Exact definitional alignment of M127 Mesh AAD packing between `MeshOpaque` and `VerifiedCodegen`. -/
theorem mesh_aad_eq_codegen_aad (epochId edgeId hopIdx slotSeq : Nat) :
    packMeshAad0 epochId edgeId = meshAadWord0 epochId edgeId ∧
    packMeshAad1 slotSeq hopIdx = meshAadWord1 slotSeq hopIdx :=
  ⟨rfl, rfl⟩

/--
  **CROSS-MODULE REFINEMENT & CONSTANT-TIME INTEGRATION THEOREM (`mesh_hop_refines_verified_ct_codegen`)**:
  Machine-checked bridge connecting `MeshOpaque`'s multi-hop anonymous protocol directly to
  `VerifiedQKD.VerifiedCodegen`'s constant-time IR and emitted C11 kernel (`libverified_qkd_v3.dylib`):
    1. **Bit-Exact Header Refinement & Lossless CT Round-Trip**:
       For any real `MeshHeader` (`h.isReal = true`), encrypting via `ir_mesh_header_mask_ct` and
       decrypting via `ir_mesh_header_unmask_ct` (with `tagOk = 1`) recovers `encodeMeshHeader h`,
       so `decodeMeshHeader` restores `h` identically; on forged MAC (`tagOk = 0`) or chaff
       (`isReal = 0`), unmasking returns `0` with empty leakage trace `[]`!
    2. **Exact 1-Bit Chaff CT Masking**:
       On chaff (`isReal = 0`), `ir_mesh_header_mask_ct` outputs `(kHdr &&& 1) ||| (rHdr &&& 0xFFFFFFFE)`
       (consuming ONLY 1 shared QKD bit + 31 local QRNG bits!) with empty leakage trace `[]`.
    3. **Certified Constant-Time Non-Interference Across All Per-Hop Kernels**:
       Every per-hop primitive (`ir_mesh_header_mask_ct`, `ir_mesh_header_unmask_ct`,
       `ir_elastic_byte_select_ct`, `ir_elastic_byte_decrypt_ct`, `ir_m127_fma`) satisfies
       `checkCTProg = true`, and therefore `ct_noninterference` guarantees identical hardware
       leakage traces across ANY pair of public-equivalent secret states `(st₁, st₂)`!
    4. **Certified M127 Mesh-AAD FMA Refinement**:
       `packMeshAad0/1` match `meshAadWord0/1` definitionally, remain `< 2^127 - 1`, and
       `ir_m127_fma` refines `FastMersenne.mersenne127Fma` bit-for-bit with empty leakage trace `[]`.
-/
theorem mesh_hop_refines_verified_ct_codegen
    (h : MeshHeader) (hreal : h.isReal = true)
    (kHdr rHdr : UInt64)
    -- Any public-equivalent states for CT non-interference of header masking & M127 FMA
    (stH₁ stH₂ : CTState) (hpubH : pubEq (initTaintEnv ir_mesh_header_mask_ct.params) stH₁ stH₂)
    (stF₁ stF₂ : CTState) (hpubF : pubEq (initTaintEnv ir_m127_fma.params) stF₁ stF₂)
    -- Any valid M127 field elements for per-hop AAD MAC step
    (w r acc : U128Limbs) (hw : w.toNat < M127) (hr : r.toNat < M127) (hacc : acc.toNat < M127) :
    -- (1) Real header mask -> unmask round-trips cleanly back to `MeshOpaque.decodeMeshHeader` = `h`
    let nh := UInt64.ofNat h.nextHopId
    let tl := UInt64.ofNat h.ttl
    let ml := UInt64.ofNat h.msgLen
    let ctReal := meshHeaderMaskU64 1 nh tl ml kHdr rHdr
    let stDecOk := ((CTState.empty.setVar "hdr_ct" (.v64 ctReal)).setVar "k_hdr" (.v64 kHdr)).setVar "tag_ok" (.v64 1)
    let stDecBad := ((CTState.empty.setVar "hdr_ct" (.v64 ctReal)).setVar "k_hdr" (.v64 kHdr)).setVar "tag_ok" (.v64 0)
    decodeMeshHeader (evalProgResult ir_mesh_header_unmask_ct stDecOk).as64.toNat = h ∧
    (evalProgResult ir_mesh_header_unmask_ct stDecBad) = .v64 0 ∧
    -- (2) Chaff header masking uses ONLY 1 shared QKD bit (`kHdr &&& 1`) + 31 local QRNG bits
    evalProgLeak ir_mesh_header_mask_ct (mkMeshHeaderMaskState 0 nh tl ml kHdr rHdr) =
      (.v64 ((kHdr &&& 1) ||| (rHdr &&& 0xFFFFFFFE)), []) ∧
    -- (3) Proven CT non-interference (identical leakage traces for arbitrary secrets!)
    (evalProgLeak ir_mesh_header_mask_ct stH₁).2 = (evalProgLeak ir_mesh_header_mask_ct stH₂).2 ∧
    (evalProgLeak ir_m127_fma stF₁).2 = (evalProgLeak ir_m127_fma stF₂).2 ∧
    checkCTProg ir_mesh_header_unmask_ct = true ∧
    checkCTProg ir_elastic_byte_select_ct = true ∧
    checkCTProg ir_elastic_byte_decrypt_ct = true ∧
    -- (4) M127 FMA IR refines `FastMersenne.mersenne127Fma` with zero leakage trace
    (let stM := ((CTState.empty.setVar "w" (.v128 w)).setVar "r" (.v128 r)).setVar "acc" (.v128 acc)
     (evalProgLeak ir_m127_fma stM).1.as128.toNat = mersenne127Fma w.toNat r.toNat acc.toNat ∧
     (evalProgLeak ir_m127_fma stM).2 = []) := by
  dsimp only
  have hrt := ir_mesh_header_roundtrip 1 (UInt64.ofNat h.nextHopId) (UInt64.ofNat h.ttl)
    (UInt64.ofNat h.msgLen) kHdr rHdr 1
  have hrtBad := ir_mesh_header_roundtrip 1 (UInt64.ofNat h.nextHopId) (UInt64.ofNat h.ttl)
    (UInt64.ofNat h.msgLen) kHdr rHdr 0
  have hdecOk :
      evalProgResult ir_mesh_header_unmask_ct
        (((CTState.empty.setVar "hdr_ct" (.v64 (meshHeaderMaskU64 1 (UInt64.ofNat h.nextHopId)
          (UInt64.ofNat h.ttl) (UInt64.ofNat h.msgLen) kHdr rHdr))).setVar "k_hdr" (.v64 kHdr)).setVar "tag_ok" (.v64 1)) =
      .v64 (packMeshHeader32 1 (UInt64.ofNat h.nextHopId) (UInt64.ofNat h.ttl) (UInt64.ofNat h.msgLen)) :=
    hrt.2.2.2 (by decide) (by decide)
  have hdecBad :
      evalProgResult ir_mesh_header_unmask_ct
        (((CTState.empty.setVar "hdr_ct" (.v64 (meshHeaderMaskU64 1 (UInt64.ofNat h.nextHopId)
          (UInt64.ofNat h.ttl) (UInt64.ofNat h.msgLen) kHdr rHdr))).setVar "k_hdr" (.v64 kHdr)).setVar "tag_ok" (.v64 0)) =
      .v64 0 :=
    hrtBad.2.1 (by decide)
  have hpack := packMeshHeader32_eq_encodeMeshHeader h
  rw [hreal] at hpack
  simp only [↓reduceIte] at hpack
  have hchaff := ir_mesh_header_mask_ct_chaff 0 (UInt64.ofNat h.nextHopId) (UInt64.ofNat h.ttl)
    (UInt64.ofNat h.msgLen) kHdr rHdr (by decide)
  have hfma := ir_m127_fma_eq_mersenne127Fma w r acc hw hr hacc
  refine ⟨?_, hdecBad, ?_, ?_, ?_, ir_mesh_header_unmask_ct_ct, ir_elastic_byte_select_ct_ct,
          ir_elastic_byte_decrypt_ct_ct, hfma.1, hfma.2.2.2⟩
  · rw [hdecOk]
    dsimp only [CTVal.as64]
    rw [hpack, decode_encode_meshHeader]
  · exact Prod.ext hchaff.1 hchaff.2
  · exact ct_noninterference ir_mesh_header_mask_ct ir_mesh_header_mask_ct_ct stH₁ stH₂ hpubH
  · exact ct_noninterference ir_m127_fma ir_m127_fma_ct stF₁ stF₂ hpubF

end MeshOpaque
end VerifiedQKD
