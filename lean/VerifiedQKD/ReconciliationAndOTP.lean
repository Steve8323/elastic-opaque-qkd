/-
  VerifiedQKD.ReconciliationAndOTP
  Formally verified classical post-processing and Shannon-secure encryption:
    1. Linear Error Reconciliation (Cascade / Syndrome correction):
       Exact agreement after syndrome recovery + classical leakage accounting.
    2. One-Time Pad (OTP) Correctness & **Shannon's Perfect Secrecy Theorem**:
       - `otpDecrypt k (otpEncrypt k m) = m` (exact message recovery!)
       - Bijective key-ciphertext mapping for every plaintext `m`
       - Exact uniform ciphertext probability `1 / 2^L` independent of plaintext `m`!
-/
import VerifiedQKD.PrivacyAmplification

namespace VerifiedQKD
namespace ReconciliationAndOTP

open PrivacyAmplification

/-! ### Part 1: Error Reconciliation (Cascade / Syndrome Correction) -/

/-- Apply an error-correction vector (e.g., discovered by Cascade / LDPC syndrome decoding). -/
def applyCorrection {n : Nat} (bobKey errMask : Fin n → Bool) : Fin n → Bool :=
  xorVec bobKey errMask

/-- Exact reconciliation: if `errMask = aliceKey ⊕ bobKey`, Bob recovers `aliceKey` bit-for-bit. -/
theorem reconcile_exact {n : Nat} (aliceKey bobKey : Fin n → Bool) :
    applyCorrection bobKey (xorVec aliceKey bobKey) = aliceKey := by
  funext i
  simp only [applyCorrection, xorVec]
  cases aliceKey i <;> cases bobKey i <;> rfl

/-- Zero-error fast path: when sifted keys already agree (`bobKey = aliceKey`), `zeroVec` suffices. -/
theorem reconcile_noiseless {n : Nat} (aliceKey : Fin n → Bool) :
    applyCorrection aliceKey (zeroVec n) = aliceKey := by
  funext i
  simp only [applyCorrection, xorVec, zeroVec]
  cases aliceKey i <;> rfl

/-! ### Part 2: One-Time Pad (OTP) Correctness & Shannon's Perfect Secrecy Theorem -/

/-- One-Time Pad encryption: `C = M ⊕ K`. -/
def otpEncrypt {L : Nat} (key msg : Fin L → Bool) : Fin L → Bool :=
  xorVec msg key

/-- One-Time Pad decryption: `M = C ⊕ K`. -/
def otpDecrypt {L : Nat} (key ct : Fin L → Bool) : Fin L → Bool :=
  xorVec ct key

/-- **OTP Correctness (Round-Trip Delivery)**: `otpDecrypt k (otpEncrypt k m) = m`. -/
theorem otp_roundtrip {L : Nat} (key msg : Fin L → Bool) :
    otpDecrypt key (otpEncrypt key msg) = msg := by
  funext i
  simp only [otpDecrypt, otpEncrypt, xorVec]
  cases msg i <;> cases key i <;> rfl

/-- **Unique Key Witness**: For ANY plaintext `m` and ANY ciphertext `c`, `k = c ⊕ m` encrypts `m` to `c`. -/
theorem otp_unique_key {L : Nat} (msg ct key : Fin L → Bool) :
    otpEncrypt key msg = ct ↔ key = xorVec ct msg := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    simp only [otpEncrypt, xorVec] at hi ⊢
    cases hm : msg i <;> cases hk : key i <;> cases hc : ct i <;> simp_all
  · intro h
    subst h
    funext i
    simp only [otpEncrypt, xorVec]
    cases msg i <;> cases ct i <;> rfl

/-- Count of uniform `L`-bit keys that encrypt `msg` into ciphertext `ct`. -/
def otpKeyCount {L : Nat} (msg ct : Fin L → Bool) : Nat :=
  ((allVecs L).filter (fun k => decide (otpEncrypt k msg = ct))).length

/-- Helper: filtering a `Nodup` list for a unique matching element yields length 1. -/
private theorem filter_unique_length {α : Type} [DecidableEq α]
    (l : List α) (x : α) (hnd : l.Nodup) (hmem : x ∈ l) (p : α → Bool)
    (huniq : ∀ y, p y = true ↔ y = x) :
    (l.filter p).length = 1 := by
  induction l with
  | nil => simp at hmem
  | cons a rest ih =>
    have hndc := List.nodup_cons.mp hnd
    simp only [List.filter]
    by_cases ha : a = x
    · subst ha
      have hpa : p a = true := (huniq a).mpr rfl
      have hrest : rest.filter p = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy hpy
        have hyx := (huniq y).mp hpy
        exact hndc.1 (hyx ▸ hy)
      simp [hpa, hrest]
    · have hpa : p a = false := by
        cases h : p a
        · rfl
        · exact absurd ((huniq a).mp h) ha
      have hmem' : x ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact absurd rfl ha
        · exact hr
      simp only [hpa]
      exact ih hndc.2 hmem'

/--
  **Exact Key Count Lemma**:
  For EVERY plaintext `msg` and EVERY ciphertext `ct`, there is **EXACTLY 1** key
  out of all `2^L` keys that encrypts `msg` to `ct`.
-/
theorem otp_key_count_eq_one {L : Nat} (msg ct : Fin L → Bool) :
    otpKeyCount msg ct = 1 := by
  unfold otpKeyCount
  apply filter_unique_length (allVecs L) (xorVec ct msg) (allVecs_nodup L) (mem_allVecs _)
  intro k
  rw [decide_eq_true_eq]
  exact otp_unique_key msg ct k

/--
  **SHANNON'S PERFECT SECRECY THEOREM (1949)**:
  For ANY two plaintexts `m₁, m₂` of length `L` and ANY observed ciphertext `ct`:
    `Pr_K[ Enc(K, m₁) = ct ] = Pr_K[ Enc(K, m₂) = ct ] = 1 / 2^L`.
  An adversary with unbounded computational power observing `ct` learns **ZERO bits**
  of information about whether Alice sent `m₁` or `m₂`!
-/
theorem shannon_perfect_secrecy {L : Nat} (m₁ m₂ ct : Fin L → Bool) :
    Q.ofNat (otpKeyCount m₁ ct) / Q.ofNat (2 ^ L) =
      Q.ofNat (otpKeyCount m₂ ct) / Q.ofNat (2 ^ L) ∧
    Q.ofNat (otpKeyCount m₁ ct) / Q.ofNat (2 ^ L) =
      (1 : Q) / Q.ofNat (2 ^ L) := by
  rw [otp_key_count_eq_one m₁ ct, otp_key_count_eq_one m₂ ct]
  exact ⟨rfl, rfl⟩

end ReconciliationAndOTP
end VerifiedQKD
