/-
  VerifiedQKD.Audit
  Complete kernel axiom audit for every flagship theorem in VerifiedQKD.
  Every `#print axioms` below must report ONLY standard Lean 4 kernel axioms
  (`propext`, `Classical.choice`, `Quot.sound`) — ZERO `sorryAx`, ZERO custom axioms.
-/
import VerifiedQKD.EndToEnd
import VerifiedQKD.OpaqueFrame
import VerifiedQKD.CompactOpaque
import VerifiedQKD.LeftoverHash
import VerifiedQKD.FiniteKeyConcentration
import VerifiedQKD.VerifiedReconciliation
import VerifiedQKD.ComposableSecurity
import VerifiedQKD.Engine
import VerifiedQKD.ElasticOpaque
import VerifiedQKD.MersennePrimes
import VerifiedQKD.FastMersenne
import VerifiedQKD.ResilientElastic
import VerifiedQKD.CodegenIR
import VerifiedQKD.VerifiedCodegen
import VerifiedQKD.MeshOpaque

#print axioms VerifiedQKD.nat_sq_ne_two_mul_sq
#print axioms VerifiedQKD.QSqrt2.fieldNorm_ne_zero
#print axioms VerifiedQKD.Quantum.bb84_matching_basis_prob
#print axioms VerifiedQKD.Quantum.bb84_mismatched_basis_prob
#print axioms VerifiedQKD.Quantum.no_cloning_general
#print axioms VerifiedQKD.Quantum.no_cloning_bb84
#print axioms VerifiedQKD.Quantum.info_disturbance_tradeoff
#print axioms VerifiedQKD.BB84Attack.intercept_resend_qber_quarter
#print axioms VerifiedQKD.BB84Attack.undetected_prob_25_lt_one_thousandth
#print axioms VerifiedQKD.BB84Attack.undetected_prob_50_lt_one_millionth
#print axioms VerifiedQKD.LossyChannel.pns_breaks_duplicate_pulse
#print axioms VerifiedQKD.LossyChannel.pns_every_detected_photon_compromised
#print axioms VerifiedQKD.LossyChannel.unique_photons_prevent_pns
#print axioms VerifiedQKD.LossyChannel.pns_fails_on_unique_photons
#print axioms VerifiedQKD.LossyChannel.lossy_sifting_exact_agreement
#print axioms VerifiedQKD.LossyChannel.lost_photon_does_not_affect_sifted_key
#print axioms VerifiedQKD.LossyChannel.gllp_unique_photons_positive_under_arbitrary_loss
#print axioms VerifiedQKD.LossyChannel.gllp_50pct_loss_unique_photons
#print axioms VerifiedQKD.LossyChannel.gllp_50pct_loss_noiseless_rate
#print axioms VerifiedQKD.LossyChannel.gllp_duplicates_collapse_under_pns
#print axioms VerifiedQKD.LossyChannel.pns_tagged_eq_one_when_loss_exceeds_single_margin
#print axioms VerifiedQKD.PrivacyAmplification.toeplitz_target_count
#print axioms VerifiedQKD.PrivacyAmplification.toeplitz_collision_count
#print axioms VerifiedQKD.PrivacyAmplification.toeplitz_two_universal
#print axioms VerifiedQKD.ReconciliationAndOTP.reconcile_exact
#print axioms VerifiedQKD.ReconciliationAndOTP.otp_roundtrip
#print axioms VerifiedQKD.ReconciliationAndOTP.shannon_perfect_secrecy
#print axioms VerifiedQKD.EndToEnd.end_to_end_lossy_qkd_delivery
#print axioms VerifiedQKD.EndToEnd.verified_100_photons_50_lost_delivers_QKD
-- Innovation: OpaqueFrame-QKD (Optimal Length/Category/Activity Hiding + IT-MAC)
#print axioms VerifiedQKD.OpaqueFrame.standard_otp_leaks_length
#print axioms VerifiedQKD.OpaqueFrame.standard_otp_malleable
#print axioms VerifiedQKD.OpaqueFrame.length_hiding_frame_lower_bound
#print axioms VerifiedQKD.OpaqueFrame.opaque_frame_with_chaff_lower_bound
#print axioms VerifiedQKD.OpaqueFrame.decode_encode_opaque
#print axioms VerifiedQKD.OpaqueFrame.encode_decode_opaque
#print axioms VerifiedQKD.OpaqueFrame.opaque_roundtrip
#print axioms VerifiedQKD.OpaqueFrame.opaque_frame_perfect_indistinguishability
#print axioms VerifiedQKD.OpaqueFrame.opaque_stream_roundtrip
#print axioms VerifiedQKD.OpaqueFrame.opaque_stream_unique_key
#print axioms VerifiedQKD.OpaqueFrame.auth_opaque_roundtrip
#print axioms VerifiedQKD.OpaqueFrame.cw_toeplitz_mac_tag_uniform
#print axioms VerifiedQKD.OpaqueFrame.cw_toeplitz_mac_unforgeable
#print axioms VerifiedQKD.OpaqueFrame.verified_opaque_four_categories
-- Innovation Part 2: CompactOpaque-QKD (Lower Bounds + F_p Root Bound + Horner Poly-MAC)
#print axioms VerifiedQKD.CompactOpaque.shannon_key_length_lower_bound
#print axioms VerifiedQKD.CompactOpaque.mac_impersonation_lower_bound
#print axioms VerifiedQKD.CompactOpaque.nat_bezout
#print axioms VerifiedQKD.CompactOpaque.isPrime_of_trial_div
#print axioms VerifiedQKD.CompactOpaque.isPrime_65521
#print axioms VerifiedQKD.CompactOpaque.poly_factor_remainder
#print axioms VerifiedQKD.CompactOpaque.poly_roots_le_deg
#print axioms VerifiedQKD.CompactOpaque.poly_mac_tag_uniform
#print axioms VerifiedQKD.CompactOpaque.poly_mac_forgery_count_le
#print axioms VerifiedQKD.CompactOpaque.poly_mac_unforgeable
#print axioms VerifiedQKD.CompactOpaque.compact_opaque_roundtrip
#print axioms VerifiedQKD.CompactOpaque.compact_opaque_key_savings
#print axioms VerifiedQKD.CompactOpaque.compact_opaque_strictly_fewer_key_bits
#print axioms VerifiedQKD.CompactOpaque.verified_compact_opaque_65521
-- Path A: Classical Leftover Hash Lemma, Finite-Key Chernoff, Cascade EC & Composable Security
#print axioms VerifiedQKD.Q.cauchy_schwarz_sumQ
#print axioms VerifiedQKD.LeftoverHash.toeplitz_l2_deviation_le
#print axioms VerifiedQKD.LeftoverHash.leftover_hash_lemma_toeplitz
#print axioms VerifiedQKD.LeftoverHash.collProb_le_of_min_entropy
#print axioms VerifiedQKD.LeftoverHash.leftover_hash_with_ec_leakage
#print axioms VerifiedQKD.FiniteKeyConcentration.bernoulli_mgf_exact
#print axioms VerifiedQKD.FiniteKeyConcentration.binomProb_sum_one
#print axioms VerifiedQKD.FiniteKeyConcentration.chernoff_qber_lower_tail
#print axioms VerifiedQKD.FiniteKeyConcentration.qber_soundness_200_check_bits
#print axioms VerifiedQKD.FiniteKeyConcentration.qber_soundness_500_check_bits
#print axioms VerifiedQKD.VerifiedReconciliation.listParity_xor_eq_hamming_mod2
#print axioms VerifiedQKD.VerifiedReconciliation.binaryLocate_correct
#print axioms VerifiedQKD.VerifiedReconciliation.binaryLocate_leak_le_log2
#print axioms VerifiedQKD.VerifiedReconciliation.reconcileBlock_strictly_reduces
#print axioms VerifiedQKD.VerifiedReconciliation.reconcileBlock_exact_le_one_error
#print axioms VerifiedQKD.VerifiedReconciliation.reconcilePass_monotonic
#print axioms VerifiedQKD.VerifiedReconciliation.reconcilePass_exact_sparse
#print axioms VerifiedQKD.VerifiedReconciliation.reconcileCascade_monotonic
#print axioms VerifiedQKD.VerifiedReconciliation.verified_cascade_fixes_paired_errors
#print axioms VerifiedQKD.ComposableSecurity.tvDist_triangle
#print axioms VerifiedQKD.ComposableSecurity.tvDist_data_processing
#print axioms VerifiedQKD.ComposableSecurity.imperfect_key_opaque_indistinguishable
#print axioms VerifiedQKD.ComposableSecurity.avg_seed_tvDist_eq_toeplitzTVDist
#print axioms VerifiedQKD.ComposableSecurity.multi_frame_pads_hide_r
#print axioms VerifiedQKD.ComposableSecurity.multi_frame_poly_mac_count_le
#print axioms VerifiedQKD.ComposableSecurity.multi_frame_poly_mac_unforgeable
#print axioms VerifiedQKD.ComposableSecurity.composable_qkd_compact_opaque_security
#print axioms VerifiedQKD.Engine.polyEvalMod_eq_polyEval_mod
#print axioms VerifiedQKD.Engine.polyMacMod_eq_polyMac
#print axioms VerifiedQKD.Engine.fastHornerMac_eq_polyMac
-- Frontier Innovation 1: ElasticOpaque-QKD (Kraft Inequality, Elastic Lower Bound, 1-Bit Chaff & Fiber Survival)
#print axioms VerifiedQKD.ElasticOpaque.kraft_inequality_prefix_free
#print axioms VerifiedQKD.ElasticOpaque.randomized_per_length_key_lower_bound
#print axioms VerifiedQKD.ElasticOpaque.elastic_kraft_key_lower_bound
#print axioms VerifiedQKD.ElasticOpaque.online_cipher_elastic_kraft_converse
#print axioms VerifiedQKD.ElasticOpaque.decode_encode_natBits
#print axioms VerifiedQKD.ElasticOpaque.elastic_opaque_roundtrip
#print axioms VerifiedQKD.ElasticOpaque.flatten_elasticEncrypt_eq_otp
#print axioms VerifiedQKD.ElasticOpaque.elastic_opaque_exact_indistinguishability
#print axioms VerifiedQKD.ElasticOpaque.elastic_opaque_imperfect_key_indistinguishable
#print axioms VerifiedQKD.ElasticOpaque.elastic_chaff_saves_B_bits
#print axioms VerifiedQKD.ElasticOpaque.elastic_real_saves_bits
#print axioms VerifiedQKD.ElasticOpaque.elastic_qkd_fiber_survival_separation
#print axioms VerifiedQKD.ElasticOpaque.verified_elastic_4kb_bursty_savings
-- Frontier Innovation 2: Zero-Division Mersenne 2^61-1 / 2^127-1 & 4-Way / 8-Way ILP Horner
#print axioms VerifiedQKD.FastMersenne.mersenne_split_mod
#print axioms VerifiedQKD.FastMersenne.mersenneCondSub_eq_mod
#print axioms VerifiedQKD.FastMersenne.mersenne61_fma_exact
#print axioms VerifiedQKD.FastMersenne.polyEval_split4
#print axioms VerifiedQKD.FastMersenne.horner4HashMod_eq_polyHash
#print axioms VerifiedQKD.FastMersenne.horner4Mac_eq_polyMac
#print axioms VerifiedQKD.FastMersenne.mersenne127_fma_exact
#print axioms VerifiedQKD.FastMersenne.horner8HashMod_eq_polyHash
#print axioms VerifiedQKD.FastMersenne.horner8Mac_eq_polyMac
-- Hardening & Upgrades: First-Principles Primality of 2^61-1 & 2^127-1 (39-Digit Prime!)
#print axioms VerifiedQKD.MersennePrimes.modPow_eq
#print axioms VerifiedQKD.MersennePrimes.isPrime_of_lucas
#print axioms VerifiedQKD.MersennePrimes.isPrime_mersenne61
#print axioms VerifiedQKD.MersennePrimes.isPrime_mersenne127
#print axioms VerifiedQKD.MersennePrimes.poly_mac_m61_unforgeable
#print axioms VerifiedQKD.MersennePrimes.poly_mac_m127_unforgeable
#print axioms VerifiedQKD.MersennePrimes.multiframe_m127_unforgeable
#print axioms VerifiedQKD.MersennePrimes.verified_m127_cryptographic_strength
-- Hardening & Upgrades: Active Adversary Resilience, QKD Control-Channel Zero-Leakage, Burst Survival & 64KB Superframes
#print axioms VerifiedQKD.ResilientElastic.aad_replay_reorder_m127_rejected
#print axioms VerifiedQKD.ResilientElastic.cache_retransmit_zero_leakage
#print axioms VerifiedQKD.ResilientElastic.epoch_resync_disjoint_slices
#print axioms VerifiedQKD.ResilientElastic.tvDist_prodBitDist_left_indep
#print axioms VerifiedQKD.ResilientElastic.tvDist_prodBitDist_right_indep
#print axioms VerifiedQKD.ResilientElastic.pushforward_blendMask_uniform
#print axioms VerifiedQKD.ResilientElastic.elastic_encrypt_shared_local_exact_indist
#print axioms VerifiedQKD.ResilientElastic.elastic_encrypt_shared_local_imperfect_indist
#print axioms VerifiedQKD.ResilientElastic.qkd_control_channel_zero_leakage
#print axioms VerifiedQKD.ResilientElastic.cache_retransmit_zero_leakage_elastic
#print axioms VerifiedQKD.ResilientElastic.elastic_super_rate_burst_survival
#print axioms VerifiedQKD.ResilientElastic.superframe_beats_single_slot_mac_floor
#print axioms VerifiedQKD.ResilientElastic.verified_64kb_superframe_m127_savings
#print axioms VerifiedQKD.ResilientElastic.composable_elastic_v2_security
-- v3 Innovation 1: Verified Constant-Time IR, Non-Interference & Bit-Exact Machine-Word Codegen
#print axioms VerifiedQKD.VerifiedCodegen.ct_noninterference
#print axioms VerifiedQKD.VerifiedCodegen.leaky_branch_rejected
#print axioms VerifiedQKD.VerifiedCodegen.leaky_mem_rejected
#print axioms VerifiedQKD.VerifiedCodegen.allVerifiedProgs_all_ct
#print axioms VerifiedQKD.VerifiedCodegen.ctCondSubM127Limbs_correct
#print axioms VerifiedQKD.VerifiedCodegen.ir_ct_cond_sub_m127_correct
#print axioms VerifiedQKD.VerifiedCodegen.ir_m127_add_correct
#print axioms VerifiedQKD.VerifiedCodegen.ir_m127_mul_correct
#print axioms VerifiedQKD.VerifiedCodegen.ir_m127_fma_eq_mersenne127Fma
#print axioms VerifiedQKD.VerifiedCodegen.ir_m127_fma_correct
#print axioms VerifiedQKD.VerifiedCodegen.ir_m61_fma_eq_mersenne61Fma
#print axioms VerifiedQKD.VerifiedCodegen.ir_m61_fma_correct
#print axioms VerifiedQKD.VerifiedCodegen.ir_mesh_header_mask_ct_chaff
#print axioms VerifiedQKD.VerifiedCodegen.ir_mesh_header_mask_ct_real
#print axioms VerifiedQKD.VerifiedCodegen.ir_mesh_header_roundtrip
#print axioms VerifiedQKD.VerifiedCodegen.ir_elastic_byte_select_ct_correct
#print axioms VerifiedQKD.VerifiedCodegen.ir_elastic_byte_decrypt_ct_correct
#print axioms VerifiedQKD.VerifiedCodegen.ir_elastic_word64_mask_ct_correct
#print axioms VerifiedQKD.VerifiedCodegen.meshAad_pack_injective
-- v3 Innovation 2: ElasticMesh-QKD (Multi-Hop Global Indistinguishability, Cut Converse, Anti-Tagging & Codegen Refinement)
#print axioms VerifiedQKD.MeshOpaque.encodeMeshHeader_lt_pow32
#print axioms VerifiedQKD.MeshOpaque.decode_encode_meshHeader
#print axioms VerifiedQKD.MeshOpaque.encode_decode_meshHeader
#print axioms VerifiedQKD.MeshOpaque.mesh_hop_roundtrip
#print axioms VerifiedQKD.MeshOpaque.mesh_hop_byte_roundtrip
#print axioms VerifiedQKD.MeshOpaque.mesh_global_wire_indistinguishability
#print axioms VerifiedQKD.MeshOpaque.mesh_global_wire_exact_indistinguishability
#print axioms VerifiedQKD.MeshOpaque.mesh_multi_epoch_global_indistinguishability
#print axioms VerifiedQKD.MeshOpaque.mesh_global_wire_with_mac_indistinguishability
#print axioms VerifiedQKD.MeshOpaque.mesh_deterministic_cut_lower_bound
#print axioms VerifiedQKD.MeshOpaque.mesh_elastic_cut_cost
#print axioms VerifiedQKD.MeshOpaque.mesh_cut_elastic_kraft_converse
#print axioms VerifiedQKD.MeshOpaque.mesh_bottleneck_survival_separation
#print axioms VerifiedQKD.MeshOpaque.verified_metro_5node_bottleneck_survival
#print axioms VerifiedQKD.MeshOpaque.mesh_aad_pack_lt_m127
#print axioms VerifiedQKD.MeshOpaque.mesh_aad_pack_injective
#print axioms VerifiedQKD.MeshOpaque.mesh_aad_mismatch_rejected
#print axioms VerifiedQKD.MeshOpaque.mesh_cross_edge_swap_rejected
#print axioms VerifiedQKD.MeshOpaque.mesh_cross_hop_tagging_rejected
#print axioms VerifiedQKD.MeshOpaque.mesh_replay_rejected
#print axioms VerifiedQKD.MeshOpaque.mesh_composable_security_bound
#print axioms VerifiedQKD.MeshOpaque.packMeshHeader32_eq_encodeMeshHeader
#print axioms VerifiedQKD.MeshOpaque.mesh_aad_eq_codegen_aad
#print axioms VerifiedQKD.MeshOpaque.mesh_hop_refines_verified_ct_codegen
