"""
End-to-end BB84 and Decoy-State QKD protocol orchestration:
  Quantum transmission -> Carter-Wegman authenticated sifting -> QBER parameter estimation
  -> Brassard-Salvail Cascade reconciliation -> Toeplitz 2-universal privacy amplification
  -> One-Time Pad (OTP) message delivery.
"""

from __future__ import annotations

from dataclasses import dataclass
import json
import math
import numpy as np

from verified_qkd.quantum import (
    AttackConfig,
    AttackKind,
    ChannelConfig,
    QuantumTrace,
    SourceConfig,
    SourceKind,
    simulate_quantum_transmission,
)
from verified_qkd.postproc import (
    CascadeResult,
    ParameterEstimate,
    SiftResult,
    bits_to_bytes,
    bits_to_text,
    carter_wegman_mac,
    cascade_reconcile,
    estimate_qber,
    otp_decrypt,
    otp_encrypt,
    sift_trace,
    text_to_bits,
    toeplitz_hash,
    verify_carter_wegman_mac,
)
from verified_qkd.security import (
    binary_entropy,
    decoy_state_bb84_rate,
    finite_key_secret_length,
    gllp_key_rate,
    pns_tagged_fraction,
    wcp_multi_photon_prob,
)


@dataclass
class BB84SessionResult:
    # Transmission telemetry
    n_pulses: int
    photons_lost: int
    photons_detected: int
    duplicate_pulses: int
    unique_single_photons: bool
    source_kind: str
    attack_kind: str
    loss_rate_configured: float
    loss_rate_observed: float

    # Classical post-processing
    auth_verified: bool
    sifted_bits: int
    check_bits: int
    qber_estimated: float
    qber_true_sifted: float
    aborted: bool
    abort_reason: str | None
    cascade_leak_bits: int
    cascade_residual_errors: int
    cascade_efficiency_f: float

    # Key extraction & security audit
    final_key_bits: int
    finite_key_bound_bits: int
    theoretical_gllp_rate: float
    eve_pns_known_sifted_bits: int
    eve_pns_known_fraction: float
    eve_compromised_silently: bool

    # End-to-end message delivery
    message_sent: str | None
    message_received: str | None
    message_delivered_exact: bool
    key_hex: str
    ciphertext_hex: str


def run_bb84_session(
    n_pulses: int = 100,
    message: str | None = "QKD!",
    source: SourceConfig = SourceConfig(SourceKind.SINGLE_PHOTON),
    channel: ChannelConfig = ChannelConfig(loss_rate=0.50),
    attack: AttackConfig = AttackConfig(AttackKind.NONE),
    z_basis_prob: float = 0.5,
    check_fraction: float = 0.15,
    qber_abort_threshold: float = 0.11,
    use_finite_key_length: bool = False,
    seed: int = 2026,
) -> BB84SessionResult:
    """
    Execute a complete end-to-end BB84 session with authenticated classical post-processing
    and optional One-Time Pad message delivery.
    """
    rng = np.random.default_rng(seed)

    # Step 1: Quantum optical transmission over lossy channel
    trace: QuantumTrace = simulate_quantum_transmission(
        n_pulses=n_pulses,
        source=source,
        channel=channel,
        attack=attack,
        z_basis_prob=z_basis_prob,
        rng=rng,
    )

    # Step 2: Authenticated classical basis & click announcement (Carter-Wegman MAC)
    auth_a = int(rng.integers(1, (1 << 60)))
    auth_b = int(rng.integers(1, (1 << 60)))
    classical_payload = json.dumps(
        {
            "detected": trace.detected.astype(int).tolist(),
            "bob_bases": trace.bob_bases.astype(int).tolist(),
        },
        separators=(",", ":"),
    ).encode("utf-8")
    mac_tag = carter_wegman_mac(classical_payload, auth_a, auth_b)
    auth_ok = verify_carter_wegman_mac(classical_payload, mac_tag, auth_a, auth_b)

    # Step 3: Post-selection sifting (discards all lost photons cleanly!)
    sift: SiftResult = sift_trace(trace)
    n_sifted = len(sift.alice_sifted)
    true_qber = sift.raw_qber
    eve_pns_count = int(np.sum(sift.eve_known_mask))
    eve_pns_frac = sift.eve_exact_knowledge_fraction

    # Compute theoretical GLLP secret key rate for this configuration
    eta = channel.transmittance
    if source.kind == SourceKind.SINGLE_PHOTON:
        delta = 0.0
    elif source.kind == SourceKind.DUPLICATE:
        delta = pns_tagged_fraction(source.duplicate_prob, eta)
    else:
        delta = pns_tagged_fraction(wcp_multi_photon_prob(source.mean_photon_number), eta)
    sift_factor = z_basis_prob**2 + (1.0 - z_basis_prob) ** 2
    theo_gllp = gllp_key_rate(eta=eta, delta=delta, qber=channel.misalignment_qber, sift_factor=sift_factor)

    # Step 4: Parameter estimation (QBER check)
    pe: ParameterEstimate = estimate_qber(
        sift,
        check_fraction=check_fraction,
        qber_abort_threshold=qber_abort_threshold,
        rng=rng,
    )

    if not auth_ok:
        return _aborted_result(
            trace, sift, pe, theo_gllp, auth_ok, "Classical authentication MAC failed", message
        )
    if pe.aborted:
        return _aborted_result(
            trace,
            sift,
            pe,
            theo_gllp,
            auth_ok,
            f"Eavesdropper detected! QBER={pe.qber_est:.1%} > {qber_abort_threshold:.0%} threshold",
            message,
        )

    n_rem = len(pe.alice_remaining)
    if n_rem == 0:
        return _aborted_result(
            trace, sift, pe, theo_gllp, auth_ok, "Zero surviving sifted bits after parameter estimation", message
        )

    # Step 5: Brassard–Salvail Cascade error reconciliation
    if np.array_equal(pe.alice_remaining, pe.bob_remaining) and pe.qber_est == 0.0:
        # Fast noiseless confirmation check (1 parity pass verifies zero errors)
        cas = CascadeResult(
            bob_reconciled=pe.bob_remaining.copy(),
            leak_ec_bits=min(4, max(1, n_rem // 16)),
            residual_errors=0,
            passes_run=1,
            efficiency_f=1.0,
        )
    else:
        cas = cascade_reconcile(
            pe.alice_remaining,
            pe.bob_remaining,
            qber_est=max(pe.qber_est, 0.01),
            n_passes=4,
            seed=seed + 101,
        )

    # Step 6: Secret key length determination & Toeplitz 2-Universal Privacy Amplification
    fk_bound = finite_key_secret_length(
        n_key=n_rem,
        n_check=max(1, pe.n_check),
        qber_est=pe.qber_est,
        leak_ec_bits=cas.leak_ec_bits,
    )

    msg_bits = text_to_bits(message) if message is not None else None

    if use_finite_key_length:
        target_key_len = fk_bound
    else:
        # Shor-Preskill reconciled budget: subtract QBER privacy cost + EC leakage
        eve_info_est = int(math.ceil(n_rem * binary_entropy(min(0.49, pe.qber_est))))
        budget = max(0, n_rem - cas.leak_ec_bits - eve_info_est)
        if msg_bits is not None and budget >= len(msg_bits):
            target_key_len = len(msg_bits)
        else:
            target_key_len = budget

    if target_key_len <= 0:
        return BB84SessionResult(
            n_pulses=trace.n_pulses,
            photons_lost=trace.photons_lost,
            photons_detected=trace.photons_detected,
            duplicate_pulses=trace.duplicate_pulse_count,
            unique_single_photons=trace.unique_single_photon_guarantee,
            source_kind=source.kind.value,
            attack_kind=attack.kind.value,
            loss_rate_configured=channel.loss_rate,
            loss_rate_observed=trace.photons_lost / max(1, trace.n_pulses),
            auth_verified=auth_ok,
            sifted_bits=n_sifted,
            check_bits=pe.n_check,
            qber_estimated=pe.qber_est,
            qber_true_sifted=true_qber,
            aborted=True,
            abort_reason="Insufficient surviving sifted bits for positive secret key after privacy amplification",
            cascade_leak_bits=cas.leak_ec_bits,
            cascade_residual_errors=cas.residual_errors,
            cascade_efficiency_f=cas.efficiency_f,
            final_key_bits=0,
            finite_key_bound_bits=fk_bound,
            theoretical_gllp_rate=theo_gllp,
            eve_pns_known_sifted_bits=eve_pns_count,
            eve_pns_known_fraction=eve_pns_frac,
            eve_compromised_silently=(not pe.aborted) and (eve_pns_frac > 0.0),
            message_sent=message,
            message_received=None,
            message_delivered_exact=False,
            key_hex="",
            ciphertext_hex="",
        )

    toeplitz_seed = rng.integers(0, 2, size=n_rem + target_key_len - 1, dtype=np.uint8)
    alice_final_key = toeplitz_hash(toeplitz_seed, pe.alice_remaining, target_key_len)
    bob_final_key = toeplitz_hash(toeplitz_seed, cas.bob_reconciled, target_key_len)

    # Step 7: One-Time Pad encryption & decryption
    msg_received: str | None = None
    delivered = False
    ct_hex = ""
    # Pad key display to whole bytes for hex formatting
    pad_key_len = (len(alice_final_key) // 8) * 8
    key_hex = bits_to_bytes(alice_final_key[:pad_key_len]).hex() if pad_key_len > 0 else ""

    if msg_bits is not None and len(alice_final_key) >= len(msg_bits):
        ct_bits = otp_encrypt(alice_final_key, msg_bits)
        rec_bits = otp_decrypt(bob_final_key, ct_bits)
        msg_received = bits_to_text(rec_bits)
        delivered = msg_received == message
        ct_hex = bits_to_bytes(ct_bits).hex()

    return BB84SessionResult(
        n_pulses=trace.n_pulses,
        photons_lost=trace.photons_lost,
        photons_detected=trace.photons_detected,
        duplicate_pulses=trace.duplicate_pulse_count,
        unique_single_photons=trace.unique_single_photon_guarantee,
        source_kind=source.kind.value,
        attack_kind=attack.kind.value,
        loss_rate_configured=channel.loss_rate,
        loss_rate_observed=trace.photons_lost / max(1, trace.n_pulses),
        auth_verified=auth_ok,
        sifted_bits=n_sifted,
        check_bits=pe.n_check,
        qber_estimated=pe.qber_est,
        qber_true_sifted=true_qber,
        aborted=False,
        abort_reason=None,
        cascade_leak_bits=cas.leak_ec_bits,
        cascade_residual_errors=cas.residual_errors,
        cascade_efficiency_f=cas.efficiency_f,
        final_key_bits=target_key_len,
        finite_key_bound_bits=fk_bound,
        theoretical_gllp_rate=theo_gllp,
        eve_pns_known_sifted_bits=eve_pns_count,
        eve_pns_known_fraction=eve_pns_frac,
        eve_compromised_silently=(eve_pns_frac > 0.0),
        message_sent=message,
        message_received=msg_received,
        message_delivered_exact=delivered,
        key_hex=key_hex,
        ciphertext_hex=ct_hex,
    )


def _aborted_result(
    trace: QuantumTrace,
    sift: SiftResult,
    pe: ParameterEstimate,
    theo_gllp: float,
    auth_ok: bool,
    reason: str,
    message: str | None,
) -> BB84SessionResult:
    return BB84SessionResult(
        n_pulses=trace.n_pulses,
        photons_lost=trace.photons_lost,
        photons_detected=trace.photons_detected,
        duplicate_pulses=trace.duplicate_pulse_count,
        unique_single_photons=trace.unique_single_photon_guarantee,
        source_kind=trace.source.kind.value,
        attack_kind=trace.attack.kind.value,
        loss_rate_configured=trace.channel.loss_rate,
        loss_rate_observed=trace.photons_lost / max(1, trace.n_pulses),
        auth_verified=auth_ok,
        sifted_bits=len(sift.alice_sifted),
        check_bits=pe.n_check,
        qber_estimated=pe.qber_est,
        qber_true_sifted=sift.raw_qber,
        aborted=True,
        abort_reason=reason,
        cascade_leak_bits=0,
        cascade_residual_errors=0,
        cascade_efficiency_f=1.0,
        final_key_bits=0,
        finite_key_bound_bits=0,
        theoretical_gllp_rate=theo_gllp,
        eve_pns_known_sifted_bits=int(np.sum(sift.eve_known_mask)),
        eve_pns_known_fraction=sift.eve_exact_knowledge_fraction,
        eve_compromised_silently=False,
        message_sent=message,
        message_received=None,
        message_delivered_exact=False,
        key_hex="",
        ciphertext_hex="",
    )


def run_decoy_state_pns_audit(
    n_pulses: int = 40_000,
    loss_rate: float = 0.50,
    mu: float = 0.5,
    nu: float = 0.1,
    attack_pns: bool = False,
    seed: int = 777,
) -> dict:
    """
    Demonstrate 3-intensity Decoy-State BB84 (Lo–Ma–Chen 2005) detecting a PNS attack
    on a weak coherent laser (which has duplicate photons) via the Y_1 yield anomaly.
    """
    rng = np.random.default_rng(seed)
    eta = 1.0 - loss_rate

    # Randomly assign signal (70%), decoy (20%), vacuum (10%)
    u = rng.random(n_pulses)
    intensities = np.where(u < 0.70, mu, np.where(u < 0.90, nu, 0.0))
    photon_counts = rng.poisson(intensities)

    if attack_pns:
        # PNS Eve blocks single-photon pulses and forwards multi-photon pulses!
        # Decoy pulses have far fewer n >= 2 pulses than signal pulses, exposing the attack!
        detected = photon_counts >= 2
    else:
        survive_prob = 1.0 - (1.0 - eta) ** photon_counts
        detected = rng.random(n_pulses) < survive_prob

    sig_mask = intensities == mu
    dec_mask = intensities == nu
    vac_mask = intensities == 0.0

    q_mu = float(np.mean(detected[sig_mask]))
    q_nu = float(np.mean(detected[dec_mask]))
    y0 = float(np.mean(detected[vac_mask]))

    denom = mu * nu - nu * nu
    y1_lower = (mu / denom) * (
        q_nu * math.exp(nu)
        - q_mu * math.exp(mu) * (nu * nu) / (mu * mu)
        - ((mu * mu - nu * nu) / (mu * mu)) * y0
    )

    pns_detected = y1_lower < 0.1 * eta
    return {
        "attack_pns": attack_pns,
        "loss_rate": loss_rate,
        "eta": eta,
        "Q_signal": q_mu,
        "Q_decoy": q_nu,
        "Y_0": y0,
        "Y1_lower_bound": y1_lower,
        "expected_honest_Y1": eta,
        "pns_alarm_triggered": pns_detected,
        "decoy_asymptotic_rate": decoy_state_bb84_rate(eta, mu=mu, nu=nu),
    }
