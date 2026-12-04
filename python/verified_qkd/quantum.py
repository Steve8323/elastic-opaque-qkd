"""
Quantum optics and Fock-space BB84 simulator supporting:
  - Unique single-photon sources (n = 1 per pulse, zero duplicates)
  - Duplicate multi-photon sources (n >= 2) to demonstrate PNS vulnerability
  - Weak Coherent Pulse (WCP) Poissonian laser sources
  - Lossy optical channels (arbitrary transmittance eta in (0, 1], fiber distance in km)
  - Honest channel, Intercept-Resend Eve, and Photon-Number Splitting (PNS) Eve
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
import numpy as np


class Basis(int, Enum):
    Z = 0  # Rectilinear: |0>, |1>
    X = 1  # Diagonal:    |+>, |->


class SourceKind(str, Enum):
    SINGLE_PHOTON = "single"
    DUPLICATE = "duplicate"
    WCP = "wcp"


class AttackKind(str, Enum):
    NONE = "none"
    INTERCEPT_RESEND = "intercept"
    PNS = "pns"


# Exact 2D qubit statevectors in computational basis {|0>, |1>}
INV_SQRT2 = 1.0 / np.sqrt(2.0)
BB84_STATES = {
    (Basis.Z, 0): np.array([1.0, 0.0], dtype=np.float64),
    (Basis.Z, 1): np.array([0.0, 1.0], dtype=np.float64),
    (Basis.X, 0): np.array([INV_SQRT2, INV_SQRT2], dtype=np.float64),
    (Basis.X, 1): np.array([INV_SQRT2, -INV_SQRT2], dtype=np.float64),
}


def born_probability(prep_basis: int, prep_bit: int, meas_basis: int, meas_bit: int) -> float:
    """Exact Born probability |<phi|psi>|^2 from BB84 statevectors."""
    psi = BB84_STATES[(Basis(prep_basis), int(prep_bit))]
    phi = BB84_STATES[(Basis(meas_basis), int(meas_bit))]
    amp = float(np.dot(phi, psi))
    return amp * amp


@dataclass(frozen=True)
class SourceConfig:
    kind: SourceKind = SourceKind.SINGLE_PHOTON
    # For DUPLICATE source: probability a pulse contains 2 duplicate photons (else 1)
    duplicate_prob: float = 1.0
    # For WCP source: mean photon number mu
    mean_photon_number: float = 0.5


@dataclass(frozen=True)
class ChannelConfig:
    # Fraction of single photons lost in transit (e.g. 0.50 = 50 of 100 photons lost)
    loss_rate: float = 0.50
    # Optional optical misalignment / depolarizing bit-flip rate on surviving photons
    misalignment_qber: float = 0.0
    # Optional detector dark-count probability per empty pulse slot
    dark_count_prob: float = 0.0
    # Optional exact loss count override (e.g. exact 50 of 100 lost for clean demos)
    exact_loss_count: int | None = None

    @property
    def transmittance(self) -> float:
        return max(0.0, min(1.0, 1.0 - self.loss_rate))

    @classmethod
    def from_fiber_km(
        cls,
        distance_km: float,
        attenuation_db_km: float = 0.2,
        detector_efficiency: float = 0.85,
        misalignment_qber: float = 0.01,
        dark_count_prob: float = 1e-6,
    ) -> "ChannelConfig":
        eta = detector_efficiency * (10.0 ** (-attenuation_db_km * distance_km / 10.0))
        return cls(
            loss_rate=1.0 - eta,
            misalignment_qber=misalignment_qber,
            dark_count_prob=dark_count_prob,
        )


@dataclass(frozen=True)
class AttackConfig:
    kind: AttackKind = AttackKind.NONE
    # For INTERCEPT_RESEND: fraction of pulses Eve intercepts
    intercept_fraction: float = 1.0


@dataclass
class QuantumTrace:
    n_pulses: int
    source: SourceConfig
    channel: ChannelConfig
    attack: AttackConfig
    alice_bits: np.ndarray        # uint8 shape (N,)
    alice_bases: np.ndarray       # uint8 shape (N,)
    bob_bases: np.ndarray         # uint8 shape (N,)
    photon_counts: np.ndarray     # int32 shape (N,)
    detected: np.ndarray          # bool shape (N,)
    bob_bits: np.ndarray          # uint8 shape (N,)
    eve_has_copy: np.ndarray      # bool shape (N,) -- True if Eve kept an exact undisturbed copy (PNS)
    eve_intercepted: np.ndarray   # bool shape (N,) -- True if Eve did intercept-resend
    eve_bits_after_sift: np.ndarray  # int8 shape (N,), -1 if unknown else 0/1

    @property
    def photons_lost(self) -> int:
        return int(np.sum(~self.detected))

    @property
    def photons_detected(self) -> int:
        return int(np.sum(self.detected))

    @property
    def duplicate_pulse_count(self) -> int:
        return int(np.sum(self.photon_counts >= 2))

    @property
    def unique_single_photon_guarantee(self) -> bool:
        return bool(np.all(self.photon_counts == 1))


def _sample_photon_counts(n_pulses: int, source: SourceConfig, rng: np.random.Generator) -> np.ndarray:
    if source.kind == SourceKind.SINGLE_PHOTON:
        return np.ones(n_pulses, dtype=np.int32)
    elif source.kind == SourceKind.DUPLICATE:
        is_dup = rng.random(n_pulses) < source.duplicate_prob
        return np.where(is_dup, 2, 1).astype(np.int32)
    elif source.kind == SourceKind.WCP:
        return rng.poisson(source.mean_photon_number, size=n_pulses).astype(np.int32)
    raise ValueError(f"Unknown source kind: {source.kind}")


def simulate_quantum_transmission(
    n_pulses: int,
    source: SourceConfig = SourceConfig(),
    channel: ChannelConfig = ChannelConfig(),
    attack: AttackConfig = AttackConfig(),
    z_basis_prob: float = 0.5,
    rng: np.random.Generator | None = None,
) -> QuantumTrace:
    """
    Simulate N pulses of BB84 over a lossy optical channel with full photon-number
    and eavesdropper physics.

    Key physics:
      - Unique single photons (n = 1): each surviving photon leaves Eve with 0 copies.
        Losing 50% (or even 99%) of pulses discards lost slots cleanly during sifting.
      - Duplicate photons (n >= 2) under PNS: Eve replaces the lossy channel with a
        lossless line, splits off 1 exact copy from every multi-photon pulse into
        quantum memory, forwards 1 undisturbed copy to Bob, and blocks single-photon
        pulses to match the channel's expected loss rate. Result: 0% QBER and up to
        100% stolen key!
      - Intercept-Resend: Eve measures in a random basis and resends; on surviving
        sifted bits she introduces an exact 25% QBER (weighted by intercept_fraction).
    """
    if rng is None:
        rng = np.random.default_rng()

    alice_bits = rng.integers(0, 2, size=n_pulses, dtype=np.uint8)
    alice_bases = (rng.random(n_pulses) >= z_basis_prob).astype(np.uint8)
    bob_bases = (rng.random(n_pulses) >= z_basis_prob).astype(np.uint8)
    photon_counts = _sample_photon_counts(n_pulses, source, rng)

    eta = channel.transmittance
    eve_has_copy = np.zeros(n_pulses, dtype=bool)
    eve_intercepted = np.zeros(n_pulses, dtype=bool)
    eve_bits_after_sift = np.full(n_pulses, -1, dtype=np.int8)

    # Effective prepared state arriving at Bob (may be altered by Intercept-Resend)
    arr_basis = alice_bases.copy()
    arr_bit = alice_bits.copy()

    if attack.kind == AttackKind.PNS:
        # Optimal physical Photon-Number Splitting (PNS) eavesdropper:
        # Eve uses a lossless fiber replacement.
        # 1) For every pulse with n >= 2 photons: Eve splits off 1 photon into quantum
        #    memory and forwards 1 undisturbed copy to Bob (probability 1, or attenuated
        #    only if multi-photon rate exceeds expected click rate eta).
        # 2) For n == 1 single-photon pulses: Eve blocks enough of them so Bob's total
        #    detection rate matches the expected honest channel yield.
        multi_mask = photon_counts >= 2
        single_mask = photon_counts == 1
        n_multi = int(np.sum(multi_mask))
        n_single = int(np.sum(single_mask))

        # Expected honest clicks across non-empty pulses
        if channel.exact_loss_count is not None:
            expected_clicks = max(0, n_pulses - channel.exact_loss_count)
        else:
            p_detect_honest = 1.0 - (1.0 - eta) ** np.maximum(photon_counts, 0)
            expected_clicks = int(round(float(np.sum(p_detect_honest))))

        detected = np.zeros(n_pulses, dtype=bool)
        if n_multi > 0:
            if n_multi >= expected_clicks:
                # Eve can satisfy 100% of Bob's clicks using ONLY split duplicate pulses!
                multi_indices = np.flatnonzero(multi_mask)
                chosen = rng.choice(multi_indices, size=expected_clicks, replace=False)
                detected[chosen] = True
                eve_has_copy[chosen] = True
            else:
                # Eve forwards ALL split duplicate pulses + just enough single photons
                # (undisturbed) to fill the remaining click budget.
                detected[multi_mask] = True
                eve_has_copy[multi_mask] = True
                remaining = min(n_single, expected_clicks - n_multi)
                if remaining > 0:
                    single_indices = np.flatnonzero(single_mask)
                    chosen_single = rng.choice(single_indices, size=remaining, replace=False)
                    detected[chosen_single] = True
        else:
            # ZERO duplicate photons (unique single-photon source!):
            # PNS cannot split ANY pulse. Eve must either forward untouched (learning 0 bits)
            # or block everything (denial of service). To stay stealthy, Eve forwards
            # single photons at rate eta and keeps ZERO copies!
            if channel.exact_loss_count is not None:
                n_keep = max(0, min(n_single, n_pulses - channel.exact_loss_count))
                single_indices = np.flatnonzero(single_mask)
                if n_keep > 0:
                    chosen = rng.choice(single_indices, size=n_keep, replace=False)
                    detected[chosen] = True
            else:
                detected = single_mask & (rng.random(n_pulses) < eta)

        # After Alice & Bob announce bases during sifting, Eve measures every stored copy
        # in Alice's exact basis and obtains Alice's bit with probability 1!
        eve_bits_after_sift[eve_has_copy] = alice_bits[eve_has_copy].astype(np.int8)

    else:
        # Standard physical lossy channel transmission:
        # Each individual photon survives independently with probability eta.
        # A pulse of n photons triggers Bob's threshold detector iff at least 1 survives:
        #   P(click | n) = 1 - (1 - eta)^n
        if channel.exact_loss_count is not None and source.kind in (
            SourceKind.SINGLE_PHOTON,
            SourceKind.DUPLICATE,
        ):
            n_keep = max(0, min(n_pulses, n_pulses - channel.exact_loss_count))
            detected = np.zeros(n_pulses, dtype=bool)
            if n_keep > 0:
                chosen = rng.choice(n_pulses, size=n_keep, replace=False)
                detected[chosen] = True
        else:
            survive_prob = 1.0 - (1.0 - eta) ** np.maximum(photon_counts, 0)
            detected = rng.random(n_pulses) < survive_prob

        if attack.kind == AttackKind.INTERCEPT_RESEND:
            eve_intercepted = rng.random(n_pulses) < attack.intercept_fraction
            eve_bases = (rng.random(n_pulses) >= z_basis_prob).astype(np.uint8)
            eve_match = eve_bases == alice_bases
            # Exact Born rule: matching basis -> alice_bit; conjugate basis -> uniform random
            eve_rand = rng.integers(0, 2, size=n_pulses, dtype=np.uint8)
            eve_meas = np.where(eve_match, alice_bits, eve_rand)

            arr_basis = np.where(eve_intercepted, eve_bases, alice_bases)
            arr_bit = np.where(eve_intercepted, eve_meas, alice_bits)
            eve_bits_after_sift[eve_intercepted] = eve_meas[eve_intercepted].astype(np.int8)

    # Dark counts on otherwise undetected slots
    dark_clicks = (~detected) & (rng.random(n_pulses) < channel.dark_count_prob)

    # Bob measures arriving photons in bob_bases using the exact Born rule
    bob_match = arr_basis == bob_bases
    bob_rand = rng.integers(0, 2, size=n_pulses, dtype=np.uint8)
    bob_bits = np.where(bob_match, arr_bit, bob_rand).astype(np.uint8)

    # Apply optical misalignment noise to genuine photon detections
    if channel.misalignment_qber > 0.0:
        flip_mask = detected & (rng.random(n_pulses) < channel.misalignment_qber)
        bob_bits = np.where(flip_mask, bob_bits ^ 1, bob_bits)

    # Dark counts yield uniform random bits
    if np.any(dark_clicks):
        dark_rand = rng.integers(0, 2, size=n_pulses, dtype=np.uint8)
        bob_bits = np.where(dark_clicks, dark_rand, bob_bits)
        detected = detected | dark_clicks

    return QuantumTrace(
        n_pulses=n_pulses,
        source=source,
        channel=channel,
        attack=attack,
        alice_bits=alice_bits,
        alice_bases=alice_bases,
        bob_bases=bob_bases,
        photon_counts=photon_counts,
        detected=detected,
        bob_bits=bob_bits,
        eve_has_copy=eve_has_copy,
        eve_intercepted=eve_intercepted,
        eve_bits_after_sift=eve_bits_after_sift,
    )
