"""
Physics-Calibrated Finite-Size 3-Intensity Decoy-State BB84 Optical Trace & Key-Buffer Model
(Lim, Curty, Walenta, Xu, Zbinden, Physical Review A 89, 022307, 2014).

SCIENTIFIC INTEGRITY NOTICE:
    This module is a **physics-calibrated optical channel & finite-size decoy-state simulator**
    parameterized from published SMF-28 fiber attenuation and commercial/academic QKD system
    datasheets (ID Quantique Clavis/Cerberis, Toshiba Metro QKD, Boaron et al. PRL 2018 / USTC
    SNSPD metro deployments). It does **NOT** read from physical optical lasers or single-photon
    detectors. When physical KME hardware is available, plug it directly into
    `verified_qkd.etsi_hil.MTLSETSIKMEClient` via `--kme-url https://...`.

What this module computes:
    1. Exact finite-block composable secret-key length `ell` and rate `R(L)` (bits/pulse and
       bits/sec) under Lim et al. (PRA 2014) Eqs. (1)-(6) with Hoeffding + Serfling bounds
       at composable secrecy `eps_sec = 1e-10` and correctness `eps_cor = 1e-15`.
    2. Published metro/long-haul QKD hardware presets (`METRO_SNSPD_1GHZ`, `METRO_INGAAS_1GHZ`,
       `CLAVIS_LAB_100MHZ`).
    3. Physics-calibrated per-link QKD key-reservoir fill/depletion model (`OpticalLinkProfile`,
       `KeyReservoirState`) driving localhost mTLS ETSI-014 KMEs in the live multi-hop mesh.
"""

from __future__ import annotations

import math
from dataclasses import dataclass, field
from typing import Optional

from verified_qkd.security import binary_entropy


@dataclass(frozen=True)
class DecoyHardwarePreset:
    """Published SMF-28 + decoy-state BB84 transceiver parameter preset (simulation model)."""

    name: str
    description: str
    rep_rate_hz: float            # Pulse repetition clock (Hz)
    fiber_db_per_km: float        # Standard SMF-28 @ 1550 nm = 0.20 dB/km
    internal_loss_db: float       # Bob internal optical insertion loss (dB)
    detector_eff: float           # Single-photon detector quantum efficiency eta_det
    dark_count_prob: float        # Dark count probability per detector per gate p_dc
    e_mis: float                  # Optical misalignment bit-error probability
    mu1: float = 0.50             # Signal intensity (photons/pulse)
    mu2: float = 0.12             # Weak decoy intensity (must satisfy mu1 > mu2 + mu3)
    mu3: float = 0.001            # Vacuum/weakest decoy intensity (mu2 > mu3 >= 0)
    p_mu1: float = 0.70           # Signal pulse probability
    p_mu2: float = 0.20           # Weak decoy pulse probability
    p_mu3: float = 0.10           # Vacuum decoy pulse probability
    p_z: float = 0.80             # Asymmetric Z-basis (key) probability
    n_pulses: int = 10**10        # Finite block size N (e.g., 10 s at 1 GHz)
    f_ec: float = 1.16            # Error-correction inefficiency vs Shannon limit
    eps_sec: float = 1e-10        # Composable secrecy parameter
    eps_cor: float = 1e-15        # Composable correctness parameter

    def validate(self) -> None:
        if not (self.mu1 > self.mu2 + self.mu3 and self.mu2 > self.mu3 >= 0.0):
            raise ValueError("Decoy intensities must satisfy mu1 > mu2 + mu3 and mu2 > mu3 >= 0")
        if abs((self.p_mu1 + self.p_mu2 + self.p_mu3) - 1.0) > 1e-9:
            raise ValueError("Pulse probabilities p_mu1 + p_mu2 + p_mu3 must sum to 1")
        if not (0.0 < self.p_z < 1.0):
            raise ValueError("Basis probability p_z must be in (0, 1)")
        if self.n_pulses <= 0 or self.rep_rate_hz <= 0:
            raise ValueError("n_pulses and rep_rate_hz must be positive")


# Published reference parameter sets (explicitly marked as physics-calibrated simulation presets)
METRO_SNSPD_1GHZ = DecoyHardwarePreset(
    name="metro_snspd_1p25ghz",
    description="Physics-calibrated 1.25 GHz SNSPD metro decoy-BB84 preset (Boaron/USTC class, SMF-28 0.20 dB/km)",
    rep_rate_hz=1.25e9,
    fiber_db_per_km=0.20,
    internal_loss_db=2.0,
    detector_eff=0.65,
    dark_count_prob=1.0e-7,
    e_mis=0.008,
    mu1=0.52,
    mu2=0.14,
    mu3=0.001,
    p_mu1=0.70,
    p_mu2=0.20,
    p_mu3=0.10,
    p_z=0.80,
    n_pulses=10**10,
    f_ec=1.16,
    eps_sec=1e-10,
    eps_cor=1e-15,
)

METRO_INGAAS_1GHZ = DecoyHardwarePreset(
    name="metro_ingaas_1ghz",
    description="Physics-calibrated 1.0 GHz gated-InGaAs metro decoy-BB84 preset (Toshiba/IDQ metro class, SMF-28)",
    rep_rate_hz=1.0e9,
    fiber_db_per_km=0.20,
    internal_loss_db=2.5,
    detector_eff=0.20,
    dark_count_prob=1.0e-6,
    e_mis=0.010,
    mu1=0.50,
    mu2=0.12,
    mu3=0.001,
    p_mu1=0.70,
    p_mu2=0.20,
    p_mu3=0.10,
    p_z=0.80,
    n_pulses=10**10,
    f_ec=1.16,
    eps_sec=1e-10,
    eps_cor=1e-15,
)

CLAVIS_LAB_100MHZ = DecoyHardwarePreset(
    name="clavis_lab_100mhz",
    description="Physics-calibrated 100 MHz benchtop decoy-BB84 preset (university/Clavis-class, SMF-28)",
    rep_rate_hz=1.0e8,
    fiber_db_per_km=0.20,
    internal_loss_db=3.0,
    detector_eff=0.15,
    dark_count_prob=2.0e-6,
    e_mis=0.012,
    mu1=0.48,
    mu2=0.12,
    mu3=0.001,
    p_mu1=0.70,
    p_mu2=0.20,
    p_mu3=0.10,
    p_z=0.80,
    n_pulses=10**9,
    f_ec=1.16,
    eps_sec=1e-10,
    eps_cor=1e-15,
)

PRESETS: dict[str, DecoyHardwarePreset] = {
    METRO_SNSPD_1GHZ.name: METRO_SNSPD_1GHZ,
    METRO_INGAAS_1GHZ.name: METRO_INGAAS_1GHZ,
    CLAVIS_LAB_100MHZ.name: CLAVIS_LAB_100MHZ,
}


@dataclass(frozen=True)
class LimDecoyResult:
    """Finite-size 3-intensity decoy-state BB84 evaluation (Lim et al., PRA 2014)."""

    preset_name: str
    is_simulated_physics_model: bool
    fiber_km: float
    channel_loss_db: float
    total_transmittance: float
    n_pulses: int
    n_z_total: float
    n_x_total: float
    qber_z: float
    qber_x: float
    s_z0_lower: float
    s_z1_lower: float
    s_x1_lower: float
    v_x1_upper: float
    phi_z_upper: float
    ec_leakage_bits: float
    finite_key_bits: int
    key_rate_per_pulse: float
    key_rate_bps: float
    eps_sec: float
    eps_cor: float


def _lim_gamma(a: float, b: float, c: float, d: float) -> float:
    """
    Lim et al. (PRA 89, 022307, 2014) Eq. (6) Serfling finite-sample phase-error deviation:
        gamma(a, b, c, d) = sqrt( ((c + d)(1 - b)b / (c * d * ln 2)) * log2(((c + d) / (c * d * (1 - b) * b)) * (21^2 / a^2)) )
    Returns 0.5 (vacuous bound) if arguments are degenerate.
    """
    if c <= 0.0 or d <= 0.0 or b <= 0.0 or b >= 1.0 or a <= 0.0:
        return 0.5
    denom = c * d * (1.0 - b) * b
    if denom <= 0.0:
        return 0.5
    inner = ((c + d) / denom) * ((21.0 / a) ** 2)
    if inner <= 1.0:
        return 0.0
    val = ((c + d) * (1.0 - b) * b / (c * d * math.log(2.0))) * math.log2(inner)
    return math.sqrt(max(0.0, val))


def lim2014_decoy_bb84_rate(
    fiber_km: float,
    preset: DecoyHardwarePreset = METRO_SNSPD_1GHZ,
    n_pulses_override: Optional[int] = None,
) -> LimDecoyResult:
    """
    Compute the composable finite-size secret-key length and rate (bits/sec) for 3-intensity
    decoy-state BB84 over `fiber_km` of optical fiber using Lim et al. (PRA 2014) Eqs. (1)-(6).

    Note: This is a deterministic physics-calibrated optical channel model (NOT physical bench
    measurements). All finite-size Hoeffding & Serfling penalties are included conservatively.
    """
    preset.validate()
    if fiber_km < 0.0:
        raise ValueError("fiber_km must be >= 0")

    N = int(n_pulses_override if n_pulses_override is not None else preset.n_pulses)
    channel_loss_db = fiber_km * preset.fiber_db_per_km
    total_loss_db = channel_loss_db + preset.internal_loss_db
    eta = preset.detector_eff * (10.0 ** (-total_loss_db / 10.0))

    # Two-detector dark click probability per gate: Y_0 = 1 - (1 - p_dc)^2
    y0 = 1.0 - (1.0 - preset.dark_count_prob) ** 2
    p_z = preset.p_z
    p_x = 1.0 - p_z

    mus = (preset.mu1, preset.mu2, preset.mu3)
    probs = (preset.p_mu1, preset.p_mu2, preset.p_mu3)

    # Expected per-intensity detection and error counts in Z and X bases
    nz_k: list[float] = []
    mz_k: list[float] = []
    nx_k: list[float] = []
    mx_k: list[float] = []

    for mu, pm in zip(mus, probs):
        p_sig = 1.0 - math.exp(-eta * mu)
        q_k = 1.0 - (1.0 - y0) * math.exp(-eta * mu)
        # Error probability: dark-count half-random + signal optical misalignment
        eq_k = 0.5 * y0 + preset.e_mis * (1.0 - y0) * p_sig
        eq_k = min(eq_k, q_k)

        nz_k.append(N * (p_z ** 2) * pm * q_k)
        mz_k.append(N * (p_z ** 2) * pm * eq_k)
        nx_k.append(N * (p_x ** 2) * pm * q_k)
        mx_k.append(N * (p_x ** 2) * pm * eq_k)

    n_z = sum(nz_k)
    m_z = sum(mz_k)
    n_x = sum(nx_k)
    m_x = sum(mx_k)

    qber_z = (m_z / n_z) if n_z > 0.0 else 0.5
    qber_x = (m_x / n_x) if n_x > 0.0 else 0.5

    # Photon-number emission probabilities tau_n = sum_k p_k * e^{-k} * k^n / n!
    tau0 = sum(pm * math.exp(-mu) for mu, pm in zip(mus, probs))
    tau1 = sum(pm * math.exp(-mu) * mu for mu, pm in zip(mus, probs))

    # Hoeffding finite-size deviations (Lim et al. 2014, eps_1 = eps_sec / 21)
    log_term = math.log(21.0 / preset.eps_sec)
    delta_nz = math.sqrt(0.5 * n_z * log_term) if n_z > 0.0 else 0.0
    delta_nx = math.sqrt(0.5 * n_x * log_term) if n_x > 0.0 else 0.0
    delta_mx = math.sqrt(0.5 * m_x * log_term) if m_x > 0.0 else 0.0

    def n_plus(val: float, delta: float, mu: float, pm: float) -> float:
        return (math.exp(mu) / pm) * (val + delta)

    def n_minus(val: float, delta: float, mu: float, pm: float) -> float:
        return (math.exp(mu) / pm) * max(0.0, val - delta)

    mu1, mu2, mu3 = mus
    p1, p2, p3 = probs

    # Eq. (2): Lower bound on vacuum detections in Z and X bases
    nz1_p = n_plus(nz_k[0], delta_nz, mu1, p1)
    nz2_p = n_plus(nz_k[1], delta_nz, mu2, p2)
    nz2_m = n_minus(nz_k[1], delta_nz, mu2, p2)
    nz3_p = n_plus(nz_k[2], delta_nz, mu3, p3)
    nz3_m = n_minus(nz_k[2], delta_nz, mu3, p3)

    s_z0_l = max(0.0, tau0 * (mu2 * nz3_m - mu3 * nz2_p) / (mu2 - mu3))

    # Eq. (3): Lower bound on single-photon detections in Z basis
    denom_s1 = mu1 * (mu2 - mu3) - (mu2 ** 2 - mu3 ** 2)
    s_z1_l = max(
        0.0,
        (tau1 * mu1 / denom_s1)
        * (nz2_m - nz3_p - ((mu2 ** 2 - mu3 ** 2) / (mu1 ** 2)) * (nz1_p - s_z0_l / tau0)),
    )

    # Same bounds in X basis for phase-error estimation
    nx1_p = n_plus(nx_k[0], delta_nx, mu1, p1)
    nx2_p = n_plus(nx_k[1], delta_nx, mu2, p2)
    nx2_m = n_minus(nx_k[1], delta_nx, mu2, p2)
    nx3_p = n_plus(nx_k[2], delta_nx, mu3, p3)
    nx3_m = n_minus(nx_k[2], delta_nx, mu3, p3)

    s_x0_l = max(0.0, tau0 * (mu2 * nx3_m - mu3 * nx2_p) / (mu2 - mu3))
    s_x1_l = max(
        0.0,
        (tau1 * mu1 / denom_s1)
        * (nx2_m - nx3_p - ((mu2 ** 2 - mu3 ** 2) / (mu1 ** 2)) * (nx1_p - s_x0_l / tau0)),
    )

    # Eq. (4): Upper bound on single-photon errors in X basis
    mx2_p = n_plus(mx_k[1], delta_mx, mu2, p2)
    mx3_m = n_minus(mx_k[2], delta_mx, mu3, p3)
    v_x1_u = max(0.0, tau1 * (mx2_p - mx3_m) / (mu2 - mu3))

    # Eq. (5) & (6): Phase error rate upper bound in Z basis
    if s_x1_l <= 1.0 or s_z1_l <= 1.0:
        phi_z_u = 0.5
    else:
        e_x1_u = min(0.5, v_x1_u / s_x1_l)
        if e_x1_u <= 0.0:
            e_x1_u = 1.0 / (2.0 * s_x1_l)
        phi_z_u = min(0.5, e_x1_u + _lim_gamma(preset.eps_sec, e_x1_u, s_z1_l, s_x1_l))

    # Error-correction leakage & Eq. (1) finite-size secret-key length
    ec_leak = preset.f_ec * n_z * binary_entropy(qber_z) if n_z > 0.0 else 0.0
    pa_penalty = 6.0 * math.log2(21.0 / preset.eps_sec) + math.log2(2.0 / preset.eps_cor)

    raw_ell = s_z0_l + s_z1_l * (1.0 - binary_entropy(phi_z_u)) - ec_leak - pa_penalty
    ell = max(0, int(math.floor(raw_ell)))
    rate_per_pulse = ell / float(N)
    rate_bps = rate_per_pulse * preset.rep_rate_hz

    return LimDecoyResult(
        preset_name=preset.name,
        is_simulated_physics_model=True,
        fiber_km=float(fiber_km),
        channel_loss_db=float(channel_loss_db),
        total_transmittance=float(eta),
        n_pulses=N,
        n_z_total=float(n_z),
        n_x_total=float(n_x),
        qber_z=float(qber_z),
        qber_x=float(qber_x),
        s_z0_lower=float(s_z0_l),
        s_z1_lower=float(s_z1_l),
        s_x1_lower=float(s_x1_l),
        v_x1_upper=float(v_x1_u),
        phi_z_upper=float(phi_z_u),
        ec_leakage_bits=float(ec_leak),
        finite_key_bits=ell,
        key_rate_per_pulse=float(rate_per_pulse),
        key_rate_bps=float(rate_bps),
        eps_sec=preset.eps_sec,
        eps_cor=preset.eps_cor,
    )


def sweep_distance_curve(
    distances_km: list[float],
    preset: DecoyHardwarePreset = METRO_SNSPD_1GHZ,
) -> list[LimDecoyResult]:
    """Evaluate finite-size Lim et al. (2014) decoy-state BB84 rates across fiber distances."""
    return [lim2014_decoy_bb84_rate(d, preset=preset) for d in distances_km]


@dataclass
class OpticalLinkProfile:
    """Physics-calibrated optical QKD link profile for one directed mesh edge."""

    edge_id: int
    src: int
    dst: int
    fiber_km: float
    preset: DecoyHardwarePreset = field(default_factory=lambda: METRO_SNSPD_1GHZ)
    lim_result: LimDecoyResult = field(init=False)

    def __post_init__(self) -> None:
        self.lim_result = lim2014_decoy_bb84_rate(self.fiber_km, preset=self.preset)

    @property
    def key_rate_bps(self) -> float:
        return self.lim_result.key_rate_bps

    def bits_minted_per_epoch(self, epoch_duration_s: float) -> float:
        return self.lim_result.key_rate_bps * epoch_duration_s


@dataclass
class KeyReservoirState:
    """
    Bounded constant-rate QKD key reservoir tracking physical key minting vs. consumption
    on a single directed QKD link. Supports overflow zeroization and starvation counting.

    Physics model scope note: uses Lim et al. (PRA 89, 022307, 2014) Eqs. (1)-(6) finite-size
    3-intensity decoy-state BB84 bounds without single-pixel detector dead-time saturation
    (assumes multi-pixel SNSPDs at short spans) or InGaAs afterpulsing `p_ap`.
    """

    edge_id: int
    key_rate_bps: float
    capacity_bits: float
    available_bits: float
    total_minted_bits: float = 0.0
    total_consumed_bits: float = 0.0
    total_overflow_zeroized_bits: float = 0.0
    starvation_epochs: int = 0

    def tick_mint(self, dt_seconds: float) -> int:
        """Advance physical QKD minting by `dt_seconds`; returns whole minted bits added."""
        minted = self.key_rate_bps * max(0.0, dt_seconds)
        self.total_minted_bits += minted
        new_level = self.available_bits + minted
        if new_level > self.capacity_bits:
            self.total_overflow_zeroized_bits += new_level - self.capacity_bits
            new_level = self.capacity_bits
        added = max(0, int(new_level) - int(self.available_bits))
        self.available_bits = new_level
        return added

    def can_consume(self, bits_needed: int) -> bool:
        """Non-mutating check whether `bits_needed` QKD bits are currently available."""
        return self.available_bits + 1e-9 >= bits_needed

    def try_consume(self, bits_needed: int) -> bool:
        """Attempt to withdraw `bits_needed` QKD bits; records starvation if insufficient."""
        if not self.can_consume(bits_needed):
            self.starvation_epochs += 1
            return False
        self.available_bits = max(0.0, self.available_bits - bits_needed)
        self.total_consumed_bits += bits_needed
        return True
