"""
Information-theoretic QKD security rate bounds from the literature:
  - Shor–Preskill (2000) single-photon BB84 bound
  - Gottesman–Lo–Lütkenhaus–Preskill (GLLP 2004) lossy + multi-photon PNS bound
  - Lo–Ma–Chen (2005) decoy-state BB84 single-photon yield & phase-error bound
  - Tomamichel et al. (2012) finite-key composable security length
"""

from __future__ import annotations

import math
import numpy as np


def binary_entropy(p: float) -> float:
    """Binary Shannon entropy h_2(p) in bits."""
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return float(-p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p))


def shor_preskill_per_sifted(qber: float, f_ec: float = 1.16) -> float:
    """
    Shor–Preskill (2000) secret key fraction per sifted single-photon bit:
      r = max(0, 1 - f_EC * h_2(Q) - h_2(Q)).
    Positive for all Q < 11.0% (at f_EC = 1.0) or Q < 9.95% (at f_EC = 1.16).
    """
    if qber < 0.0 or qber >= 0.5:
        return 0.0
    h = binary_entropy(qber)
    return max(0.0, 1.0 - (1.0 + f_ec) * h)


def pns_tagged_fraction(p_multi: float, eta: float) -> float:
    """
    Fraction Delta of Bob's detected clicks that originate from multi-photon pulses
    under an optimal PNS adversary: Delta = min(1, p_multi / eta).
    """
    if eta <= 0.0:
        return 1.0
    return min(1.0, max(0.0, p_multi / eta))


def wcp_multi_photon_prob(mu: float) -> float:
    """Poissonian probability P(n >= 2) = 1 - e^{-mu}(1 + mu) for a WCP laser."""
    if mu <= 0.0:
        return 0.0
    return 1.0 - math.exp(-mu) * (1.0 + mu)


def gllp_key_rate(
    eta: float,
    delta: float,
    qber: float,
    f_ec: float = 1.16,
    sift_factor: float = 0.5,
) -> float:
    """
    Gottesman–Lo–Lütkenhaus–Preskill (GLLP 2004) secret key rate per sent pulse:
      R = sift_factor * eta * [ (1 - Delta) * (1 - h_2(Q / (1 - Delta))) - f_EC * h_2(Q) ]

    Note:
      - For unique single photons: Delta = 0 -> R > 0 for ALL eta > 0 (arbitrary loss!)
        whenever (1 + f_EC) * h_2(Q) < 1.
      - For duplicate photons with p_multi >= eta: Delta = 1 -> R = 0 (PNS collapse!).
    """
    if eta <= 0.0 or delta >= 1.0:
        return 0.0
    e_single = qber / (1.0 - delta)
    if e_single >= 0.5:
        return 0.0
    inner = (1.0 - delta) * (1.0 - binary_entropy(e_single)) - f_ec * binary_entropy(qber)
    return max(0.0, sift_factor * eta * inner)


def gllp_wcp_no_decoy_rate(
    eta: float,
    mu: float = 0.5,
    qber_opt: float = 0.015,
    dark_prob: float = 1e-6,
    f_ec: float = 1.16,
    sift_factor: float = 0.5,
) -> float:
    """
    Unprotected Weak Coherent Pulse (WCP) BB84 without decoy states under PNS.
    Total gain Q_mu = 1 - (1 - Y_0) * exp(-mu * eta).
    Tagged fraction Delta = P(n >= 2) / Q_mu.
    """
    q_mu = 1.0 - (1.0 - dark_prob) * math.exp(-mu * eta)
    if q_mu <= 0.0:
        return 0.0
    # Effective QBER including dark counts
    e_mu = (0.5 * dark_prob + qber_opt * (1.0 - math.exp(-mu * eta))) / q_mu
    p_multi = wcp_multi_photon_prob(mu)
    delta = min(1.0, p_multi / q_mu)
    if delta >= 1.0:
        return 0.0
    e1 = e_mu / (1.0 - delta)
    if e1 >= 0.5:
        return 0.0
    inner = (1.0 - delta) * (1.0 - binary_entropy(e1)) - f_ec * binary_entropy(e_mu)
    return max(0.0, sift_factor * q_mu * inner)


def decoy_state_bb84_rate(
    eta: float,
    mu: float = 0.5,
    nu: float = 0.1,
    qber_opt: float = 0.015,
    dark_prob: float = 1e-6,
    f_ec: float = 1.16,
    sift_factor: float = 0.5,
) -> float:
    """
    Lo–Ma–Chen (2005) weak + vacuum decoy-state BB84 secret key rate per signal pulse.
    Uses signal intensity mu, decoy intensity nu (0 < nu < mu), and vacuum (0) to
    bound the single-photon yield Y_1^L and single-photon error rate e_1^U, defeating PNS!
    """
    y0 = dark_prob
    q_mu = y0 + 1.0 - math.exp(-mu * eta)
    q_nu = y0 + 1.0 - math.exp(-nu * eta)
    e_mu_q_mu = 0.5 * y0 + qber_opt * (1.0 - math.exp(-mu * eta))
    e_nu_q_nu = 0.5 * y0 + qber_opt * (1.0 - math.exp(-nu * eta))

    e_mu = e_mu_q_mu / q_mu if q_mu > 0 else 0.5

    # Ma et al. (2005) Eq. (34) lower bound on Y_1
    denom = mu * nu - nu * nu
    if denom <= 0.0:
        return 0.0
    y1_lower = (mu / denom) * (
        q_nu * math.exp(nu)
        - q_mu * math.exp(mu) * (nu * nu) / (mu * mu)
        - ((mu * mu - nu * nu) / (mu * mu)) * y0
    )
    y1_lower = max(0.0, min(1.0, y1_lower))
    q1_lower = mu * math.exp(-mu) * y1_lower

    # Ma et al. (2005) Eq. (37) upper bound on e_1
    if y1_lower <= 0.0:
        return 0.0
    e1_upper = (e_nu_q_nu * math.exp(nu) - 0.5 * y0) / (y1_lower * nu)
    e1_upper = max(0.0, min(0.5, e1_upper))

    rate = sift_factor * (q1_lower * (1.0 - binary_entropy(e1_upper)) - q_mu * f_ec * binary_entropy(e_mu))
    return max(0.0, rate)


def finite_key_secret_length(
    n_key: int,
    n_check: int,
    qber_est: float,
    leak_ec_bits: int,
    eps_sec: float = 1e-9,
    eps_cor: float = 1e-12,
) -> int:
    """
    Tomamichel et al. (2012) composable finite-key secret length for single-photon BB84:
      l <= floor( n_key * (1 - h_2(Q + mu_stat)) - leak_EC - log2(2 / eps_cor) - 2 * log2(1 / eps_PA) )
    where mu_stat is the Serfling finite-sample statistical fluctuation bound.
    """
    if n_key <= 0 or n_check <= 0:
        return 0
    eps_bar = eps_sec / 3.0
    eps_pa = eps_sec / 3.0

    # Serfling finite-sample statistical bound on phase error rate
    n_total = n_key + n_check
    mu_stat = math.sqrt(
        (n_total * (n_check + 1)) / (2.0 * n_key * (n_check ** 2))
        * math.log(1.0 / eps_bar)
    )
    q_upper = min(0.5, qber_est + mu_stat)
    if q_upper >= 0.5:
        return 0

    pa_overhead = math.log2(2.0 / eps_cor) + 2.0 * math.log2(1.0 / (2.0 * eps_pa))
    raw_len = n_key * (1.0 - binary_entropy(q_upper)) - leak_ec_bits - pa_overhead
    return max(0, int(math.floor(raw_len)))


def loss_curve_table(
    loss_rates: np.ndarray,
    qber: float = 0.015,
    mu: float = 0.5,
    f_ec: float = 1.16,
) -> dict[str, np.ndarray]:
    """Compute theoretical secret key rates across a grid of photon loss rates."""
    etas = np.clip(1.0 - loss_rates, 1e-6, 1.0)
    single_rates = np.array([gllp_key_rate(e, 0.0, qber, f_ec) for e in etas])
    dup50_rates = np.array([gllp_key_rate(e, pns_tagged_fraction(0.50, e), qber, f_ec) for e in etas])
    wcp_no_decoy = np.array([gllp_wcp_no_decoy_rate(e, mu=mu, qber_opt=qber, f_ec=f_ec) for e in etas])
    wcp_decoy = np.array([decoy_state_bb84_rate(e, mu=mu, nu=0.1, qber_opt=qber, f_ec=f_ec) for e in etas])
    return {
        "loss_rate": loss_rates,
        "eta": etas,
        "single_photon": single_rates,
        "dup50_pns": dup50_rates,
        "wcp_no_decoy": wcp_no_decoy,
        "wcp_decoy": wcp_decoy,
    }
