"""
seam_perturbation_numbers.py -- the numbers of the loop-quantum seam correction to tensor transfer.

(1) Seam constants in units a_B = t_B = 1 (exact bounce a(t)^4 = 1 + t^2):
      delta_tau = lim_{t->inf} [2 sqrt(t) - tau(t)],   predicted 2 C4 = 2 sqrt(pi) Gamma(3/4)/Gamma(1/4)
      G_inf     = int_0^inf (1 + t^2)^{-3/4} dt,       predicted pi / (2 C4)
(2) Independent O(k^2) computation of the seam transfer. With h = 1 + k^2 h1 + O(k^4) the tensor
    equation (a^2 h')' = -k^2 a^2 h (prime = conformal time) gives (a^2 h1')' = -a^2. The incoming mode
    is the regular radiation branch of the contracting asymptote a_in = (delta_tau - tau)/2, i.e.
    h1 -> -(delta_tau - tau)^2/6. At late times h1 -> -(tau + delta_tau)^2/6 + alpha1 - b/(tau + delta_tau)
    against the outgoing asymptote a_out = (tau + delta_tau)/2, so the amplitude of the regular branch is
    A = 1 + alpha1 k^2 and T_seam = 1 - c2 (k delta_tau)^2 with c2 = -alpha1 / delta_tau^2.
(3) Physical numbers on the Planck 2018 background (a = 1 today): a_B = (rho_r0/rho_c)^{1/4},
    t_B = sqrt(3/(4 kappa rho_c)), comoving delta_tau = 2 C4 t_B / a_B, the correction at the CMB pivot,
    the wavenumber at which it reaches one percent, and its ratio to the comoving Planck scale at the
    bounce, 2 pi a_B / l_Pl.

Run:  python seam_perturbation_numbers.py      Writes results/seam_perturbation_numbers.json
"""
import json
import os

import numpy as np
from scipy import integrate, special

HERE = os.path.dirname(os.path.abspath(__file__))

C4 = np.sqrt(np.pi) * special.gamma(0.75) / special.gamma(0.25)


def a_of_t(t):
    return (1.0 + t * t) ** 0.25


def seam_constants():
    # delta_tau = int_0^inf [s^{-1/2} - (1+s^2)^{-1/4}] ds  (tau(t) = 2 sqrt(t) - delta_tau + o(1))
    f = lambda s: s ** -0.5 - (1.0 + s * s) ** -0.25
    d1 = integrate.quad(f, 0, 1, limit=400, epsabs=1e-14, epsrel=1e-13)[0]
    d2 = integrate.quad(f, 1, np.inf, limit=400, epsabs=1e-14, epsrel=1e-13)[0]
    delta_tau = d1 + d2
    G_inf = integrate.quad(lambda t: (1.0 + t * t) ** -0.75, 0, np.inf, limit=400, epsabs=1e-14, epsrel=1e-13)[0]
    return delta_tau, G_inf


def okk_transfer(delta_tau, L):
    """alpha1 and b from integrating (a^2 h1')' = -a^2 in proper time t over [-L, L]."""
    # state y = [tau, I, K]:  tau' = 1/a;  I' = (a^2 - a_in^2)/a  (I = int (a^2 - a_in^2) dtau);
    # K' = (J/a^2 - J_in/a_in^2)/a with J = J_in - I, J_in = (delta_tau - tau)^3/12, a_in^2 = (delta_tau - tau)^2/4
    def rhs(t, y):
        tau, I, K = y
        a = a_of_t(t)
        ain2 = 0.25 * (delta_tau - tau) ** 2
        Jin = (delta_tau - tau) ** 3 / 12.0
        J = Jin - I
        return [1.0 / a, (a * a - ain2) / a, (J / (a * a) - Jin / ain2) / a]

    # start: tau(-L) from the exact integral; tails beyond -L neglected (they vanish as L -> inf)
    tau0 = -integrate.quad(lambda s: 1.0 / a_of_t(s), 0, L, limit=2000, epsabs=1e-13, epsrel=1e-13)[0]
    sol = integrate.solve_ivp(rhs, [-L, L], [tau0, 0.0, 0.0], method="DOP853", rtol=1e-12, atol=1e-14,
                              dense_output=False)
    tau, I, K = sol.y[:, -1]
    alpha1 = K + (2.0 / 3.0) * tau * delta_tau            # h1 + (tau+dtau)^2/6 at late times
    Jout = -(tau + delta_tau) ** 3 / 12.0
    Jin = (delta_tau - tau) ** 3 / 12.0
    beta = (Jin - I) - Jout                                  # = b/4
    return alpha1, 4.0 * beta


def main():
    out = {}
    delta_tau, G_inf = seam_constants()
    out["C4"] = float(C4)
    out["delta_tau_units_aB_tB"] = float(delta_tau)
    out["delta_tau_predicted_2C4"] = float(2 * C4)
    out["G_inf"] = float(G_inf)
    out["G_inf_predicted_pi_over_2C4"] = float(np.pi / (2 * C4))
    print(f"delta_tau = {delta_tau:.10f}  (2 C4 = {2 * C4:.10f})")
    print(f"G_inf     = {G_inf:.10f}  (pi/(2 C4) = {np.pi / (2 * C4):.10f})")

    # O(k^2) transfer, extrapolated in L
    Ls = [1e3, 4e3, 1.6e4, 6.4e4, 2.56e5]
    rows = []
    for L in Ls:
        a1, b = okk_transfer(delta_tau, L)
        rows.append((L, a1, b))
        print(f"L = {L:9.0f}:  (1 - A)/k^2 = {-a1:.6f}   b = {b:.6f}")
    Larr = np.array([r[0] for r in rows])
    a1arr = np.array([r[1] for r in rows])
    barr = np.array([r[2] for r in rows])
    # fit alpha1(L) = alpha1_inf + c L^{-1/2} on the largest three L
    X = np.vstack([np.ones(3), Larr[-3:] ** -0.5]).T
    a1_inf = float(np.linalg.lstsq(X, a1arr[-3:], rcond=None)[0][0])
    b_inf = float(np.linalg.lstsq(X, barr[-3:], rcond=None)[0][0])
    c2 = -a1_inf / delta_tau ** 2
    out["okk"] = {"L": Ls, "one_minus_A_over_k2": [-r[1] for r in rows], "b": [r[2] for r in rows],
                  "one_minus_A_over_k2_extrapolated": -a1_inf, "b_extrapolated": b_inf,
                  "c2": c2, "B_coefficient_of_(k dtau)^3": b_inf / delta_tau ** 3}
    print(f"extrapolated (1 - A)/k^2 = {-a1_inf:.5f};  c2 = {c2:.5f};  b = {b_inf:.5f}  "
          f"(B = {b_inf / delta_tau ** 3:.3f} (k delta_tau)^3)")

    # physical numbers, Planck 2018
    c, hbar, G = 2.99792458e8, 1.054571817e-34, 6.67430e-11
    Mpc = 3.0856775814913673e22
    H0 = 67.36e3 / Mpc
    h = 0.6736
    Omega_gamma = 2.4728e-5 / h ** 2          # T_CMB = 2.7255 K
    Omega_r = Omega_gamma * (1 + 0.22711 * 3.046)
    rho_crit0 = 3 * H0 ** 2 / (8 * np.pi * G)
    rho_Pl = c ** 5 / (hbar * G ** 2)
    rho_c = 0.41 * rho_Pl
    t_Pl = np.sqrt(hbar * G / c ** 5)
    l_Pl = c * t_Pl
    aB = (Omega_r * rho_crit0 / rho_c) ** 0.25
    tB = np.sqrt(3.0 / (4 * 8 * np.pi * 0.41)) * t_Pl
    dtau_Mpc = 2 * C4 * c * tB / aB / Mpc
    k_pivot = 0.05
    corr_pivot = c2 * (k_pivot * dtau_Mpc) ** 2
    k_1pct = np.sqrt(0.01 / c2) / dtau_Mpc
    k_Planck = 2 * np.pi * aB / (l_Pl / Mpc)
    corr_k10 = c2 * (10.0 * dtau_Mpc) ** 2
    Omega_m = 0.3153
    rho_L_over_rho_c = (1.0 - Omega_m - Omega_r) * rho_crit0 / rho_c
    out["physical"] = {"Omega_r": Omega_r, "a_B": aB, "t_B_in_t_Pl": tB / t_Pl, "delta_tau_comoving_Mpc": dtau_Mpc,
                       "correction_at_pivot_0.05_per_Mpc": corr_pivot, "k_at_one_percent_per_Mpc": k_1pct,
                       "comoving_Planck_wavenumber_2pi_aB_over_lPl_per_Mpc": k_Planck,
                       "ratio_kPlanck_over_k1pct": k_Planck / k_1pct, "correction_at_k_10_per_Mpc": corr_k10,
                       "rho_Lambda_over_rho_c": rho_L_over_rho_c}
    for kk, v in out["physical"].items():
        print(f"{kk:48s} {v:.4g}")

    ok = {"delta_tau_equals_2C4": bool(abs(delta_tau - 2 * C4) < 1e-8),
          "G_inf_equals_pi_over_2C4": bool(abs(G_inf - np.pi / (2 * C4)) < 1e-8)}
    out["checks"] = ok
    print("CHECKS:", ok)
    os.makedirs(os.path.join(HERE, "results"), exist_ok=True)
    with open(os.path.join(HERE, "results", "seam_perturbation_numbers.json"), "w") as fh:
        json.dump(out, fh, indent=2)
    print("# wrote results/seam_perturbation_numbers.json")


if __name__ == "__main__":
    main()
