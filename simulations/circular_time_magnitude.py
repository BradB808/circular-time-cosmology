"""
circular_time_magnitude.py — The magnitude of the circular-time vacuum stress
for the observed universe.

The flat computation (lorentzian_stress.py; Gott & Li 1998, Sec. VI) gives, for a
conformally coupled massless scalar on Minkowski space with t ~ t + T,

    <T_mu_nu> = diag( pi^2/(30 T^4), pi^2/(90 T^4), pi^2/(90 T^4), pi^2/(90 T^4) ).

A flat FLRW universe with periodic CONFORMAL time, (eta, x) ~ (eta + P, x) and
g = a^2(eta) eta_flat, is conformal to that cylinder, so for a conformally
coupled field the identification-induced part of the renormalized stress is the
conformal transform of the flat result,

    rho_top(a) = (pi^2/30) / (a P)^4  =  (pi^2/30) / L^4,   p = rho/3,

where L = a P is the physical (proper) length that the conformal period P
subtends at scale factor a. It redshifts exactly like radiation, so its RATIO to
the photon density is the same at every epoch. The local anomaly terms (Brown &
Cassidy 1977; Birrell & Davies Sec. 6.3) are independent of the identification
and of order H^4/(2880 pi^2); they are estimated separately below.

This script computes, for Planck-2018 parameters:
  * P = total conformal lifetime of the aeon = Int_0^inf da / (a^2 H(a))
    (finite because Lambda > 0; cf. ccc_crossover.py),
  * rho_top today, and its ratios to rho_crit, rho_Lambda, rho_gamma,
  * the equivalent Delta N_eff,
  * the effective temperature 1/P,
  * the size of the anomaly terms today for comparison,
and writes results/circular_time_magnitude.json and a figure.

Every number printed comes from this run. Planck 2018 (TT,TE,EE+lowE+lensing):
H0 = 67.36 km/s/Mpc, Omega_m = 0.3153, T_CMB = 2.7255 K, N_eff = 3.046.
"""
import json, os
import numpy as np
from scipy.integrate import quad
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results"); FIG = os.path.join(HERE, "figures")
os.makedirs(RES, exist_ok=True); os.makedirs(FIG, exist_ok=True)

# ---------- physical constants (SI, CODATA) ----------
c      = 2.99792458e8        # m/s
hbar   = 1.054571817e-34     # J s
G      = 6.67430e-11         # m^3 kg^-1 s^-2
kB     = 1.380649e-23        # J/K
Mpc    = 3.0856775814913673e22  # m

# Planck units
t_Pl   = np.sqrt(hbar * G / c**5)      # s
l_Pl   = np.sqrt(hbar * G / c**3)      # m
rho_Pl = c**5 / (hbar * G**2)          # kg/m^3  (Planck density)

# ---------- Planck 2018 background ----------
H0_kms = 67.36
H0     = H0_kms * 1e3 / Mpc            # s^-1
h      = H0_kms / 100.0
T_cmb  = 2.7255                        # K
Neff   = 3.046
Om_m   = 0.3153

# photon density from first principles: rho_gamma = (pi^2/15) (kT)^4 / (hbar^3 c^5)
rho_gamma = (np.pi**2 / 15.0) * (kB * T_cmb)**4 / (hbar**3 * c**5)   # J/m^3 / c^2 -> use energy density
u_gamma   = (np.pi**2 / 15.0) * (kB * T_cmb)**4 / (hbar * c)**3      # J/m^3 (energy density)
rho_crit  = 3.0 * H0**2 * c**2 / (8.0 * np.pi * G)                   # J/m^3 (energy density)
Om_g      = u_gamma / rho_crit
Om_r      = Om_g * (1.0 + 0.2271 * Neff)   # photons + relativistic neutrinos
Om_L      = 1.0 - Om_m - Om_r

def E(a):
    return np.sqrt(Om_r / a**4 + Om_m / a**3 + Om_L)

def main():
    print("# Planck 2018 flat LCDM: H0=%.2f km/s/Mpc, Om_m=%.4f, Om_r=%.3e, Om_L=%.4f"
          % (H0_kms, Om_m, Om_r, Om_L))

    # ---- total conformal lifetime of the aeon (a0 = 1 frame): P = Int_0^inf da/(a^2 E(a)) / H0
    # split at a=1 for quadrature robustness
    I1, e1 = quad(lambda a: 1.0 / (a**2 * E(a)), 0.0, 1.0, limit=400)
    I2, e2 = quad(lambda a: 1.0 / (a**2 * E(a)), 1.0, np.inf, limit=400)
    P_H0 = I1 + I2                       # in units of 1/H0
    eta_today_H0 = I1                    # conformal age today, units 1/H0
    P_s   = P_H0 / H0                    # seconds (conformal time x c = comoving length/c)
    L0_m  = c * P_s                      # physical length today (a0=1): L = a0 * P
    L0_Gly = L0_m / (9.4607e15 * 1e9)
    print("# conformal lifetime of the aeon: P = %.6f / H0  (today's conformal age = %.6f / H0)"
          % (P_H0, eta_today_H0))
    print("#   quadrature errors: %.1e, %.1e" % (e1, e2))
    print("#   physical length today L0 = c*P = %.4e m = %.2f Gly" % (L0_m, L0_Gly))

    # ---- topological (circular-time) vacuum energy density today: u_top = (pi^2/30) (hbar c) / L^4
    u_top0 = (np.pi**2 / 30.0) * hbar * c / L0_m**4      # J/m^3
    ratio_crit  = u_top0 / rho_crit
    ratio_gamma = u_top0 / u_gamma                        # constant at ALL epochs (both ~ a^-4)
    u_L         = Om_L * rho_crit
    ratio_L     = u_top0 / u_L
    # Delta N_eff: one neutrino species has u_nu = (7/8)(4/11)^{4/3} u_gamma
    dNeff = ratio_gamma / ((7.0/8.0) * (4.0/11.0)**(4.0/3.0))
    # effective temperature of the (non-thermal) radiation-form stress: T_eff = hbar c/(kB L)
    T_eff = hbar * c / (kB * L0_m)
    print("# topological vacuum stress today:")
    print("#   u_top = %.4e J/m^3" % u_top0)
    print("#   u_top/u_crit   = %.3e" % ratio_crit)
    print("#   u_top/u_Lambda = %.3e" % ratio_L)
    print("#   u_top/u_gamma  = %.3e   (epoch-independent: both scale as a^-4)" % ratio_gamma)
    print("#   equivalent Delta N_eff = %.3e" % dNeff)
    print("#   T_eff = 1/(P) = %.3e K  (vs T_CMB = %.4f K)" % (T_eff, T_cmb))

    # in Planck units
    u_top_pl  = u_top0 / (rho_Pl * c**2)
    H0_pl     = H0 * t_Pl
    print("#   in Planck units: u_top = %.3e rho_Pl ; H0 = %.3e / t_Pl" % (u_top_pl, H0_pl))

    # ---- anomaly terms, order of magnitude today ----
    # local geometric terms ~ (1/(2880 pi^2)) x O(H^4) (Birrell-Davies Sec 6.3); today H = H0.
    u_anom = (1.0 / (2880.0 * np.pi**2)) * (H0 / c)**4 * hbar * c   # J/m^3 (order of magnitude)
    print("# anomaly-term scale today: ~ H0^4/(2880 pi^2) = %.3e J/m^3  (u_anom/u_crit = %.1e)"
          % (u_anom, u_anom / rho_crit))
    print("#   (local, identification-independent; also utterly negligible)")

    # ---- figure: density history with the topological component ----
    a = np.logspace(-8, 4, 600)
    u_r = Om_r * rho_crit / a**4
    u_m = Om_m * rho_crit / a**3
    uL  = Om_L * rho_crit * np.ones_like(a)
    u_t = u_top0 / a**4
    fig, ax = plt.subplots(figsize=(7.2, 4.6))
    ax.loglog(a, u_r, label=r"radiation", lw=1.6)
    ax.loglog(a, u_m, label=r"matter", lw=1.6)
    ax.loglog(a, uL,  label=r"$\Lambda$", lw=1.6)
    ax.loglog(a, u_t, label=r"circular-time term $\propto (aP)^{-4}$", lw=2.0, ls="--", c="C3")
    ax.set_xlabel(r"scale factor $a$ ($a_0=1$)")
    ax.set_ylabel(r"energy density [J m$^{-3}$]")
    ax.set_title("The circular-time vacuum term tracks radiation,\n"
                 r"suppressed by a constant factor $u_{\rm top}/u_\gamma \approx$ %.1e" % ratio_gamma)
    ax.legend(fontsize=9)
    fig.tight_layout()
    figpath = os.path.join(FIG, "circular_time_magnitude.png")
    fig.savefig(figpath, dpi=140)
    print("# figure saved: %s" % figpath)

    out = dict(H0_kms=H0_kms, Om_m=Om_m, Om_r=Om_r, Om_L=Om_L, T_cmb=T_cmb, Neff=Neff,
               P_over_H0inv=P_H0, eta_today_over_H0inv=eta_today_H0,
               L0_m=L0_m, L0_Gly=L0_Gly,
               u_top_J_per_m3=u_top0, u_gamma_J_per_m3=u_gamma, u_crit_J_per_m3=rho_crit,
               ratio_top_crit=ratio_crit, ratio_top_gamma=ratio_gamma, ratio_top_Lambda=ratio_L,
               delta_Neff=dNeff, T_eff_K=T_eff,
               u_top_Planck=u_top_pl, H0_Planck=H0_pl,
               anomaly_scale_J_per_m3=u_anom)
    with open(os.path.join(RES, "circular_time_magnitude.json"), "w") as f:
        json.dump(out, f, indent=2)
    print("# wrote results/circular_time_magnitude.json")


if __name__ == "__main__":
    main()
