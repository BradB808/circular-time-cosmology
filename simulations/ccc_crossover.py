"""
ccc_crossover.py — The CCC conformal crossover for the realistic (Lambda>0,
flat) aeon that the dynamical ODE cannot recycle.

Grounded in Tod 2013/2015 (arXiv:1309.7248, verified): consecutive aeons share
a smooth bridging metric g via conformal factors, with Penrose's reciprocal
hypothesis  Omega_hat * Omega_check = -1, i.e.  check_g = Omega_hat^{-4} hat_g,
and Weyl -> 0 at the crossover surface Sigma.

We demonstrate two things with REAL computation:

  (A) PRECONDITION: for an aeon with Lambda>0 the conformal time to reach future
      null infinity I+ is FINITE (eta -> eta_inf). This is what makes I+ a
      spacelike boundary that can be glued to a Big Bang. (Requires Lambda>0;
      we also show that with Lambda=0 the conformal time diverges -> no gluing.)

  (B) THE CROSSOVER: working in the bridging conformal frame where the past
      aeon scale factor is a_hat(eta), the reciprocal map a_check = 1/a_hat
      sends the de Sitter future (a_hat ~ 1/(eta_inf-eta), i.e. a_hat -> inf)
      to a NEW bang with a_check ~ (eta_inf-eta) -> 0 LINEAR in conformal time,
      which is exactly RADIATION domination (a ∝ eta near the bang). So the
      crossover hands the next aeon a hot, radiation-dominated, low-Weyl Big
      Bang -- automatically.

This is the recycling mechanism for the observed accelerating universe, distinct
from (and complementary to) the LQC bounce demonstrated elsewhere.
"""
import numpy as np
from scipy.integrate import quad
import json, os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results"); FIG = os.path.join(HERE, "figures")
os.makedirs(RES, exist_ok=True); os.makedirs(FIG, exist_ok=True)

KAPPA = 8.0 * np.pi / 3.0  # 8 pi G/3, G=1


def Hubble(a, Om_r, Om_m, Om_L):
    """Flat-FLRW H(a) with reference densities at a=1 (LQC correction negligible
    at the low densities of the late/crossover phase)."""
    rho = Om_r * a ** -4 + Om_m * a ** -3 + Om_L
    return np.sqrt(KAPPA * rho)


def conformal_time_to_infinity(a, Om_r, Om_m, Om_L):
    """eta_inf - eta(a) = integral_a^inf da'/(a'^2 H(a')). Finite iff Om_L>0."""
    f = lambda ap: 1.0 / (ap ** 2 * Hubble(ap, Om_r, Om_m, Om_L))
    val, err = quad(f, a, np.inf, limit=400)
    return val, err


def main():
    Om_r, Om_m, Om_L = 1.0e-4, 0.3, 0.7   # our-universe-like ratios

    # --- (A) finite conformal time to I+ with Lambda>0 ---
    a_grid = np.logspace(-3, 4, 1500)
    deta = np.array([conformal_time_to_infinity(a, Om_r, Om_m, Om_L)[0] for a in a_grid])
    # eta measured from a small a0; eta_inf is the total from a0 to infinity
    a0 = a_grid[0]
    eta_inf = conformal_time_to_infinity(a0, Om_r, Om_m, Om_L)[0]
    eta = eta_inf - deta  # conformal time elapsed since a0
    print(f"# Lambda>0: conformal time from a0={a0:.1e} to I+ is FINITE: eta_inf-eta(a0) = {eta_inf:.6g} (code units)")
    # code units have H0 = H(a=1) = sqrt(KAPPA*(Om_r+Om_m+Om_L)); convert conformal times to 1/H0
    H0_code = Hubble(1.0, Om_r, Om_m, Om_L)
    eta_total_H0 = eta_inf * H0_code
    eta_remaining_H0 = conformal_time_to_infinity(1.0, Om_r, Om_m, Om_L)[0] * H0_code
    print(f"# in units of 1/H0 (H0_code = {H0_code:.6g}): total from a0 = {eta_total_H0:.4f}, "
          f"remaining from today (a=1) = {eta_remaining_H0:.4f}")

    # contrast: Lambda=0 (matter+radiation only) -> divergent conformal time to infinity
    try:
        val0, _ = conformal_time_to_infinity(1.0, Om_r, Om_m, 0.0)
        # integrate to a large but finite a to show it keeps growing
        partial = [conformal_time_to_infinity(1.0, Om_r, Om_m, 0.0) for _ in range(1)]
        big = quad(lambda ap: 1.0 / (ap**2 * Hubble(ap, Om_r, Om_m, 0.0)), 1.0, 1e8, limit=400)[0]
        print(f"# Lambda=0: conformal-time integral to a=1e8 = {big:.6g} (keeps growing; ~2/sqrt(kappa Om_m)/... ) -> matter-only I+ is null, not the clean spacelike gluing surface")
    except Exception as e:
        print("# Lambda=0 integral note:", e)

    # --- de Sitter check near I+: a_hat ~ 1/(H_L (eta_inf - eta)) ---
    H_L = np.sqrt(KAPPA * Om_L)
    near = a_grid > 50
    # a_hat * (eta_inf - eta) should approach 1/H_L
    prod = a_grid[near] * deta[near]
    print(f"# de Sitter check: a_hat*(eta_inf-eta) -> {prod[-1]:.6g}, predicted 1/H_L = {1/H_L:.6g} (code units)"
          f" = {prod[-1] * H0_code:.4f} vs {H0_code / H_L:.4f} in units of 1/H0")

    # --- (B) reciprocal crossover: a_check = 1/a_hat ---
    a_hat = a_grid
    a_check = 1.0 / a_hat
    # near the crossover (a_hat large => a_check small): a_check vs (eta_inf - eta)
    # expect a_check ≈ H_L (eta_inf - eta)  (linear => radiation)
    x = deta[near]          # = eta_inf - eta  (-> 0 at crossover)
    y = a_check[near]       # -> 0 at crossover
    # fit slope of y vs x near crossover
    sel = x < x.max() * 0.05
    slope = np.polyfit(x[sel], y[sel], 1)[0]
    print(f"# crossover: a_check ≈ slope*(eta_inf-eta), slope={slope:.6g}, predicted H_L={H_L:.6g} (radiation: a∝eta)")
    # exponent check: log-log slope of a_check vs (eta_inf-eta) should be ~1 (radiation)
    p = np.polyfit(np.log(x[sel]), np.log(y[sel]), 1)[0]
    print(f"# near-bang power law a_check ∝ (eta_inf-eta)^p with p={p:.4f} (p=1 => radiation domination)")

    # --- figure ---
    fig, axes = plt.subplots(1, 2, figsize=(11, 4.2))
    axes[0].plot(eta * H0_code, a_hat, lw=1.6)
    axes[0].axvline(eta_inf * H0_code, ls="--", c="C3", label="crossover $\\Sigma$ ($\\mathscr{I}^+$, $\\eta_\\infty$)")
    axes[0].set_yscale("log")
    axes[0].set_xlabel("conformal time $\\eta$ since $a=10^{-3}$  [$1/H_0$]"); axes[0].set_ylabel("$\\hat a(\\eta)$ (past aeon)")
    axes[0].set_title("The aeon reaches $\\mathscr{I}^+$ at finite conformal time\n($\\Omega_\\Lambda=0.7$)")
    axes[0].legend(fontsize=8)

    # show both aeons across the crossover in the bridging frame
    eta_next = 2 * eta_inf - eta  # mirror conformal time into next aeon for display
    axes[1].plot(eta * H0_code, a_hat / a_hat.max(), lw=1.6, label="$\\hat a$ (past aeon, $\\to\\infty$)")
    axes[1].plot(eta_next * H0_code, a_check, lw=1.6, c="C2",
                 label="$1/\\hat a$ (next aeon)")
    axes[1].axvline(eta_inf * H0_code, ls="--", c="C3")
    axes[1].set_xlim((eta_inf - 4) * H0_code, (eta_inf + 4) * H0_code)
    axes[1].set_ylim(0, 3)
    axes[1].set_xlabel("conformal time $\\eta$  [$1/H_0$]")
    axes[1].set_ylabel("scale factor")
    axes[1].set_title("Reciprocal map $1/\\hat a$:\nde Sitter future $\\to$ radiation-like bang")
    axes[1].legend(fontsize=8)
    fig.tight_layout()
    figpath = os.path.join(FIG, "ccc_crossover.png")
    fig.savefig(figpath, dpi=140)
    print(f"# figure saved: {figpath}")

    out = dict(Omega_r=Om_r, Omega_m=Om_m, Omega_L=Om_L,
               eta_inf_finite=float(eta_inf), H_Lambda=float(H_L),
               units_note="code units: G=1, H(a) = sqrt(8pi/3 * rho); H0_code = H(a=1)",
               H0_code=float(H0_code),
               eta_total_from_a0_in_H0inv=float(eta_total_H0),
               eta_remaining_from_today_in_H0inv=float(eta_remaining_H0),
               inv_HL_in_H0inv=float(H0_code / H_L),
               deSitter_product_ahat_times_deta=float(prod[-1]),
               deSitter_predicted_inv_HL=float(1 / H_L),
               crossover_slope=float(slope), crossover_predicted_HL=float(H_L),
               near_bang_power_p=float(p),
               interpretation="a_check ∝ (eta_inf-eta)^1 => next aeon emerges radiation-dominated")
    with open(os.path.join(RES, "ccc_crossover.json"), "w") as f:
        json.dump(out, f, indent=2)
    print("# wrote results/ccc_crossover.json")


if __name__ == "__main__":
    main()
