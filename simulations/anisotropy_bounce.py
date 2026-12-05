"""
anisotropy_bounce.py — Does the cycle survive anisotropy (shear)?

A classic worry for closed cyclic universes: shear energy density scales as
rho_shear ∝ a^{-6} (a "stiff" component, w=1), which BEATS radiation (a^{-4})
and curvature (a^{-2}) as a -> 0. In classical GR this drives the
BKL/Mixmaster chaotic approach to the singularity and can destroy the cycle.

In LQC the total density is capped at rho_c, so we test (homogeneous Bianchi-I
level, shear modelled as a stiff fluid in the averaged Friedmann equation):
  (1) the bounce still occurs and CAPS the total density at ~rho_c no matter how
      large the shear (no shear-driven singularity);
  (2) genuine cycles persist over a finite range of shear amplitudes, and we find
      the largest shear for which 2 turning points (a bounce + a turnaround) still
      exist (beyond which the universe no longer recollapses -> single bounce).

Caveat: the shear is modelled as a stiff (w=1, a^-6) term added to the isotropic LQC
Friedmann equation, a proxy for homogeneous shear, not Bianchi-I LQC proper
(Ashtekar & Wilson-Ewing 2009). Inhomogeneous BKL mode growth is left open.
"""
import numpy as np
import json, os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from lqc_core import Model, Fluid, KAPPA

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results"); FIG = os.path.join(HERE, "figures")
os.makedirs(RES, exist_ok=True); os.makedirs(FIG, exist_ok=True)

_CBRT2 = 2.0 ** (1.0 / 3.0)
_W1 = 1.0 / (2.0 - _CBRT2); _W0 = -_CBRT2 / (2.0 - _CBRT2)
C = (_W1 / 2.0, (_W0 + _W1) / 2.0, (_W0 + _W1) / 2.0, _W1 / 2.0)
D = (_W1, _W0, _W1)


def integrate_cycle(model, a0, dt, n_steps):
    a, v = a0, 0.0
    A = np.empty(n_steps + 1); A[0] = a
    rho = np.empty(n_steps + 1); rho[0] = float(model.rho(a))
    for i in range(n_steps):
        a = a + C[0] * dt * v; v = v + D[0] * dt * 0.5 * float(model.Fprime(a))
        a = a + C[1] * dt * v; v = v + D[1] * dt * 0.5 * float(model.Fprime(a))
        a = a + C[2] * dt * v; v = v + D[2] * dt * 0.5 * float(model.Fprime(a))
        a = a + C[3] * dt * v
        A[i + 1] = a; rho[i + 1] = float(model.rho(a))
    return A, rho


def main():
    rho_c = 0.41; k = 1.0
    A_r = 4.8609  # radiation amplitude (same family)

    # --- (1) bounce caps total density regardless of shear ---
    shear_vals = [0.0, 0.5, 2.0, 10.0, 50.0]
    bounce_densities = []
    for S in shear_vals:
        fl = [Fluid(A=A_r, w=1.0/3.0, name="rad")]
        if S > 0:
            fl.append(Fluid(A=S, w=1.0, name="shear"))  # stiff w=1 ~ a^-6
        m = Model(fluids=fl, k=k, rho_c=rho_c)
        tps = m.turning_points(a_lo=1e-4, a_hi=1e4, n_scan=120000)
        if len(tps) >= 1:
            a_b = float(tps[0])
            bounce_densities.append((S, a_b, float(m.rho(a_b)), len(tps)))
    print("# CLOSED (k=+1) model: shear S | a_bounce | rho_total(a_bounce) | radiation share | n_turning_points")
    closed_rows = []
    for S, ab, rb, n in bounce_densities:
        rad = A_r / ab ** 4
        closed_rows.append(dict(S=S, a_bounce=ab, rho_total_over_rhoc=rb / rho_c, rho_rad_over_rhoc=rad / rho_c, n_tp=n))
        print(f"#   {S:6.2f} | {ab:.5g} | {rb/rho_c:.3f} rho_c | radiation {rad/rho_c:.3f} rho_c | {n}")

    # --- (1b) the FLAT seam (k = 0): the bounce is exactly at rho_total = rho_c for any shear;
    #          report how the bounce density splits between radiation and the stiff (shear) term ---
    from scipy.optimize import brentq
    flat_rows = []
    print("# FLAT (k=0) seam: shear S | a_bounce | rho_total/rho_c | radiation share | shear share")
    for S in shear_vals:
        f = lambda a: A_r / a ** 4 + S / a ** 6 - rho_c
        ab = brentq(f, 1e-3, 1e3, xtol=1e-14)
        rad, sh = A_r / ab ** 4, S / ab ** 6
        flat_rows.append(dict(S=S, a_bounce=ab, rho_total_over_rhoc=(rad + sh) / rho_c,
                              rho_rad_over_rhoc=rad / rho_c, rho_shear_over_rhoc=sh / rho_c))
        print(f"#   {S:6.2f} | {ab:.5g} | {(rad + sh)/rho_c:.4f} | {rad/rho_c:.3f} | {sh/rho_c:.3f}")

    # --- (2) largest shear that still yields a cycle (2 turning points) ---
    Ss = np.logspace(-2, 3, 400)
    cycles = []
    a_mins, a_maxs = [], []
    for S in Ss:
        fl = [Fluid(A=A_r, w=1.0/3.0), Fluid(A=S, w=1.0)]
        m = Model(fluids=fl, k=k, rho_c=rho_c)
        tps = m.turning_points(a_lo=1e-4, a_hi=1e4, n_scan=60000)
        if len(tps) == 2:
            cycles.append(S); a_mins.append(float(tps[0])); a_maxs.append(float(tps[1]))
    S_max_cycle = max(cycles) if cycles else float("nan")
    print(f"# cycles persist for shear S up to ~{S_max_cycle:.4g} "
          f"(beyond this the closed universe no longer recollapses)")

    # --- integrate one cycle each for a few shear values; show rho capped ---
    fig, axes = plt.subplots(1, 3, figsize=(14, 4))
    for S in [0.0, 2.0, 20.0]:
        fl = [Fluid(A=A_r, w=1.0/3.0)]
        if S > 0:
            fl.append(Fluid(A=S, w=1.0))
        m = Model(fluids=fl, k=k, rho_c=rho_c)
        tps = m.turning_points(a_lo=1e-4, a_hi=1e4, n_scan=120000)
        if len(tps) < 2:
            continue
        a0 = float(tps[0])
        A_hist, rho_hist = integrate_cycle(m, a0, 1e-3, 30000)
        tau = np.arange(len(A_hist)) * 1e-3
        axes[0].plot(tau, A_hist, lw=1.2, label=f"shear S={S:g}")
        axes[1].plot(tau, rho_hist / rho_c, lw=1.2, label=f"S={S:g}")
    axes[0].set_xlabel("$\\tau$ [$t_{Pl}$]"); axes[0].set_ylabel("$a$")
    axes[0].set_title("Cycle persists with homogeneous shear"); axes[0].legend(fontsize=8)
    axes[1].axhline(1.0, ls="--", c="k", lw=0.8, label="$\\rho_c$")
    axes[1].set_xlabel("$\\tau$ [$t_{Pl}$]"); axes[1].set_ylabel("$\\rho/\\rho_c$")
    axes[1].set_title("Total density capped at $\\rho_c$ at the bounce"); axes[1].legend(fontsize=8)

    axes[2].semilogx(cycles, a_mins, label="$a_{min}$ (bounce)")
    axes[2].semilogx(cycles, a_maxs, label="$a_{max}$ (turnaround)")
    axes[2].axvline(S_max_cycle, ls="--", c="C3", label=f"max shear $\\approx${S_max_cycle:.2g}")
    axes[2].set_xlabel("shear amplitude $S$"); axes[2].set_ylabel("scale factor")
    axes[2].set_title("Cycle endpoints vs shear"); axes[2].legend(fontsize=8)
    fig.tight_layout()
    figpath = os.path.join(FIG, "anisotropy_bounce.png")
    fig.savefig(figpath, dpi=140)
    print(f"# figure saved: {figpath}")

    out = dict(rho_c=rho_c, k=k, A_radiation=A_r,
               closed_model_bounce=closed_rows, flat_seam_bounce=flat_rows,
               model_note="isotropic LQC Friedmann equation with an added stiff (w=1, a^-6) term standing in "
                          "for homogeneous shear; not Bianchi-I LQC proper (Ashtekar & Wilson-Ewing 2009)",
               bounce_density_vs_shear=[dict(shear=S, a_bounce=ab, rho_bounce=rb,
                                             rho_bounce_over_rho_c=rb/rho_c, n_turning=n)
                                        for S, ab, rb, n in bounce_densities],
               max_shear_for_cycle=S_max_cycle)
    with open(os.path.join(RES, "anisotropy_bounce.json"), "w") as f:
        json.dump(out, f, indent=2)
    print("# wrote results/anisotropy_bounce.json")
    print("# NOTE: stiff-term proxy for homogeneous shear only; inhomogeneous BKL growth is left open.")


if __name__ == "__main__":
    main()
