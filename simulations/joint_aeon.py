"""
joint_aeon.py — Both mechanisms in ONE spacetime (the joint construction).

A single flat (k=0) aeon with radiation + matter + a cosmological constant,
evolved with the LQC-modified Friedmann equation. The point is that the two
singularity-removing mechanisms act on the SAME aeon, at its two ends:

  * at the high-density end (the aeon's own Big Bang) the LQC bounce caps the
    density at rho_c and makes a-double-dot > 0, so the bang is non-singular;
  * at the low-density end the universe is Lambda-dominated and asymptotes to
    de Sitter, H -> sqrt(kappa rho_Lambda) -- this de Sitter future IS the
    conformal-crossover surface that is glued to the next aeon (ccc_crossover.py).

So a single trajectory exhibits the LQC-regularised bang and the de-Sitter /
CCC-crossover future together. (Parameters are scaled for numerical tractability;
the qualitative two-ended structure -- bounce at rho_c, de Sitter at large a --
is independent of the parameter values, since flat LQC bounces at rho=rho_c for
any matter content and any Lambda>0 yields a de Sitter future.)
"""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
import json, os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from lqc_core import Model, Fluid, KAPPA

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results"); FIG = os.path.join(HERE, "figures")
os.makedirs(RES, exist_ok=True); os.makedirs(FIG, exist_ok=True)


def main():
    rho_c = 0.41
    # scaled illustrative content: radiation, matter, Lambda (flat, k=0)
    A_r, A_m, rho_L = 0.41, 1.0, 1.0e-6
    m = Model(fluids=[Fluid(A=A_r, w=1.0/3.0, name="rad"),
                      Fluid(A=A_m, w=0.0, name="matter"),
                      Fluid(A=rho_L, w=-1.0, name="Lambda")], k=0.0, rho_c=rho_c)

    # bounce of a flat LQC universe is at rho = rho_c
    rho_of_a = lambda a: float(m.rho(a))
    a_bounce = brentq(lambda a: rho_of_a(a) - rho_c, 1e-3, 1e3, xtol=1e-14)
    rho_b = rho_of_a(a_bounce)
    acc_b = 0.5 * float(m.Fprime(a_bounce))             # a-double-dot at bounce
    H_L = np.sqrt(KAPPA * rho_L)                        # de Sitter rate

    print(f"# flat LQC aeon: A_r={A_r}, A_m={A_m}, rho_Lambda={rho_L}")
    print(f"# BANG (LQC bounce): a_bounce={a_bounce:.6g}, rho={rho_b:.6g} = {rho_b/rho_c:.4f} rho_c, "
          f"a''={acc_b:+.4g} (>0 => non-singular)")

    # integrate forward from the bounce to large a (into the de Sitter regime)
    def rhs(t, y):
        a, v = y
        return [v, 0.5 * float(m.Fprime(a))]
    # start just off the bounce with the tiny outward velocity set by the constraint
    a0 = a_bounce
    sol = solve_ivp(rhs, [0, 4.0e4], [a0, 0.0], rtol=1e-10, atol=1e-12,
                    dense_output=True, max_step=20.0)
    a = sol.y[0]; v = sol.y[1]; tau = sol.t
    H = v / a
    rho = m.rho(a)
    # late-time (de Sitter) Hubble rate
    H_late = float(H[-1])
    print(f"# FUTURE (crossover surface): a_max_reached={a[-1]:.4g}, "
          f"H_late={H_late:.6g} vs de Sitter sqrt(kappa rho_L)={H_L:.6g} "
          f"(ratio {H_late/H_L:.4f})")
    # density at late time approaches rho_Lambda
    print(f"# rho_late={float(rho[-1]):.6g} -> rho_Lambda={rho_L:.6g}")

    # equation-of-state phases (radiation -> matter -> Lambda)
    a_rm = (A_r / A_m)                                   # rad-matter equality
    a_mL = (A_m / rho_L) ** (1.0/3.0)                    # matter-Lambda equality
    print(f"# rad=matter at a~{a_rm:.4g}; matter=Lambda at a~{a_mL:.4g}")

    # ---- figure ----
    fig, ax = plt.subplots(1, 2, figsize=(12, 4.4))
    ax[0].plot(tau, a, lw=1.6)
    ax[0].set_yscale("log")
    ax[0].set_xlabel(r"$\tau$ [$t_{\rm Pl}$]"); ax[0].set_ylabel(r"$a(\tau)$")
    ax[0].set_title("One flat $\\Lambda>0$ aeon:\nLQC-bounced bang $\\to$ de Sitter future")
    ax[0].axhline(a_bounce, ls=":", c="C3", lw=1,
                  label=f"LQC bounce (bang), $\\rho=\\rho_c$")
    ax[0].legend(fontsize=8, loc="lower right")

    ax[1].plot(a, rho / rho_c, lw=1.6)
    ax[1].set_xscale("log"); ax[1].set_yscale("log")
    ax[1].axhline(1.0, ls="--", c="k", lw=0.8, label=r"$\rho_c$ (LQC cap)")
    ax[1].axhline(rho_L / rho_c, ls=":", c="C2", lw=1, label=r"$\rho_\Lambda$ floor")
    ax[1].axvline(a_mL, ls=":", c="C1", lw=0.8)
    ax[1].set_xlabel(r"$a$"); ax[1].set_ylabel(r"$\rho/\rho_c$")
    ax[1].set_title("Density: capped at $\\rho_c$ at the bang,\napproaches $\\rho_\\Lambda$ at the crossover")
    ax[1].legend(fontsize=8)
    fig.tight_layout()
    figpath = os.path.join(FIG, "joint_aeon.png")
    fig.savefig(figpath, dpi=140)
    print(f"# figure saved: {figpath}")

    out = dict(rho_c=rho_c, A_r=A_r, A_m=A_m, rho_Lambda=rho_L,
               a_bounce=a_bounce, rho_bounce=rho_b, rho_bounce_over_rho_c=rho_b/rho_c,
               acc_at_bounce=acc_b, H_late=H_late, H_deSitter=H_L,
               H_ratio=H_late/H_L, a_rad_matter_eq=a_rm, a_matter_Lambda_eq=a_mL)
    with open(os.path.join(RES, "joint_aeon.json"), "w") as f:
        json.dump(out, f, indent=2)
    print("# wrote results/joint_aeon.json")
    print("# => the SAME aeon carries the LQC-regularised bang and the de-Sitter")
    print("#    crossover future; the two mechanisms are not separate spacetimes.")


if __name__ == "__main__":
    main()
