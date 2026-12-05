"""
lambda_threshold.py — does a closed LQC toy universe still cycle once a cosmological
constant is present?

We add a Lambda component (w=-1, rho_Lambda = const) to a closed (k=+1)
radiation+matter LQC model, scan rho_Lambda, and count the turning points
(roots of F(a) = a^2 H^2):

  * 3 roots  -> a bounce + a turnaround + a de-Sitter re-expansion. The
    low-a allowed band [root1, root2] is a genuine eternal cycle; the high-a
    region beyond root3 is de-Sitter expansion. The two are separated by a
    classically forbidden gap (F<0).
  * 1 root   -> only the bounce survives: the universe expands from the
    bounce straight to de Sitter. NO dynamical cycle.

The critical rho_Lambda where roots 2 and 3 merge is the recollapse/de-Sitter
threshold. Above it, dynamical cycling is impossible -- which is the regime of
the OBSERVED (accelerating) universe. This is why the recycling in a realistic
model must come from the CCC conformal crossover, not dynamical recollapse.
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


def integrate(model, a0, v0, dt, n_steps, a_cap=1e6):
    a, v = a0, v0
    A = np.empty(n_steps + 1); V = np.empty(n_steps + 1)
    A[0], V[0] = a, v
    n = n_steps
    for i in range(n_steps):
        a = a + C[0] * dt * v; v = v + D[0] * dt * 0.5 * float(model.Fprime(a))
        a = a + C[1] * dt * v; v = v + D[1] * dt * 0.5 * float(model.Fprime(a))
        a = a + C[2] * dt * v; v = v + D[2] * dt * 0.5 * float(model.Fprime(a))
        a = a + C[3] * dt * v
        A[i + 1] = a; V[i + 1] = v
        if a > a_cap or a < 1e-3:
            n = i + 1
            break
    return A[:n + 1], V[:n + 1]


def main():
    rho_c = 0.41; k = 1.0
    A_r = 4.8609          # radiation amplitude (same family as before)
    A_m = 2.0             # add some matter for realism

    base_fluids = [Fluid(A=A_r, w=1.0 / 3.0, name="rad"),
                   Fluid(A=A_m, w=0.0, name="matter")]

    # --- scan rho_Lambda, count roots ---
    lambdas = np.logspace(-6, 0, 400)
    nroots = []
    for rL in lambdas:
        m = Model(fluids=base_fluids + [Fluid(A=rL, w=-1.0, name="Lambda")],
                  k=k, rho_c=rho_c)
        tps = m.turning_points(a_lo=1e-3, a_hi=1e6, n_scan=80000)
        nroots.append(len(tps))
    nroots = np.array(nroots)

    # critical rho_Lambda: last lambda with a turnaround band (>=3 roots) before
    # it collapses to a single root (only bounce).
    cyc = lambdas[nroots >= 3]
    sgl = lambdas[nroots == 1]
    rho_L_crit = float(cyc.max()) if len(cyc) else float("nan")
    print(f"# rho_Lambda values giving cycling band (>=3 roots): "
          f"{cyc.min() if len(cyc) else float('nan'):.3g} .. {rho_L_crit:.3g}")
    print(f"# rho_Lambda values giving single bounce (1 root) start at: "
          f"{sgl.min() if len(sgl) else float('nan'):.3g}")
    print(f"# => critical rho_Lambda / rho_c ~ {rho_L_crit/rho_c:.3g}")

    # --- integrate a sub-critical example (cycles) ---
    rL_sub = rho_L_crit * 0.3
    m_sub = Model(fluids=base_fluids + [Fluid(A=rL_sub, w=-1.0)], k=k, rho_c=rho_c)
    tps_sub = m_sub.turning_points(a_lo=1e-3, a_hi=1e6, n_scan=80000)
    a_min = float(tps_sub[0])
    As, Vs = integrate(m_sub, a_min, 0.0, 2e-3, 60000)
    tau_s = np.arange(len(As)) * 2e-3

    # --- integrate a super-critical example (single bounce -> de Sitter) ---
    rL_sup = rho_L_crit * 3.0
    m_sup = Model(fluids=base_fluids + [Fluid(A=rL_sup, w=-1.0)], k=k, rho_c=rho_c)
    tps_sup = m_sup.turning_points(a_lo=1e-3, a_hi=1e6, n_scan=80000)
    a_min_sup = float(tps_sup[0])
    Asup, Vsup = integrate(m_sup, a_min_sup, 0.0, 2e-3, 200000, a_cap=1e3)
    tau_sup = np.arange(len(Asup)) * 2e-3
    # de Sitter check: H should approach sqrt(kappa*rho_Lambda) at large a
    H_late = float(m_sup.adot(Asup[-1]) / Asup[-1])
    H_dS = float(np.sqrt(KAPPA * rL_sup))
    print(f"# super-critical: roots={len(tps_sup)} (expect 1). "
          f"H_late={H_late:.5g} vs de Sitter sqrt(kappa rho_L)={H_dS:.5g}")

    # --- figure ---
    fig, axes = plt.subplots(1, 3, figsize=(14, 4))
    axes[0].semilogx(lambdas, nroots, ".", ms=3)
    axes[0].axvline(rho_L_crit, ls="--", c="C3",
                    label=f"$\\rho_\\Lambda^{{crit}}\\approx${rho_L_crit:.2g}")
    axes[0].set_xlabel("$\\rho_\\Lambda$"); axes[0].set_ylabel("# turning points")
    axes[0].set_title("Cycling band vanishes above $\\rho_\\Lambda^{crit}$")
    axes[0].legend(fontsize=8)

    axes[1].plot(tau_s, As, lw=1.2)
    axes[1].set_title(f"Sub-critical $\\rho_\\Lambda$={rL_sub:.2g}: cycles")
    axes[1].set_xlabel("$\\tau$ [$t_{Pl}$]"); axes[1].set_ylabel("$a$")

    axes[2].plot(tau_sup, Asup, lw=1.2, c="C3")
    axes[2].set_title(f"Super-critical $\\rho_\\Lambda$={rL_sup:.2g}: single bounce $\\to$ de Sitter")
    axes[2].set_xlabel("$\\tau$ [$t_{Pl}$]"); axes[2].set_ylabel("$a$")
    fig.tight_layout()
    figpath = os.path.join(FIG, "lambda_threshold.png")
    fig.savefig(figpath, dpi=140)
    print(f"# figure saved: {figpath}")

    out = dict(rho_c=rho_c, k=k, A_radiation=A_r, A_matter=A_m,
               rho_Lambda_crit=rho_L_crit, rho_Lambda_crit_over_rho_c=rho_L_crit / rho_c,
               subcritical=dict(rho_Lambda=rL_sub, n_roots=len(tps_sub),
                                a_min=a_min, a_max=float(tps_sub[1]) if len(tps_sub) > 1 else None),
               supercritical=dict(rho_Lambda=rL_sup, n_roots=len(tps_sup),
                                  H_late=H_late, H_deSitter=H_dS))
    with open(os.path.join(RES, "lambda_threshold.json"), "w") as f:
        json.dump(out, f, indent=2)
    print("# wrote results/lambda_threshold.json")
    print("\n# INTERPRETATION: above rho_Lambda_crit a closed LQC universe cannot")
    print("# dynamically recollapse -- it bounces once then expands to de Sitter.")
    print("# The observed universe (accelerating, Lambda>0) is in THIS regime, so")
    print("# its recycling must be CCC-conformal, not a dynamical LQC recollapse.")


if __name__ == "__main__":
    main()
