"""
validate_single_cycle.py — Establish that a closed LQC universe genuinely
cycles, and that the bounce is non-singular. Cross-checks the symplectic
integrator against scipy's high-accuracy solver. Real output only.
"""
import numpy as np
from scipy.integrate import solve_ivp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import json, os

from lqc_core import Model, Fluid, yoshida4_step, constraint, KAPPA

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")
FIG = os.path.join(HERE, "figures")
os.makedirs(RES, exist_ok=True)
os.makedirs(FIG, exist_ok=True)


def find_cycling_radiation_amplitude(rho_c=0.41, k=1.0):
    """Scan radiation amplitude A; return the model for a representative A that
    yields exactly two positive turning points (a bounce and a turnaround)."""
    good = []
    for A in np.logspace(-2, 2, 400):
        m = Model(fluids=[Fluid(A=A, w=1.0 / 3.0, name="radiation")], k=k, rho_c=rho_c)
        tps = m.turning_points(a_lo=1e-4, a_hi=1e4, n_scan=60000)
        if len(tps) == 2:
            good.append((A, tps))
    return good


def integrate_cycles(model, a0, v0, dt, n_steps):
    a, v = a0, v0
    A = np.empty(n_steps + 1)
    V = np.empty(n_steps + 1)
    C = np.empty(n_steps + 1)
    A[0], V[0], C[0] = a, v, constraint(model, a, v)
    for i in range(n_steps):
        a, v = yoshida4_step(model, a, v, dt)
        A[i + 1], V[i + 1], C[i + 1] = a, v, constraint(model, a, v)
    return A, V, C


def detect_turning_points(A, V):
    """Indices where V changes sign: bounce (- to +) / turnaround (+ to -)."""
    bounces, turns = [], []
    for i in range(1, len(V)):
        if V[i - 1] < 0 <= V[i]:
            bounces.append(i)
        elif V[i - 1] > 0 >= V[i]:
            turns.append(i)
    return bounces, turns


def main():
    rho_c = 0.41
    good = find_cycling_radiation_amplitude(rho_c=rho_c, k=1.0)
    print(f"# radiation amplitudes giving a 2-turning-point cycle: {len(good)}")
    if not good:
        print("NO cycling parameters found in scanned range.")
        return
    # pick one comfortably inside the cycling band (median)
    A, tps = good[len(good) // 2]
    a_min, a_max = float(tps[0]), float(tps[1])
    model = Model(fluids=[Fluid(A=A, w=1.0 / 3.0, name="radiation")], k=1.0, rho_c=rho_c)

    rho_bounce = float(model.rho(a_min))
    rho_turn = float(model.rho(a_max))
    acc_bounce = 0.5 * float(model.Fprime(a_min))
    acc_turn = 0.5 * float(model.Fprime(a_max))

    print(f"# chosen radiation amplitude A = {A:.6g}")
    print(f"# bounce  a_min = {a_min:.6g},  rho(a_min) = {rho_bounce:.6g}  (rho_c = {rho_c})  ratio = {rho_bounce/rho_c:.4f}")
    print(f"# turnaround a_max = {a_max:.6g},  rho(a_max) = {rho_turn:.6g}")
    print(f"# acceleration a'' at bounce     = {acc_bounce:+.6g}  (must be > 0 for non-singular bounce)")
    print(f"# acceleration a'' at turnaround = {acc_turn:+.6g}  (must be < 0)")

    # ---- Symplectic integration from the bounce ----
    dt = 1e-3
    # integrate enough steps to capture a few full cycles; estimate period first
    # rough period via energy: integrate a chunk and detect bounces
    A_hist, V_hist, C_hist = integrate_cycles(model, a_min, 0.0, dt, 400000)
    bounces, turns = detect_turning_points(A_hist, V_hist)
    tau = np.arange(len(A_hist)) * dt

    # measure period between successive bounces (use detected v sign changes)
    periods = np.diff([b * dt for b in bounces]) if len(bounces) >= 2 else []
    amaxs = [float(A_hist[t]) for t in turns]

    print(f"# detected bounces: {len(bounces)}, turnarounds: {len(turns)}")
    if len(periods) > 0:
        print(f"# cycle period(s) (t_Pl): {np.array(periods)}")
    if len(amaxs) > 0:
        print(f"# a_max per cycle: {np.array(amaxs)}")
    print(f"# constraint |H_sys| max over run = {np.max(np.abs(C_hist)):.3e} (should stay tiny & bounded)")

    # ---- Cross-check with scipy solve_ivp (independent integrator) ----
    def rhs(t, y):
        a, v = y
        return [v, 0.5 * float(model.Fprime(a))]
    if len(periods) > 0:
        t_end = float(periods[0]) * 1.0
    else:
        t_end = tau[-1]
    sol = solve_ivp(rhs, [0, t_end], [a_min, 0.0], rtol=1e-11, atol=1e-12,
                    dense_output=True, max_step=t_end / 5000)
    a_max_scipy = float(np.max(sol.y[0]))
    print(f"# cross-check a_max: symplectic = {max(amaxs) if amaxs else float('nan'):.8g}, "
          f"scipy = {a_max_scipy:.8g}, analytic root = {a_max:.8g}")

    # ---- figure ----
    n_plot = bounces[3] if len(bounces) >= 4 else len(A_hist) - 1
    fig, axes = plt.subplots(2, 1, figsize=(8, 6), sharex=True)
    axes[0].plot(tau[:n_plot], A_hist[:n_plot], lw=1.4)
    axes[0].axhline(a_min, ls=":", c="k", lw=0.8)
    axes[0].axhline(a_max, ls=":", c="k", lw=0.8)
    axes[0].set_ylabel("scale factor  $a(\\tau)$")
    axes[0].set_title("Closed LQC universe: non-singular cyclic bounce (real integration)")
    axes[1].plot(tau[:n_plot], C_hist[:n_plot], lw=1.0, c="C3")
    axes[1].set_ylabel("constraint $\\mathcal{H}_{sys}$")
    axes[1].set_xlabel("conformal-like time $\\tau$  [$t_{Pl}$]")
    fig.tight_layout()
    figpath = os.path.join(FIG, "single_cycle_validation.png")
    fig.savefig(figpath, dpi=140)
    print(f"# figure saved: {figpath}")

    out = {
        "rho_c": rho_c, "k": 1.0, "radiation_amplitude_A": A,
        "a_min_bounce": a_min, "a_max_turnaround": a_max,
        "rho_bounce": rho_bounce, "rho_bounce_over_rho_c": rho_bounce / rho_c,
        "acc_at_bounce": acc_bounce, "acc_at_turnaround": acc_turn,
        "n_bounces_detected": len(bounces), "n_turnarounds_detected": len(turns),
        "periods_tPl": list(map(float, periods)) if len(periods) else [],
        "a_max_per_cycle": amaxs,
        "constraint_abs_max": float(np.max(np.abs(C_hist))),
        "a_max_scipy_crosscheck": a_max_scipy,
        "dt": dt,
    }
    with open(os.path.join(RES, "single_cycle_validation.json"), "w") as f:
        json.dump(out, f, indent=2)
    print("# wrote results/single_cycle_validation.json")


if __name__ == "__main__":
    main()
