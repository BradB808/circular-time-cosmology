"""
vacuum_state_theorem.py -- numerical checks of Theorem 1 of the paper
(the image-sum vacuum on time-periodic Minkowski space is a positive, locally Hadamard state).

Minkowski space with time identified, (t, x) ~ (t + T, x).  For test functions f_i the image-sum
two-point function is W_T(f_i*, f_j) = sum_n <psi_i, U(nT) psi_j>, psi_i = phi(f_i) Omega, and
Theorem 1(a) gives the frequency-shell form

    W_T(f_i*, f_j) = 1/(8 pi^2 T) * sum_{m>=1} k_m * Int dOmega F_i^* F_j |_{|k| = k_m},
    omega_m = 2 pi m / T,  k_m = sqrt(omega_m^2 - mass^2).

Tests (each can fail):
  1. The direct image sum, computed term by term and Richardson-extrapolated, equals the shell sum
     (massless).
  2. The DIRECT image-sum Gram matrix of eight complex wave packets is positive definite.
  4. The image part of the massive commutator at a small timelike separation tends to zero as the
     mass goes to zero, like m^2 (the massless value is zero by Huygens' principle).
  5. For a massive field the image commutator is not identically zero near coincidence: at every
     sampled mT one of its Taylor coefficients c_k = sum_n J_{2+k}(n mT)/n^{1+k}, k = 0..3, is nonzero.
  6. For a massive field the direct image sum equals the massive shell sum, and the direct Gram
     matrix is positive definite (mT = 1, 5).
Illustration (true by design, not a test):
  3. The image part alone (n != 0, the renormalized two-point function) is not positive.

Run:  python vacuum_state_theorem.py
Writes results/vacuum_state_theorem.json and figures/vacuum_state_theorem.png.
"""
import json
import os

import numpy as np
from scipy import integrate, special

HERE = os.path.dirname(os.path.abspath(__file__))
T = 1.0              # period (units with T = 1)
SIG_X = 0.13         # spatial width of every packet

# Test functions f_j(t, x) = exp(-(t-t_j)^2 / 2 s_j^2) exp(-i W_j t) exp(-|x-x_j|^2 / 2 SIG_X^2).
# (t_j, x_j, s_j, W_j): four broad-band packets and four narrow-band packets whose carrier
# frequency W_j = 3 pi / T sits between the shells 2 pi / T and 4 pi / T.
PACKETS = [
    (0.00, (0.00, 0.00, 0.00), 0.11, 0.0),
    (0.31, (0.00, 0.21, 0.00), 0.11, 0.0),
    (0.62, (0.00, 0.00, 0.33), 0.11, 0.0),
    (0.25, (0.60, 0.30, 0.10), 0.11, 0.0),
    (0.10, (0.05, 0.00, 0.00), 0.45, 3 * np.pi / T),
    (0.47, (0.30, 0.10, 0.00), 0.45, 3 * np.pi / T),
    (0.78, (0.12, 0.40, 0.05), 0.45, 3 * np.pi / T),
    (0.90, (0.45, 0.00, 0.20), 0.45, 3 * np.pi / T),
]
KMAX = 80.0


def ghat(w, p):
    """time Fourier transform  int g(t) e^{i w t} dt  of packet p"""
    tj, _, s, W = p
    return np.sqrt(2 * np.pi) * s * np.exp(-0.5 * (s * (w - W)) ** 2) * np.exp(1j * (w - W) * tj)


def hhat_abs2(k):
    """|spatial Fourier transform|^2 of the Gaussian (centre phase handled by `angular`)"""
    return ((2 * np.pi) ** 1.5 * SIG_X ** 3) ** 2 * np.exp(-(SIG_X * k) ** 2)


def angular(k, r):
    """int dOmega exp(i k khat.(x_i - x_j)) = 4 pi sin(k r)/(k r)"""
    return 4 * np.pi * np.sinc(k * r / np.pi)


def dist(i, j):
    return float(np.linalg.norm(np.subtract(PACKETS[i][1], PACKETS[j][1])))


def phi(k, i, j):
    """k Fi^* Fj (angular-integrated): the integrand of the one-particle inner product"""
    return k * np.conj(ghat(k, PACKETS[i])) * ghat(k, PACKETS[j]) * hhat_abs2(k) * angular(k, dist(i, j))


def shell_gram(mass=0.0, mmax=60):
    """Theorem 1(a): G_ij = 1/(8 pi^2 T) sum_m k_m * (angular-integrated Fi^* Fj at the shell)."""
    n = len(PACKETS)
    G = np.zeros((n, n), dtype=complex)
    for m in range(1, mmax + 1):
        w = 2 * np.pi * m / T
        if w <= mass:
            continue
        k = np.sqrt(w * w - mass * mass)
        for i in range(n):
            for j in range(n):
                # massive: Fi evaluated at (omega_m, k_m); the time transform sees omega_m
                val = (k * np.conj(ghat(w, PACKETS[i])) * ghat(w, PACKETS[j]) * hhat_abs2(k)
                       * angular(k, dist(i, j)))
                G[i, j] += val
    return G / (8 * np.pi ** 2 * T)


def phi_mass(w, i, j, mass):
    """massive spectral integrand in omega: k(omega) Fi^* Fj (angular-integrated), omega >= mass"""
    k = np.sqrt(np.maximum(w * w - mass * mass, 0.0))
    return (k * np.conj(ghat(w, PACKETS[i])) * ghat(w, PACKETS[j]) * hhat_abs2(k)
            * angular(k, dist(i, j)))


def image_term(i, j, n, mass=0.0):
    """<psi_i, U(nT) psi_j> = 1/(16 pi^3) int_mass^inf phi(omega) e^{-i omega n T} d omega"""
    fr = lambda w: phi_mass(w, i, j, mass).real
    fi = lambda w: phi_mass(w, i, j, mass).imag
    opts = dict(limit=4000, epsabs=1e-15, epsrel=1e-12)
    lo = mass
    if n == 0:
        a = integrate.quad(fr, lo, KMAX, **opts)[0]
        b = integrate.quad(fi, lo, KMAX, **opts)[0]
        return (a + 1j * b) / (16 * np.pi ** 3)
    w = n * T
    rc = integrate.quad(fr, lo, KMAX, weight="cos", wvar=w, **opts)[0]
    rs = integrate.quad(fr, lo, KMAX, weight="sin", wvar=w, **opts)[0]
    ic = integrate.quad(fi, lo, KMAX, weight="cos", wvar=w, **opts)[0]
    is_ = integrate.quad(fi, lo, KMAX, weight="sin", wvar=w, **opts)[0]
    return ((rc + is_) + 1j * (ic - rs)) / (16 * np.pi ** 3)


def direct_terms(Nmax, mass=0.0):
    """all image terms for |n| <= Nmax; G_ji follows from Hermitian symmetry of the symmetric sum"""
    npk = len(PACKETS)
    terms = np.zeros((2 * Nmax + 1, npk, npk), dtype=complex)
    for i in range(npk):
        for j in range(i, npk):
            for s_ in range(-Nmax, Nmax + 1):
                terms[s_ + Nmax, i, j] = image_term(i, j, s_, mass)
    for i in range(npk):
        for j in range(i):
            terms[:, i, j] = np.conj(terms[::-1, j, i])
    return terms


def massive_smooth_commutator(t, r, mass):
    """inside-cone part of the massive Pauli-Jordan function: sgn(t) m J1(m s)/(4 pi s), s = sqrt(t^2 - r^2)"""
    s_ = np.sqrt(t * t - r * r)
    return np.sign(t) * mass * special.j1(mass * s_) / (4 * np.pi * s_)


def image_commutator(t, r, mass, N=200000):
    """sum over n != 0 of the commutator image terms at small (t, r), all image separations timelike.
    For mass > 0 only the inside-cone part contributes; the massless commutator is supported on the
    light cone (Huygens), so its image part vanishes there -- tested below as the limit mass -> 0."""
    n = np.arange(1, N + 1)
    return float(massive_smooth_commutator(t - n * T, r, mass).sum()
                 + massive_smooth_commutator(t + n * T, r, mass).sum())


def taylor_coefficients(mT, kmax=3, N=400000):
    """c_k = sum_{n>=1} J_{2+k}(n mT)/n^{1+k}: Taylor data (in r^2) of the image commutator's time
    derivative at t = 0; if all vanished the massive image commutator could vanish near coincidence"""
    n = np.arange(1, N + 1, dtype=float)
    return [float(np.sum(special.jv(2 + k, n * mT) / n ** (1 + k))) for k in range(kmax + 1)]


def main():
    out = {"T": T, "sigma_x": SIG_X, "packets": [[p[0], list(p[1]), p[2], p[3]] for p in PACKETS]}

    # (1) direct image sum vs shell formula, massless
    Gs = shell_gram()
    Nmax = 160
    terms = direct_terms(Nmax)
    Ns = [20, 40, 80, 160]
    partial = {N: terms[Nmax - N:Nmax + N + 1].sum(axis=0) for N in Ns}
    rel_raw = {N: float(np.abs(partial[N] - Gs).max() / np.abs(Gs).max()) for N in Ns}
    G_rich = 2 * partial[160] - partial[80]          # tail ~ 1/N: Richardson
    rel_rich = float(np.abs(G_rich - Gs).max() / np.abs(Gs).max())
    out["direct_vs_shell_rel_err_raw"] = rel_raw
    out["direct_vs_shell_rel_err_richardson"] = rel_rich
    print(f"[1] direct image sum vs shell formula: raw {rel_raw}; Richardson(80,160) {rel_rich:.2e}")

    # (2) positivity of the DIRECT image-sum Gram matrix
    ev = np.linalg.eigvalsh(0.5 * (G_rich + G_rich.conj().T))
    out["eig_direct_full"] = ev.tolist()
    out["hermiticity_defect_direct"] = float(np.abs(G_rich - G_rich.conj().T).max() / np.abs(G_rich).max())
    print(f"[2] direct W_T Gram eigenvalues: min {ev.min():.3e}, max {ev.max():.3e}")

    # (3) illustration: the image part alone is not positive
    G0 = terms[Nmax]
    Gimg = G_rich - G0
    ev_img = np.linalg.eigvalsh(0.5 * (Gimg + Gimg.conj().T))
    out["eig_image_part_only"] = ev_img.tolist()
    out["eig_minkowski_only"] = np.linalg.eigvalsh(0.5 * (G0 + G0.conj().T)).tolist()
    print(f"[3] image part alone: min {ev_img.min():.3e}, max {ev_img.max():.3e} ({int((ev_img < 0).sum())} negative)")

    # (4) massless limit of the image commutator at small timelike separation
    t0, r0 = 0.10, 0.05
    mts = [1e-1, 3e-2, 1e-2, 3e-3, 1e-3]
    vals = [image_commutator(t0, r0, m / T) for m in mts]
    slope = float(np.polyfit(np.log(mts), np.log(np.abs(vals)), 1)[0])
    out["massless_limit"] = {"mT": mts, "image_commutator": vals, "loglog_slope": slope}
    print(f"[4] image commutator at (t,r)=({t0},{r0})T as m->0: {['%.2e' % v for v in vals]}; slope {slope:.3f} (2 => ~m^2 -> 0)")

    # (5) massive: the image commutator is not identically zero near coincidence
    grid = np.linspace(0.05, 40.0, 800)
    cks = np.array([taylor_coefficients(x) for x in grid])
    maxabs = np.abs(cks).max(axis=1)
    out["massive_taylor"] = {"mT_grid_min": float(grid.min()), "mT_grid_max": float(grid.max()),
                             "min_over_grid_of_max_k_abs_ck": float(maxabs.min()),
                             "argmin_mT": float(grid[maxabs.argmin()])}
    floc = []
    for (t, r) in [(0.10, 0.05), (0.20, 0.10), (-0.15, 0.20), (0.05, 0.22)]:
        row = {"t": t, "r": r}
        for mT in (1.0, 5.0, 20.0):
            row[f"massive_mT={mT}"] = image_commutator(t, r, mT / T)
        floc.append(row)
    out["massive_image_commutator_samples"] = floc
    print(f"[5] max_k |c_k(mT)| over mT in [0.05, 40]: min {maxabs.min():.3e} at mT={grid[maxabs.argmin()]:.3f}")

    # (6) massive: direct image sum vs massive shell sum, and positivity of the direct Gram matrix
    massive = {}
    for mT in (1.0, 5.0):
        m = mT / T
        Gm_shell = shell_gram(mass=m)
        tm = direct_terms(120, mass=m)
        Gm_dir = tm.sum(axis=0)
        rel = float(np.abs(Gm_dir - Gm_shell).max() / np.abs(Gm_shell).max())
        evm = np.linalg.eigvalsh(0.5 * (Gm_dir + Gm_dir.conj().T))
        massive[str(mT)] = {"direct_vs_shell_rel_err": rel, "eig_direct_min": float(evm.min()),
                            "eig_direct_max": float(evm.max())}
        print(f"[6] massive mT={mT}: direct vs shell rel. diff {rel:.2e}; direct Gram eigenvalues {evm.min():.3e} .. {evm.max():.3e}")
    out["massive"] = massive

    tol = 1e-12
    out["checks"] = {
        "1_shell_formula_matches_direct_image_sum": bool(rel_rich < 1e-4),
        "2_direct_two_point_function_positive": bool(ev.min() > tol * ev.max()),
        "4_massless_limit_of_image_commutator_vanishes_like_m2": bool(abs(slope - 2) < 0.05 and abs(vals[-1]) < 1e-5),
        "5_massive_image_commutator_not_identically_zero": bool(maxabs.min() > 1e-2),
        "6_massive_direct_equals_shell_and_positive": all(v["direct_vs_shell_rel_err"] < 1e-2 and v["eig_direct_min"] > 0
                                                         for v in massive.values()),
    }
    out["illustration_3_image_part_alone_not_positive"] = bool(ev_img.min() < 0)
    n_pass = sum(out["checks"].values())
    print(f"CHECKS: {out['checks']}")
    print(f"SUMMARY: {n_pass}/{len(out['checks'])} tests PASS; illustration 3: {out['illustration_3_image_part_alone_not_positive']}")
    os.makedirs(os.path.join(HERE, "results"), exist_ok=True)
    with open(os.path.join(HERE, "results", "vacuum_state_theorem.json"), "w") as fh:
        json.dump(out, fh, indent=2)

    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    fig, ax = plt.subplots(1, 3, figsize=(14, 4.1))
    idx = np.arange(1, len(ev) + 1)
    ax[0].semilogy(idx, ev, "o-", label=r"direct image sum $W_T$: all $> 0$")
    pos = ev_img > 0
    ax[0].semilogy(idx[pos], ev_img[pos], "s", color="C1", label="image part alone, > 0")
    ax[0].semilogy(idx[~pos], -ev_img[~pos], "x", color="C3", ms=9, mew=2,
                   label="image part alone, < 0 (|value|)")
    ax[0].set_xlabel("eigenvalue index")
    ax[0].set_ylabel("|eigenvalue| of Gram matrix")
    ax[0].set_title("(a) positivity of the image-sum state")
    ax[0].legend(fontsize=8)
    ax[1].loglog(Ns, [rel_raw[N] for N in Ns], "o-", label=r"images $|n|\leq N$")
    ax[1].axhline(rel_rich, color="C2", ls="--", label=f"Richardson: {rel_rich:.1e}")
    ax[1].set_xticks(Ns)
    ax[1].set_xticklabels([str(N) for N in Ns])
    ax[1].minorticks_off()
    ax[1].set_xlabel(r"$N$")
    ax[1].set_ylabel("max rel. difference from shell sum")
    ax[1].set_title("(b) image sum = frequency-shell sum")
    ax[1].legend(fontsize=8)
    mgrid = np.logspace(-3, np.log10(30), 160)
    cvals = np.array([image_commutator(t0, r0, m / T, N=20000) for m in mgrid])
    ax[2].semilogx(mgrid, cvals, label=r"image part of $[\phi,\phi]$ at $(t,r)=(0.1,0.05)\,T$")
    ax[2].axhline(0.0, color="k", lw=0.8)
    ax[2].set_xlabel(r"$mT$")
    ax[2].set_ylabel(r"$\sum_{n\neq 0}\Delta_m(x-y-nTe_t)$")
    ax[2].set_title("(c) F-locality: vanishes as $m\\to0$, not for $m>0$")
    ax[2].legend(fontsize=8)
    fig.tight_layout()
    os.makedirs(os.path.join(HERE, "figures"), exist_ok=True)
    fig.savefig(os.path.join(HERE, "figures", "vacuum_state_theorem.png"), dpi=160)
    print("# figure saved: figures/vacuum_state_theorem.png")


if __name__ == "__main__":
    main()
