"""
lqc_core.py — Core dynamical system for the LQC-modified Friedmann cosmology.

From-scratch implementation: every result this module produces comes from
integrating the equations.

Units: Planck units with G = c = hbar = 1, so:
    rho_Pl = 1,  ell_Pl = 1,  t_Pl = 1.
The critical density is rho_c ~ 0.41 (in units of rho_Pl) [Ashtekar-Singh].

Effective LQC Friedmann equation:

    H^2 = (a'/a)^2 = (8 pi G / 3) rho (1 - rho/rho_c) - k / a^2

with a barotropic, non-interacting multi-fluid source obeying the continuity
equation rho_i' = -3 H (rho_i + p_i), p_i = w_i rho_i, which integrates to
    rho_i(a) = A_i a^{-3(1+w_i)}.
A cosmological constant is the w = -1 component (rho_Lambda = const).

Reformulation used for stable integration through turning points
-----------------------------------------------------------------
Define
    F(a) = a^2 H^2 = (8 pi G /3) a^2 rho(a)(1 - rho(a)/rho_c) - k.
Then the Friedmann *constraint* is simply
    v^2 = F(a),   where v = a' = da/dtau.
Differentiating v^2 = F(a) gives the acceleration equation
    v' = a'' = (1/2) F'(a),
which is regular at turning points (v = 0) — no sign bookkeeping needed.

This is a 1-DOF Hamiltonian system: with "position" a and "momentum" v,
    H_sys(a, v) = (1/2) v^2 - (1/2) F(a),
the Friedmann constraint is exactly H_sys = 0, and Hamilton's equations are
    a' =  dH_sys/dv = v
    v' = -dH_sys/da = (1/2) F'(a).
So a symplectic (Yoshida) integrator is the natural, structure-preserving
choice, and the drift of H_sys away from 0 is a genuine constraint-violation
diagnostic.

A bounce is a turning point with v=0, v'>0 (a'' > 0): a_min.
A recollapse/turnaround is a turning point with v=0, v'<0: a_max.
"""

from __future__ import annotations
import numpy as np
from dataclasses import dataclass, field
from scipy.optimize import brentq

KAPPA = 8.0 * np.pi / 3.0  # 8 pi G / 3 with G = 1


@dataclass
class Fluid:
    """A barotropic component rho = A * a^{-3(1+w)}."""
    A: float       # amplitude (>=0)
    w: float       # equation-of-state parameter
    name: str = ""

    @property
    def n(self) -> float:
        return 3.0 * (1.0 + self.w)


@dataclass
class Model:
    """LQC closed/flat/open FLRW model with arbitrary barotropic fluids."""
    fluids: list = field(default_factory=list)
    k: float = 1.0          # spatial curvature: +1 closed, 0 flat, -1 open
    rho_c: float = 0.41     # critical density in rho_Pl

    # ---- matter sector ----
    def rho(self, a):
        a = np.asarray(a, dtype=float)
        out = np.zeros_like(a)
        for f in self.fluids:
            out = out + f.A * a ** (-f.n)
        return out

    def drho_da(self, a):
        a = np.asarray(a, dtype=float)
        out = np.zeros_like(a)
        for f in self.fluids:
            out = out + f.A * (-f.n) * a ** (-f.n - 1.0)
        return out

    # ---- F(a) = a^2 H^2 and its derivative ----
    def F(self, a):
        a = np.asarray(a, dtype=float)
        r = self.rho(a)
        return KAPPA * a ** 2 * r * (1.0 - r / self.rho_c) - self.k

    def Fprime(self, a):
        a = np.asarray(a, dtype=float)
        r = self.rho(a)
        rp = self.drho_da(a)
        # d/da [ KAPPA a^2 (r - r^2/rho_c) ] - 0
        term = KAPPA * (2.0 * a * (r - r ** 2 / self.rho_c)
                        + a ** 2 * (rp - 2.0 * r * rp / self.rho_c))
        return term

    def H2(self, a):
        """Hubble^2 = F(a)/a^2."""
        a = np.asarray(a, dtype=float)
        return self.F(a) / a ** 2

    def adot(self, a):
        """|a'| = sqrt(F) where F>=0."""
        return np.sqrt(np.clip(self.F(a), 0.0, None))

    # ---- turning points: roots of F(a) ----
    def turning_points(self, a_lo=1e-6, a_hi=1e6, n_scan=200000):
        """Find sign changes of F(a) on a log grid and refine with brentq.
        Returns sorted array of positive roots."""
        grid = np.logspace(np.log10(a_lo), np.log10(a_hi), n_scan)
        Fg = self.F(grid)
        roots = []
        for i in range(len(grid) - 1):
            f0, f1 = Fg[i], Fg[i + 1]
            if np.isfinite(f0) and np.isfinite(f1) and f0 * f1 < 0.0:
                try:
                    r = brentq(lambda x: float(self.F(x)), grid[i], grid[i + 1],
                               xtol=1e-14, rtol=1e-14, maxiter=200)
                    roots.append(r)
                except Exception:
                    pass
        return np.array(sorted(roots))

    def classify_turning_point(self, a_tp):
        """Return 'bounce' (a''>0) or 'turnaround' (a''<0)."""
        acc = 0.5 * float(self.Fprime(a_tp))
        return "bounce" if acc > 0 else "turnaround"


# ----------------------------------------------------------------------
# Yoshida 4th-order symplectic integrator for H = (1/2) v^2 + V(a),
# with V(a) = -(1/2) F(a)  =>  force = -V'(a) = (1/2) F'(a).
# ----------------------------------------------------------------------
# Yoshida (1990) 4th-order coefficients (triple-jump composition of leapfrog):
_CBRT2 = 2.0 ** (1.0 / 3.0)
_W1 = 1.0 / (2.0 - _CBRT2)
_W0 = -_CBRT2 / (2.0 - _CBRT2)
# drift (c) and kick (d) coefficients
_C = np.array([_W1 / 2.0, (_W0 + _W1) / 2.0, (_W0 + _W1) / 2.0, _W1 / 2.0])
_D = np.array([_W1, _W0, _W1])


def yoshida4_step(model: Model, a, v, dt):
    """One 4th-order Yoshida symplectic step. force(a) = 0.5*F'(a)."""
    for i in range(3):
        a = a + _C[i] * dt * v
        v = v + _D[i] * dt * 0.5 * float(model.Fprime(a))
    a = a + _C[3] * dt * v
    return a, v


def leapfrog_step(model: Model, a, v, dt):
    """2nd-order leapfrog (kick-drift-kick), for comparison."""
    v = v + 0.5 * dt * 0.5 * float(model.Fprime(a))
    a = a + dt * v
    v = v + 0.5 * dt * 0.5 * float(model.Fprime(a))
    return a, v


def constraint(model: Model, a, v):
    """Friedmann constraint residual: should be ~0.  H_sys = 0.5(v^2 - F)."""
    return 0.5 * (v ** 2 - float(model.F(a)))
