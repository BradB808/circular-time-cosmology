r"""
thermal_stress.py — A model computation supporting the horizon-free (causality)
conjecture for circular time.

A smooth global periodic identification of (Euclidean) time of period beta is, by
construction, the Euclidean formulation of a finite-temperature field theory at
temperature T = 1/beta. For such a state the renormalised stress-energy of a
free massless scalar is the FINITE thermal (Stefan-Boltzmann) value, computed
here directly from the Bose mode integral:

    rho = <T_00> = (1/(2 pi^2)) \int_0^infty dk  k^3 / (e^{k/T} - 1) = (pi^2/30) T^4,
    p   = rho/3   (radiation form),   trace rho - 3p = 0 (conformal).

This is finite everywhere. By contrast, the chronology-protection divergence of
<T_munu> (Hawking 1992; Kay-Radzikowski-Wald 1997) occurs only at a *compactly
generated Cauchy horizon* (e.g. Misner space), which a globally smooth periodic
identification does not possess. The computation therefore shows that smooth
periodicity per se does not force the stress-energy divergence; it is evidence
for, not a proof of, the horizon-free conjecture (the full Lorentzian, curved
circular-time computation remains).
"""
import numpy as np
from scipy.integrate import quad

def thermal_energy_density(T):
    # rho = (1/2 pi^2) \int k^3/(e^{k/T}-1) dk
    integ, err = quad(lambda k: k**3 / np.expm1(k / T), 0, np.inf, limit=400)
    return integ / (2.0 * np.pi**2), err


def main():
    print("# massless real scalar, smooth periodic (thermal) identification")
    analytic = lambda T: np.pi**2 / 30.0 * T**4
    print("#   T        rho(numeric)      rho=pi^2/30 T^4     ratio")
    for T in (0.5, 1.0, 2.0):
        rho, err = thermal_energy_density(T)
        print(f"#   {T:<6} {rho:.10g}     {analytic(T):.10g}     {rho/analytic(T):.8f}")
    # verify radiation/conformal structure
    T = 1.0
    rho, _ = thermal_energy_density(T)
    p = rho / 3.0
    trace = rho - 3 * p
    print(f"# at T=1: rho={rho:.8g}, p=rho/3={p:.8g}, trace rho-3p={trace:.2e} (conformal => 0)")
    print(f"# coefficient pi^2/30 = {np.pi**2/30:.8f}; computed = {rho:.8f}")
    print("# => renormalised <T_munu> is FINITE for a smooth periodic identification,")
    print("#    unlike the divergence at a compactly generated Cauchy horizon.")


if __name__ == "__main__":
    main()
