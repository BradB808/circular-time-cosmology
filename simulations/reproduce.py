#!/usr/bin/env python3
"""Re-run every simulation script and check its numbers against the stored results.

Usage (from the repository root):

    python simulations/reproduce.py            # all 21 scripts, about 16 minutes
    python simulations/reproduce.py --quick    # skip the three slowest, about 3 minutes
    python simulations/reproduce.py --only seam_crossing statistical_loop

Each script runs in a fresh temporary copy of this folder with empty results/ and
figures/, so the committed files are never overwritten and a script that fails to write
its output cannot pass by accident. Every number in each newly written results/*.json is
compared with the committed file:

  * physical quantities must agree to a relative tolerance (--rtol, default 1e-6),
    however small they are (the 1.1e-124 vacuum ratio is checked relatively). The
    scripts built on long numerical integrations, seam_crossing,
    seam_perturbation_numbers, fade_transfer, aeon_budget and inflation_after_bounce,
    are compared to 1e-4 instead: their last digits depend on the machine's
    floating-point library (Linux and macOS differ at about 1e-5). inflation_start is
    compared to 1e-3: its hot-start scan integrates eternal starts with millions of
    e-folds, whose totals move by about 1e-4 when the library's rounding changes;
  * a run whose integrator stopped at a singularity (its "status" is -1 in both files)
    is compared by that status alone: the numbers it recorded on the way to the
    singularity are not results, and they change at random between machines;
  * a quantity stored as exactly 0 may come back as round-off no larger than --noise;
  * a table label that is a computed number is matched to 10 significant digits;
  * quantities that measure numerical error (residuals, deviations, drifts, round-off
    imaginary parts) may instead differ by up to an absolute amount (--noise, default
    1e-6), because round-off differs between machines and compilers;
  * wall-clock timings are ignored.

Scripts that write no JSON are checked by their exit status and the markers they print
(PASS lines, benchmark flags). Any line containing the word FAIL fails the script.
Exit status 0 means everything reproduced.
"""
import argparse
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))

# name, stored JSON (None if the script writes none), slow?, extra output markers that must appear,
# and optionally a relative tolerance that overrides --rtol for that script
SCRIPTS = [
    ("lqc_core", None, False, []),
    ("validate_single_cycle", "single_cycle_validation.json", False, []),
    ("stability_longrun", "stability_longrun.json", True, []),
    ("lambda_threshold", "lambda_threshold.json", False, []),
    ("ccc_crossover", "ccc_crossover.json", False, []),
    ("joint_aeon", "joint_aeon.json", False, []),
    ("circular_time_magnitude", "circular_time_magnitude.json", False, []),
    ("vacuum_state_theorem", "vacuum_state_theorem.json", True, ["5/5 tests PASS"]),
    ("lorentzian_stress", None, False, ['"benchmarks_passed": true']),
    ("verify_conformal_Tmunu_formula", None, False, ["Trace anomaly check (MTW conventions): PASS"]),
    ("thermal_stress", None, False, []),
    ("massive_cylinder_stress", "massive_cylinder_stress.json", False, []),
    ("verify_massive_cylinder", None, False, []),
    ("seam_crossing", "seam_crossing.json", False, ["SUMMARY: 61/61 prediction tests PASS"], 1e-4),
    ("anisotropy_bounce", "anisotropy_bounce.json", False, []),
    ("seam_perturbation_numbers", "seam_perturbation_numbers.json", True, [], 1e-4),
    ("statistical_loop", "statistical_loop.json", False, []),
    ("fade_transfer", "fade_transfer.json", False, [], 1e-4),
    ("aeon_budget", "aeon_budget.json", False, [], 1e-4),
    ("inflation_after_bounce", "inflation_after_bounce.json", False, [], 1e-4),
    ("inflation_start", "inflation_start.json", False, [], 1e-3),
]

# scripts that read another script's results/*.json; --only runs the dependency first
DEPENDS = {"massive_cylinder_stress": ["circular_time_magnitude"]}

# keys that measure numerical error rather than physics: compared against an absolute floor
NOISE_KEY = re.compile(
    r"(resid|dev|diff|err|imag|defect|min_eig|omega_kt|constraint|drift|peak_to_peak|"
    r"measured|commutator|hermiticity|(^|_)rel(_|$))", re.I)
TIMING_KEY = re.compile(r"(runtime|time_s|seconds|elapsed|wall)", re.I)


def _label(k):
    """A dict key that is a computed number (a parameter value used as a table label) is
    shortened to 10 significant digits: its last digits differ between machines."""
    s = str(k)
    if any(c in s for c in ".eE"):
        try:
            return format(float(s), ".10g")
        except ValueError:
            pass
    return s


def flatten(obj, prefix=""):
    if isinstance(obj, dict):
        for k, v in obj.items():
            yield from flatten(v, prefix + "/" + _label(k))
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            yield from flatten(v, prefix + "[%d]" % i)
    else:
        yield prefix, obj


def compare_json(stored_path, new_path, rtol, noise):
    stored = dict(flatten(json.load(open(stored_path))))
    new = dict(flatten(json.load(open(new_path))))
    counts = {"exact": 0, "within_rtol": 0, "noise_floor": 0, "ignored": 0, "failed_run": 0}
    problems = []
    # runs that stopped at a singularity in both files: only their status is compared
    failed = {k[:-len("status")] for k, v in stored.items()
              if k.endswith("/status") and v == -1 and new.get(k) == -1}
    for key, a in stored.items():
        if key not in new:
            problems.append("missing key %s" % key)
            continue
        b = new[key]
        if TIMING_KEY.search(key):
            counts["ignored"] += 1
            continue
        if not key.endswith("/status") and any(key.startswith(f) for f in failed):
            counts["failed_run"] += 1
            continue
        num_a = isinstance(a, (int, float)) and not isinstance(a, bool)
        num_b = isinstance(b, (int, float)) and not isinstance(b, bool)
        if num_a and num_b:
            if a == b or (math.isnan(a) and math.isnan(b)):
                counts["exact"] += 1
            elif math.isfinite(a) and math.isfinite(b) and abs(a - b) <= rtol * max(abs(a), abs(b)):
                counts["within_rtol"] += 1
            elif (NOISE_KEY.search(key.split("/")[-1]) and math.isfinite(a) and math.isfinite(b)
                  and abs(a - b) <= noise):
                counts["noise_floor"] += 1
            elif (a == 0 or b == 0) and math.isfinite(a) and math.isfinite(b) and abs(a - b) <= noise:
                counts["noise_floor"] += 1
            else:
                problems.append("%s: stored %r, new %r" % (key, a, b))
        elif a == b:
            counts["exact"] += 1
        else:
            problems.append("%s: stored %r, new %r" % (key, str(a)[:80], str(b)[:80]))
    return counts, problems


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--quick", action="store_true", help="skip the three slowest scripts")
    ap.add_argument("--only", nargs="+", metavar="NAME", help="run only these scripts")
    ap.add_argument("--rtol", type=float, default=1e-6, help="relative tolerance (default 1e-6)")
    ap.add_argument("--noise", type=float, default=1e-6,
                    help="allowed absolute difference for error measures (default 1e-6)")
    ap.add_argument("--keep", action="store_true", help="keep the temporary run folder")
    args = ap.parse_args()

    work = tempfile.mkdtemp(prefix="circular_time_reproduce_")
    sim = os.path.join(work, "simulations")
    os.makedirs(os.path.join(sim, "results"))
    os.makedirs(os.path.join(sim, "figures"))
    for f in os.listdir(HERE):
        if f.endswith(".py"):
            shutil.copy(os.path.join(HERE, f), sim)
    env = dict(os.environ, MPLBACKEND="Agg", PYTHONHASHSEED="0")

    wanted = None
    if args.only:
        wanted = set(args.only)
        for n in args.only:
            wanted.update(DEPENDS.get(n, []))
    print("Python %s, running in %s\n" % (sys.version.split()[0], sim))
    rows, failed = [], 0
    for entry in SCRIPTS:
        name, js, slow, markers = entry[:4]
        rtol = entry[4] if len(entry) > 4 else args.rtol
        if wanted is not None and name not in wanted:
            continue
        if args.quick and slow:
            rows.append((name, "skipped (--quick)", ""))
            continue
        t0 = time.time()
        proc = subprocess.run([sys.executable, name + ".py"], cwd=sim, env=env,
                              capture_output=True, text=True)
        dt = time.time() - t0
        out = proc.stdout + proc.stderr
        with open(os.path.join(work, "log_%s.txt" % name), "w") as fh:
            fh.write(out)
        notes, ok = [], proc.returncode == 0
        if not ok:
            notes.append("exit status %d" % proc.returncode)
        fail_lines = [l for l in out.splitlines() if re.search(r"\bFAIL\b", l)]
        if fail_lines:
            ok = False
            notes.append("FAIL printed: " + fail_lines[0].strip()[:100])
        for m in markers:
            if m not in out:
                ok = False
                notes.append("missing marker '%s'" % m)
        if js:
            new_path = os.path.join(sim, "results", js)
            if not os.path.exists(new_path):
                ok = False
                notes.append("did not write results/%s" % js)
            else:
                counts, problems = compare_json(os.path.join(HERE, "results", js), new_path,
                                                rtol, args.noise)
                total = sum(counts.values())
                notes.append("%d values: %d identical, %d within rtol, %d at noise floor, %d timings"
                             % (total + len(problems), counts["exact"], counts["within_rtol"],
                                counts["noise_floor"], counts["ignored"])
                             + (", %d in runs stopped at a singularity" % counts["failed_run"]
                                if counts["failed_run"] else ""))
                if problems:
                    ok = False
                    notes.append("%d MISMATCHES (rtol %g):\n      " % (len(problems), rtol)
                                 + "\n      ".join(problems[:12]))
                    if os.environ.get("GITHUB_ACTIONS") == "true":
                        # an annotation is readable on the run page without signing in
                        print("::error title=%s does not reproduce::%s" % (
                            name, "%0A".join(p.replace("%", "%25") for p in problems[:20])), flush=True)
        failed += 0 if ok else 1
        rows.append((name, ("ok" if ok else "FAILED") + "  (%.0f s)" % dt, "; ".join(notes)))
        print("%-32s %-14s %s" % rows[-1], flush=True)

    print("\n%d of %d scripts failed." % (failed, sum(1 for r in rows if not r[1].startswith("skipped"))))
    if args.keep or failed:
        print("Logs and outputs kept in %s" % work)
    else:
        shutil.rmtree(work, ignore_errors=True)
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
