#!/usr/bin/env python3
"""Deterministic Gate-0 verifier for the exact uncovered deficit u(3^a * q^b * r^c).

Verifies:
1. Exhaustive 9-coset corner bounds for a=2 (min = 19) and a=3 (min = 52) over Z/9Z.
2. Direct Z/M*Z residue-class witness check (using CRT to construct one residue r_d mod d
   for every divisor d > 1 of M = 3^a * q^b * r^c, then counting uncovered residues in [0, M))
   across 19 representative cases spanning a in 1..5, b in 1..3, c in 1..2.
3. Exact uniform density bound 432 * U(a,b,c,q,r) > 53 * 3^a * q^b * r^c across small and
   extreme exponents (up to a, b, c = 25) using exact integer/Fraction arithmetic.
4. Emits single-source-of-truth constants.json bound by script_sha256.
"""
import argparse
import hashlib
import json
import os
import sys
from fractions import Fraction

VIOLATION_EXIT = 10


class VerificationViolation(Exception):
    """Raised when an exact mathematical verification check fails."""


def fail_violation(label, detail):
    raise VerificationViolation(f"VIOLATION: {label}: {detail}")


def c_coeff(a):
    """Exact quadratic coefficient C_a for M = 3^a * q^b * r^c."""
    if a == 1:
        return 1
    if a == 2:
        return 7
    return (17 * (3 ** (a - 2)) - 1) // 2


def formula_u(a, b, c, q, r):
    """Exact closed-form formula U(a, b, c, q, r) for u(3^a * q^b * r^c)."""
    n = 3 ** a
    sb = (q ** b - 1) // (q - 1)
    sc = (r ** c - 1) // (r - 1)
    return ((n + 1) // 2) * (q ** b) * (r ** c) - n * (q ** b) * sc - n * sb * (r ** c) + c_coeff(a) * sb * sc


def corner_weight(u_val, v_val):
    return (3 - u_val) * (3 - v_val) - 1


def verify_nine_coset_bounds(bound_a2=19, bound_a3=52):
    """Exhaustively verify the exact 9-coset corner bounds for a=2 and a=3."""
    # Canonical translation-reduced weight vectors (A1 = 0 mod 3, A2 = 1 mod 9).
    # For any A2 = 0 mod 3, w_t is coordinatewise >= w_a2; since corner_weight >= 0,
    # this covers all (A1, A2).
    w_a2 = [0, 0, 1, 0, 1, 1, 0, 1, 1]
    min_a2 = None
    for b1 in range(3):
        for c1 in range(3):
            for b2 in range(9):
                for c2 in range(9):
                    total = 0
                    for t in range(9):
                        if w_a2[t] == 0:
                            continue
                        ut = (1 if t % 3 == b1 else 0) + (1 if t == b2 else 0)
                        vt = (1 if t % 3 == c1 else 0) + (1 if t == c2 else 0)
                        total += w_a2[t] * corner_weight(ut, vt)
                    if min_a2 is None or total < min_a2:
                        min_a2 = total
    if min_a2 < bound_a2:
        fail_violation("nine_coset_a2", f"minimum {min_a2} < required {bound_a2}")
    if min_a2 != 19:
        fail_violation("nine_coset_a2_exact", f"unexpected minimum {min_a2} != 19")

    # For a=3: all 9 choices of A3 mod 9 (covering all 27 choices mod 27).
    min_a3 = None
    for a3_mod9 in range(9):
        w_a3 = [0 if (t % 3 == 0 or t == 1) else 3 for t in range(9)]
        if w_a3[a3_mod9] > 0:
            w_a3[a3_mod9] -= 1
        for b1 in range(3):
            for c1 in range(3):
                for b2 in range(9):
                    for c2 in range(9):
                        total = 0
                        for t in range(9):
                            if w_a3[t] == 0:
                                continue
                            ut = (1 if t % 3 == b1 else 0) + (1 if t == b2 else 0)
                            vt = (1 if t % 3 == c1 else 0) + (1 if t == c2 else 0)
                            total += w_a3[t] * corner_weight(ut, vt)
                        if min_a3 is None or total < min_a3:
                            min_a3 = total
    if min_a3 < bound_a3:
        fail_violation("nine_coset_a3", f"minimum {min_a3} < required {bound_a3}")
    if min_a3 != 52:
        fail_violation("nine_coset_a3_exact", f"unexpected minimum {min_a3} != 52")

    return min_a2, min_a3


def crt3(r1, m1, r2, m2, r3, m3):
    """Exact Chinese Remainder Theorem for pairwise coprime m1, m2, m3."""
    m = m1 * m2 * m3
    res = 0
    for ri, mi in ((r1, m1), (r2, m2), (r3, m3)):
        if mi == 1:
            continue
        ni = m // mi
        inv = pow(ni, -1, mi)
        res = (res + ri * ni * inv) % m
    return res


def build_explicit_assignment(a, b, c, q, r):
    """Construct explicit residue r_d mod d for every divisor d > 1 of 3^a * q^b * r^c."""
    def inv2_mod_3pow(m):
        return (3 ** m + 1) // 2

    def a_res(m):
        return (3 ** (m - 1) - 1) // 2

    def f_res(m):
        return ((2 * (3 ** (m - 1)) - 1) * inv2_mod_3pow(m)) % (3 ** m)

    s_tip = (3 ** a - 1) // 2

    def b_pack(t, j):
        return ((t + 1) * (q ** (j - 1)) - 1) % (q ** j)

    def c_pack(s, k):
        return ((s + 1) * (r ** (k - 1)) - 1) % (r ** k)

    triples = {}
    for i in range(1, a + 1):
        triples[(i, 0, 0)] = (a_res(i), 0, 0)

    for j in range(1, b + 1):
        triples[(0, j, 0)] = (0, b_pack(0, j), 0)
        if a == 1:
            triples[(1, j, 0)] = (f_res(1), b_pack(1, j), 0)
        elif a == 2:
            triples[(1, j, 0)] = (f_res(1), b_pack(1, j), 0)
            triples[(2, j, 0)] = (f_res(2), b_pack(1, j), 0)
        else:
            triples[(1, j, 0)] = (f_res(1), b_pack(1, j), 0)
            triples[(2, j, 0)] = (f_res(2), b_pack(1, j), 0)
            for m in range(3, a + 1):
                r3 = (f_res(2) + 9 * ((3 ** (m - 3) - 1) // 2)) % (3 ** m)
                triples[(m, j, 0)] = (r3, b_pack(2, j), 0)

    for k in range(1, c + 1):
        triples[(0, 0, k)] = (0, 0, c_pack(0, k))
        if a == 1:
            triples[(1, 0, k)] = (s_tip, 0, c_pack(1, k))
        elif a == 2:
            triples[(1, 0, k)] = (f_res(1), 0, c_pack(1, k))
            triples[(2, 0, k)] = (s_tip, 0, c_pack(1, k))
        else:
            triples[(1, 0, k)] = (f_res(1), 0, c_pack(1, k))
            triples[(2, 0, k)] = (f_res(1) % 9, 0, c_pack(2, k))
            for m in range(3, a + 1):
                triples[(m, 0, k)] = (f_res(m), 0, c_pack(1, k))

    for j in range(1, b + 1):
        for k in range(1, c + 1):
            triples[(0, j, k)] = (0, b_pack(3, j), c_pack(3, k))
            if a == 1:
                triples[(1, j, k)] = (f_res(1), b_pack(2, j), c_pack(3, k))
            elif a == 2:
                triples[(1, j, k)] = (f_res(1), b_pack(2, j), c_pack(3, k))
                triples[(2, j, k)] = (f_res(2), b_pack(2, j), c_pack(3, k))
            else:
                triples[(1, j, k)] = (f_res(1), b_pack(2, j), c_pack(3, k))
                triples[(2, j, k)] = (f_res(2), b_pack(3, j), c_pack(2, k))
                for m in range(3, a + 1):
                    triples[(m, j, k)] = (f_res(m), b_pack(2, j), c_pack(3, k))

    assignment = {}
    for (i, j, k), (r3, rq, rr) in triples.items():
        m1, m2, m3 = 3 ** i, q ** j, r ** k
        d = m1 * m2 * m3
        assignment[d] = crt3(r3, m1, rq, m2, rr, m3)
    return assignment


def all_proper_gt1_divisors(m):
    divs = []
    d = 2
    while d * d <= m:
        if m % d == 0:
            divs.append(d)
            if d * d != m:
                divs.append(m // d)
        d += 1
    divs.append(m)
    divs.sort()
    return divs


def verify_direct_witness(a, b, c, q, r, assignment=None, expected_override=None):
    """Directly verify in Z/M*Z that the residue assignment leaves exact U(a,b,c,q,r) uncovered."""
    m = (3 ** a) * (q ** b) * (r ** c)
    if assignment is None:
        assignment = build_explicit_assignment(a, b, c, q, r)
    divs = all_proper_gt1_divisors(m)
    if set(assignment.keys()) != set(divs):
        fail_violation("witness_divisors", f"M={m}: divisor key mismatch")
    covered = bytearray(m)
    for d, res in assignment.items():
        rd = res % d
        for x in range(rd, m, d):
            covered[x] = 1
    uncov = m - sum(covered)
    expected = formula_u(a, b, c, q, r) if expected_override is None else expected_override
    if uncov != expected:
        fail_violation(
            "witness_count",
            f"M={m} (3^{a}*{q}^{b}*{r}^{c}): direct uncovered={uncov} != expected={expected}",
        )
    return m, uncov


def verify_uniform_density(density_num=53, density_den=432):
    """Verify 432 * U(a,b,c,q,r) > 53 * M across small and extreme exponents."""
    target = Fraction(density_num, density_den)
    min_ratio = None
    min_case = None
    primes = [(5, 7), (7, 5), (5, 11), (11, 13), (5, 97)]
    exponents = [1, 2, 3, 4, 5, 10, 25]
    checked = 0
    for q, r in primes:
        for a in exponents:
            for b in (1, 2, 3, 10, 25):
                for c in (1, 2, 3, 10, 25):
                    m = (3 ** a) * (q ** b) * (r ** c)
                    u_val = formula_u(a, b, c, q, r)
                    if density_den * u_val <= density_num * m:
                        fail_violation(
                            "uniform_density",
                            f"(a={a},b={b},c={c},q={q},r={r}): {u_val}/{m} <= {density_num}/{density_den}",
                        )
                    ratio = Fraction(u_val, m)
                    if min_ratio is None or ratio < min_ratio:
                        min_ratio = ratio
                        min_case = (a, b, c, q, r)
                    checked += 1
    margin = float(min_ratio - target)
    return checked, min_ratio, min_case, margin


def run_all_checks():
    min_a2, min_a3 = verify_nine_coset_bounds(19, 52)
    witness_cases = [
        (1, 1, 1, 5, 7),
        (1, 2, 1, 5, 7),
        (1, 2, 2, 5, 7),
        (2, 1, 1, 5, 7),
        (2, 2, 1, 5, 7),
        (2, 2, 1, 7, 5),
        (2, 3, 1, 5, 7),
        (2, 2, 2, 5, 7),
        (3, 1, 1, 5, 7),
        (3, 2, 1, 5, 7),
        (3, 2, 1, 7, 5),
        (3, 2, 1, 5, 11),
        (3, 3, 1, 5, 7),
        (3, 2, 2, 5, 7),
        (4, 1, 1, 5, 7),
        (4, 2, 1, 5, 7),
        (4, 2, 1, 7, 5),
        (5, 1, 1, 5, 7),
        (5, 2, 1, 5, 7),
    ]
    witness_results = {}
    for tup in witness_cases:
        m, uncov = verify_direct_witness(*tup)
        witness_results[m] = uncov

    checked_density, min_ratio, min_case, margin = verify_uniform_density(53, 432)
    return {
        "min_a2": min_a2,
        "min_a3": min_a3,
        "witness_results": witness_results,
        "witness_count": len(witness_cases),
        "checked_density": checked_density,
        "min_ratio": min_ratio,
        "min_case": min_case,
        "margin": margin,
    }


def run_self_test(plant_mode=None):
    """Direction-aware self-test calling real verification functions."""
    if plant_mode == "corner_a3":
        verify_nine_coset_bounds(19, 53)
        return
    if plant_mode == "witness_formula":
        verify_direct_witness(3, 2, 1, 5, 7, expected_override=790)
        return
    if plant_mode == "density":
        verify_uniform_density(54, 432)
        return

    # Test 1: Planted violation (tightening a=3 9-coset bound 52 -> 53 must fail)
    caught_corner = False
    try:
        verify_nine_coset_bounds(19, 53)
    except VerificationViolation as exc:
        print(str(exc))
        caught_corner = True
    if not caught_corner:
        raise SystemExit(1)

    # Test 2: Planted violation (perturbing Beltran Conjecture 5 value u(4725)=791 -> 790 must fail)
    caught_witness = False
    try:
        verify_direct_witness(3, 2, 1, 5, 7, expected_override=790)
    except VerificationViolation as exc:
        print(str(exc))
        caught_witness = True
    if not caught_witness:
        raise SystemExit(1)

    # Test 3: Planted violation (tightening sharp density 53/432 -> 54/432 must fail)
    caught_density = False
    try:
        verify_uniform_density(54, 432)
    except VerificationViolation as exc:
        print(str(exc))
        caught_density = True
    if not caught_density:
        raise SystemExit(1)

    # Positive control: restore true values on the real verifiers
    verify_nine_coset_bounds(19, 52)
    verify_direct_witness(3, 2, 1, 5, 7)
    verify_uniform_density(53, 432)
    print("CONTROL_OK")


def write_constants(out_path, results):
    script_path = os.path.abspath(__file__)
    with open(script_path, "rb") as fh:
        digest = hashlib.sha256(fh.read()).hexdigest()
    wr = results["witness_results"]
    payload = {
        "script": os.path.basename(script_path),
        "script_sha256": digest,
        "constants": {
            "corner_bound_a2": results["min_a2"],
            "corner_bound_a3": results["min_a3"],
            "C_1": c_coeff(1),
            "C_2": c_coeff(2),
            "C_3": c_coeff(3),
            "C_4": c_coeff(4),
            "C_5": c_coeff(5),
            "density_num": 53,
            "density_den": 432,
            "u_1575": wr[1575],
            "u_2205": wr[2205],
            "u_4725": wr[4725],
            "u_6615": wr[6615],
            "u_7875": wr[7875],
            "u_11025": wr[11025],
            "u_14175": wr[14175],
            "u_19845": wr[19845],
            "u_23625": wr[23625],
            "u_33075": wr[33075],
            "u_42525": wr[42525],
            "direct_witness_cases": results["witness_count"],
            "density_grid_cases": results["checked_density"],
        },
    }
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(payload, fh, indent=2, sort_keys=True)
        fh.write("\n")


def main():
    parser = argparse.ArgumentParser(description="Gate-0 verifier for Erdos #7 exact deficit theorem.")
    parser.add_argument("--self-test", action="store_true", help="Run planted violation + positive control tests.")
    parser.add_argument(
        "--plant",
        choices=["corner_a3", "witness_formula", "density"],
        default=None,
        help="Trigger a single planted violation (exits 10).",
    )
    parser.add_argument("--write-constants", default=None, help="Write constants.json to path.")
    args = parser.parse_args()

    try:
        if args.self_test or args.plant is not None:
            run_self_test(args.plant)
            return 0
        results = run_all_checks()
        if args.write_constants:
            write_constants(args.write_constants, results)
    except VerificationViolation as exc:
        print(str(exc))
        return VIOLATION_EXIT

    target_float = 53.0 / 432.0
    min_ratio_float = float(results["min_ratio"])
    print(f"9-coset corner bounds: a=2 min={results['min_a2']} (exact 19), a=3 min={results['min_a3']} (exact 52)")
    print(f"Direct Z/M*Z witness verification: {results['witness_count']} cases all match U(a,b,c,q,r)")
    print(
        f"  Spotlights: u(4725)={results['witness_results'][4725]}, "
        f"u(7875)={results['witness_results'][7875]}, "
        f"u(11025)={results['witness_results'][11025]}, "
        f"u(14175)={results['witness_results'][14175]}, "
        f"u(23625)={results['witness_results'][23625]}, "
        f"u(42525)={results['witness_results'][42525]}"
    )
    print(
        f"Uniform density check ({results['checked_density']} cases): "
        f"min u(M)/M = {min_ratio_float:.12f} at {results['min_case']} "
        f"> 53/432 = {target_float:.12f} (margin={results['margin']:.3e})"
    )
    print("ALL_CHECKS_PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
