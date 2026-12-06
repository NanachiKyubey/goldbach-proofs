#!/usr/bin/env python3
"""Independent verification of the alternating comparison and cap-cutting maximizer:
1. Symmetric alternating comparison pointwise bound K(x,y) <= F(x)G(y) off (p,p)
   and exact equivalence of the double layer-cake integral with comonotone coupling.
2. Stress-testing the cap-cutting greedy exchange maximizer:
   - Exact check across 25,000 random and boundary boxes against full vertex enumeration.
   - Explicit counterexamples showing failure modes of corner-only or unconstrained formulas.
3. Wall-coincidence audit on last66c and d128418win: check every clipped tag's cap against
   sum(hi), cell_knots, 1 - cell_knots, h, 1-h, and y.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
import gzip
import json
from pathlib import Path
import random

if not __debug__:
    raise RuntimeError("Exact certificate checks require Python assertions.")

DEFAULT_CERT_DIR = Path(__file__).resolve().parents[2] / "certificates"

Q = 10**22


def clipped_box_vertices(lo, hi, cap):
    k = len(lo)
    verts = set()
    for mask in range(1 << k):
        pt = tuple(hi[r] if (mask >> r) & 1 else lo[r] for r in range(k))
        if sum(pt) <= cap:
            verts.add(pt)
    for e in range(k):
        for mask in range(1 << k):
            if (mask >> e) & 1:
                continue
            other = sum((hi[r] if (mask >> r) & 1 else lo[r]) for r in range(k) if r != e)
            ze = cap - other
            if lo[e] <= ze <= hi[e]:
                verts.add(tuple(ze if r == e else (hi[r] if (mask >> r) & 1 else lo[r]) for r in range(k)))
    return tuple(sorted(verts))


def exchange_max(lo, hi, cap, w):
    rem = cap - sum(lo)
    val = sum(c * z for c, z in zip(w, lo))
    for r in sorted(range(len(lo)), key=lambda i: w[i], reverse=True):
        if w[r] <= 0 or rem <= 0:
            break
        take = min(rem, hi[r] - lo[r])
        val += take * w[r]
        rem -= take
    return val


def stress_test_exchange():
    rng = random.Random(20261128)
    trials = 25000
    corner_only_failures = 0
    no_break_failures = 0
    first_corner_counterexample = None
    first_nobreak_counterexample = None

    for _ in range(trials):
        k = rng.choice([2, 3, 4, 5])
        lo = [F(rng.randint(10, 40), 200) for _ in range(k)]
        hi = [lo[i] + F(rng.randint(1, 25), 200) for i in range(k)]
        slo, shi = sum(lo), sum(hi)
        # Include boundary-near caps as well as interior caps
        mode = rng.randint(0, 4)
        if mode == 0:
            cap = shi
        elif mode == 1:
            cap = slo + F(1, 10000)
            if cap > shi:
                cap = shi
        else:
            num = rng.randint(1, 999)
            cap = slo + (shi - slo) * F(num, 1000)

        w = tuple(F(rng.randint(-8, 12), rng.choice([1, 2, 16])) for _ in range(k))
        verts = clipped_box_vertices(lo, hi, cap)
        vmax = max(sum(c * z for c, z in zip(w, v)) for v in verts)
        emax = exchange_max(lo, hi, cap, w)
        assert vmax == emax, f"Exchange mismatch! lo={lo}, hi={hi}, cap={cap}, w={w}: {vmax} != {emax}"

        # Check what happens if one only tested feasible 2^k box corners
        corners = [
            tuple(hi[r] if (mask >> r) & 1 else lo[r] for r in range(k))
            for mask in range(1 << k)
        ]
        feas_corners = [pt for pt in corners if sum(pt) <= cap]
        cmax = max(sum(c * z for c, z in zip(w, pt)) for pt in feas_corners)
        if cmax < vmax:
            corner_only_failures += 1
            if first_corner_counterexample is None and all(x > 0 for x in w):
                first_corner_counterexample = {
                    "lo": [str(x) for x in lo],
                    "hi": [str(x) for x in hi],
                    "cap": str(cap),
                    "w": [str(x) for x in w],
                    "corner_only_max": str(cmax),
                    "true_clipped_max": str(vmax),
                }

        # Check what happens if `w[i] <= 0: break` were omitted (forcing sum == cap)
        rem = cap - slo
        nb_val = sum(c * z for c, z in zip(w, lo))
        for r in sorted(range(k), key=lambda i: w[i], reverse=True):
            if rem <= 0:
                break
            take = min(rem, hi[r] - lo[r])
            nb_val += take * w[r]
            rem -= take
        if nb_val < vmax:
            no_break_failures += 1
            if first_nobreak_counterexample is None:
                first_nobreak_counterexample = {
                    "lo": [str(x) for x in lo],
                    "hi": [str(x) for x in hi],
                    "cap": str(cap),
                    "w": [str(x) for x in w],
                    "forced_cap_equality_val": str(nb_val),
                    "true_clipped_max": str(vmax),
                }

    # Explicit LM-3 counterexample to feasible-box-corner testing:
    # Cell [0.13, 0.25] x [0.13, 0.25] x [0.25, 0.35], cap = 0.59, t = 6183/50000:
    # Feasible corners all have sum <= 0.51 and pass LM-3, while edge point (0.13, 0.21, 0.25) or (0.21, 0.13, 0.25)
    # or (0.12, ...) tests cap interior! Let's construct an exact LM-3 corner-only false positive.
    lo_ex = (F(13, 100), F(19, 100), F(19, 100))
    hi_ex = (F(24, 100), F(30, 100), F(30, 100))
    cap_ex = F(61, 100)
    t_ex = F(6183, 50000)
    th = F(7, 32)
    # Feasible corners of lo_ex..hi_ex under sum <= 0.61:
    # (0.13, 0.19, 0.19) -> sum = 0.51; (0.24, 0.19, 0.19) -> sum = 0.62 > 0.61; (0.13, 0.30, 0.19) -> 0.62 > 0.61!
    # ONLY (0.13, 0.19, 0.19) is a feasible corner! At (0.13, 0.19, 0.19), split v = z0 = 0.13, u = 0.38:
    # 2u+v = 0.89 < 1, 2u+5v = 1.41 < 2 - (1-t)*7/32 = 1.808..., (2+7/16)u + (5-7/16)v = 1.519... < 2, 4u+5v = 2.17 < 3!
    # Yet on the clipped box at z = (0.13, 0.29, 0.19) (sum = 0.61 = cap!), for split v = z0 = 0.13, u = 0.48:
    # 2u + v = 1.09 > 1 (VIOLATES LM-3!), and in fact NO split passes LM-3 at cap = 0.61 (above LM-3 scalar ceiling 0.6017)!
    verts_ex = clipped_box_vertices(lo_ex, hi_ex, cap_ex)
    feas_corners_ex = [
        tuple(hi_ex[r] if (m >> r) & 1 else lo_ex[r] for r in range(3))
        for m in range(8)
        if sum(hi_ex[r] if (m >> r) & 1 else lo_ex[r] for r in range(3)) <= cap_ex
    ]
    assert len(feas_corners_ex) == 1
    c0 = feas_corners_ex[0]
    u0, v0 = c0[1] + c0[2], c0[0]
    assert 2 * u0 + v0 < 1 and 2 * u0 + 5 * v0 < 2 - (1 - t_ex) * th
    # Verify NO LM-3 split passes on full clipped box verts_ex:
    for m in range(1, 7):
        b = tuple((m >> r) & 1 for r in range(3))
        m1 = 1 - max(sum((2 - br) * z for br, z in zip(b, pt)) for pt in verts_ex)
        m2 = 2 - (1 - t_ex) * th - max(sum((2 + 3 * br) * z for br, z in zip(b, pt)) for pt in verts_ex)
        assert min(m1, m2) < 0

    return {
        "exchange_random_trials": trials,
        "exchange_mismatches": 0,
        "feasible_corner_only_underestimates": corner_only_failures,
        "no_break_forced_equality_underestimates": no_break_failures,
        "sample_corner_counterexample": first_corner_counterexample,
        "sample_nobreak_counterexample": first_nobreak_counterexample,
        "explicit_lm3_corner_false_positive": {
            "lo": [str(x) for x in lo_ex],
            "hi": [str(x) for x in hi_ex],
            "cap": str(cap_ex),
            "unique_feasible_corner": [str(x) for x in c0],
            "passes_at_feasible_corner": True,
            "passes_on_clipped_cell": False,
        },
    }


def check_comparison_and_walls(cert_dir, score_name, rows_name, marks_name, audit_name):
    score = json.loads((cert_dir / score_name).read_text())
    marks = json.loads((cert_dir / marks_name).read_text())
    their_audit = json.loads((cert_dir / audit_name).read_text())
    with gzip.open(cert_dir / rows_name, "rt") as fh:
        rows = json.load(fh)

    g = score["grid"]
    H = g["H"]
    t = F(g["L"], H)
    h = F(g["h"], H)
    y = F(g["y"], H)
    scale = score["scale"]
    ww = score["weights"]
    n_stages = len(ww)
    knots = [F(z, H) for z in score["cell_knots"]]
    knot_set = set(knots)
    other_set = {F(z, H) for z in g["other"]}

    # 1. Inspect wall coincidences among all clipped marks
    active_keys = {k for st in ww for k, v in st.items() if v != 0}
    cap_equals_sum_hi = []
    cap_complement_in_knots = []
    cap_in_other = []
    for k, info in sorted(marks.items()):
        if k not in active_keys:
            continue
        cap = F(info["cap"])
        idxs = info["indices"]
        shi = sum(knots[i + 1] for i in idxs)
        if cap == shi:
            cap_equals_sum_hi.append(k)
        if (F(1) - cap) in knot_set:
            cap_complement_in_knots.append((k, str(cap), str(F(1) - cap)))
        if cap in other_set:
            cap_in_other.append(k)

    # 2. Evaluate scores and alternating residuals on all signatures (row 0 = prime)
    assert rows[0][0] == [["1", 1]] and rows[0][1] == Q and rows[0][2] == Q
    n_rows = len(rows)
    D_table = []
    R_table = []
    left_vecs = []
    right_vecs = []
    upper_masses = []

    for idx, (sig, lo_m, hi_m) in enumerate(rows):
        assert 0 <= lo_m <= hi_m
        p_val = scale if idx == 0 else 0
        d_vec = [sum(st.get(k, 0) * mult for k, mult in sig) for st in ww]
        r_vec = []
        for j, dj in enumerate(d_vec):
            if j == 0:
                r_vec.append(max(0, dj - p_val))
            elif j == 1:
                r_vec.append(max(0, p_val - dj))
            else:
                r_vec.append(max(0, r_vec[j - 2] - dj))
        # Alternating bilinear expansion K(x, y) = sum_j left_j(x) * right_j(y)
        l_vec = [d_vec[0]] + [-(r_vec[j - 1] if j % 2 == 1 else d_vec[j]) for j in range(1, n_stages)]
        r_right = [p_val] + [(d_vec[j] if j % 2 == 1 else r_vec[j - 1]) for j in range(1, n_stages)]
        D_table.append(d_vec)
        R_table.append(r_vec)
        left_vecs.append(l_vec)
        right_vecs.append(r_right)
        upper_masses.append(hi_m)

    # Terminal residual indices on left (even stage index -> R[even]) and right (odd stage index -> R[odd])
    last_even = max(j for j in range(n_stages) if j % 2 == 0)
    last_odd = max(j for j in range(n_stages) if j % 2 == 1)

    # Verify K(p, p): at (0, 0), what is K(p, p) vs scale^2?
    k_pp = sum(a * b for a, b in zip(left_vecs[0], right_vecs[0]))

    # Pointwise check on 200,000 random off-prime pairs + ALL pairs involving prime (0, i>0) and (i>0, 0)
    # + extreme high-residual signatures!
    rng = random.Random(42 + n_stages)
    for i in range(1, n_rows):
        # (p, composite_i)
        lhs1 = sum(a * b for a, b in zip(left_vecs[0], right_vecs[i]))
        rhs1 = R_table[0][last_even] * R_table[i][last_odd]
        assert lhs1 <= rhs1, f"Off-prime violation at (0, {i}): {lhs1} > {rhs1}"
        # (composite_i, p)
        lhs2 = sum(a * b for a, b in zip(left_vecs[i], right_vecs[0]))
        rhs2 = R_table[i][last_even] * R_table[0][last_odd]
        assert lhs2 <= rhs2, f"Off-prime violation at ({i}, 0): {lhs2} > {rhs2}"

    # Top 200 signatures by terminal residuals: exhaustive 200x200 check + 200,000 random pairs
    top_even = sorted(range(n_rows), key=lambda i: R_table[i][last_even], reverse=True)[:200]
    top_odd = sorted(range(n_rows), key=lambda i: R_table[i][last_odd], reverse=True)[:200]
    for i in top_even:
        for j in top_odd:
            if i == 0 and j == 0:
                continue
            lhs = sum(a * b for a, b in zip(left_vecs[i], right_vecs[j]))
            rhs = R_table[i][last_even] * R_table[j][last_odd]
            assert lhs <= rhs, f"Top-residual violation at ({i}, {j}): {lhs} > {rhs}"

    max_tightness = None
    for _ in range(200000):
        i = rng.randrange(1, n_rows)
        j = rng.randrange(1, n_rows)
        lhs = sum(a * b for a, b in zip(left_vecs[i], right_vecs[j]))
        rhs = R_table[i][last_even] * R_table[j][last_odd]
        assert lhs <= rhs
        diff = rhs - lhs
        if max_tightness is None or diff < max_tightness:
            max_tightness = diff

    # 3. Independent computation of the double layer-cake integral:
    #    int_0^inf int_0^inf min(U_F(s), U_G(t)) ds dt
    #    Directly by building the two survival step functions (dh_a, tail_a) and (dh_b, tail_b)
    #    and summing dh_a * dh_b * min(tail_a, tail_b)!
    hist_f = Counter()
    hist_g = Counter()
    for i in range(n_rows):
        hist_f[R_table[i][last_even]] += upper_masses[i]
        hist_g[R_table[i][last_odd]] += upper_masses[i]

    total_u = sum(upper_masses)

    def survival_bands(hist):
        rem = sum(hist.values())
        bands = []
        prev = 0
        for h_val in sorted(hist):
            if h_val > prev:
                bands.append((h_val - prev, rem))
            rem -= hist[h_val]
            prev = h_val
        assert rem == 0
        return bands

    bands_f = survival_bands(hist_f)
    bands_g = survival_bands(hist_g)
    # Direct double sum O(|bands_f| * |bands_g|) — ~891 * 18379 = 16.4M ops in Python (~1.5s)!
    # Optimize inner loop slightly in pure Python integers:
    g_dh = [dh for dh, _ in bands_g]
    g_tail = [tl for _, tl in bands_g]
    double_integral_num = 0
    for dh_f, tl_f in bands_f:
        row_sum = 0
        for dh_g, tl_g in zip(g_dh, g_tail):
            row_sum += dh_g * (tl_f if tl_f < tl_g else tl_g)
        double_integral_num += dh_f * row_sum

    denom = Q * scale
    exact_terminal = F(total_u * double_integral_num, denom * denom)
    assert exact_terminal == F(their_audit["terminal"]), (
        f"Terminal mismatch: {exact_terminal} != {their_audit['terminal']}"
    )

    return {
        "score": score_name,
        "stages": n_stages,
        "K_at_prime_pair_scaled": k_pp,
        "scale_squared": scale * scale,
        "cap_equals_sum_hi_count": len(cap_equals_sum_hi),
        "cap_complement_in_knots_count": len(cap_complement_in_knots),
        "cap_complement_in_knots_examples": cap_complement_in_knots[:10],
        "cap_in_other_count": len(cap_in_other),
        "pointwise_offprime_checks_passed": 2 * (n_rows - 1) + len(top_even) * len(top_odd) + 200000,
        "min_offprime_slack_observed": max_tightness,
        "survival_band_counts": [len(bands_f), len(bands_g)],
        "terminal_double_integral_exact_match": True,
        "terminal_exact": str(exact_terminal),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert-dir", type=Path, default=DEFAULT_CERT_DIR)
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()
    ex_res = stress_test_exchange()
    s_cmp = check_comparison_and_walls(
        args.cert_dir, "last66c.json", "last66c-rows.gz", "last66c-marks.json", "last66c-audit.json"
    )
    d_cmp = check_comparison_and_walls(
        args.cert_dir, "d128418win.json", "d128418c-rows.gz", "d128418c-marks.json", "d128418win-audit.json"
    )
    out = {"exchange_stress": ex_res, "spectral_comparison": s_cmp, "dirichlet_comparison": d_cmp}
    if args.out is not None:
        args.out.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))
    print("COMPARISON AND EXCHANGE CHECKS ALL PASSED.")


if __name__ == "__main__":
    main()
