#!/usr/bin/env python3
"""Independent exact-rational check of the range conditions of all active factored tags.

This checks that every tagged box satisfies the numeric conditions under which its estimate
(KW-1, KW-1c, LM-3, FM-1) is claimed to apply. It does not check that the estimate holds there:
that analytic part is in notes/level3/ and is not proved.

Pure Python standard library.
Maximizes linear forms over clipped boxes via explicit exact vertex enumeration of
P = prod_r [lo_r, hi_r] cap {sum_r z_r <= cap}, cross-checked against greedy exchange.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Exact certificate checks require Python assertions.")

DEFAULT_CERT_DIR = Path(__file__).resolve().parents[2] / "certificates"

THETA = F(7, 32)


def clipped_box_vertices(lo, hi, cap):
    """Exact vertices of prod_r [lo_r, hi_r] intersect {sum_r z_r <= cap}."""
    k = len(lo)
    assert k >= 2
    assert all(lo[r] < hi[r] for r in range(k))
    assert sum(lo) < cap <= sum(hi)
    verts = set()
    # 1. Box corners satisfying sum(z) <= cap
    for mask in range(1 << k):
        pt = tuple(hi[r] if (mask >> r) & 1 else lo[r] for r in range(k))
        if sum(pt) <= cap:
            verts.add(pt)
    # 2. Intersections of 1D box edges with hyperplane sum(z) == cap
    for edge_coord in range(k):
        for mask in range(1 << k):
            if (mask >> edge_coord) & 1:
                continue
            other_sum = sum(
                (hi[r] if (mask >> r) & 1 else lo[r])
                for r in range(k)
                if r != edge_coord
            )
            z_e = cap - other_sum
            if lo[edge_coord] <= z_e <= hi[edge_coord]:
                pt = tuple(
                    z_e if r == edge_coord else (hi[r] if (mask >> r) & 1 else lo[r])
                    for r in range(k)
                )
                assert sum(pt) == cap
                verts.add(pt)
    assert verts, "Empty clipped box!"
    return tuple(sorted(verts))


def poly_max(verts, w):
    """Exact maximum of linear form sum_r w[r]*z[r] over vertex list."""
    return max(sum(c * z for c, z in zip(w, v)) for v in verts)


def exchange_max(lo, hi, cap, w):
    """Greedy exchange maximizer, for comparison against exact vertex maximum."""
    rem = cap - sum(lo)
    val = sum(c * z for c, z in zip(w, lo))
    for r in sorted(range(len(lo)), key=lambda i: w[i], reverse=True):
        if w[r] <= 0 or rem <= 0:
            break
        take = min(rem, hi[r] - lo[r])
        val += take * w[r]
        rem -= take
    return val


def check_lm3(verts, k, t):
    """LM-3 quintilinear dispersion inequalities:
       2u + v < 1
       2u + 5v < 2 - (1 - t)*theta
       (2 + 2*theta)u + (5 - 2*theta)v < 2
       4u + 5v < 3
    where v = sum_{i in B} z_i, u = x - v = sum_{i not in B} z_i, 1 <= |B| <= k-1.
    """
    best = None
    for mask in range(1, (1 << k) - 1):
        b = tuple((mask >> r) & 1 for r in range(k))
        # u_coeff * (1 - b_r) + v_coeff * b_r
        w1 = tuple(2 * (1 - br) + 1 * br for br in b)
        w2 = tuple(2 * (1 - br) + 5 * br for br in b)
        w3 = tuple((2 + 2 * THETA) * (1 - br) + (5 - 2 * THETA) * br for br in b)
        w4 = tuple(4 * (1 - br) + 5 * br for br in b)
        margins = [
            F(1) - poly_max(verts, w1),
            F(2) - (F(1) - t) * THETA - poly_max(verts, w2),
            F(2) - poly_max(verts, w3),
            F(3) - poly_max(verts, w4),
        ]
        if min(margins) > 0:
            if best is None or min(margins) > min(best["margins"]):
                best = {"method": "LM-3", "mask": mask, "margins": margins}
    return best


def check_fm1(verts, k, t):
    """FM-1 spectral dispersion inequalities:
       v <= u   (i.e. 2v - x <= 0)
       2x - v < 1 + t
       3x - v < 2
       24x + 12v < 15 + t   <=> x < (15+t)/24 - v/2
       22x + 13v < 14 + 2t  <=> x < (7+t)/11 - 13v/22
    Note: we check v <= u explicitly via vertex enumeration on the UNSORTED clipped box
    EVEN for mask == 1 (without relying on the m==1 shortcut!).
    """
    best = None
    for mask in range(1, (1 << k) - 1):
        b = tuple((mask >> r) & 1 for r in range(k))
        w_order = tuple(2 * br - 1 for br in b)  # 2v - x = v - u <= 0
        order_max_unsorted = poly_max(verts, w_order)
        if order_max_unsorted > 0:
            continue
        w1 = tuple(2 - br for br in b)
        w2 = tuple(3 - br for br in b)
        w3 = tuple(24 + 12 * br for br in b)
        w4 = tuple(22 + 13 * br for br in b)
        margins = [
            F(1) + t - poly_max(verts, w1),
            F(2) - poly_max(verts, w2),
            F(15) + t - poly_max(verts, w3),
            F(14) + 2 * t - poly_max(verts, w4),
        ]
        if min(margins) > 0:
            if best is None or min(margins) > min(best["margins"]):
                best = {
                    "method": "FM-1",
                    "mask": mask,
                    "margins": margins,
                    "v_minus_u_max_unsorted": order_max_unsorted,
                }
    return best


def check_kw(verts, k, t):
    """Elementary Kloosterman-Weil (KW-1 and KW-1c) inequalities.
    Write eta = x - 1/2, j = 2*eta = 2x - 1, a_2 = t.
    KW-1 (1 <= |B| <= k-1, s1 = sum_{i in B} z_i, s2 = x - s1):
      eta < 1/14          <=> 7x < 4             (4j - x < 0)
      s1 > 6*eta - t      <=> 6x - s1 < 3 + t    (3j - t - s1 < 0)
      s2 > 6*eta - t      <=> 5x + s1 < 3 + t    (3j - t - s2 < 0)
      s1 > 4*eta          <=> 4x - s1 < 2        (4j - 2*s1 < 0)
    KW-1c (single prime |B| == 1, s1 = z_r, s2 = x - s1):
      eta < 1/14          <=> 7x < 4             (4j - x < 0)
      s1 > 4*eta - t      <=> 4x - s1 < 2 + t    (2j - t - s1 < 0)
      s1 > 3*eta - t/2    <=> 6x - 2*s1 < 3 + t  (3j - t - 2*s1 < 0)
      s2 > 8*eta - t      <=> 7x + s1 < 4 + t    (4j - t - s2 < 0)
      s1 > 2*eta          <=> 2x - s1 < 1        (covers p > 2H, 2j - 2*s1 < 0, 3j - 3*s1 < 0)
    """
    best = None
    w_gate = (7,) * k
    gate_margin = F(4) - poly_max(verts, w_gate)
    if gate_margin <= 0:
        return None
    for mask in range(1, (1 << k) - 1):
        b = tuple((mask >> r) & 1 for r in range(k))
        # KW-1
        w_kw1 = [
            tuple(6 - br for br in b),
            tuple(5 + br for br in b),
            tuple(4 - br for br in b),
        ]
        m_kw1 = [
            gate_margin,
            F(3) + t - poly_max(verts, w_kw1[0]),
            F(3) + t - poly_max(verts, w_kw1[1]),
            F(2) - poly_max(verts, w_kw1[2]),
        ]
        if min(m_kw1) > 0:
            if best is None or min(m_kw1) > min(best["margins"]):
                best = {"method": "KW-1", "mask": mask, "margins": m_kw1}
        # KW-1c (single prime ONLY: sum(b) == 1)
        if sum(b) == 1:
            w_kw1c = [
                tuple(4 - br for br in b),
                tuple(6 - 2 * br for br in b),
                tuple(7 + br for br in b),
                tuple(2 - br for br in b),
            ]
            m_kw1c = [
                gate_margin,
                F(2) + t - poly_max(verts, w_kw1c[0]),
                F(3) + t - poly_max(verts, w_kw1c[1]),
                F(4) + t - poly_max(verts, w_kw1c[2]),
                F(1) - poly_max(verts, w_kw1c[3]),
            ]
            if min(m_kw1c) > 0:
                if best is None or min(m_kw1c) > min(best["margins"]):
                    best = {"method": "KW-1c", "mask": mask, "margins": m_kw1c}
    return best


def audit_certificate(cert_dir, score_name, marks_name, audit_name, expected_track):
    score = json.loads((cert_dir / score_name).read_text())
    marks = json.loads((cert_dir / marks_name).read_text())
    their_audit = json.loads((cert_dir / audit_name).read_text())

    g = score["grid"]
    H = g["H"]
    L = g["L"]
    t = F(L, H)
    h = F(g["h"], H)
    y = F(g["y"], H)
    assert g["track"] == expected_track
    assert h == (F(1) + t) / 2
    if expected_track == "d":
        # Strict Dirichlet-only purity checks
        assert y == F(1, 8) + t / 4, f"Unexpected y={y} on Dirichlet track"
        assert not g.get("pairs", False), "pairs enabled on Dirichlet track!"
        assert not g.get("rectangle_pairs", False), "rectangle_pairs enabled on Dirichlet track!"
    else:
        assert F(3, 25) < t < F(7, 50), "t outside spectral strip range (3/25, 7/50)"
        assert y == min(F(13, 50), F(1, 4) + 3 * t / 38)

    knots = [F(z, H) for z in score["cell_knots"]]
    assert knots == sorted(knots) and len(set(knots)) == len(knots)
    assert knots[0] == t and knots[-1] == F(1)

    # Collect all keys with nonzero weight in at least one stage
    active_keys = sorted({k for stage in score["weights"] for k, val in stage.items() if val != 0})
    prefix_counts = Counter(k.split(".")[0] for k in active_keys)

    # Verify native keys on Dirichlet-only track use ZERO spectral inputs
    allowed_native = {"1", "I", "F"}
    factored_keys = []
    for k in active_keys:
        parts = k.split(".")
        tag = parts[0]
        idxs = tuple(map(int, parts[1:]))
        assert idxs == tuple(sorted(idxs)), f"Unsorted indices in {k}"
        assert all(0 <= i < len(knots) - 1 for i in idxs), f"Out of range index in {k}"
        if tag == "1":
            assert len(idxs) == 0
        elif tag == "I":
            assert len(idxs) == 1
            # Single-prime Type I mark: check upper or cut at h
        elif tag.startswith("I") and tag[1:].isdigit():
            assert len(idxs) >= 2
            b_idx = int(tag[1:])
            assert 0 <= b_idx <= len(g["aggregate"])
        elif tag == "F":
            assert len(idxs) in (1, 2)
            if expected_track == "d":
                assert len(idxs) == 1, f"Two-prime F column {k} on Dirichlet track!"
            if len(idxs) == 2 and not g.get("pairs", False):
                assert g.get("rectangle_pairs", False)
                assert sum(knots[i + 1] for i in idxs) <= y, f"2-prime F {k} exceeds y!"
        elif tag.startswith("J") and tag[1:].isdigit():
            assert len(idxs) in (1, 2)
            if expected_track == "d":
                assert len(idxs) == 1, f"Two-prime J column {k} on Dirichlet track!"
        elif tag.startswith("V") and "x" in tag[1:]:
            assert len(idxs) in (1, 2)
            if expected_track == "d":
                assert len(idxs) == 1, f"Two-prime V column {k} on Dirichlet track!"
        elif tag in ("L", "M", "B", "K", "CL", "CM", "CB", "CK"):
            if expected_track == "d":
                assert tag in ("K", "CK"), f"Spectral tag {k} found on Dirichlet track!"
            factored_keys.append(k)
        else:
            raise AssertionError(f"Unknown active key family: {k}")

    method_counts = Counter()
    min_slack = None
    min_slack_info = None
    exchange_checks = 0

    for k in factored_keys:
        parts = k.split(".")
        tag = parts[0]
        idxs = tuple(map(int, parts[1:]))
        dim = len(idxs)
        assert dim >= 2
        lo = tuple(knots[i] for i in idxs)
        hi = tuple(knots[i + 1] for i in idxs)
        if tag.startswith("C"):
            assert k in marks, f"Clipped key {k} missing from marks file"
            m_entry = marks[k]
            assert tuple(m_entry["indices"]) == idxs
            assert m_entry["method"] == tag[1:]
            cap = F(m_entry["cap"])
            # Clipped cap must lie strictly above h and strictly above sum(lo), and <= sum(hi)
            assert cap > h, f"{k}: cap {cap} <= h {h}"
            assert sum(lo) < cap <= sum(hi), f"{k}: invalid cap {cap} vs [{sum(lo)}, {sum(hi)}]"
            # Verify cap is of form min(sum(hi), h + w/2000) for w in score['clip']
            valid_caps = {min(sum(hi), h + F(w, 2000)) for w in score["clip"]}
            assert cap in valid_caps, f"{k}: cap {cap} not in candidate clip set"
        else:
            cap = sum(hi)
            assert cap > h, f"Uncapped factored key {k} has sum(hi) <= h"

        verts = clipped_box_vertices(lo, hi, cap)

        # Cross-check exact vertex max vs greedy exchange on test forms
        for test_w in [(2, -1) + (1,) * (dim - 2), (7,) * dim, tuple(range(-1, dim - 1))]:
            assert poly_max(verts, test_w) == exchange_max(lo, hi, cap, test_w)
            exchange_checks += 1

        fam = tag[-1]
        if fam == "L":
            res = check_lm3(verts, dim, t)
        elif fam == "M":
            res = check_fm1(verts, dim, t)
        elif fam == "K":
            res = check_kw(verts, dim, t)
        else:
            raise AssertionError(f"Unsupported factored family {fam} in {k}")

        assert res is not None, f"ADMISSION FAILURE on {k} (cap={cap})"
        method_counts[res["method"]] += 1
        key_min = min(res["margins"])
        assert key_min > 0
        if min_slack is None or key_min < min_slack:
            min_slack = key_min
            min_slack_info = (k, res["method"], str(key_min), [str(x) for x in res["margins"]])

        # Compare with their audit entry
        ta = their_audit["assignments"][k]
        assert ta["method"] == res["method"], f"Method mismatch on {k}: {ta['method']} vs {res['method']}"
        assert F(ta["cap"]) == cap
        assert [F(x) for x in ta["margins"]] == res["margins"], f"Margins mismatch on {k}"

    summary = {
        "score": score_name,
        "track": expected_track,
        "target": str(t),
        "target_decimal": float(t),
        "h": str(h),
        "y": str(y),
        "stages": len(score["weights"]),
        "stage_nonzero_counts": [sum(1 for v in s.values() if v != 0) for s in score["weights"]],
        "distinct_active_keys": len(active_keys),
        "active_prefix_counts": dict(sorted(prefix_counts.items())),
        "factored_tag_total": len(factored_keys),
        "method_counts": dict(sorted(method_counts.items())),
        "min_slack": str(min_slack),
        "min_slack_float": float(min_slack),
        "min_slack_witness": min_slack_info,
        "vertex_vs_exchange_checks": exchange_checks,
    }
    print(json.dumps(summary, indent=2))
    return summary


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert-dir", type=Path, default=DEFAULT_CERT_DIR)
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()
    s_res = audit_certificate(args.cert_dir, "last66c.json", "last66c-marks.json", "last66c-audit.json", "s")
    d_res = audit_certificate(args.cert_dir, "d128418win.json", "d128418c-marks.json", "d128418win-audit.json", "d")
    assert s_res["method_counts"] == {"FM-1": 5, "KW-1": 2, "LM-3": 504}
    assert d_res["method_counts"] == {"KW-1": 12, "KW-1c": 32}
    if args.out is not None:
        args.out.write_text(json.dumps({"spectral": s_res, "dirichlet": d_res}, indent=2) + "\n")
    print("ALL ADMISSION RANGE CONDITIONS VERIFIED (numeric conditions only; the analytic estimates are not checked here).")


if __name__ == "__main__":
    main()
