#!/usr/bin/env python3
"""Independent end-to-end exact arithmetic recomputation of both level-3 lower nets.

Pure Python standard library.
Recomputes from scratch:
  1. Ordered rough-simplex hyperplane partitioning (all singleton knots, complement knots,
     and proper-subset walls in `other`), checking exact theoretical degree volumes
     (1 - k*t)^(k-1) / (k! (k-1)!) and chamber vertex/interior invariants.
  2. Cap-clipping of every chamber meeting an active/candidate clipped tag (using an
     independent admissions table), verifying sum of clipped simplex volumes equals
     parent chamber volume on every subdivided chamber.
  3. Independent exact rational simplex mass enclosure at precision Q_REF = 10^26 (10,000x
     finer than the archived 10^22) with unrounded rational coordinate-spread bounds and
     verified symmetric simplex cubature moments + rigorous Taylor remainder.
  4. Full fine-signature aggregation (verifying every single signature's enclosure intersects
     the archived [l, u] interval across all 68,929 spectral and 38,079 Dirichlet rows),
     plus independent computation of both outward-interval and correlated lower nets,
     exact terminal level-set charge, and 10^-12 halo allowance.

Uses at most 4 worker processes by default with single-threaded BLAS/OpenMP settings.
"""
import argparse
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
import gzip
from itertools import combinations
import json
from math import factorial, gcd, lcm, prod
import multiprocessing as mp
import os
from pathlib import Path
import time

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"

if not __debug__:
    raise RuntimeError("Exact certificate checks require Python assertions.")

DEFAULT_CERT_DIR = Path(__file__).resolve().parents[2] / "certificates"

Q_REF = 10**26
Q_ARCHIVE = 10**22
THETA = F(7, 32)


def int_ceil(n, d):
    return -(-n // d)


def norm_homog(coords, den):
    g = gcd(den, *coords)
    return (*[c // g for c in coords], den // g)


def initial_ordered_simplex(k, H, L):
    """Ordered simplex L <= x_0 <= x_1 <= ... <= x_{k-1}, sum(x_i) = H."""
    verts = []
    for r in range(k):
        rem = k - r
        verts.append(norm_homog([L * rem] * r + [H - r * L] * rem, rem))
    # Facet j (0 <= j < k): j=0 is x_0 = L; j>0 is x_{j-1} = x_j. Vertex r misses facet r.
    inc = [((1 << k) - 1) ^ (1 << r) for r in range(k)]
    return verts, inc


def cut_polytope(poly, subset_idx, rhs_H, bit_idx):
    """Intersect polytope on sum(x)=H with sum_{i in subset_idx} x_i <= rhs_H (and >= rhs_H)."""
    verts, inc = poly
    vals = [sum(v[i] for i in subset_idx) - rhs_H * v[-1] for v in verts]
    mn, mx = min(vals), max(vals)
    if mn >= 0:
        return None, poly
    if mx <= 0:
        return poly, None
    new_bit = 1 << bit_idx
    neg_i, pos_i, zero_i = [], [], []
    for idx, val in enumerate(vals):
        if val < 0:
            neg_i.append(idx)
        elif val > 0:
            pos_i.append(idx)
        else:
            zero_i.append(idx)
    ridge = [(verts[idx], inc[idx] | new_bit) for idx in zero_i]
    need_facets = len(verts[0]) - 3  # (k - 1) - 1 = k - 2 common facets for an edge
    for a in pos_i:
        ia = inc[a]
        va = vals[a]
        pa = verts[a]
        for b in neg_i:
            common = ia & inc[b]
            if common.bit_count() < need_facets:
                continue
            if any((inc[j] & common) == common for j in range(len(inc)) if j != a and j != b):
                continue
            wb = -vals[b]
            raw = [wb * s + va * t for s, t in zip(pa, verts[b])]
            ridge.append((norm_homog(raw[:-1], raw[-1]), common | new_bit))

    def build_child(keep):
        pts = [verts[i] for i in keep] + [p for p, _ in ridge]
        codes = [inc[i] for i in keep] + [c for _, c in ridge]
        return pts, codes

    return build_child(neg_i), build_child(pos_i)


def barycenter_homog(verts):
    return tuple(map(sum, zip(*verts)))


def iter_bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask -= b


def pull_triangulate(poly):
    verts, inc = poly
    k = len(verts[0]) - 1  # ambient simplex dimension is k - 1 (need k vertices)
    if len(verts) == k:
        yield tuple(verts)
        return
    facet_map = {}
    for v_i, mask in enumerate(inc):
        m = mask
        while m:
            b = m & -m
            facet_map[b] = facet_map.get(b, 0) | (1 << v_i)
            m -= b
    facet_vsets = tuple(set(facet_map.values()))

    def rec(face_mask, dim):
        if face_mask.bit_count() == dim + 1:
            yield tuple(verts[i] for i in iter_bits(face_mask))
            return
        apex_bit = face_mask & -face_mask
        apex_v = verts[apex_bit.bit_length() - 1]
        candidates = {
            fv & face_mask
            for fv in facet_vsets
            if not (fv & apex_bit) and (fv & face_mask).bit_count() >= dim
        }
        for sub in candidates:
            if any(sub != other and (sub & other) == sub for other in candidates):
                continue
            for simp in rec(sub, dim - 1):
                yield (apex_v, *simp)

    yield from rec((1 << len(verts)) - 1, k - 1)


def bareiss_det(mat):
    a = [list(r) for r in mat]
    n = len(a)
    sign = 1
    prev_piv = 1
    for j in range(n - 1):
        if a[j][j] == 0:
            swap = next((i for i in range(j + 1, n) if a[i][j] != 0), None)
            if swap is None:
                return 0
            a[j], a[swap] = a[swap], a[j]
            sign = -sign
        piv = a[j][j]
        for i in range(j + 1, n):
            u = a[i][j]
            for col in range(j + 1, n):
                a[i][col] = (piv * a[i][col] - u * a[j][col]) // prev_piv
        prev_piv = piv
    return sign * a[-1][-1]


def simplex_volume(simp, H):
    k = len(simp)
    det_abs = abs(bareiss_det([(*v[: k - 1], v[-1]) for v in simp]))
    return F(det_abs, (H ** (k - 1)) * factorial(k - 1) * prod(v[-1] for v in simp))


@lru_cache(None)
def weak_compositions(k, total):
    if k == 1:
        return ((total,),)
    return tuple((first, *rest) for first in range(total + 1) for rest in weak_compositions(k - 1, total - first))


@lru_cache(None)
def gm_cubature(k, s):
    """Grundmann-Moller (1978) degree-(2s+1) invariant cubature on (k-1)-simplex, verified on all moments."""
    layers = []
    for j in range(s + 1):
        nodes = tuple(tuple(2 * b + 1 for b in comp) for comp in weak_compositions(k, s - j))
        denom = k + 2 * (s - j)
        weight = F(
            ((-1) ** j) * factorial(k - 1) * (denom ** (2 * s + 1)),
            (4 ** s) * factorial(j) * factorial(k + 2 * s - j),
        )
        layers.append((denom, nodes, weight))
    # Verify exactness on every monomial orbit up to degree 2s + 1
    for deg in range(2 * s + 2):
        for exp_orbit in {tuple(sorted(c, reverse=True)) for c in weak_compositions(k, deg)}:
            nz = [(idx, e) for idx, e in enumerate(exp_orbit) if e]
            lhs = sum(
                wt * F(sum(prod(nd[idx] ** e for idx, e in nz) for nd in nodes), denom ** deg)
                for denom, nodes, wt in layers
            )
            rhs = F(factorial(k - 1) * prod(factorial(e) for e in exp_orbit), factorial(k - 1 + deg))
            assert lhs == rhs
    l1_norm = sum(len(nodes) * abs(wt) for _, nodes, wt in layers)
    return layers, l1_norm


def simplex_mass_enclosure_ref(simp, H, tol=200000):
    """Independent exact rational enclosure of int_simp prod(x_i^-1) dx in units of Q_REF = 10^26."""
    k = len(simp)
    vol = simplex_volume(simp, H)
    assert vol > 0
    common_d = lcm(*(v[-1] for v in simp))
    unit = H * common_d
    scaled_verts = [tuple(c * (common_d // v[-1]) for c in v[:-1]) for v in simp]
    cols = list(zip(*scaled_verts))
    lo_c = [min(c) for c in cols]
    hi_c = [max(c) for c in cols]
    two_mid = [a + b for a, b in zip(lo_c, hi_c)]
    # Exact unrounded rational spreads rho_i = (hi_i - lo_i) / (hi_i + lo_i)
    rhos = [F(b - a, m) for a, b, m in zip(lo_c, hi_c, two_mid)]
    max_rho = max(rhos)
    # Complete homogeneous symmetric polynomials h_r(rhos) for r = 0..12
    h_poly = [F(1)] + [F(0)] * 12
    for rho in rhos:
        for r in range(1, 13):
            h_poly[r] += rho * h_poly[r - 1]

    chosen_s = None
    for s in range(1, 6):
        r = 2 * s + 2
        # Ratio bound h_{r+1}/h_r <= ((r + k)/(r + 1)) * max_rho
        common_ratio = F(r + k, r + 1) * max_rho
        if common_ratio >= 1:
            continue
        tail_bound = h_poly[r] / (1 - common_ratio)
        layers, l1_norm = gm_cubature(k, s)
        rel_err = (1 + l1_norm) * tail_bound
        if rel_err * tol < 1 or s == 5:
            chosen_s = (layers, l1_norm, rel_err)
            break
    if chosen_s is None:
        raise ArithmeticError("Simplex too wide for degree-11 Taylor remainder")

    layers, l1_norm, rel_err = chosen_s
    cub_sum = F(0)
    for denom, nodes, wt in layers:
        num = ((unit * denom) ** k) * Q_REF
        node_floor_sum = sum(
            num // prod(sum(b * c for b, c in zip(nd, col)) for col in cols)
            for nd in nodes
        )
        cub_sum += wt * node_floor_sum

    # Total error in Q_REF units before multiplying by vol:
    # rel_err * (prod (2*unit / two_mid_i)) * Q_REF + l1_norm (for floor truncation <= 1 per node)
    err_q = rel_err * F((2 * unit) ** k, prod(two_mid)) * Q_REF + l1_norm
    lo_val = (cub_sum - err_q) * vol
    hi_val = (cub_sum + err_q) * vol
    return max(0, lo_val.numerator // lo_val.denominator), int_ceil(hi_val.numerator, hi_val.denominator)


def all_subset_sums(xs):
    out = [0]
    for x in xs:
        out.extend([s + x for s in out])
    return out


@lru_cache(None)
def bit_indices(n, mask):
    return tuple(i for i in range(n) if (mask >> i) & 1)


def make_whole_admit_table(track, H, L, h, bands):
    """Precompute whole-cell admissions helper matching theorem rules (from scratch)."""
    @lru_cache(None)
    def admit_cell(c):
        lo = tuple(bands[i] for i in c)
        hi = tuple(bands[i + 1] for i in c)
        x = sum(hi)
        if x <= h or 5 * x > 4 * H:
            return ""
        n = len(c)
        if track == "s":
            # LM-3
            for m in range(1, (1 << n) - 1):
                v = sum(hi[i] for i in range(n) if (m >> i) & 1)
                u = x - v
                if (
                    2 * u + v < H
                    and 32 * (2 * u + 5 * v) + 7 * (H - L) < 64 * H
                    and 78 * u + 146 * v < 64 * H
                    and 4 * u + 5 * v < 3 * H
                ):
                    return "L"
            # FM-1
            for m in range(1, (1 << n) - 1):
                v = sum(hi[i] for i in range(n) if (m >> i) & 1)
                if m != 1 and v > sum(lo[i] for i in range(n) if not ((m >> i) & 1)):
                    continue
                if (
                    2 * x - v < H + L
                    and 3 * x - v < 2 * H
                    and 24 * x + 12 * v < 15 * H + L
                    and 22 * x + 13 * v < 14 * H + 2 * L
                ):
                    return "M"
            # FM-2 (included for completeness of whole-cell check)
            if n >= 3 and 256 * x < 160 * H - 7 * (H - L):
                from itertools import product
                for gs in product(range(3), repeat=n):
                    q1, q2, q3 = (sum(hi[i] for i in range(n) if gs[i] == j) for j in range(3))
                    for m in range(1, 1 << n):
                        b_hi = sum(hi[i] for i in range(n) if (m >> i) & 1)
                        gap = sum(
                            (int(gs[i] == 0) - ((m >> i) & 1)) * (hi[i] if gs[i] == 0 else lo[i])
                            for i in range(n)
                        )
                        if gap < 0 and 2 * b_hi + q2 + 2 * q3 < H:
                            v_sum = b_hi + q1 + 5 * q2 + 2 * q3
                            if 7 * (H - L) + 32 * v_sum < 64 * H and 14 * (b_hi + q3 - q2) + 32 * v_sum < 64 * H:
                                return "B"
        # KW-1 and KW-1c
        if 7 * x < 4 * H:
            for m in range(1, (1 << n) - 1):
                s1 = sum(hi[i] for i in range(n) if (m >> i) & 1)
                if 6 * x - s1 < 3 * H + L and 4 * x - s1 < 2 * H and 5 * x + s1 < 3 * H + L:
                    return "K"
                if m.bit_count() == 1:
                    if (
                        4 * x - s1 < 2 * H + L
                        and 6 * x - 2 * s1 < 3 * H + L
                        and 2 * x - s1 < H
                        and 7 * x + s1 < 4 * H + L
                    ):
                        return "K"
            # KW-1d
            for i in range(n):
                for j in range(i + 1, n):
                    z = 2 * x - H
                    r = hi[i] + hi[j]
                    s = x - r
                    if lo[i] > z and lo[j] > hi[i] + z:
                        if max(2 * z - L - r, 3 * z - L - 2 * r, 4 * z - L - s, 2 * z - 2 * r, 3 * z - 3 * r, 4 * z - x) < 0:
                            return "K"
        return ""

    return admit_cell


def make_clip_legal_table(track, H, L, h, bands, clip_widths, admit_cell):
    """Precompute clipped tag (key, cap) for cells failing whole-cell admission."""
    step = H // 2000
    max_w = max(clip_widths)

    @lru_cache(None)
    def clip_cell(c):
        lo = tuple(bands[i] for i in c)
        hi = tuple(bands[i + 1] for i in c)
        if sum(hi) <= h or sum(lo) >= h + max_w * step or admit_cell(c):
            return None
        n = len(c)
        for w_idx in sorted(clip_widths, reverse=True):
            cap = min(sum(hi), h + w_idx * step)
            if cap <= h or cap <= sum(lo):
                continue

            def mx(w):
                rem = cap - sum(lo)
                val = sum(a * b for a, b in zip(w, lo))
                for r in sorted(range(n), key=lambda i: w[i], reverse=True):
                    if w[r] <= 0 or rem <= 0:
                        break
                    e = min(rem, hi[r] - lo[r])
                    val += e * w[r]
                    rem -= e
                return val

            chosen = ""
            if track == "s":
                for m in range(1, (1 << n) - 1):
                    v = tuple((m >> i) & 1 for i in range(n))
                    if (
                        mx(tuple(2 - z for z in v)) < H
                        and 32 * mx(tuple(2 + 3 * z for z in v)) + 7 * (H - L) < 64 * H
                        and mx(tuple(78 + 68 * z for z in v)) < 64 * H
                        and mx(tuple(4 + z for z in v)) < 3 * H
                    ):
                        chosen = "L"
                        break
                    if (m == 1 or mx(tuple(2 * z - 1 for z in v)) <= 0) and (
                        mx(tuple(2 - z for z in v)) < H + L
                        and mx(tuple(3 - z for z in v)) < 2 * H
                        and mx(tuple(24 + 12 * z for z in v)) < 15 * H + L
                        and mx(tuple(22 + 13 * z for z in v)) < 14 * H + 2 * L
                    ):
                        chosen = "M"
                        break
                if not chosen and n >= 3:
                    from itertools import product
                    for gs in product(range(3), repeat=n):
                        for m in range(1, 1 << n):
                            v = tuple((m >> i) & 1 for i in range(n))
                            f0 = tuple(int(j == 0) - z for j, z in zip(gs, v))
                            f1 = tuple(2 * z + (0, 1, 2)[j] for j, z in zip(gs, v))
                            f2 = tuple(32 * (z + (1, 5, 2)[j]) for j, z in zip(gs, v))
                            f3 = tuple(32 * (z + (1, 5, 2)[j]) + 14 * (z + (0, -1, 1)[j]) for j, z in zip(gs, v))
                            if mx(f0) < 0 and mx(f1) < H and mx(f2) < 64 * H - 7 * (H - L) and mx(f3) < 64 * H:
                                chosen = "B"
                                break
                        if chosen:
                            break
            if not chosen and mx((7,) * n) < 4 * H:
                for m in range(1, (1 << n) - 1):
                    v = tuple((m >> i) & 1 for i in range(n))
                    if (
                        mx(tuple(6 - z for z in v)) < 3 * H + L
                        and mx(tuple(4 - z for z in v)) < 2 * H
                        and mx(tuple(5 + z for z in v)) < 3 * H + L
                    ):
                        chosen = "K"
                        break
                    if sum(v) == 1:
                        if (
                            mx(tuple(4 - z for z in v)) < 2 * H + L
                            and mx(tuple(6 - 2 * z for z in v)) < 3 * H + L
                            and mx(tuple(2 - z for z in v)) < H
                            and mx(tuple(7 + z for z in v)) < 4 * H + L
                        ):
                            chosen = "K"
                            break
            if chosen:
                return ("C" + chosen + "." + ".".join(map(str, c)), cap)
        return None

    return clip_cell


def eval_base_signature(pt, g, bands, admit_cell):
    *xs, den = pt
    k = len(xs)
    full = (1 << k) - 1
    cells = tuple(bisect_right(bands, z // den) - 1 for z in xs)
    assert all(bands[c] * den < z < bands[c + 1] * den for c, z in zip(cells, xs))
    sums = all_subset_sums(xs)
    h = g["h"]
    y = g["y"]
    agg = g["aggregate"]
    side_knots = g["side_knots"]
    allow_pairs = g.get("pairs", False)
    rect_pairs = g.get("rectangle_pairs", False)
    cnt = Counter({"1": 1})
    for m in range(1, full):
        idxs = bit_indices(k, m)
        c = tuple(cells[i] for i in idxs)
        nm = ".".join(map(str, c))
        s = sums[m]
        if s < h * den:
            prefix = "I" if len(c) == 1 else "I" + str(bisect_right(agg, s // den))
            cnt[prefix + "." + nm] += 1
        elif len(c) >= 2:
            fam = admit_cell(c)
            if fam:
                cnt[fam + "." + nm] += 1
        if len(c) <= 2 and k - len(c) >= 2:
            if len(c) == 2 and not allow_pairs:
                if not rect_pairs or sum(bands[i + 1] for i in c) > y:
                    continue
            if s < y * den:
                cnt["F." + nm] += (1 << (k - len(c))) - 2
                rest = full ^ m
                sub = (rest - 1) & rest
                while sub:
                    oth = rest ^ sub
                    if sub < oth:
                        z_lo, z_hi = (sums[sub], sums[oth]) if sums[sub] <= sums[oth] else (sums[oth], sums[sub])
                        bi = bisect_right(side_knots, z_lo // den)
                        bj = bisect_right(side_knots, z_hi // den)
                        cnt[f"J{bi}.{nm}"] += 1
                        cnt[f"V{bi}x{bj}.{nm}"] += 1
                    sub = (sub - 1) & rest
    return tuple(sorted(cnt.items()))


def generate_degree_chambers(k, H, L, knots, other):
    cuts = []
    for i in range(k):
        for z in sorted(set(knots)):
            if L < z < H - (k - 1) * L:
                cuts.append(((i,), z))
    for sz in range(2, k - 1):
        for S in combinations(range(k), sz):
            for z in other:
                if sz * L < z < H - (k - sz) * L:
                    U = tuple(i for i in range(k) if i not in S)
                    cuts.append((S, z) if (len(S), S) < (len(U), U) else (U, H - z))
    cuts = list(dict.fromkeys(cuts))

    def dfs(poly, idx):
        while idx < len(cuts):
            S, z = cuts[idx]
            left_p, right_p = cut_polytope(poly, S, z, k + idx)
            idx += 1
            if left_p is not None and right_p is not None:
                yield from dfs(left_p, idx)
                poly = right_p
            else:
                poly = left_p if left_p is not None else right_p
        yield poly

    yield from dfs(initial_ordered_simplex(k, H, L), 0)


# Globals for worker processes
_W_CTX = None


def _init_worker(ctx):
    global _W_CTX
    _W_CTX = ctx
    g = ctx["grid"]
    bands = ctx["bands"]
    admit_cell = make_whole_admit_table(g["track"], g["H"], g["L"], g["h"], bands)
    clip_cell = make_clip_legal_table(g["track"], g["H"], g["L"], g["h"], bands, ctx["clip"], admit_cell)
    _W_CTX["admit_cell"] = admit_cell
    _W_CTX["clip_cell"] = clip_cell


def _process_chamber_batch(args):
    k, polys = args
    g = _W_CTX["grid"]
    H = g["H"]
    L = g["L"]
    h = g["h"]
    bands = _W_CTX["bands"]
    admit_cell = _W_CTX["admit_cell"]
    clip_cell = _W_CTX["clip_cell"]
    sets = _W_CTX["sets_by_k"][k]

    base_masses = defaultdict(lambda: [0, 0])
    clip_splits = defaultdict(lambda: defaultdict(lambda: [0, 0]))
    vol_sum = F(0)
    n_simplices = 0
    n_clipped_pieces = 0

    for poly in polys:
        mid = barycenter_homog(poly[0])
        # Verify chamber invariants on every vertex
        sums_mid = all_subset_sums(mid[:-1])
        den_mid = mid[-1]
        cells = tuple(bisect_right(bands, x // den_mid) - 1 for x in mid[:-1])
        for v in poly[0]:
            dv = v[-1]
            assert sum(v[:-1]) == H * dv
            assert all(v[i] <= v[i + 1] for i in range(k - 1))
            assert all(bands[cells[i]] * dv <= v[i] <= bands[cells[i] + 1] * dv for i in range(k))

        sig = eval_base_signature(mid, g, bands, admit_cell)

        # Base chamber simplex volumes and Q_REF mass bounds
        poly_vol = F(0)
        bm = base_masses[sig]
        for simp in pull_triangulate(poly):
            sv = simplex_volume(simp, H)
            assert sv > 0
            poly_vol += sv
            n_simplices += 1
            lo_q, hi_q = simplex_mass_enclosure_ref(simp, H)
            bm[0] += lo_q
            bm[1] += hi_q
        vol_sum += poly_vol

        # Check if any 2- or 3-subset triggers a clipped tag
        if not sets:
            continue
        tests = []
        for ix in sets:
            if sum(mid[i] for i in ix) > h * den_mid:
                c = tuple(cells[i] for i in ix)
                res = clip_cell(c)
                if res is not None and any(sum(v[i] for i in ix) < res[1] * v[-1] for v in poly[0]):
                    tests.append((ix, res[0], res[1]))
        if not tests:
            continue

        cuts = sorted({(ix, z) for ix, _, z in tests})
        start_bit = 1 + max(code.bit_length() for code in poly[1])

        def cut_seq(p, j):
            while j < len(cuts):
                S, z = cuts[j]
                lp, rp = cut_polytope(p, S, z, start_bit + j)
                j += 1
                if lp is not None and rp is not None:
                    yield from cut_seq(lp, j)
                    p = rp
                else:
                    p = lp if lp is not None else rp
            yield p

        sub_vol_sum = F(0)
        for piece in cut_seq(poly, 0):
            pmid = barycenter_homog(piece[0])
            added = Counter(key for ix, key, z in tests if sum(pmid[i] for i in ix) < z * pmid[-1])
            if not added:
                for simp in pull_triangulate(piece):
                    sub_vol_sum += simplex_volume(simp, H)
                continue
            # Verify vertex consistency against every cut
            for ix, _, z in tests:
                below = sum(pmid[i] for i in ix) < z * pmid[-1]
                for v in piece[0]:
                    if below:
                        assert sum(v[i] for i in ix) <= z * v[-1]
                    else:
                        assert sum(v[i] for i in ix) >= z * v[-1]
            plo = phi = 0
            for simp in pull_triangulate(piece):
                sv = simplex_volume(simp, H)
                assert sv > 0
                sub_vol_sum += sv
                zq, vq = simplex_mass_enclosure_ref(simp, H)
                plo += zq
                phi += vq
            slot = clip_splits[sig][tuple(sorted(added.items()))]
            slot[0] += plo
            slot[1] += phi
            n_clipped_pieces += 1

        assert sub_vol_sum == poly_vol, f"Clipped volume mismatch: {sub_vol_sum} != {poly_vol}"

    # Convert nested defaultdicts to plain dicts for pickling
    plain_base = dict(base_masses)
    plain_clips = {s: dict(d) for s, d in clip_splits.items()}
    return len(polys), n_simplices, n_clipped_pieces, vol_sum, plain_base, plain_clips


def price_from_rows(weights, scale, rows, unit_Q):
    """Independent exact rational pricing (both outward-interval and correlated lower bounds)."""
    n_stages = len(weights)
    d_lo = [0] * n_stages
    d_hi = [0] * n_stages
    r_lo = [0] * n_stages
    r_hi = [0] * n_stages
    hist_even = Counter()
    hist_odd = Counter()
    records = []

    last_even = max(j for j in range(n_stages) if j % 2 == 0)
    last_odd = max(j for j in range(n_stages) if j % 2 == 1)

    for idx, (sig, l_m, u_m) in enumerate(rows):
        assert 0 <= l_m <= u_m
        p_val = scale if idx == 0 else 0
        if idx == 0:
            assert sig == (("1", 1),) and l_m == u_m == unit_Q
        d_vals = [sum(st.get(k, 0) * mult for k, mult in sig) for st in weights]
        r_vals = []
        for j, dj in enumerate(d_vals):
            if j == 0:
                rj = max(0, dj - p_val)
            elif j == 1:
                rj = max(0, p_val - dj)
            else:
                rj = max(0, r_vals[j - 2] - dj)
            r_vals.append(rj)
            d_lo[j] += min(l_m * dj, u_m * dj)
            d_hi[j] += max(l_m * dj, u_m * dj)
            r_lo[j] += l_m * rj
            r_hi[j] += u_m * rj

        hist_even[r_vals[last_even]] += u_m
        hist_odd[r_vals[last_odd]] += u_m

        a_vec = [d_vals[0]] + [-(r_vals[j - 1] if j % 2 == 1 else d_vals[j]) for j in range(1, n_stages)]
        b_vec = [p_val] + [(d_vals[j] if j % 2 == 1 else r_vals[j - 1]) for j in range(1, n_stages)]
        records.append((l_m + u_m, u_m - l_m, a_vec, b_vec))

    denom = unit_Q * scale
    # 1. Separate outward-rounded stage-mean products
    outward_num = d_lo[0] * denom - sum(
        max(rv * dv for rv in (r_lo[j - 1], r_hi[j - 1]) for dv in (d_lo[j], d_hi[j]))
        for j in range(1, n_stages)
    )
    outward_mean = F(outward_num, denom * denom)

    # 2. Correlated signed-mean enclosure (triangle inequality on linear + quadratic remainders)
    a_mid = [sum(c * a[j] for c, e, a, b in records) for j in range(n_stages)]
    b_mid = [sum(c * b[j] for c, e, a, b in records) for j in range(n_stages)]
    lin_err = sum(
        e * (abs(sum(x * y for x, y in zip(a, b_mid))) + abs(sum(x * y for x, y in zip(b, a_mid))))
        for c, e, a, b in records
    )
    quad_err = sum(
        sum(e * abs(a[j]) for c, e, a, b in records) * sum(e * abs(b[j]) for c, e, a, b in records)
        for j in range(n_stages)
    )
    corr_mean = F(sum(x * y for x, y in zip(a_mid, b_mid)) - lin_err - quad_err, 4 * denom * denom)

    # 3. Exact terminal level-set charge via comonotone coupling
    tot_u = sum(hist_even.values())
    assert tot_u == sum(hist_odd.values())
    aa = sorted(hist_even.items())
    bb = sorted(hist_odd.items())
    i = j = 0
    qa, qb = aa[0][1], bb[0][1]
    coup = 0
    while i < len(aa) and j < len(bb):
        w = qa if qa < qb else qb
        coup += w * aa[i][0] * bb[j][0]
        qa -= w
        qb -= w
        if qa == 0:
            i += 1
            if i < len(aa):
                qa = aa[i][1]
        if qb == 0:
            j += 1
            if j < len(bb):
                qb = bb[j][1]
    guard = F(tot_u * coup, denom * denom)
    halo = F(1, 10**12)
    return {
        "outward_mean": str(outward_mean),
        "correlated_mean": str(corr_mean),
        "terminal_guard": str(guard),
        "halo_allowance": str(halo),
        "outward_net": str(outward_mean - guard - halo),
        "outward_net_float": float(outward_mean - guard - halo),
        "correlated_net": str(corr_mean - guard - halo),
        "correlated_net_float": float(corr_mean - guard - halo),
    }


def recompute_certificate(cert_dir, score_name, archived_rows_name, expected_audit_name, jobs=4):
    t0 = time.monotonic()
    doc = json.loads((cert_dir / score_name).read_text())
    expected_audit = json.loads((cert_dir / expected_audit_name).read_text())
    with gzip.open(cert_dir / archived_rows_name, "rt") as fh:
        archived_rows = json.load(fh)

    gd = doc["grid"]
    oH = gd["H"]
    # Scale H to lcm(2000, oH) for exact integer cap coordinates
    H = lcm(2000, oH)
    fac = H // oH
    g = {
        k: (
            v * fac
            if k in ("L", "h", "y")
            else [x * fac for x in v]
            if k in ("knots", "aggregate", "side_knots", "other")
            else v
        )
        for k, v in gd.items()
    }
    g["H"] = H
    L = g["L"]
    h = g["h"]
    t_frac = F(L, H)
    bands = tuple(x * fac for x in doc["cell_knots"])
    clip_widths = tuple(sorted(set(doc["clip"])))

    max_k = (H - 1) // L
    sets_by_k = {
        k: [
            ix
            for m in (2, 3)
            if m < k and (k - m) * L < H - h
            for ix in combinations(range(k), m)
        ]
        for k in range(2, max_k + 1)
    }

    ctx = {"grid": g, "bands": bands, "clip": clip_widths, "sets_by_k": sets_by_k}

    base_masses = defaultdict(lambda: [0, 0])
    clip_splits = defaultdict(lambda: defaultdict(lambda: [0, 0]))
    degree_stats = []
    total_chambers = 0
    total_simplices = 0
    total_clipped = 0

    with mp.Pool(processes=jobs, initializer=_init_worker, initargs=(ctx,)) as pool:
        for k in range(2, max_k + 1):
            tk = time.monotonic()
            chambers_k = list(generate_degree_chambers(k, H, L, bands[:-1], g["other"]))
            # Chunk chambers across the 4 workers
            chunk_sz = max(1, (len(chambers_k) + 15) // 16)
            batches = [(k, chambers_k[i : i + chunk_sz]) for i in range(0, len(chambers_k), chunk_sz)]
            n_ch = n_si = n_cl = 0
            vol_k = F(0)
            for b_ch, b_si, b_cl, b_vol, b_base, b_clips in pool.imap_unordered(_process_chamber_batch, batches):
                n_ch += b_ch
                n_si += b_si
                n_cl += b_cl
                vol_k += b_vol
                for sig, (lo_q, hi_q) in b_base.items():
                    dst = base_masses[sig]
                    dst[0] += lo_q
                    dst[1] += hi_q
                for sig, sub_dict in b_clips.items():
                    dst_sub = clip_splits[sig]
                    for add_k, (lo_q, hi_q) in sub_dict.items():
                        s2 = dst_sub[add_k]
                        s2[0] += lo_q
                        s2[1] += hi_q
            theo_vol = ((1 - k * t_frac) ** (k - 1)) / (factorial(k) * factorial(k - 1))
            assert vol_k == theo_vol, f"Degree {k} volume mismatch: {vol_k} != {theo_vol}"
            degree_stats.append(
                {"k": k, "chambers": n_ch, "simplices": n_si, "clipped_pieces": n_cl, "sec": round(time.monotonic() - tk, 2)}
            )
            total_chambers += n_ch
            total_simplices += n_si
            total_clipped += n_cl
            print(f"[{score_name}] k={k}: chambers={n_ch}, simplices={n_si}, clipped={n_cl} ({time.monotonic()-tk:.2f}s)", flush=True)

    # Assemble fine signature rows in Q_REF = 10^26 units:
    fine_rows_ref = [((("1", 1),), Q_REF, Q_REF)]
    for sig, (lo_b, hi_b) in base_masses.items():
        splits = clip_splits.pop(sig, {})
        rem_lo = max(0, lo_b - sum(v[1] for v in splits.values()))
        rem_hi = hi_b - sum(v[0] for v in splits.values())
        assert 0 <= rem_lo <= rem_hi, f"Invalid remainder interval [{rem_lo}, {rem_hi}]"
        if rem_hi > 0:
            fine_rows_ref.append((sig, rem_lo, rem_hi))
        for extra_keys, (slo, shi) in splits.items():
            merged_sig = tuple(sorted((*sig, *extra_keys)))
            fine_rows_ref.append((merged_sig, slo, shi))
    assert not clip_splits, "Unmatched clip_splits!"

    # Cross-check signature set and mathematical overlap of EVERY signature interval against archived Q=10^22 rows!
    archived_map = {tuple(map(tuple, sig)): (lo, hi) for sig, lo, hi in archived_rows}
    ref_map = {}
    for sig, lo, hi in fine_rows_ref:
        assert sig not in ref_map, "Duplicate fine signature!"
        ref_map[sig] = (lo, hi)
    assert set(ref_map.keys()) == set(archived_map.keys()), (
        f"Signature set mismatch! diff={len(set(ref_map) ^ set(archived_map))}"
    )

    ratio = Q_REF // Q_ARCHIVE  # 10^4
    nested_count = 0
    for sig, (lo_ref, hi_ref) in ref_map.items():
        lo_arc, hi_arc = archived_map[sig]
        # Intervals must overlap (both enclose the true positive integral!)
        assert max(lo_ref, lo_arc * ratio) <= min(hi_ref, hi_arc * ratio), (
            f"Disjoint mass enclosures on sig! ref=[{lo_ref},{hi_ref}], arc*10^4=[{lo_arc*ratio},{hi_arc*ratio}]"
        )
        if lo_arc * ratio <= lo_ref and hi_ref <= hi_arc * ratio:
            nested_count += 1

    # Price using OUR OWN independent Q_REF = 10^26 enclosures
    ref_price = price_from_rows(doc["weights"], doc["scale"], fine_rows_ref, Q_REF)
    assert F(ref_price["correlated_net"]) > 0
    assert F(ref_price["outward_net"]) > 0

    # Also verify our pricing engine on archived rows reproduces the archived audit fraction identically
    arc_tuple_rows = [(tuple(map(tuple, s)), l, u) for s, l, u in archived_rows]
    arc_price = price_from_rows(doc["weights"], doc["scale"], arc_tuple_rows, Q_ARCHIVE)
    assert F(arc_price["correlated_net"]) == F(expected_audit["net"])
    assert F(arc_price["terminal_guard"]) == F(expected_audit["terminal"])
    assert F(arc_price["correlated_mean"]) == F(expected_audit["mean"])

    elapsed = round(time.monotonic() - t0, 2)
    res = {
        "score": score_name,
        "target": str(t_frac),
        "total_base_chambers": total_chambers,
        "total_base_simplices": total_simplices,
        "total_clipped_subchambers": total_clipped,
        "total_fine_signatures": len(fine_rows_ref),
        "enclosure_overlaps_verified": len(fine_rows_ref),
        "ref_strictly_inside_archived_count": nested_count,
        "degree_stats": degree_stats,
        "independent_Q1e26_price": ref_price,
        "archived_Q1e22_cross_price": arc_price,
        "elapsed_seconds": elapsed,
    }
    print(f"=== {score_name} DONE in {elapsed}s ===", flush=True)
    print("  Independent Q=10^26 correlated net:", ref_price["correlated_net_float"], flush=True)
    print("  Independent Q=10^26 outward net:   ", ref_price["outward_net_float"], flush=True)
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert-dir", type=Path, default=DEFAULT_CERT_DIR)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()
    d_res = recompute_certificate(args.cert_dir, "d128418win.json", "d128418c-rows.gz", "d128418win-audit.json", jobs=args.jobs)
    s_res = recompute_certificate(args.cert_dir, "last66c.json", "last66c-rows.gz", "last66c-audit.json", jobs=args.jobs)
    assert F(s_res["independent_Q1e26_price"]["correlated_net"]) > F(66, 10**6)
    assert F(d_res["independent_Q1e26_price"]["correlated_net"]) > F(2, 10**6)
    if args.out is not None:
        args.out.write_text(json.dumps({"spectral": s_res, "dirichlet": d_res}, indent=2) + "\n")
    print("FULL END-TO-END INDEPENDENT RECOMPUTATION OF BOTH CERTIFICATES SUCCEEDED.")


if __name__ == "__main__":
    main()
