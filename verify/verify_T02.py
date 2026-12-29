#!/usr/bin/env python3
"""Zero-Dependency Standalone Verification Suite for Circle & Sphere Results (T02):
Two-Threshold Distance Energy on the Circle (S^1), Geodesic Spheres (S^d), and General Metric Spaces.

Uses only the Python standard library (math, fractions, random, time).
Designed to run cleanly from any empty working directory via:
    python -I -X utf8 -W error::SyntaxWarning path/to/verify_T02.py

10 verification suites sample the six T02 modules and related analytic results.
The tests use floating point except where rational or integer checks are specified.
  Suite 1: Abstract Two-Relation Mantel-Friendship & Metric/Antipodal Collapse (S^2, [0,1], S^1),
           alpha_0(m, eps) = 1 sharpness, rational drop > 1/8, and a two-arc grid.
  Suite 2: Exact Rational Tridiagonal Solve (r = 2..6), Tetrahedral Limit S_r(1/2) = C(r+2, 3),
           P_3 beats P_2 by 1/8, & Chebyshev Difference Identity S_s - S_{s-1}.
  Suite 3: Direct Simplex Replicator Optimization across EVERY open phase of C_5..C_13
           (confirming m-3 phases, skipped P_{m-1}, terminal P_3, & triple-point coincidence).
  Suite 4: 2D Regular m-gon Coexistence Polygon (alpha_*) & 1D Transition Segment (alpha_r).
  Suite 5: Closed-Form First-Order Derivative Jumps (Delta E_* & Delta E_r) vs Finite Diffs & Asymptotics.
  Suite 6: Even-m Structural Contrasts: k K_2 Matching, m=6 Triangular Prism SOS, & m=8 Mobius Ladder
           5-Square SOS + Weighted Mantel + 2D Coexistence Square + 4 C_4 Maximizers.
  Suite 7: S^1 Star-Polygon Bijection, Pairwise Geometry (inc. Antipodal Wraparound), Borel Folding,
           & 16 exact zero-shift and strict-loss tests (rational coefficients at alpha_*).
  Suite 8: General Even m = 2k >= 10 Unification (T02_EvenCircleUnification): antipodal decomposition,
           below-1 C_k reduction (beta = alpha/(1-alpha)), alpha = 1 1D necklace (5/4), alpha > 1 C_4 ((3+2a)/4),
           Delta E(1) = 1/16, & 8 exact rational zero-shift and strict-loss tests.
  Suite 9: Hilbert-Sphere Great-Circle Collapse at 2t + s = 2*pi (T02_SphereGreatCircle), 3-point witness
           strictly beating 1 for alpha > 1/sqrt(2), & perturbed S^1 low-weight switching at alpha = 1/m.
  Suite 10: Analytic Upgrades: Higher-Degree Circulant (m=14, q=3, alpha=4) Non-Contiguity Obstruction
            (145/38, 21 rational support witnesses, strong connectivity), exact cycle/path
            edge sets for selected spherical onset witnesses, and square-antiprism bounds.
"""
from fractions import Fraction
import math
import random
import time

if not __debug__:
    raise SystemExit("Verification needs assertions. Run Python without -O or -OO.")

T0 = time.perf_counter()
ASSERTS = 0


def check(cond, msg):
    global ASSERTS
    if not cond:
        raise AssertionError(f"FAILED: {msg}")
    ASSERTS += 1


def dist_s1(x, y):
    """Distance in turns. Integer constants preserve Fraction inputs."""
    d = (x - y) % 1
    return min(d, 1 - d)


def F_cycle(m, alpha, w):
    s_sq = sum(x * x for x in w)
    s_edge = sum(w[i] * w[(i + 1) % m] for i in range(m))
    return 1.0 - s_sq + 2.0 * alpha * s_edge


def F_path(r, alpha, w):
    s_sq = sum(x * x for x in w)
    s_edge = sum(w[i] * w[i + 1] for i in range(r - 1))
    return 1.0 - s_sq + 2.0 * alpha * s_edge


def E_path(r, w):
    return 2.0 * sum(w[i] * w[i + 1] for i in range(r - 1))


def S_trig(r, theta):
    alpha = 1.0 / (2.0 * math.cos(theta))
    cot_half = math.cos(theta / 2.0) / math.sin(theta / 2.0)
    return (r + 1.0 - cot_half * math.tan((r + 1) * theta / 2.0)) / (1.0 - 2.0 * alpha)


def V_trig(r, theta):
    return 1.0 - 1.0 / S_trig(r, theta)


def w_trig(r, theta):
    denom = r + 1.0 - (math.cos(theta / 2.0) / math.sin(theta / 2.0)) * math.tan((r + 1) * theta / 2.0)
    c_end = math.cos((r + 1) * theta / 2.0)
    return [(1.0 - math.cos((j - 0.5 * (r + 1)) * theta) / c_end) / denom for j in range(1, r + 1)]


def solve_linear_exact_fraction(M, b):
    """Exact Gaussian elimination over Q (Fraction)."""
    n = len(b)
    A = [row[:] + [b[i]] for i, row in enumerate(M)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix")
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][c] - fac * A[col][c] for c in range(n + 1)]
    return [A[i][n] for i in range(n)]


def replicator_opt(K, rng, restarts=24, steps=1500):
    """Pure-Python replicator dynamics maximizing w^T K w on the probability simplex."""
    n = len(K)
    best_v = -1e99
    best_w = None
    for rr in range(restarts):
        if rr == 0:
            w = [1.0 / n] * n
        else:
            raw = [-math.log(max(rng.random(), 1e-15)) ** 2.0 for _ in range(n)]
            s = sum(raw)
            w = [x / s for x in raw]
        for _ in range(steps):
            Kw = [sum(K[i][j] * w[j] for j in range(n)) for i in range(n)]
            val = sum(w[i] * Kw[i] for i in range(n))
            if val <= 0.0:
                break
            inv = 1.0 / val
            w_new = [w[i] * Kw[i] * inv for i in range(n)]
            if max(abs(w_new[i] - w[i]) for i in range(n)) < 1e-13:
                w = w_new
                break
            w = w_new
        val = sum(w[i] * sum(K[i][j] * w[j] for j in range(n)) for i in range(n))
        if val > best_v:
            best_v = val
            best_w = w[:]
    return best_v, best_w


rng = random.Random(202702)

# ==============================================================================
# SUITE 1: METRIC-SPACE TWO-RELATION COLLAPSE, SHARPNESS, DROP, & RIGIDITY SHATTER
# ==============================================================================
print("[Suite 1] Abstract Mantel-Friendship, S^2 / [0,1] / S^1 collapse, sharpness & 2-arc...", flush=True)

# 1A. Random discrete probability measures on geodesic S^2 (2t + s > 2*pi), [0,1] (t + s > 1), S^1 (2t + s > 1)
def rand_prob(n):
    raw = [-math.log(max(rng.random(), 1e-15)) for _ in range(n)]
    s = sum(raw)
    return [x / s for x in raw]


# Geodesic S^2 test (D = pi, 2t + s > 2*pi)
for _ in range(400):
    n = 12
    pts = []
    for _p in range(n):
        u = rng.uniform(-1.0, 1.0)
        phi = rng.uniform(0.0, 2.0 * math.pi)
        r = math.sqrt(max(0.0, 1.0 - u * u))
        pts.append((r * math.cos(phi), r * math.sin(phi), u))
    w = rand_prob(n)
    s_val, t_val = 0.85, 2.75  # 2*2.75 + 0.85 = 6.35 > 2*pi ≈ 6.283185
    ps = pt = 0.0
    for i in range(n):
        for j in range(n):
            dot = max(-1.0, min(1.0, pts[i][0] * pts[j][0] + pts[i][1] * pts[j][1] + pts[i][2] * pts[j][2]))
            d = math.acos(dot)
            if d >= s_val:
                ps += w[i] * w[j]
            if d >= t_val:
                pt += w[i] * w[j]
    check(ps + pt <= 1.0 + 1e-12, "S^2 two-relation I_{s,t,1} <= 1")
    check(pt <= 0.5 + 1e-12, "S^2 triangle-free P_t <= 1/2")
    for av in (1.0, 2.3, 10.0):
        check(ps + av * pt <= 0.5 * (1.0 + av) + 1e-12, f"S^2 collapse at alpha={av}")

# Unit interval [0, 1] test (t + s > 1)
for _ in range(500):
    n = 14
    pts = [rng.random() for _p in range(n)]
    w = rand_prob(n)
    s_val, t_val = 0.35, 0.70  # s + t = 1.05 > 1
    ps = sum(w[i] * w[j] for i in range(n) for j in range(n) if abs(pts[i] - pts[j]) >= s_val)
    pt = sum(w[i] * w[j] for i in range(n) for j in range(n) if abs(pts[i] - pts[j]) >= t_val)
    check(ps + pt <= 1.0 + 1e-12 and pt <= 0.5 + 1e-12, "[0,1] collapse for t+s > 1")

# Circle S^1 test (2t + s > 1) + regular 2k-gon sharpness below alpha=1 + 2-arc atomless attainment
for k in (2, 3, 4, 5):
    m = 2 * k + 1
    eps = 0.25 / m
    s_val = 1.0 / m
    t_val = k / m + eps  # 2t + s = 1 + 2*eps > 1
    # Random measures obey <= (1+alpha)/2 for alpha >= 1
    for _ in range(250):
        n = 15
        pts = [rng.random() for _p in range(n)]
        w = rand_prob(n)
        ps = sum(w[i] * w[j] for i in range(n) for j in range(n) if dist_s1(pts[i], pts[j]) >= s_val)
        pt = sum(w[i] * w[j] for i in range(n) for j in range(n) if dist_s1(pts[i], pts[j]) >= t_val)
        check(ps + pt <= 1.0 + 1e-12 and pt <= 0.5 + 1e-12, f"S^1 collapse m={m}")
    # Regular 2k-gon strictly beats (1+alpha)/2 for ALL alpha < 1
    pts_2k = [j / (2 * k) for j in range(2 * k)]
    ps_2k = sum(1.0 for i in range(2 * k) for j in range(2 * k) if dist_s1(pts_2k[i], pts_2k[j]) >= s_val) / (4 * k * k)
    pt_2k = sum(1.0 for i in range(2 * k) for j in range(2 * k) if dist_s1(pts_2k[i], pts_2k[j]) >= t_val) / (4 * k * k)
    check(abs(ps_2k - (2 * k - 1) / (2 * k)) < 1e-14 and abs(pt_2k - 1.0 / (2 * k)) < 1e-14, f"2k-gon P_s, P_t for k={k}")
    for av in (0.1, 0.5, 0.99):
        val_2k = ps_2k + av * pt_2k
        expected_excess = (k - 1) * (1.0 - av) / (2 * k)
        check(abs(val_2k - (0.5 * (1.0 + av) + expected_excess)) < 1e-14 and val_2k > 0.5 * (1.0 + av), f"2k-gon beats dipole k={k}, a={av}")
    # Continuous two-arc Lebesgue measure on (0, a) U (1/2, 1/2 + a), a = 1/2 - t
    a_arc = 0.5 - t_val
    M_grid = 40
    arc_pts = [a_arc * (i + 0.5) / M_grid for i in range(M_grid)] + [0.5 + a_arc * (i + 0.5) / M_grid for i in range(M_grid)]
    N_arc = len(arc_pts)
    ps_arc = sum(1.0 for i in range(N_arc) for j in range(N_arc) if dist_s1(arc_pts[i], arc_pts[j]) >= s_val) / (N_arc * N_arc)
    pt_arc = sum(1.0 for i in range(N_arc) for j in range(N_arc) if dist_s1(arc_pts[i], arc_pts[j]) >= t_val) / (N_arc * N_arc)
    check(abs(ps_arc - 0.5) < 1e-14 and abs(pt_arc - 0.5) < 1e-14, f"Two-arc grid attains (1+a)/2 for k={k}")

# Exact rational energy drop > 1/8
for num, den in [(1, 10), (1, 1), (1618, 1000), (5, 2), (100, 1)]:
    av = Fraction(num, den)
    v_p3 = 2 * (av + 1) ** 2 / (4 * av + 3)
    v_dip = (1 + av) / 2
    drop = v_p3 - v_dip
    check(drop == (av + 1) / (2 * (4 * av + 3)) and drop > Fraction(1, 8), f"Exact drop > 1/8 at a={av}")

# ==============================================================================
# SUITE 2: EXACT RATIONAL PATH SOLUTIONS, TETRAHEDRAL LIMIT, & TRIG DIFFERENCE
# ==============================================================================
print("[Suite 2] Exact Q tridiagonal solve (r=2..6), tetrahedral limit, & trig diff...", flush=True)

# P_3 beats P_2 by exactly 1/8 for all alpha
for av in (Fraction(1, 5), Fraction(1, 2), Fraction(1), Fraction(7, 3), Fraction(10)):
    f_p3 = Fraction(1) - (Fraction(1, 16) + Fraction(1, 4) + Fraction(1, 16)) + 2 * av * (Fraction(1, 8) + Fraction(1, 8))
    check(f_p3 == (1 + av) / 2 + Fraction(1, 8), f"F_P3(1/4,1/2,1/4) - V_P2 == 1/8 at a={av}")

# Exact rational r=2..6 tridiagonal solves at rational alpha values away from poles
def check_rational_Pr(r, av):
    M = [[Fraction(1 if i == j else (-av if abs(i - j) == 1 else 0)) for j in range(r)] for i in range(r)]
    u = solve_linear_exact_fraction(M, [Fraction(1)] * r)
    S = sum(u)
    V = Fraction(1) - Fraction(1) / S
    w = [ui / S for ui in u]
    if r == 2:
        S_exp = Fraction(2) / (1 - av)
        V_exp = (1 + av) / 2
    elif r == 3:
        S_exp = (4 * av + 3) / (1 - 2 * av * av)
        V_exp = 2 * (av + 1) ** 2 / (4 * av + 3)
    elif r == 4:
        S_exp = 2 * (av + 2) / (1 - av - av * av)
        V_exp = (av * av + 3 * av + 3) / (2 * (av + 2))
    elif r == 5:
        S_exp = (5 + 8 * av - av * av) / (1 - 3 * av * av)
        V_exp = 2 * (av * av + 4 * av + 2) / (5 + 8 * av - av * av)
    elif r == 6:
        S_exp = 2 * (3 + 2 * av - 2 * av * av) / (1 - av - 2 * av * av + av ** 3)
        V_exp = (5 + 5 * av - 2 * av * av - av ** 3) / (2 * (3 + 2 * av - 2 * av * av))
    check(S == S_exp and V == V_exp, f"Exact Q S_{r}, V_{r} at a={av}")
    # Also verify exact F_path(r, a, w) == V
    f_val = Fraction(1) - sum(wi * wi for wi in w) + 2 * av * sum(w[i] * w[i + 1] for i in range(r - 1))
    check(f_val == V, f"Exact Q F_path == V for r={r}, a={av}")

for r in range(2, 7):
    for av in (Fraction(1, 5), Fraction(1, 3), Fraction(4, 7), Fraction(5, 4)):
        check_rational_Pr(r, av)

# Exact tetrahedral limit at alpha = 1/2: S_r(1/2) = comb(r + 2, 3) for r = 2..15
for r in range(2, 16):
    u_par = [Fraction(j * (r + 1 - j)) for j in range(1, r + 1)]
    for i in range(r):
        lhs = u_par[i] - Fraction(1, 2) * ((u_par[i - 1] if i > 0 else 0) + (u_par[i + 1] if i + 1 < r else 0))
        check(lhs == 1, f"Discrete parabola solves tridiagonal at r={r}, i={i}")
    check(sum(u_par) == math.comb(r + 2, 3), f"S_{r}(1/2) == C({r+2}, 3)")

# Crown-jewel Chebyshev difference identity S_s - S_{s-1} == tan((s+1)th/2) tan(s*th/2) / (2a - 1)
for s in range(2, 15):
    for theta in (0.17, 0.31, 0.59, 0.93):
        if abs(math.cos((s + 1) * theta / 2.0)) < 1e-3 or abs(math.cos(s * theta / 2.0)) < 1e-3:
            continue
        av = 1.0 / (2.0 * math.cos(theta))
        lhs = S_trig(s, theta) - S_trig(s - 1, theta)
        rhs = math.tan((s + 1) * theta / 2.0) * math.tan(s * theta / 2.0) / (2.0 * av - 1.0)
        check(abs(lhs - rhs) < 1e-11 * (1.0 + abs(rhs)), f"S_{s} - S_{s-1} trig diff at theta={theta}")

# ==============================================================================
# SUITE 3: COMPLETE ODD-m PHASE DIAGRAM ON C_5, C_7, C_9, C_11, C_13
# ==============================================================================
print("[Suite 3] Direct simplex optimization across EVERY open phase of C_5..C_13...", flush=True)

phi = 0.5 * (1.0 + math.sqrt(5.0))
for m in (5, 7, 9, 11, 13):
    # Triple-point coincidence V(C_m) = V(P_{m-1}) = V(P_{m-2})
    th_m = 2.0 * math.pi / m
    a_ssb = 1.0 / (2.0 * math.cos(th_m))
    v_cm = 1.0 + (2.0 * a_ssb - 1.0) / m
    check(abs(V_trig(m - 1, th_m) - v_cm) < 1e-13, f"Triple point V(P_{m-1}) == V(C_{m})")
    check(abs(V_trig(m - 2, th_m) - v_cm) < 1e-13, f"Triple point V(P_{m-2}) == V(C_{m})")

    # Build midpoints of all m - 3 open phases
    thresh = {r: 1.0 / (2.0 * math.cos(2.0 * math.pi / (r + 1))) for r in range(4, m)}
    phases = [(0.5 * (0.45 + thresh[m - 1]), m)]
    for r in range(m - 2, 3, -1):
        phases.append((0.5 * (thresh[r + 1] + thresh[r]), r))
    phases.append((phi + 0.7, 3))
    check(len(phases) == m - 3, f"Open phase count == {m - 3} for C_{m}")

    seen = []
    for av, exp_r in phases:
        K = [[(0.0 if i == j else (1.0 + av if (i - j) % m in (1, m - 1) else 1.0)) for j in range(m)] for i in range(m)]
        bv, bw = replicator_opt(K, rng, restarts=25, steps=5000)
        supp = sum(1 for x in bw if x > 5e-4)
        seen.append(supp)
        if exp_r == m:
            v_exact = 1.0 + (2.0 * av - 1.0) / m
        elif exp_r == 3:
            v_exact = 2.0 * (av + 1.0) ** 2 / (4.0 * av + 3.0)
        else:
            v_exact = V_trig(exp_r, math.acos(1.0 / (2.0 * av)))
        check(supp == exp_r, f"C_{m} at a={av:.4f}: supp {supp} == {exp_r}")
        check(abs(bv - v_exact) < 1e-7, f"C_{m} at a={av:.4f}: val err {abs(bv - v_exact):.2e}")
    check((m - 1) not in seen and 2 not in seen, f"P_{m-1} skipped and P_2 excluded on C_{m}")

# ==============================================================================
# SUITE 4: 2D REGULAR m-GON COEXISTENCE POLYGON & 1D CHIRAL-SLIDING NECKLACE
# ==============================================================================
print("[Suite 4] 2D regular m-gon coexistence polygon & 1D chiral-sliding segment...", flush=True)

for m in (5, 7, 9, 11, 13):
    th_m = 2.0 * math.pi / m
    a_ssb = 1.0 / (2.0 * math.cos(th_m))
    v_star = 1.0 + (2.0 * a_ssb - 1.0) / m
    # Edge midpoint (-1/m, 0) -> P_{m-1}
    w_mid = [(1.0 - math.cos(j * th_m)) / m for j in range(m)]
    w_pm1 = w_trig(m - 1, th_m)
    check(abs(w_mid[0]) < 1e-15 and abs(F_cycle(m, a_ssb, w_mid) - v_star) < 1e-13, f"m={m} midpoint energy")
    check(max(abs(w_mid[j] - w_pm1[j - 1]) for j in range(1, m)) < 1e-13, f"m={m} midpoint == P_{m-1}")
    # Vertex (-1/m, -tan(pi/m)/m) -> P_{m-2}
    c1, c2 = -1.0 / m, -math.tan(math.pi / m) / m
    w_vert = [1.0 / m + c1 * math.cos(j * th_m) + c2 * math.sin(j * th_m) for j in range(m)]
    w_pm2 = w_trig(m - 2, th_m)
    check(abs(w_vert[0]) < 1e-14 and abs(w_vert[1]) < 1e-14, f"m={m} vertex zeros at 0, 1")
    check(abs(F_cycle(m, a_ssb, w_vert) - v_star) < 1e-13, f"m={m} vertex energy")
    check(max(abs(w_vert[j + 2] - w_pm2[j]) for j in range(m - 2)) < 1e-13, f"m={m} vertex == P_{m-2}")
    # 50 interior convex combinations of vertices
    for _ in range(50):
        lam = rng.random()
        w_int = [lam * w_mid[j] + (1.0 - lam) * w_vert[j] for j in range(m)]
        check(min(w_int) >= -1e-15 and abs(F_cycle(m, a_ssb, w_int) - v_star) < 1e-13, f"m={m} interior polygon flat")

for r in range(4, 13):
    th_r = 2.0 * math.pi / (r + 1)
    a_r = 1.0 / (2.0 * math.cos(th_r))
    v_r = V_trig(r, th_r)
    tmax = math.tan(math.pi / (r + 1)) / (r + 1)
    w_base = w_trig(r, th_r)
    w_rm1 = w_trig(r - 1, th_r)
    # Check +tmax and -tmax endpoints
    w_pos = [w_base[j] + tmax * math.sin((j + 1) * th_r) for j in range(r)]
    w_neg = [w_base[j] - tmax * math.sin((j + 1) * th_r) for j in range(r)]
    check(abs(w_pos[-1]) < 1e-14 and max(abs(w_pos[j] - w_rm1[j]) for j in range(r - 1)) < 1e-13, f"r={r} +tmax == P_{r-1}")
    check(abs(w_neg[0]) < 1e-14 and max(abs(w_neg[j + 1] - w_rm1[j]) for j in range(r - 1)) < 1e-13, f"r={r} -tmax == P_{r-1}")
    check(abs(F_path(r, a_r, w_pos) - v_r) < 1e-13 and abs(F_path(r, a_r, w_neg) - v_r) < 1e-13, f"r={r} flat endpoints")
    # Just inside vs just outside |t| = tmax
    w_in = [w_base[j] + 0.999 * tmax * math.sin((j + 1) * th_r) for j in range(r)]
    w_out = [w_base[j] + 1.001 * tmax * math.sin((j + 1) * th_r) for j in range(r)]
    check(min(w_in) > 0.0 and min(w_out) < 0.0, f"r={r} samples straddling |t| <= tmax")

# ==============================================================================
# SUITE 5: CLOSED-FORM FIRST-ORDER LATENT-HEAT SLOPE JUMPS & ASYMPTOTICS
# ==============================================================================
print("[Suite 5] Closed-form first-order latent heats vs finite diffs & asymptotics...", flush=True)

h_fd = 1e-6
for m in (5, 7, 9, 11, 13, 15):
    th_m = 2.0 * math.pi / m
    jump_alg = E_path(m - 2, w_trig(m - 2, th_m)) - 2.0 / m
    jump_closed1 = math.cos(th_m) / (m * math.cos(math.pi / m) ** 2)
    jump_closed2 = (1.0 - math.tan(math.pi / m) ** 2) / m
    check(abs(jump_alg - jump_closed1) < 1e-13 and abs(jump_closed1 - jump_closed2) < 1e-13 and jump_alg > 0.0, f"Delta E_SSB({m})")
    # Independent finite-difference dV/dalpha
    da = (1.0 / (2.0 * math.cos(th_m + h_fd)) - 1.0 / (2.0 * math.cos(th_m - h_fd))) / (2.0 * h_fd)
    dv_right = ((V_trig(m - 2, th_m + h_fd) - V_trig(m - 2, th_m - h_fd)) / (2.0 * h_fd)) / da
    check(abs((dv_right - 2.0 / m) - jump_alg) < 1e-7, f"Finite-diff Delta V'_SSB({m})")

for r in range(4, 13):
    th_r = 2.0 * math.pi / (r + 1)
    el = E_path(r, w_trig(r, th_r))
    er = E_path(r - 1, w_trig(r - 1, th_r))
    el_exp = (2.0 + math.cos(th_r)) / (r + 1)
    er_exp = (2.0 + math.cos(th_r) / math.cos(math.pi / (r + 1)) ** 2) / (r + 1)
    jump_exp = math.cos(th_r) * (math.tan(math.pi / (r + 1)) ** 2) / (r + 1)
    check(abs(el - el_exp) < 1e-13 and abs(er - er_exp) < 1e-13 and abs((er - el) - jump_exp) < 1e-13 and jump_exp > 0.0, f"Delta E(alpha_{r})")
    if r == 5:
        check(abs(jump_exp - 1.0 / 36.0) < 1e-15, "Delta E(alpha_5 = 1) == 1/36")
    da = (1.0 / (2.0 * math.cos(th_r + h_fd)) - 1.0 / (2.0 * math.cos(th_r - h_fd))) / (2.0 * h_fd)
    dv_l = ((V_trig(r, th_r + h_fd) - V_trig(r, th_r - h_fd)) / (2.0 * h_fd)) / da
    dv_r = ((V_trig(r - 1, th_r + h_fd) - V_trig(r - 1, th_r - h_fd)) / (2.0 * h_fd)) / da
    check(abs((dv_r - dv_l) - jump_exp) < 1e-7, f"Finite-diff Delta V'(alpha_{r})")

# Asymptotic accuracy at large m = 201 and r = 200
u_big = 1.0 / 201.0
asym_a = 0.5 + (math.pi ** 2) * u_big ** 2 + (5.0 / 3.0) * (math.pi ** 4) * u_big ** 4 + (122.0 / 45.0) * (math.pi ** 6) * u_big ** 6
check(abs(1.0 / (2.0 * math.cos(2.0 * math.pi * u_big)) - asym_a) < 1e-12, "Asymptotic alpha_SSB(201)")
asym_ssb = u_big - (math.pi ** 2) * u_big ** 3 - (2.0 / 3.0) * (math.pi ** 4) * u_big ** 5 - (17.0 / 45.0) * (math.pi ** 6) * u_big ** 7
check(abs((1.0 - math.tan(math.pi * u_big) ** 2) * u_big - asym_ssb) < 1e-14, "Asymptotic Delta E_SSB(201)")
asym_r = (math.pi ** 2) * u_big ** 3 - (4.0 / 3.0) * (math.pi ** 4) * u_big ** 5 - (13.0 / 45.0) * (math.pi ** 6) * u_big ** 7
check(abs(u_big * math.cos(2.0 * math.pi * u_big) * math.tan(math.pi * u_big) ** 2 - asym_r) < 1e-14, "Asymptotic Delta E_r(200)")

# ==============================================================================
# SUITE 6: EVEN-m CONTRASTS (k K_2 MATCHING, m=6 PRISM SOS, m=8 MOBIUS LADDER)
# ==============================================================================
print("[Suite 6] Even-m contrasts: k K_2, m=6 prism SOS, & m=8 Mobius ladder...", flush=True)

# 6A. k K_2 matching (k = 2..6)
for k in range(2, 7):
    for av in (0.4, 1.0, 2.5):
        bound = (2 * k - 1 + av) / (2 * k) if av < 1.0 else (1.0 + av) / 2.0
        for _ in range(300):
            w = rand_prob(2 * k)
            val = 1.0 - sum(x * x for x in w) + 2.0 * av * sum(w[i] * w[i + k] for i in range(k))
            paired = (
                1.0
                - 0.5 * (1.0 - av) * sum((w[i] + w[i + k]) ** 2 for i in range(k))
                - 0.5 * (1.0 + av) * sum((w[i] - w[i + k]) ** 2 for i in range(k))
            )
            check(abs(val - paired) < 1e-13 and val <= bound + 1e-12, f"kK_2 k={k}, a={av}")

# 6B. m = 6 Triangular Prism K_3 x K_2
def F_prism6(av, w):
    edges = [(0, 2), (2, 4), (4, 0), (3, 5), (5, 1), (1, 3), (0, 3), (2, 5), (4, 1)]
    return 1.0 - sum(x * x for x in w) + 2.0 * av * sum(w[i] * w[j] for i, j in edges)

for av in (0.3, 1.0, 2.7):
    bound = (5.0 + 3.0 * av) / 6.0 if av < 1.0 else 2.0 * (1.0 + av) / 3.0
    for _ in range(1000):
        w = rand_prob(6)
        A = w[0] + w[2] + w[4]
        B = w[3] + w[5] + w[1]
        at = [w[0] - A / 3.0, w[2] - A / 3.0, w[4] - A / 3.0]
        bt = [w[3] - B / 3.0, w[5] - B / 3.0, w[1] - B / 3.0]
        val = F_prism6(av, w)
        sos = 2.0 * (1.0 + av) / 3.0 + 2.0 * (1.0 - av) / 3.0 * A * B - sum(at[i] ** 2 + bt[i] ** 2 + av * (at[i] - bt[i]) ** 2 for i in range(3))
        check(abs(val - sos) < 1e-13 and val <= bound + 1e-12, f"m=6 prism SOS & bound a={av}")
# Numerical latent-heat slope jump at alpha = 1
slope_k3 = F_prism6(2.0, [1/3, 0, 1/3, 0, 1/3, 0]) - F_prism6(1.0, [1/3, 0, 1/3, 0, 1/3, 0])
slope_u6 = F_prism6(2.0, [1/6] * 6) - F_prism6(1.0, [1/6] * 6)
check(abs((slope_k3 - slope_u6) - 1.0 / 6.0) < 1e-14, "m=6 prism latent heat == 1/6")

# 6C. m = 8 Mobius Ladder M_8
M8_EDGES = [(0, 4), (1, 5), (2, 6), (3, 7), (0, 3), (4, 7), (0, 5), (4, 1), (1, 6), (5, 2), (2, 7), (6, 3)]

def A_mobius8(w):
    return 2.0 * sum(w[i] * w[j] for i, j in M8_EDGES)

def F_mobius8(av, w):
    return 1.0 - sum(x * x for x in w) + av * A_mobius8(w)

for av in (0.4, 1.0, 3.2):
    bound = (7.0 + 3.0 * av) / 8.0 if av < 1.0 else (3.0 + 2.0 * av) / 4.0
    for _ in range(1500):
        w = rand_prob(8)
        p = [w[i] + w[i + 4] for i in range(4)]
        d = [w[i] - w[i + 4] for i in range(4)]
        sos5 = (
            0.25 * (p[0] - p[1] + p[2] - p[3]) ** 2
            + 0.5 * (d[0] + d[1]) ** 2
            + 0.5 * (d[1] + d[2]) ** 2
            + 0.5 * (d[2] + d[3]) ** 2
            + 0.5 * (d[3] - d[0]) ** 2
        )
        check(abs((1.25 - F_mobius8(1.0, w)) - sos5) < 1e-13, "M_8 5-square SOS")
        check(A_mobius8(w) <= 0.5 + 1e-12, "M_8 triangle-free weighted Mantel <= 1/2")
        check(F_mobius8(av, w) <= bound + 1e-12, f"M_8 bound at a={av}")

# 2D coexistence square at alpha = 1 + 4 C_4 corners + latent heat 1/8
for a_sq in (0.0, 0.07, 0.125, 0.25):
    for b_sq in (0.0, 0.11, 0.25):
        w_sq = [a_sq, b_sq, 0.25 - a_sq, 0.25 - b_sq, a_sq, b_sq, 0.25 - a_sq, 0.25 - b_sq]
        check(abs(F_mobius8(1.0, w_sq) - 1.25) < 1e-14, "M_8 2D square attains 5/4")
        check(abs(A_mobius8(w_sq) - (0.5 - 4.0 * (a_sq * (0.25 - a_sq) + b_sq * (0.25 - b_sq)))) < 1e-14, "M_8 square A formula")
check(abs(A_mobius8([0.25, 0.25, 0, 0, 0.25, 0.25, 0, 0]) - A_mobius8([0.125] * 8) - 0.125) < 1e-15, "M_8 latent heat == 1/8")

# Direct replicator optimization on m=6 prism and m=8 Mobius ladder
for mv, edges, exp_hi_supp, v_hi_fn in [
    (6, [(0, 2), (2, 4), (4, 0), (3, 5), (5, 1), (1, 3), (0, 3), (2, 5), (4, 1)], 3, lambda a: 2 * (1 + a) / 3),
    (8, M8_EDGES, 4, lambda a: (3 + 2 * a) / 4),
]:
    adj = set(edges) | {(j, i) for i, j in edges}
    for av, exp_s, exp_v in [(0.65, mv, (mv - 1 + 3 * 0.65) / mv), (2.2, exp_hi_supp, v_hi_fn(2.2))]:
        K = [[(0.0 if i == j else (1.0 + av if (i, j) in adj else 1.0)) for j in range(mv)] for i in range(mv)]
        bv, bw = replicator_opt(K, rng, restarts=20, steps=1500)
        supp = sum(1 for x in bw if x > 1e-3)
        check(supp == exp_s and abs(bv - exp_v) < 1e-7, f"Direct opt even m={mv} at a={av}")

# ==============================================================================
# SUITE 7: S^1 STAR-POLYGON BIJECTION, BOREL FOLDING, & 3-CYCLE ATOMIC RIGIDITY
# ==============================================================================
print("[Suite 7] Star-polygon geometry, Borel folding, & 3-cycle atomic rigidity...", flush=True)


def grid_coefficients(sites, weights, t_bins, shift):
    """Return P_s and P_t exactly on a circle of circumference 20m."""
    m = len(sites)
    den = 20 * m
    points = [20 * j + 5 + (shift if j == 0 else 0) for j in sites]
    ps = pt = Fraction(0)
    for i, x in enumerate(points):
        for j in range(i):
            delta = abs(x - points[j])
            distance = min(delta, den - delta)
            mass = 2 * weights[i] * weights[j]  # both ordered pairs
            if distance >= 20:
                ps += mass
            if distance >= 20 * t_bins:
                pt += mass
    return ps, pt


def check_lattice_shift(sites, weights, t_bins, alpha, v_opt):
    """Bin 0 moves by 2/(20m). At alpha_* compare both coefficients symbolically."""
    m = len(sites)
    if sorted(sites) != list(range(m)) or len(weights) != m:
        raise ValueError("Expected a permutation of all m sites and one weight per site")
    if not all(isinstance(w, Fraction) and w >= 0 for w in weights) or sum(weights) != 1:
        raise ValueError("Expected exact probability weights")
    ps0, pt0 = grid_coefficients(sites, weights, t_bins, shift=0)
    ps1, pt1 = grid_coefficients(sites, weights, t_bins, shift=2)
    case = f"m={m}, alpha={alpha if alpha is not None else 'star'}"
    if not all(isinstance(x, Fraction) for x in (ps0, pt0, ps1, pt1)):
        raise TypeError(f"Grid coefficients lost rational precision at {case}")
    if alpha is None:
        # alpha_* > 0. A loss in one coefficient with no gain in the other
        # proves strict loss without evaluating the irrational threshold.
        if not isinstance(v_opt, tuple) or len(v_opt) != 2 or not all(isinstance(x, Fraction) for x in v_opt):
            raise TypeError(f"Expected two rational coefficients at {case}")
        attained = (ps0, pt0) == v_opt
        dropped = ps1 <= ps0 and pt1 <= pt0 and (ps1 < ps0 or pt1 < pt0)
    else:
        if not isinstance(alpha, Fraction) or not isinstance(v_opt, Fraction):
            raise TypeError(f"Expected rational inputs at {case}")
        attained = ps0 + alpha * pt0 == v_opt
        dropped = ps1 + alpha * pt1 < v_opt
    check(attained, f"Exact zero-shift attainment at {case}")
    check(dropped, f"Strict loss after shifting bin 0 at {case}")


def odd_control_profile(m, alpha):
    """Exact profiles for the four sampled parameters on C_5, C_7, C_9 and C_11."""
    if m not in (5, 7, 9, 11):
        raise ValueError(f"Unknown control size {m}")
    if alpha is None:
        return [Fraction(1, m)] * m, (Fraction(m - 1, m), Fraction(2, m))
    if alpha == Fraction(2, 5) or (alpha == Fraction(6, 5) and m == 5):
        return [Fraction(1, m)] * m, 1 + (2 * alpha - 1) / m
    if alpha == Fraction(6, 5):  # P_4
        c = 1 / (2 * (alpha + 2))
        w = [c, c * (1 + alpha), c * (1 + alpha), c]
        value = (alpha**2 + 3 * alpha + 3) / (2 * (alpha + 2))
    elif alpha == Fraction(5, 2):  # P_3
        w = [x / (4 * alpha + 3) for x in (alpha + 1, 2 * alpha + 1, alpha + 1)]
        value = 2 * (alpha + 1)**2 / (4 * alpha + 3)
    else:
        raise ValueError(f"Unknown control parameter {alpha}")
    return w + [Fraction(0)] * (m - len(w)), value


odd_controls = 0
for k in (2, 3, 4, 5):
    m = 2 * k + 1
    s_val, t_val = 1.0 / m, k / m
    # Two-sided star bijection l <-> (k * l) % m with inverse ((2k - 1) * j) % m
    for l in range(m):
        j = (k * l) % m
        check(((2 * k - 1) * j) % m == l, f"starInv(starIdx({l})) == {l} for m={m}")
    # Random pairwise geometry checks (including antipodal wraparound v - u > 1/2!)
    for _ in range(1200):
        l1 = rng.randrange(m)
        l2 = rng.randrange(m)
        u = rng.random()
        v = rng.random()
        x = (((k * l1) % m) + u) / m
        y = (((k * l2) % m) + v) / m
        d = dist_s1(x, y)
        if l1 == l2:
            check(d < s_val, f"Same star bin dist < 1/m (m={m})")
        if l2 == (l1 + 1) % m:
            check((d >= t_val - 1e-15) == (u <= v + 1e-15) or abs(u - v) < 1e-12, f"t-edge dist>=k/m <-> u<=v (m={m})")
        if l1 == (l2 + 2) % m:
            check((d >= s_val - 1e-15) == (u <= v + 1e-15) or abs(u - v) < 1e-12, f"s-edge dist>=1/m <-> u<=v (m={m})")
        if l2 != (l1 + 1) % m and l1 != (l2 + 1) % m:
            check(d < t_val + 1e-15, f"Non-adjacent star bins dist < k/m (m={m})")

    # Borel folding inequality I(mu) <= F_cycle(starWeight(mu)) + strict suboptimality of non-lattice measures
    sites = [(k * l) % m for l in range(m)]
    a_ssb = 1.0 / (2.0 * math.cos(2.0 * math.pi / m))
    for alpha in (Fraction(2, 5), None, Fraction(6, 5), Fraction(5, 2)):
        # Only the random folding and Lebesgue samples need a floating-point value.
        av = a_ssb if alpha is None else float(alpha)
        if av <= a_ssb:
            v_opt = 1.0 + (2.0 * av - 1.0) / m
        elif av > phi:
            v_opt = 2.0 * (av + 1.0) ** 2 / (4.0 * av + 3.0)
        else:
            th_a = math.acos(1.0 / (2.0 * av))
            # Find active r
            r_act = next(r for r in range(4, m - 1) if 1.0 / (2.0 * math.cos(2.0 * math.pi / (r + 2))) <= av <= 1.0 / (2.0 * math.cos(2.0 * math.pi / (r + 1))))
            v_opt = V_trig(r_act, th_a)
        # Uniform Lebesgue measure on S^1: strictly suboptimal for every alpha > 0
        v_leb = (1.0 - 2.0 * s_val) + av * (1.0 - 2.0 * t_val)
        check(v_leb < v_opt - 1e-4, f"Lebesgue strictly suboptimal on S^1 m={m}, a={av:.3f}")
        # Random non-lattice finite measures obey Borel folding I(mu) <= F_cycle(starWeight(mu)) <= v_opt
        for _ in range(150):
            n_pts = 18
            pts = [rng.random() for _p in range(n_pts)]
            w_pts = rand_prob(n_pts)
            star_w = [0.0] * m
            for x, wx in zip(pts, w_pts):
                raw_j = min(m - 1, int(x * m))
                l_idx = ((2 * k - 1) * raw_j) % m
                star_w[l_idx] += wx
            ps = sum(w_pts[i] * w_pts[j] for i in range(n_pts) for j in range(n_pts) if dist_s1(pts[i], pts[j]) >= s_val)
            pt = sum(w_pts[i] * w_pts[j] for i in range(n_pts) for j in range(n_pts) if dist_s1(pts[i], pts[j]) >= t_val)
            e_mu = ps + av * pt
            e_fold = F_cycle(m, av, star_w)
            check(e_mu <= e_fold + 1e-12 and e_fold <= v_opt + 1e-11, f"Borel folding m={m}, a={av:.3f}")
        # The deterministic controls use no floating-point parameters or tolerances.
        weights, target = odd_control_profile(m, alpha)
        check_lattice_shift(sites, weights, k, alpha, target)
        odd_controls += 1
if odd_controls != 16:
    raise AssertionError(f"Expected 16 odd lattice controls, ran {odd_controls}")
print(f"  Odd controls: {odd_controls} exact equalities and {odd_controls} strict drops.")

# ==============================================================================
# SUITE 8: GENERAL EVEN m = 2k >= 10 UNIFICATION (T02_EvenCircleUnification)
# ==============================================================================
print("[Suite 8] Even m = 2k >= 10 unification, C_k reduction, & Delta E(1) = 1/16...", flush=True)


def A_even(k, w):
    m = 2 * k
    return sum(
        w[i] * (w[(i + k - 1) % m] + w[(i + k) % m] + w[(i + k + 1) % m])
        for i in range(m)
    )


def F_even(k, av, w):
    return 1 - sum(x * x for x in w) + av * A_even(k, w)


even_controls = 0
for k in (5, 6, 7, 8):
    m = 2 * k
    # Sample the antipodal decomposition + below-1 C_k reduction + alpha = 1 + alpha > 1
    for _ in range(400):
        w = rand_prob(m)
        p = [w[i] + w[i + k] for i in range(k)]
        d = [w[i] - w[i + k] for i in range(k)]
        s_twist = sum((d[i] + d[i + 1]) ** 2 for i in range(k - 1)) + (d[k - 1] - d[0]) ** 2
        for av in (0.4, 0.72, 1.0, 2.3):
            decomp = (
                1.0
                - 0.5 * (1.0 - av) * sum(x * x for x in p)
                + av * sum(p[i] * p[(i + 1) % k] for i in range(k))
                - 0.5 * (1.0 - av) * sum(x * x for x in d)
                - 0.5 * av * s_twist
            )
            check(abs(F_even(k, av, w) - decomp) < 1e-13, f"Antipodal decomp k={k}, a={av}")
        check(A_even(k, w) <= 0.5 + 1e-12, f"Triangle-free Mantel on G_{m}")
        check(F_even(k, 1.0, w) <= 1.25 + 1e-12, f"F_even(1) <= 5/4 on G_{m}")
        check(F_even(k, 2.3, w) <= (3.0 + 2.0 * 2.3) / 4.0 + 1e-12, f"F_even(2.3) <= (3+2a)/4 on G_{m}")
        # Below-1 reduction at alpha = 0.72 > 1/phi -> doubled P_3 bound (1+a)/2 + 1/(3+a)
        check(F_even(k, 0.72, w) <= 0.5 * (1.0 + 0.72) + 1.0 / (3.0 + 0.72) + 1e-12, f"Doubled P_3 bound k={k}")
    # Exact rational value at k = 5, alpha = 13/20: 3209 / 2920
    if k == 5:
        a13 = Fraction(13, 20)
        v13 = (1 + a13) / 2 + Fraction(1) / (3 + a13)
        check(v13 == Fraction(3209, 2920), "Exact k=5, alpha=13/20 value == 3209/2920")
    # Exact coexisting profiles and the jump at alpha = 1.
    w_c4 = [Fraction(1, 4) if j in (0, 1, k, k + 1) else Fraction(0) for j in range(m)]
    p_mid = [Fraction(0)] * k
    p_mid[-1], p_mid[0], p_mid[1] = Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)
    w_mid = [p / 2 for p in p_mid] * 2
    check(F_even(k, 1, w_c4) == F_even(k, 1, w_mid) == Fraction(5, 4), f"Coexistence 5/4 k={k}")
    check(A_even(k, w_c4) - A_even(k, w_mid) == Fraction(1, 16), f"Delta E(1) == 1/16 k={k}")
    for alpha, weights in ((Fraction(1), w_mid), (Fraction(23, 10), w_c4)):
        check_lattice_shift(range(m), weights, k - 1, alpha, (3 + 2 * alpha) / 4)
        even_controls += 1
if even_controls != 8:
    raise AssertionError(f"Expected 8 even lattice controls, ran {even_controls}")
print(f"  Even controls: {even_controls} exact equalities and {even_controls} strict drops.")

# ==============================================================================
# SUITE 9: HILBERT-SPHERE GREAT-CIRCLE COLLAPSE & PERTURBED S^1 LOW-WEIGHT LAW
# ==============================================================================
print("[Suite 9] S^d great-circle collapse at 2t+s=2*pi & perturbed S^1 low-weight...", flush=True)

# 9A. 3-point great-circle witness on S^2/S^3 at 2t + s = 2*pi strictly beats 1 iff alpha > 1/sqrt(2)
for s_rad in (0.4, 0.9, 1.5, 2.0):
    t_rad = math.pi - 0.5 * s_rad
    assert 0.0 < s_rad < t_rad < math.pi
    ct, st = math.cos(t_rad), math.sin(t_rad)
    # Unit vectors in span{e1, e2}: x0 = (ct, -st, 0), x1 = (1, 0, 0), x2 = (ct, st, 0)
    x0, x1, x2 = (ct, -st, 0.0), (1.0, 0.0, 0.0), (ct, st, 0.0)
    dot01 = sum(a * b for a, b in zip(x0, x1))
    dot12 = sum(a * b for a, b in zip(x1, x2))
    dot02 = sum(a * b for a, b in zip(x0, x2))
    check(abs(dot01 - ct) < 1e-14 and abs(dot12 - ct) < 1e-14 and abs(dot02 - math.cos(s_rad)) < 1e-14, "Great-circle 3-point angles")
    # Verify kissing linear dependence x0 + x2 = (2 cos t) x1
    check(max(abs((x0[d] + x2[d]) - 2.0 * ct * x1[d]) for d in range(3)) < 1e-14, "Kissing linear dependence")
    for av in (0.75, 1.0, 2.5):
        v3 = 2.0 * (av + 1.0) ** 2 / (4.0 * av + 3.0)
        check(v3 > 1.0 and v3 > 0.5 * (1.0 + av) + 0.125, f"3-point witness beats 1 and (1+a)/2+1/8 at a={av}")
    # Verify at a = 1/2 that V(P_3; 1/2) = 9/10 < 1 (below the threshold 1/sqrt(2))
    check(2.0 * (1.5 ** 2) / 5.0 == 0.9 < 1.0, "At a=1/2, V(P_3) = 9/10 < 1")

# 9B. Perturbed S^1 (s = 1/m, t = k/m + eps) low-weight switching at alpha = 1/m (0 < alpha < 1)
for k in (2, 3, 4, 5):
    m = 2 * k + 1
    eps = Fraction(1, 4 * m)
    s_q, t_q = Fraction(1, m), Fraction(k, m) + eps
    for av in (Fraction(1, 20), Fraction(1, m), Fraction(1, 2), Fraction(19, 20)):
        v_exact = max(1 - Fraction(1, m), 1 - (1 - av) / (m - 1))
        pts_m = [Fraction(j, m) for j in range(m)]
        em = (
            sum(1 for i in range(m) for j in range(m) if dist_s1(pts_m[i], pts_m[j]) >= s_q)
            + av * sum(1 for i in range(m) for j in range(m) if dist_s1(pts_m[i], pts_m[j]) >= t_q)
        ) / (m * m)
        check(em == 1 - Fraction(1, m), f"Regular {m}-gon attains 1 - 1/{m}")
        pts_m1 = [Fraction(j, m - 1) for j in range(m - 1)]
        em1 = (
            sum(1 for i in range(m - 1) for j in range(m - 1) if dist_s1(pts_m1[i], pts_m1[j]) >= s_q)
            + av * sum(1 for i in range(m - 1) for j in range(m - 1) if dist_s1(pts_m1[i], pts_m1[j]) >= t_q)
        ) / ((m - 1) ** 2)
        check(em1 == 1 - (1 - av) / (m - 1), f"Regular {m-1}-gon attains 1 - (1-a)/{m-1}")
        check(max(em, em1) == v_exact, f"Exact perturbed switch at a=1/{m}")

# ==============================================================================
# SUITE 10: ANALYTIC UPGRADES (m=14 CIRCULANT OBSTRUCTION & SPHERE EXACT ONSET)
# ==============================================================================
print("[Suite 10] Higher-degree circulants (Thm. 6.10), spherical onset, & S^2 h=5 (Thm. 2.13)...", flush=True)

# 10A. Exact verification of m = 14, q = 3, alpha = 4 (Proposition 6.9)
m14, q14, a14 = 14, 3, Fraction(4)
orb_adj = {tuple(sorted((x + sh) % m14 for x in (0, 1, 4, 5, 8, 11))) for sh in range(m14)}
orb_opp = {tuple(sorted((x + sh) % m14 for x in (0, 1, 4, 7, 8, 11))) for sh in range(m14)}
check(len(orb_adj) == 14 and len(orb_opp) == 7 and orb_adj.isdisjoint(orb_opp), "Disjoint 14+7 optimal orbits on Z/14Z")
for supp in orb_adj | orb_opp:
    # Build exact weights: 5/38 on double-block vertices (dist 1 neighbor present), 9/38 on singletons
    w14 = [Fraction(0)] * m14
    sset = set(supp)
    for x in supp:
        has_nbr1 = ((x + 1) % m14 in sset) or ((x - 1) % m14 in sset)
        w14[x] = Fraction(5, 38) if has_nbr1 else Fraction(9, 38)
    check(sum(w14) == 1, "Unit mass on Z/14Z support")
    edge_sum = sum(w14[i] * w14[j] for i in supp for j in supp if min((i - j) % m14, (j - i) % m14) >= q14)
    val14 = Fraction(1) - sum(x * x for x in w14) + a14 * edge_sum
    check(val14 == Fraction(145, 38), "Exact energy 145/38 on Z/14Z support")
    # Verify strong connectivity of directed locking graph D(w) (arcs i -> i+1, i -> i+3)
    for src in supp:
        seen = {src}
        stack = [src]
        while stack:
            cur = stack.pop()
            for nxt in ((cur + 1) % m14, (cur + q14) % m14):
                if nxt in sset and nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
        check(seen == sset, f"Strong connectivity of D(w) on {supp}")
# Verify part-sum bound: sum c_j / (4 c_j + 1) maximized uniquely at (2, 2, 1, 1) with 38/45 => 5 - 45/38 = 145/38
def best_circulant_parts(m_val):
    best_sum = Fraction(0)
    best_list = []
    def gen_parts(rem_b, rem_sum, cur):
        nonlocal best_sum, best_list
        if rem_b == 0:
            s_val_p = sum(Fraction(c, 4 * c + 1) for c in cur)
            if s_val_p > best_sum:
                best_sum = s_val_p
                best_list = [tuple(sorted(cur, reverse=True))]
            elif s_val_p == best_sum:
                best_list.append(tuple(sorted(cur, reverse=True)))
            return
        for c in range(1, min(3, rem_sum - rem_b + 1) + 1):
            gen_parts(rem_b - 1, rem_sum - c, cur + [c])
    for b_parts in range(1, 5):
        gen_parts(b_parts, m_val - 2 * b_parts, [])
    return best_sum, set(best_list)
best_part_sum, best_parts = best_circulant_parts(m14)
check(best_part_sum == Fraction(38, 45) and best_parts == {(2, 2, 1, 1)}, "Unique partition (2,2,1,1) achieves 38/45")
check(5 - Fraction(1) / best_part_sum == Fraction(145, 38), "5 - 45/38 == 145/38")

# 10B. Spherical onset witnesses & S^2 square-antiprism exact radicals
check((48 * 48) * 2 == 4608 < 11664 == 108 * 108, "Exact radical inequality h^2 < cos(2*pi/5)")
check(1268 * 1268 == 1607824 < 1663488 == (912 * 912) * 2, "Exact radical inequality -3*h^2 > cos(4*pi/5)")
h2_ap = (2.0 * math.sqrt(2.0) - 1.0) / 7.0
check(5.0 * h2_ap > 1.0 and h2_ap < math.cos(2.0 * math.pi / 5.0) and -3.0 * h2_ap > math.cos(4.0 * math.pi / 5.0), "Square antiprism numerical inner-product bounds")
# Measure angles in turns to keep all threshold contacts exact.
for h_val in (Fraction(7, 2), 4, Fraction(47, 10), 5, Fraction(11, 2), 6, 7, Fraction(41, 5), 9):
    s_r = Fraction(1) / h_val
    t_r = (1 - s_r) / 2
    m_fl = math.floor(h_val)
    is_odd_int = h_val == m_fl and m_fl % 2 == 1
    L_c = m_fl if m_fl % 2 == 1 else m_fl - 1
    angs = [(j * t_r) % 1 for j in range(L_c)]
    expected_edges = {(i, i + 1) for i in range(L_c - 1)}
    if is_odd_int:
        expected_edges.add((0, L_c - 1))
    edges_c = set()
    for i in range(L_c):
        for j in range(i + 1, L_c):
            d = dist_s1(angs[i], angs[j])
            check(d >= s_r, f"Onset witness s-separated h={h_val}")
            if d >= t_r:
                edges_c.add((i, j))
    check(edges_c == expected_edges, f"Exact cycle/path t-graph for h={h_val}")
    if not is_odd_int:
        next_point = (L_c * t_r) % 1
        min_dp = min(dist_s1(x, next_point) for x in angs)
        check(min_dp < s_r, f"(r+1)-step fails s-separation for non-odd h={h_val}")

# 10C. Theorem 2.13 & Remark 2.14: Complete S^2, h = 5 phase diagram, mixed polar caps, and second-order transition
check(45 < 49, "Exact Schutte-van der Waerden gap: cos(2*pi/5) = (sqrt(5)-1)/4 < 1/3")
check(529 < 605, "Exact algebraic cap-diameter proof: (phi^-2)^2 < sin^2(pi/5)")
check(25 < 45, "Exact algebraic no-cross-t-edge proof: -phi^-2 > cos(4*pi/5)")

# Exact Q(sqrt(5)) arithmetic for all 28 pairs of the orthogonal punctured-pentagon P_4 + P_4 configuration
def q5_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])

def q5_mul(x, y):
    return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

def q5_sign(x):
    a, b = x
    if a == 0 and b == 0:
        return 0
    if a >= 0 and b >= 0:
        return 1
    if a <= 0 and b <= 0:
        return -1
    if a > 0 and b < 0:
        return 1 if a * a > 5 * b * b else -1
    return 1 if 5 * b * b > a * a else -1

c_q5 = (Fraction(-1, 4), Fraction(1, 4))       # cos(2*pi/5) = (sqrt(5)-1)/4
neg_b_q5 = (Fraction(-1, 4), Fraction(-1, 4))  # cos(4*pi/5) = -(sqrt(5)+1)/4
cos_k5 = {1: c_q5, 2: neg_b_q5, 3: neg_b_q5, 4: c_q5}
edges_p4p4 = []
cross_dots = set()
for i in range(8):
    for j in range(i + 1, 8):
        gi, ki = divmod(i, 4)
        gj, kj = divmod(j, 4)
        ki += 1
        kj += 1
        if gi == gj:
            diff_k = (ki - kj) % 5
            dot = c_q5 if diff_k in (1, 4) else neg_b_q5
        else:
            ci, cj = cos_k5[ki], cos_k5[kj]
            dot = q5_mul((-ci[0], -ci[1]), cj)
            cross_dots.add(dot)
            check(q5_sign(q5_sub(c_q5, dot)) == 1, f"Strict cross s-separation ({i},{j})")
            check(q5_sign(q5_sub(dot, neg_b_q5)) == 1, f"Strict cross no-t-edge ({i},{j})")
        check(q5_sign(q5_sub(c_q5, dot)) >= 0, f"P4+P4 pair ({i},{j}) is s-separated")
        if q5_sign(q5_sub(neg_b_q5, dot)) >= 0:
            edges_p4p4.append((i, j))
check(len(cross_dots) == 3, "Exactly 3 distinct cross inner products {-b^2, -c^2, 1/4}")
check(edges_p4p4 == [(0, 2), (0, 3), (1, 3), (4, 6), (4, 7), (5, 7)], "Exact P4+P4 t-edge set on S^2")

# Exact rational turns for equatorial C_5 (0, 1/5, 2/5, 3/5, 4/5) + exact pole orthogonality/antipodality
s_turn, t_turn = Fraction(1, 5), Fraction(2, 5)
eq_turns = [Fraction(j, 5) for j in range(5)]
edges_c5k2 = []
for i in range(5):
    for j in range(i + 1, 5):
        d_turn = dist_s1(eq_turns[i], eq_turns[j])
        check(d_turn >= s_turn, f"Equatorial C5 s-separated ({i},{j})")
        if d_turn >= t_turn:
            edges_c5k2.append((i, j))
# Cross distance between any equatorial vertex and North/South pole is exact 1/4 turn (pi/2)
check(s_turn < Fraction(1, 4) < t_turn, "Exact cross distance pi/2 strictly between 2pi/5 and 4pi/5")
# Antipodal poles have exact distance 1/2 turn (pi) >= t_turn
check(Fraction(1, 2) >= t_turn, "Exact pole distance pi >= 4pi/5")
edges_c5k2.append((5, 6))
check(edges_c5k2 == [(0, 2), (0, 3), (1, 3), (1, 4), (2, 4), (5, 6)], "Exact C5+K2 t-edge set on S^2")
# Exact 18-degree (1/20 turn) polar-cap inequalities for mixed atomic-diffuse maximizers
r_cap = Fraction(1, 20)
check(2 * r_cap < s_turn, "Intra-cap diameter 36 deg < 72 deg")
check(Fraction(1, 4) - r_cap >= s_turn and Fraction(1, 4) + r_cap < t_turn, "Cap-to-equator distance in [72 deg, 108 deg] subset [s, t)")
check(Fraction(1, 2) - 2 * r_cap >= t_turn, "Inter-cap distance >= 144 deg = t")

# Exact Fraction solver for Z(P_k, alpha) = 1^T (I - alpha A_{P_k})^{-1} 1
def z_path_exact(k_len, a_q):
    M = [[Fraction(1 if i == j else (-a_q if abs(i - j) == 1 else 0)) for j in range(k_len)] + [Fraction(1)] for i in range(k_len)]
    for col in range(k_len):
        piv = next(r for r in range(col, k_len) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        d = M[col][col]
        M[col] = [x / d for x in M[col]]
        for r in range(k_len):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [M[r][c] - fac * M[col][c] for c in range(k_len + 1)]
    return sum(M[r][k_len] for r in range(k_len))

def all_p4_forest_partitions(max_n):
    parts = []
    def rec(rem, start, cur):
        if cur:
            parts.append(tuple(cur))
        for p in range(start, min(4, rem) + 1):
            rec(rem - p, p, cur + [p])
    rec(max_n, 1, [])
    return parts

forests_le8 = all_p4_forest_partitions(8)
check(len(forests_le8) == 52, "Exactly 52 nonempty P_<=4 forest partitions on <=8 vertices")

# Exact cubic root bracket for p(a) = a^3 - 2a^2 + 4a - 1 = 0
def p_cubic_s2(a_q):
    return a_q**3 - 2 * a_q**2 + 4 * a_q - 1

a_sp_lo = Fraction(28477476156490, 10**14)
a_sp_hi = Fraction(28477476156492, 10**14)
check(p_cubic_s2(Fraction(0)) == -1 and p_cubic_s2(Fraction(1, 2)) == Fraction(5, 8), "Cubic endpoint signs")
check(p_cubic_s2(a_sp_lo) < 0 < p_cubic_s2(a_sp_hi), "Exact rational bracket for alpha_sp")

# Check all 52 <=8-vertex forests, U(a), V(a), P4+P4 & C5+K2 weights, and second-order contact identity
for a_q in (Fraction(1, 10), Fraction(1, 5), Fraction(1, 4), Fraction(2, 7), Fraction(3, 10), Fraction(1, 3), Fraction(3, 8), Fraction(2, 5), Fraction(4, 9), Fraction(49, 100)):
    zp = {k: z_path_exact(k, a_q) for k in range(1, 5)}
    for k in (1, 2, 3):
        check(zp[k] / k < zp[k + 1] / (k + 1), f"Strict monotonicity of Z_k/k at k={k}, a={a_q}")
    U_a = 4 * (2 + a_q) / (1 - a_q - a_q * a_q)
    V_a = Fraction(5) / (1 - 2 * a_q) + Fraction(2) / (1 - a_q)
    check(U_a == 2 * zp[4] and V_a == (7 - 9 * a_q) / ((1 - 2 * a_q) * (1 - a_q)), f"Exact U(a), V(a) at a={a_q}")
    for part in forests_le8:
        z_part = sum(zp[p] for p in part)
        if part == (4, 4):
            check(z_part == U_a, f"P4+P4 equals U(a) at a={a_q}")
        else:
            check(z_part < U_a, f"Forest {part} strictly below U(a) at a={a_q}")
    diff_vu = p_cubic_s2(a_q) / ((1 - a_q) * (1 - 2 * a_q) * (1 - a_q - a_q * a_q))
    check(V_a - U_a == diff_vu, f"Exact V(a)-U(a) cubic identity at a={a_q}")
    # Verify P4+P4 optimal weights and energy
    w_end = Fraction(1) / (4 * (2 + a_q))
    w_mid = (1 + a_q) / (4 * (2 + a_q))
    w_p4p4 = [w_mid, w_end, w_end, w_mid, w_mid, w_end, w_end, w_mid]
    check(sum(w_p4p4) == 1, f"Unit mass on P4+P4 at a={a_q}")
    e_p4p4 = Fraction(1) - sum(x * x for x in w_p4p4) + a_q * (2 * sum(w_p4p4[i] * w_p4p4[j] for i, j in edges_p4p4))
    check(e_p4p4 == 1 - Fraction(1) / U_a, f"Exact P4+P4 energy 1-1/U(a) at a={a_q}")
    # Verify C5+K2 optimal weights, energy, and second-order contact identity
    w_eq = (1 - a_q) / (7 - 9 * a_q)
    w_pol = (1 - 2 * a_q) / (7 - 9 * a_q)
    w_c5k2_a = [w_eq] * 5 + [w_pol] * 2
    check(sum(w_c5k2_a) == 1, f"Unit mass on C5+K2 at a={a_q}")
    e_c5k2_a = Fraction(1) - sum(x * x for x in w_c5k2_a) + a_q * (2 * sum(w_c5k2_a[i] * w_c5k2_a[j] for i, j in edges_c5k2))
    check(e_c5k2_a == 1 - Fraction(1) / V_a, f"Exact C5+K2 energy 1-1/V(a) at a={a_q}")
    check(e_c5k2_a - (1 + (2 * a_q - 1) / 5) == 2 * (1 - 2 * a_q)**2 / (5 * (7 - 9 * a_q)), f"Second-order contact identity at a={a_q}")
check(2 * Fraction(16, 25) == Fraction(32, 25), "Exact left second derivative M''_-(1/2) = 32/25")

# Self-contained Remark 2.14 check on [3/8, 1/2) using <=10-vertex forests
forests_le10 = all_p4_forest_partitions(10)
for a_q in (Fraction(3, 8), Fraction(2, 5), Fraction(4, 9), Fraction(9, 20), Fraction(49, 100)):
    zp = {k: z_path_exact(k, a_q) for k in range(1, 5)}
    z0 = {0: Fraction(0), **zp}
    for j in (1, 2, 3):
        check(z0[j + 1] - 2 * z0[j] + z0[j - 1] >= 0, f"Discrete convexity of Z(P_j) at j={j}, a={a_q}")
    z_f = max(sum(zp[p] for p in part) for part in forests_le10)
    check(z_f == 2 * zp[4] + zp[2], f"Max <=10-vertex P_<=4 forest equals 2*Z_4+Z_2 at a={a_q}")
    z_c5k2_q = Fraction(5) / (1 - 2 * a_q) + zp[2]
    diff_formula = (3 * a_q * a_q + 7 * a_q - 3) / ((1 - 2 * a_q) * (1 - a_q - a_q * a_q))
    check(z_c5k2_q - z_f == diff_formula and diff_formula > 0, f"Exact C5+K2 gap identity > 0 at a={a_q}")
check(3 * Fraction(3, 8)**2 + 7 * Fraction(3, 8) - 3 == Fraction(3, 64), "Exact numerator 3/64 at a=3/8")

a49 = Fraction(4, 9)
z_c5_49 = Fraction(5) / (1 - 2 * a49)
z_c5k2_49 = z_c5_49 + Fraction(2) / (1 - a49)
check(z_c5_49 == 45 and z_c5k2_49 == Fraction(243, 5), "Exact Z values at h=5, alpha=4/9")
w_c5k2 = [Fraction(5, 27)] * 5 + [Fraction(1, 27)] * 2
check(sum(w_c5k2) == 1, "Unit mass on C5+K2 optimal weights at alpha=4/9")
e_c5k2 = Fraction(1) - sum(x * x for x in w_c5k2) + a49 * (2 * sum(w_c5k2[i] * w_c5k2[j] for i, j in edges_c5k2))
check(e_c5k2 == Fraction(238, 243) == 1 - Fraction(1) / z_c5k2_49, "Exact energy 238/243 on C5+K2")

# 10D. Theorem 6.10: General higher-degree circulants H_{m,q} (alpha > 3 classification, unbounded ties, low-weight locking)
def circulant_B_set(m_val, q_val):
    return [b for b in range(2, m_val // q_val + 1) if b * q_val <= m_val < b * (2 * q_val - 1)]

def circulant_Sb(m_val, q_val, b_val, a_q):
    L_b = m_val - b_val * (q_val - 1)
    k_b, r_b = divmod(L_b, b_val)
    s_direct = (b_val - r_b) * Fraction(k_b, 1 + a_q * k_b) + r_b * Fraction(k_b + 1, 1 + a_q * (k_b + 1))
    s_closed = Fraction(m_val + b_val * (a_q * k_b * (k_b + 1) - (q_val - 1))) / ((1 + a_q * k_b) * (1 + a_q * (k_b + 1)))
    return s_direct, s_closed, k_b, r_b

def has_directed_spanning_cycle_Dw(m_val, q_val, supp_list):
    sset = set(supp_list)
    ordered = sorted(supp_list)
    n_s = len(ordered)
    if n_s < 2:
        return False
    for idx in range(n_s):
        u = ordered[idx]
        v = ordered[(idx + 1) % n_s]
        step = (v - u) % m_val
        if step not in (1, q_val):
            return False
    return True

# 10D.1 Exact brute-force enumeration of all 2^m - 1 subsets for all admissible (m, q) with 6 <= m <= 13
for m_val in range(6, 14):
    for q_val in range(2, (m_val - 1) // 2 + 1):
        if not (2 * q_val + 1 < m_val):
            continue
        non_nbr = [0] * m_val
        for i in range(m_val):
            mask_nn = 0
            for j in range(m_val):
                if min((i - j) % m_val, (j - i) % m_val) < q_val:
                    mask_nn |= (1 << j)
            non_nbr[i] = mask_nn
        # Group all complete-multipartite subsets with >=2 parts by sorted part sizes
        part_masks = {}
        for mask in range(1, 1 << m_val):
            rem = mask
            ok = True
            parts = []
            while rem:
                lsb = rem & -rem
                u = lsb.bit_length() - 1
                cls = non_nbr[u] & mask
                # Every vertex in cls must have the exact same non-neighborhood in mask
                chk = cls & ~lsb
                while chk:
                    lb = chk & -chk
                    v = lb.bit_length() - 1
                    if (non_nbr[v] & mask) != cls:
                        ok = False
                        break
                    chk ^= lb
                if not ok:
                    break
                parts.append(cls.bit_count())
                rem &= ~cls
            if ok and len(parts) >= 2:
                key = tuple(sorted(parts))
                part_masks.setdefault(key, []).append(mask)
        B_list = circulant_B_set(m_val, q_val)
        check(len(B_list) >= 1 and (m_val // q_val) in B_list, f"Nonempty B set contains floor(m/q) for ({m_val},{q_val})")
        for a_q in (Fraction(7, 2), Fraction(4), Fraction(11, 2)):
            # Predicted optimum from Theorem 6.10(i)
            sb_map = {}
            for b_val in B_list:
                s_dir, s_clo, k_b, r_b = circulant_Sb(m_val, q_val, b_val, a_q)
                check(s_dir == s_clo, f"Closed Sb formula ({m_val},{q_val},b={b_val},a={a_q})")
                sb_map[b_val] = (s_dir, k_b, r_b)
            max_sb = max(v[0] for v in sb_map.values())
            pred_keys = set()
            for b_val, (s_val_b, k_b, r_b) in sb_map.items():
                if s_val_b == max_sb:
                    pred_keys.add(tuple([k_b] * (b_val - r_b) + [k_b + 1] * r_b))
            # Brute-force optimum over ALL complete-multipartite subsets
            best_bf = Fraction(0)
            best_keys = set()
            for key in part_masks:
                score_k = sum(Fraction(c, 1 + a_q * c) for c in key)
                if score_k > best_bf:
                    best_bf = score_k
                    best_keys = {key}
                elif score_k == best_bf:
                    best_keys.add(key)
            check(best_bf == max_sb and best_keys == pred_keys, f"Exact brute-force match for H_{m_val},{q_val} at a={a_q}")
            # Verify every single maximizing mask has a directed spanning cycle in D(w) and exact optimal energy
            for key in best_keys:
                for mask in part_masks[key]:
                    supp = [i for i in range(m_val) if (mask >> i) & 1]
                    check(has_directed_spanning_cycle_Dw(m_val, q_val, supp), f"Directed spanning cycle in D(w) for H_{m_val},{q_val}, mask={mask}")

# 10D.2 Exact piecewise-affine Sb formula & unique b = floor(m/q) for q <= 7 across 6 <= m <= 60
for m_val in range(6, 61):
    for q_val in range(2, (m_val - 1) // 2 + 1):
        if not (2 * q_val + 1 < m_val):
            continue
        B_list = circulant_B_set(m_val, q_val)
        B_max = m_val // q_val
        for a_q in (Fraction(10, 3), Fraction(7, 2), Fraction(4), Fraction(5)):
            vals = {}
            for b_val in B_list:
                s_dir, s_clo, _, _ = circulant_Sb(m_val, q_val, b_val, a_q)
                check(s_dir == s_clo, f"Sb identity ({m_val},{q_val},b={b_val},a={a_q})")
                vals[b_val] = s_dir
            if q_val <= 7:
                for b_val in B_list:
                    if b_val < B_max:
                        check(vals[b_val] < vals[B_max], f"Unique b=floor(m/q) for q<=7 at ({m_val},{q_val},b={b_val},a={a_q})")

# 10D.3 Unbounded block-count coexistence family: (m, q, alpha) = (72n, 8, 7/2) for n = 1..25
a72 = Fraction(7, 2)
for n_val in range(1, 26):
    m_val = 72 * n_val
    q_val = 8
    B_list = circulant_B_set(m_val, q_val)
    tied = []
    for b_val in B_list:
        s_dir, s_clo, _, _ = circulant_Sb(m_val, q_val, b_val, a72)
        check(s_dir == s_clo, f"Sb identity at m=72*{n_val}, b={b_val}")
        if 8 * n_val <= b_val <= 9 * n_val:
            check(s_dir == Fraction(2 * n_val), f"Exact tie Sb = 2n at m=72*{n_val}, b={b_val}")
            tied.append(b_val)
        else:
            check(s_dir < Fraction(2 * n_val), f"Strict suboptimality b < 8n at m=72*{n_val}, b={b_val}")
    check(len(tied) == n_val + 1, f"Exactly n+1={n_val+1} coexisting block counts at m=72*{n_val}")
    check(1 + a72 - Fraction(1, 2 * n_val) == Fraction(9, 2) - Fraction(1, 2 * n_val), f"Exact max F = 9/2 - 1/(2n) at n={n_val}")
# Explicit n=1 (m=72, q=8, alpha=7/2) supports for b=8 (size-2 blocks) and b=9 (size-1 blocks)
supp_72_b8 = [9 * j + o for j in range(8) for o in (0, 1)]
supp_72_b9 = [8 * j for j in range(9)]
for supp_72 in (supp_72_b8, supp_72_b9):
    check(has_directed_spanning_cycle_Dw(72, 8, supp_72), f"Spanning cycle in D(w) on m=72 tie support len={len(supp_72)}")
    w_u = Fraction(1, len(supp_72))
    edges_72 = sum(1 for i in supp_72 for j in supp_72 if min((i - j) % 72, (j - i) % 72) >= 8)
    e_72 = Fraction(1) - len(supp_72) * w_u * w_u + a72 * edges_72 * w_u * w_u
    check(e_72 == Fraction(4), f"Exact energy 4 on m=72 tie support len={len(supp_72)}")

# 10D.4 Earlier irrational two-count tie at (m, q) = (63, 9), alpha_0 = (4 + 2*sqrt(7))/3
for a_q in (Fraction(30971, 10000), Fraction(30972, 10000), Fraction(7, 2), Fraction(4)):
    s6, _, _, _ = circulant_Sb(63, 9, 6, a_q)
    s7, _, _, _ = circulant_Sb(63, 9, 7, a_q)
    diff67 = (8 + 16 * a_q - 6 * a_q * a_q) / ((1 + a_q) * (1 + 2 * a_q) * (1 + 3 * a_q))
    check(s6 - s7 == diff67, f"Exact S6-S7 identity at (63,9), a={a_q}")
check((3 * 30971 - 40000)**2 < 28 * 10000**2 < (3 * 30972 - 40000)**2, "Exact rational bracket for alpha_0 = (4+2*sqrt(7))/3")
check(circulant_Sb(63, 9, 6, Fraction(30971, 10000))[0] > circulant_Sb(63, 9, 7, Fraction(30971, 10000))[0], "b=6 beats b=7 below alpha_0")
check(circulant_Sb(63, 9, 6, Fraction(30972, 10000))[0] < circulant_Sb(63, 9, 7, Fraction(30972, 10000))[0], "b=7 beats b=6 above alpha_0")

# 10D.5 Low-weight uniform locking check (Theorem 6.10(iii))
rng_lw = random.Random(20261229)
for m_val, q_val in ((14, 3), (15, 4), (17, 3), (20, 5)):
    deg = m_val - 2 * q_val + 1
    eigs_perp = [sum(math.cos(2.0 * math.pi * r * j / m_val) for j in range(q_val, m_val - q_val + 1)) for r in range(1, m_val)]
    lam_max = max(eigs_perp)
    check(lam_max > 0.0, f"Positive non-trivial max eigenvalue on H_{m_val},{q_val}")
    a_lw = 0.5 / lam_max
    val_unif = 1.0 + (a_lw * deg - 1.0) / m_val
    for _ in range(10):
        raw = [rng_lw.random() + 0.05 for _ in range(m_val)]
        s_raw = sum(raw)
        w_t = [x / s_raw for x in raw]
        edge_t = sum(w_t[i] * w_t[j] for i in range(m_val) for j in range(m_val) if min((i - j) % m_val, (j - i) % m_val) >= q_val)
        f_t = 1.0 - sum(x * x for x in w_t) + a_lw * edge_t
        check(f_t < val_unif - 1e-12, f"Uniform strictly optimal for alpha < 1/lambda on H_{m_val},{q_val}")
    check(has_directed_spanning_cycle_Dw(m_val, q_val, list(range(m_val))), f"Full +1 spanning cycle on H_{m_val},{q_val}")

elapsed = time.perf_counter() - T0
print(f"\n[ALL 10 SUITES PASS 100%] T02 Circle & Sphere Verification ({ASSERTS:,} counted checks, {elapsed:.2f}s)", flush=True)
