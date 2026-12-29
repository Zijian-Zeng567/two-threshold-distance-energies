#!/usr/bin/env python3
"""
Independent Numerical Verification Suite for Interval Results (T01)
Zero external dependencies beyond Python standard library (`fractions`, `math`, `random`).
Run from any empty working directory via:
    python -I -X utf8 -W error::SyntaxWarning path/to/verify_T01.py

The nine suites sample the five T01 modules and the analytic interval results.
These are floating-point checks except for the Fraction tests in 8b and 9a.
  1. Golden Ratio SSB (N = 1): symmetric vs asymmetric energy, critical value 1 + 1/sqrt(5), crossing.
  2. Even-N Symmetry Locking (N = 2m - 2, m = 1..6, alpha >= 1): 48,000 random simplex stress tests.
  3. Odd-N Full-Graph Q_red6 SOS & local perturbations (k = 1..6, N = 2k - 1):
     Q_tri <= Q_red6 <= V_sym/V_asym bounds + SOS residuals + 36,000 full-graph simplex stress tests
     + selected strict-loss perturbations on full G_{2k-1}(alpha) away from alpha_c(k).
  4. Borderline m = 3 (g_3(1) = 0) and Re-Entrant Asymmetry Bubble for m = 4..12 on (alpha_re(m), 1),
     with root bounds checked by bisection.
  5. Sharpness Counterexample at s = 1/9, t = 4/9 (t < 1/2): 3-atom measure gives 2(1+alpha)/3 > 1 + alpha/2 for alpha > 2.
  6. Dual Reciprocal Golden Ratio 1/phi = (sqrt(5)-1)/2 Reflection-Symmetric Tail-Splitting Contraction.
  7. T01_Closure Module:
     - (7a) Q_even6 5-square & 4-square+a1*b1 SOS identities + non-symmetric core optimality (20,160 tests);
     - (7b) 3-line non-skewed KKT factor (1 - 3a^2 + a^4) = (a^2+a-1)(a^2-a-1) <= 0 on [1/phi, 1);
     - (7c) Anti-triangular Chebyshev spectrum beta_L = 2 cos(L*pi/(2L+1)) = 2 sin(pi/(4L+2)) (L = 1..10),
            cubic c^3 - c^2 - 2c + 1 = 0 at L = 3, eigenvector identity, global non-symmetric waterline (20k signed-vector tests),
            attainment Q_N = 1 at beta_{N+1}, continuous uniform M-atom breakdown,
            and g^2 > 0 sharpness witnesses below 2 cos(3*pi/7) and 1/phi.
  8. T01_GlobalLowWeight Module:
     - (8a) Unrestricted non-symmetric global supremum on G_{2r}(alpha) for alpha in [beta_3, 1) and
            on G_{2k-1}(alpha) for alpha in [1/phi, 1) (24,000 random full-simplex stress tests);
     - (8b) Exact rational (Fraction) verification of the strictly suboptimal skewed full-graph KKT point
            at r = 29, N = 58, alpha = 4/5 (Q = 533972/386005 < 106996/77345 = V_even_asym(30, 4/5),
            strictly negative inactive dual scores max R_p = -3139/386005, max R_q = -7/386005).
  9. Analytic full-interval formulas (0 < alpha < 1):
     - (9a) Middle gap, N = 1..6, with R = 0, 1 or 3. Compare the formula with
            the enlarged linear system at 36 floating-point and 36 rational inputs.
     - (9b) Floating-point KKT comparisons on band interiors and internal boundaries
            for N = 1..10, the N = 15 tie near 0.58184762634, and a finite-difference
            check of the derivative jump at beta_2.
"""
from fractions import Fraction
import math
import random


def V_even(m, a):
    return 1.0 - 1.0 / (2.0 * m) + a / 2.0


def V_sym(k, a):
    return (k * a * a + 3 * k * a + 2 * k + 1) / (2 * (k * a + k + 1))


def V_asym(k, a):
    return k * ((k + 1) * a * a + 2 * (k + 1) * a + 2) / (2 * k * (k + 1) * a + 2 * k + 1)


def alpha_crit(k):
    return 0.5 * (1.0 + math.sqrt(1.0 + 4.0 / k))


def P_m(m, a):
    return (m - 1) * a**3 + (m - 1) * a**2 - m * a - 1


def V_even_sym_ext(m, a):
    D1 = (m - 1) * a**2 - (m - 2) * a - (m + 1)
    return ((m - 1) * a**3 + (m - 1) * a**2 - 3 * m * a + 4 * a - 2 * m - 1) / (2.0 * D1)


def V_even_asym_ext(m, a):
    D2 = 2 * m * (m - 1) * a**3 + (2 * m - 1) * a**2 - 2 * (m * m + m - 1) * a - (2 * m + 1)
    return (m * (m - 1) * a**4 + 2 * m * (m - 1) * a**3 - m * (m - 1) * a**2 - 2 * m * (m + 1) * a + 2 * a - 2 * m) / D2


def Q_tri(N, a, p, q):
    S = sum(p) + sum(q)
    val = S * S - sum(x * x for x in p) - sum(y * y for y in q)
    cross = 0.0
    for i in range(N + 1):
        for j in range(N + 1 - i):
            cross += p[i] * q[j]
    return val + 2.0 * a * cross


def Q_red6(k, alpha, A0, B0, a, b, TL, TR):
    S = A0 + B0 + a + b + TL + TR
    return (
        S * S
        - ((A0 + TR) ** 2 + (B0 + TL) ** 2) / k
        - a * a
        - b * b
        + 2.0 * alpha * ((A0 + a + TL) * (B0 + b + TR) - (a + TL) * (b + TR))
    )


def Q_even6(r, alpha, A, B, a0, b0, a1, b1):
    S = A + B + a0 + b0 + a1 + b1
    return (
        S * S
        - (A * A + B * B) / r
        - a0 * a0
        - b0 * b0
        - a1 * a1
        - b1 * b1
        + 2.0 * alpha * (A * B + A * b0 + A * b1 + B * a0 + B * a1 + a0 * b0)
    )


def chebyshev_alpha(L):
    return 2.0 * math.cos(L * math.pi / (2 * L + 1))


def main():
    if not __debug__:
        raise SystemExit("Verification needs assertions. Run Python without -O or -OO.")
    rng = random.Random(20261227)
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    phi_inv = (math.sqrt(5.0) - 1.0) / 2.0
    assert abs(phi * phi_inv - 1.0) < 1e-15
    assert abs(phi_inv * phi_inv + phi_inv - 1.0) < 1e-15

    # 1. Golden Ratio Critical Point (N = 1, k = 1)
    assert abs(alpha_crit(1) - phi) < 1e-15
    vc = 1.0 + 1.0 / math.sqrt(5.0)
    assert abs(V_sym(1, phi) - vc) < 1e-14
    assert abs(V_asym(1, phi) - vc) < 1e-14
    for a in [1.0, 1.3, 1.61]:
        assert V_sym(1, a) > V_asym(1, a)
        p_sym = [(a + 1) / (2 * (a + 2)), 1 / (2 * (a + 2))]
        assert abs(Q_tri(1, a, p_sym, p_sym) - V_sym(1, a)) < 1e-14
    for a in [1.62, 2.0, 5.0, 20.0]:
        assert V_asym(1, a) > V_sym(1, a)
        p_as = [(a + 1) / (4 * a + 3), (a + 1) / (4 * a + 3)]
        q_as = [(2 * a + 1) / (4 * a + 3), 0.0]
        assert abs(Q_tri(1, a, p_as, q_as) - V_asym(1, a)) < 1e-14
        for _ in range(5000):
            ws = [rng.expovariate(1.0) for _ in range(4)]
            tot = sum(ws)
            ws = [w / tot for w in ws]
            assert Q_tri(1, a, ws[:2], ws[2:]) <= V_asym(1, a) + 1e-12
    print("[PASS] 1. Golden Ratio SSB (N=1) checked: critical value 1+1/sqrt(5), crossing, and 20k stress tests.")

    # 2. Even-N Permanent Symmetry Locking (m = 1..6, N = 2m - 2, alpha >= 1)
    for m in range(1, 7):
        N = 2 * m - 2
        for a in [1.0, 1.5, 3.0, 10.0]:
            ve = V_even(m, a)
            w = [1.0 / (2 * m) if i < m else 0.0 for i in range(N + 1)]
            assert abs(Q_tri(N, a, w, w) - ve) < 1e-13
            for _ in range(2000):
                ws = [rng.expovariate(1.0) ** 2 for _ in range(2 * (N + 1))]
                tot = sum(ws)
                ws = [v / tot for v in ws]
                val = Q_tri(N, a, ws[: N + 1], ws[N + 1 :])
                assert val <= ve + 1e-12, f"Even violation at m={m}, a={a}: {val} > {ve}"
    print("[PASS] 2. Even-N symmetric profile checked (m=1..6, 48k stress tests, 0 violations).")

    # 3. General Odd-N Metallic Ratio Complete Full-Graph Q_red6 SOS & General-k Uniqueness (k = 1..6)
    for k in range(1, 7):
        N = 2 * k - 1
        ac = alpha_crit(k)
        assert abs(k * ac * ac - k * ac - 1.0) < 1e-14
        assert abs(V_sym(k, ac) - V_asym(k, ac)) < 1e-13
        for alpha in [1.0, 0.5 * (1.0 + ac), ac - 0.02, ac + 0.02, 2.5, 8.0]:
            Ds = 2 * (k * alpha + k + 1)
            w_sym = [(alpha + 1) / Ds if i < k else (1.0 / Ds if i == k else 0.0) for i in range(N + 1)]
            assert abs(2 * sum(w_sym) - 1.0) < 1e-14
            assert abs(Q_tri(N, alpha, w_sym, w_sym) - V_sym(k, alpha)) < 1e-13
            Da = 2 * k * (k + 1) * alpha + 2 * k + 1
            p_as = [(k * alpha + 1) / Da if i <= k else 0.0 for i in range(N + 1)]
            q_as = [((k + 1) * alpha + 1) / Da if j < k else 0.0 for j in range(N + 1)]
            assert abs(sum(p_as) + sum(q_as) - 1.0) < 1e-14
            assert abs(sum(p_as) - sum(q_as) - 1.0 / Da) < 1e-14
            assert abs(Q_tri(N, alpha, p_as, q_as) - V_asym(k, alpha)) < 1e-13
            # Test a particular mass transfer on each side of the transition.
            eps = 1e-3
            if alpha < ac:
                p_pert = list(w_sym)
                q_pert = list(w_sym)
                p_pert[0] += eps
                q_pert[0] -= eps
                assert Q_tri(N, alpha, p_pert, q_pert) < V_sym(k, alpha) - 1e-8
            else:
                p_pert = list(p_as)
                q_pert = list(q_as)
                p_pert[k] -= eps
                q_pert[k] += eps
                assert Q_tri(N, alpha, p_pert, q_pert) < V_asym(k, alpha) - 1e-8
            for _ in range(1000):
                ws = [rng.expovariate(1.0) ** 2 for _ in range(2 * (N + 1))]
                tot = sum(ws)
                ws = [v / tot for v in ws]
                p, q = ws[: N + 1], ws[N + 1 :]
                A0, a1, TL = sum(p[:k]), p[k], sum(p[k + 1 :])
                B0, b1, TR = sum(q[:k]), q[k], sum(q[k + 1 :])
                qtri = Q_tri(N, alpha, p, q)
                qred = Q_red6(k, alpha, A0, B0, a1, b1, TL, TR)
                assert qtri <= qred + 1e-12
                u, v, w = A0 + B0, a1 + b1, TL + TR
                du, dv, dw = A0 - B0, a1 - b1, TL - TR
                Ds_half = k * alpha + k + 1
                Da_full = 2 * k * (k + 1) * alpha + 2 * k + 1
                lhs_s = 2 * k * (k * alpha + 1) * Ds_half * (V_sym(k, alpha) - qred)
                rhs_s = (
                    (k * alpha + 1) * (u + w - k * (alpha + 1) * v) ** 2
                    + Ds_half * ((k * alpha + 1) * du + k * alpha * dv + (k * alpha - 1) * dw) ** 2
                    + k * (1 + k * alpha - k * alpha * alpha) * Ds_half * dv * dv
                    + 4 * k * alpha * Ds_half * dw * dw
                    + 4 * k * alpha * (k * alpha + 1) * Ds_half * TL * TR
                    + 4 * k * alpha * (k * alpha - 1) * Ds_half * (a1 * TR + b1 * TL)
                    + 4 * k * alpha * Ds_half * v * w
                )
                assert abs(lhs_s - rhs_s) < 1e-9 * (1.0 + abs(rhs_s))
                lhs_a = 2 * k * (k * alpha + 1) * Da_full * (V_asym(k, alpha) - qred)
                rhs_a = (
                    ((k * alpha + 1) * (u + w) - k * (2 * k * alpha + alpha + 2) * v) ** 2
                    + Da_full * ((k * alpha + 1) * du + k * alpha * dv + (k * alpha - 1) * dw) ** 2
                    + 4 * k * (k * alpha * alpha - k * alpha - 1) * Da_full * a1 * b1
                    + 4 * k * alpha * Da_full * dw * dw
                    + 4 * k * alpha * (k * alpha + 1) * Da_full * TL * TR
                    + 4 * k * alpha * (k * alpha - 1) * Da_full * (a1 * TR + b1 * TL)
                    + 4 * k * alpha * Da_full * v * w
                )
                assert abs(lhs_a - rhs_a) < 1e-9 * (1.0 + abs(rhs_a))
                target = V_sym(k, alpha) if alpha <= ac else V_asym(k, alpha)
                assert qtri <= qred + 1e-12 <= target + 2e-12
                p_norm = [x / (2.0 * sum(p)) for x in p]
                assert Q_tri(N, alpha, p_norm, p_norm) <= V_sym(k, alpha) + 1e-12
    print("[PASS] 3. Odd-N G_{2k-1}(alpha), Q_red6 SOS & selected perturbations checked (k=1..6, 36k tests).")

    # 4. Tricriticality at m=3 (N=4) & Re-Entrant Asymmetry Bubble for m=4..12
    for i in range(1, 1000):
        a = i / 1000.0
        assert P_m(2, a) < 0.0 and V_even_asym_ext(2, a) < V_even_sym_ext(2, a)
        assert P_m(3, a) < 0.0 and V_even_asym_ext(3, a) < V_even_sym_ext(3, a)
    assert P_m(3, 1.0) == 0.0

    for m in range(4, 13):
        N = 2 * m - 2
        assert P_m(m, 1.0) == m - 3 > 0
        lo, hi = phi_inv, 1.0
        assert P_m(m, lo) < 0.0 < P_m(m, hi)
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if P_m(m, mid) < 0.0:
                lo = mid
            else:
                hi = mid
        a_re = 0.5 * (lo + hi)
        assert phi_inv < a_re < 1.0 - 1.0 / (6.0 * m)
        if m >= 8:
            assert a_re < phi_inv + 2.0 / (m - 2.0)
        a_sub = 0.5 * (phi_inv + a_re)
        assert V_even_asym_ext(m, a_sub) < V_even_sym_ext(m, a_sub)
        a = 0.5 * (a_re + 1.0)
        V_se = V_even_sym_ext(m, a)
        V_ae = V_even_asym_ext(m, a)
        assert 1.0 <= V_se < V_ae
        D2 = 2 * m * (m - 1) * a**3 + (2 * m - 1) * a**2 - 2 * (m * m + m - 1) * a - (2 * m + 1)
        x = (a + 1) * ((m - 1) * a**2 - (m - 1) * a - 1) / D2
        y = (a - 1) * (m * a + 1) / D2
        z = (a + 1) * (m * a**2 - m * a - 1) / D2
        w = ((m - 1) * a**2 - m * a - 1) / D2
        assert x > 0 and y > 0 and z > 0 and w > 0
        p = [x if i < m else (y if i == m else 0.0) for i in range(N + 1)]
        q = [z if j < m - 1 else (w if j == m - 1 else 0.0) for j in range(N + 1)]
        assert abs(sum(p) + sum(q) - 1.0) < 1e-14
        assert abs(sum(p) - sum(q)) > 1e-9
        assert abs(Q_tri(N, a, p, q) - V_ae) < 1e-13
    print("[PASS] 4. Tricriticality (m=3) & bisected root alpha_re(m) Re-Entrant Bubble (m=4..12) verified.")

    # 5. Sharpness Counterexample (s=1/9, t=4/9 -> 2t-1 = -1/9 < 0)
    pts = [0.0, 4.0 / 9.0, 8.0 / 9.0]
    for a in [2.1, 3.0, 10.0]:
        E_s = sum(1.0 / 9.0 for x in pts for y in pts if abs(x - y) >= 1.0 / 9.0 - 1e-12)
        E_t = sum(1.0 / 9.0 for x in pts for y in pts if abs(x - y) >= 4.0 / 9.0 - 1e-12)
        E_tot = E_s + a * E_t
        assert abs(E_tot - (2.0 / 3.0) * (1.0 + a)) < 1e-14
        assert E_tot > 1.0 + a / 2.0
    print("[PASS] 5. Sharpness Counterexample (t < 1/2) verified: 2(1+a)/3 > 1 + a/2 at a=2.1, 3, 10.")

    # 6. Reciprocal Golden Ratio 1/phi Full-Space Reflection-Symmetric Tail-Splitting Bound (r = 1..6)
    for r in range(1, 7):
        N = 2 * r
        m = r + 1
        for alpha in [phi_inv, 0.70, 0.85, 0.96, 0.995]:
            V_se = V_even_sym_ext(m, alpha)
            assert V_se >= 1.0 - 1e-14
            for _ in range(1000):
                p = [rng.expovariate(1.0) ** 2 for _ in range(N + 1)]
                tot = 2.0 * sum(p)
                p = [v / tot for v in p]
                T = sum(p[r + 2 :])
                pt = [0.0] * (N + 1)
                pt[0] = p[0]
                for i in range(1, r):
                    pt[i] = p[i] + alpha * p[2 * r + 1 - i]
                pt[r] = p[r]
                pt[r + 1] = p[r + 1] + (1.0 - alpha) * T
                assert abs(sum(pt) - sum(p)) < 1e-14
                qp = Q_tri(N, alpha, p, p)
                qpt = Q_tri(N, alpha, pt, pt)
                assert qp <= qpt + 1e-12 <= V_se + 2e-12
    print("[PASS] 6. Dual 1/phi Reflection-Symmetric Tail-Splitting Contraction verified (r=1..6, 30k tests).")

    # 7. T01_Closure Module: Q_even6 SOS residuals + 3-Line KKT + Anti-Triangular Chebyshev Spectrum & Sharpness
    # (7a) Q_even6 5-square & 4-square+a1*b1 SOS identities (20,160 non-symmetric tests)
    for r in range(1, 9):
        m = r + 1
        for alpha in [0.25, 0.50, phi_inv, 0.78, 0.92, 0.98]:
            D1 = r * alpha**2 - (r - 1) * alpha - (r + 2)
            D2 = 2 * m * r * alpha**3 + (2 * m - 1) * alpha**2 - 2 * (m * m + m - 1) * alpha - (2 * m + 1)
            K = (r * alpha + 1) * (1 - alpha) * (alpha + 3) + 4 * alpha
            Pm = P_m(m, alpha)
            assert D1 < 0 and D2 < 0 and K > 0
            for _ in range(420):
                A, B, a0, b0, a1, b1 = [rng.expovariate(1.0) ** 2 for _ in range(6)]
                S = A + B + a0 + b0 + a1 + b1
                A, B, a0, b0, a1, b1 = [v / S for v in (A, B, a0, b0, a1, b1)]
                u, v0, v1 = A + B, a0 + b0, a1 + b1
                du, dv0, dv1 = A - B, a0 - b0, a1 - b1
                q6 = Q_even6(r, alpha, A, B, a0, b0, a1, b1)
                # 5-square identity (Q_even6_sym_identity)
                rhs_sym = (
                    ((2 - alpha) * u - r * (1 + alpha - alpha * alpha) * (v0 + v1)) ** 2 / (2 * r * (-D1) * (2 - alpha))
                    + ((1 - alpha) * v0 - v1) ** 2 / (2 * (2 - alpha))
                    + ((alpha * r + 1) * du + alpha * r * (dv0 + dv1)) ** 2 / (2 * r * (alpha * r + 1))
                    + ((m * alpha + 1) * dv0 - alpha * alpha * r * dv1) ** 2 / (2 * (alpha * r + 1) * (m * alpha + 1))
                    + (-Pm) * dv1 * dv1 / (2 * (m * alpha + 1))
                )
                assert abs((V_even_sym_ext(m, alpha) - q6) - rhs_sym) < 1e-11
                # 4-square + a1*b1 identity (Q_even6_asym_identity)
                rhs_asym = (
                    (K * u + r * (alpha + 1) * (2 * r * alpha * alpha + alpha * alpha - 2 * r * alpha - alpha - 2) * (v0 + v1)) ** 2
                    / (2 * r * (-D2) * K)
                    + ((1 - alpha) * (m * alpha + 1) * v0 + (r * alpha**3 + r * alpha**2 - 2 * r * alpha - 2 * alpha - 2) * v1) ** 2
                    / (2 * K * (m * alpha + 1))
                    + ((alpha * r + 1) * du + alpha * r * (dv0 + dv1)) ** 2 / (2 * r * (alpha * r + 1))
                    + ((m * alpha + 1) * dv0 - alpha * alpha * r * dv1) ** 2 / (2 * (alpha * r + 1) * (m * alpha + 1))
                    + (2 * Pm / (m * alpha + 1)) * (a1 * b1)
                )
                assert abs((V_even_asym_ext(m, alpha) - q6) - rhs_asym) < 1e-11
                if Pm <= 0.0:
                    assert q6 <= V_even_sym_ext(m, alpha) + 1e-12
                else:
                    assert q6 <= V_even_asym_ext(m, alpha) + 1e-12

    # (7b) 3-line non-skewed KKT factor (1 - 3a^2 + a^4) = (a^2+a-1)(a^2-a-1) <= 0 on [1/phi, 1)
    for k_i in range(0, 100):
        a = phi_inv + (1.0 - phi_inv) * (k_i / 100.0)
        val = 1.0 - 3.0 * a * a + a**4
        fac = (a * a + a - 1.0) * (a * a - a - 1.0)
        assert abs(val - fac) < 1e-14
        assert val <= 1e-14

    # (7c) Anti-Triangular Chebyshev Spectrum, Global Waterline, Continuous Breakdown & Sharpness
    assert abs(chebyshev_alpha(1) - 1.0) < 1e-15
    assert abs(chebyshev_alpha(2) - phi_inv) < 1e-15
    a3 = chebyshev_alpha(3)
    assert abs(a3**3 - a3**2 - 2.0 * a3 + 1.0) < 1e-14
    assert 0.0 < a3 < 1.0

    for L in range(1, 11):
        aL = chebyshev_alpha(L)
        theta = math.pi / (2.0 * (2 * L + 1))
        assert abs(aL - 2.0 * math.sin(theta)) < 1e-14
        v = [math.cos((2 * k + 1) * theta) for k in range(L)]
        assert all(vk > 0.0 for vk in v)
        for i in range(L):
            lhs = aL * sum(v[j] for j in range(L - i))
            assert abs(lhs - v[i]) < 1e-13
        # Check attainment at alpha = alpha_L on G_{L-1}(alpha_L): Q_tri = 1!
        N = L - 1
        sv = sum(v)
        p_star = [vk / (2.0 * sv) for vk in v]
        assert abs(2.0 * sum(p_star) - 1.0) < 1e-14
        assert abs(Q_tri(N, aL, p_star, p_star) - 1.0) < 1e-13
        # Global non-symmetric waterline across 2,000 signed vectors per L (20,000 total!)
        for _ in range(2000):
            alpha = rng.uniform(0.0, aL)
            p = [rng.uniform(-1.5, 2.0) for _ in range(L)]
            q = [rng.uniform(-1.5, 2.0) for _ in range(L)]
            S = sum(p) + sum(q)
            bound = (1.0 - (1.0 - alpha / aL) / (2.0 * L)) * (S * S)
            assert Q_tri(N, alpha, p, q) <= bound + 1e-11
        # Continuous uniform M-atom middle-gap breakdown below alpha_{N+1} (for N >= 1)
        if N >= 1:
            alpha = 0.7 * aL
            delta = (1.0 - alpha / aL) / (2.0 * L)
            M = max(int(math.ceil(1.0 / delta)) + 2, 2 * N + 3)
            s = 1.0 / M
            t = 1.0 - (N + 0.5) * s
            assert 0.0 < s and t <= 1.0 and s <= 2.0 * t - 1.0 + 1e-15
            assert N * s <= 1.0 - t + 1e-15 and 1.0 - t < (N + 1) * s - 1e-15
            # Uniform M-atom measure on {0, s, ..., (M-1)s} has E_s = 1 - 1/M > 1 - delta >= Q_tri!
            E_s = 1.0 - 1.0 / M
            assert E_s > 1.0 - delta + 1e-12

    # Sharpness witnesses below alpha_3 = 2 cos(3*pi/7) (even N=2r >= 4) and below 1/phi (odd N=2r+1 >= 3)
    for r in range(2, 7):
        m = r + 1
        for alpha in [0.1, 0.25, 0.40, a3 - 0.005]:
            D1 = r * alpha**2 - (r - 1) * alpha - (r + 2)
            x1 = 1.0 / (2.0 * (-D1))
            x0 = (1.0 + alpha - alpha * alpha) * x1
            x2 = (1.0 - alpha) * x1
            g = x2 - alpha * x0
            assert g > 0.0
            eps = 0.5 * g
            p0 = [x0 if i < r else (x1 if i == r else (x2 if i == r + 1 else 0.0)) for i in range(2 * r + 1)]
            p = [x0 if i < r else (x1 if i == r else (x2 - eps if i == r + 1 else (eps if i == r + 2 else 0.0))) for i in range(2 * r + 1)]
            assert all(v >= 0.0 for v in p)
            assert abs(2.0 * sum(p) - 1.0) < 1e-14
            assert abs(Q_tri(2 * r, alpha, p0, p0) - V_even_sym_ext(m, alpha)) < 1e-13
            assert abs((Q_tri(2 * r, alpha, p, p) - Q_tri(2 * r, alpha, p0, p0)) - g * g) < 1e-13

    for r in range(1, 7):
        k = r + 1
        for alpha in [0.1, 0.35, 0.55, phi_inv - 0.005]:
            Ds = 2.0 * (k * alpha + k + 1.0)
            x0 = (alpha + 1.0) / Ds
            x1 = 1.0 / Ds
            g = x1 - alpha * x0
            assert g > 0.0
            eps = 0.5 * g
            p0 = [x0 if i < k else (x1 if i == k else 0.0) for i in range(2 * r + 2)]
            p = [x0 if i < k else (x1 - eps if i == k else (eps if i == k + 1 else 0.0)) for i in range(2 * r + 2)]
            assert all(v >= 0.0 for v in p)
            assert abs(2.0 * sum(p) - 1.0) < 1e-14
            assert abs(Q_tri(2 * r + 1, alpha, p0, p0) - V_sym(k, alpha)) < 1e-13
            assert abs((Q_tri(2 * r + 1, alpha, p, p) - Q_tri(2 * r + 1, alpha, p0, p0)) - g * g) < 1e-13

    print("[PASS] 7. T01_Closure verified: Q_even6 SOS (20,160), 3-line KKT, Chebyshev beta_L (L=1..10), waterline (20k), breakdown & g^2 sharpness.")

    # 8. T01_GlobalLowWeight Module: Unrestricted Global Low-Weight Bounds & Skewed KKT Counterexample (r = 29, alpha = 4/5)
    # (8a) Unrestricted full-simplex stress tests on even [beta_3, 1) and odd [1/phi, 1)
    for r in range(1, 7):
        N = 2 * r
        m = r + 1
        for alpha in [a3, 0.52, phi_inv, 0.78, 0.92]:
            vmax = max(V_even_sym_ext(m, alpha), V_even_asym_ext(m, alpha))
            for _ in range(400):
                ws = [rng.expovariate(1.0) ** 2 for _ in range(2 * (N + 1))]
                tot = sum(ws)
                ws = [v / tot for v in ws]
                assert Q_tri(N, alpha, ws[: N + 1], ws[N + 1 :]) <= vmax + 1e-12
    for k in range(1, 7):
        N = 2 * k - 1
        for alpha in [phi_inv, 0.70, 0.82, 0.95]:
            vmax = V_sym(k, alpha)
            for _ in range(500):
                ws = [rng.expovariate(1.0) ** 2 for _ in range(2 * (N + 1))]
                tot = sum(ws)
                ws = [v / tot for v in ws]
                assert Q_tri(N, alpha, ws[: N + 1], ws[N + 1 :]) <= vmax + 1e-12

    # (8b) Exact rational (Fraction) verification of skewed full-graph KKT point at r = 29, N = 58, alpha = 4/5
    alpha_q = Fraction(4, 5)
    p_q = [Fraction(1233, 77201) if i < 31 else (Fraction(445, 77201) if i == 31 else Fraction(0)) for i in range(59)]
    q_q = [Fraction(1341, 77201) if j < 28 else (Fraction(985, 77201) if j == 28 else Fraction(0)) for j in range(59)]
    assert sum(p_q) + sum(q_q) == 1
    assert p_q[31] > 0 and q_q[30] == 0
    g30 = 29 * alpha_q**3 + 29 * alpha_q**2 - 30 * alpha_q - 1
    assert g30 == Fraction(1051, 125) and g30 > 0
    cross_q = sum(p_q[i] * q_q[j] for i in range(59) for j in range(59 - i))
    Q_val_q = Fraction(1) - sum(x * x for x in p_q) - sum(y * y for y in q_q) + 2 * alpha_q * cross_q
    assert Q_val_q == Fraction(533972, 386005)
    c_q = Fraction(1) - Q_val_q
    inactive_rp = []
    for i in range(59):
        rhs_i = c_q + alpha_q * sum(q_q[j] for j in range(59 - i))
        if p_q[i] > 0:
            assert p_q[i] == rhs_i
        else:
            assert rhs_i < 0
            inactive_rp.append(rhs_i)
    inactive_rq = []
    for j in range(59):
        rhs_j = c_q + alpha_q * sum(p_q[i] for i in range(59 - j))
        if q_q[j] > 0:
            assert q_q[j] == rhs_j
        else:
            assert rhs_j < 0
            inactive_rq.append(rhs_j)
    assert max(inactive_rp) == Fraction(-3139, 386005)
    assert max(inactive_rq) == Fraction(-7, 386005)
    D2_q = 2 * 30 * 29 * alpha_q**3 + 59 * alpha_q**2 - 2 * (900 + 30 - 1) * alpha_q - 61
    V_asym30_q = (30 * 29 * alpha_q**4 + 2 * 30 * 29 * alpha_q**3 - 30 * 29 * alpha_q**2 - 2 * (900 + 30 - 1) * alpha_q - 60) / D2_q
    assert V_asym30_q == Fraction(106996, 77345)
    assert Q_val_q < V_asym30_q
    print(f"[PASS] 8. T01_GlobalLowWeight verified: unrestricted [beta_3,1)/[1/phi,1) stress tests (24k) & exact r=29 skewed KKT counterexample (inactive maxima {max(inactive_rp)}, {max(inactive_rq)}).")

    # 9. Analytic Full-Interval Closures: Middle-Interval Formula (0 < alpha < beta_{N+1}) & Full Band Rule (beta_{N+1} < alpha < 1)
    def solve_linear(A, b):
        n = len(b)
        M = [row[:] + [b[i]] for i, row in enumerate(A)]
        for col in range(n):
            piv = max(range(col, n), key=lambda r_idx: abs(M[r_idx][col]))
            pivot = M[piv][col]
            # The rational systems use an exact zero test, even on small pivots.
            if pivot == 0 or (isinstance(pivot, float) and abs(pivot) < 1e-12):
                return None
            M[col], M[piv] = M[piv], M[col]
            pv = M[col][col]
            for j in range(col, n + 1):
                M[col][j] /= pv
            for r_idx in range(n):
                if r_idx != col:
                    fac = M[r_idx][col]
                    if fac != 0:
                        for j in range(col, n + 1):
                            M[r_idx][j] -= fac * M[col][j]
        return [M[i][n] for i in range(n)]

    # (9a) Theorem 4.7. Compare the boundary reduction with the full KKT system.
    def check_middle_gap(L, R, alpha):
        exact = isinstance(alpha, Fraction)
        one = Fraction(1) if exact else 1.0
        zero = one - one
        boundary = [
            [(one if i == j else zero) - (alpha if i + j < L else zero) for j in range(L)]
            for i in range(L)
        ]
        z = solve_linear(boundary, [one] * L)
        assert z is not None and min(z) > 0
        Z = sum(z)
        V = one - one / (2 * Z)
        reduced = one - (one - V) / (one + R * (one - V))
        direct = one - one / (2 * Z + R)

        nt = 2 * L + R
        full = [[one if i == j else zero for j in range(nt)] for i in range(nt)]
        for i in range(L):
            for j in range(L - i):
                full[i][L + R + j] = full[L + R + j][i] = -alpha
        w = solve_linear(full, [one] * nt)
        assert w is not None and min(w) > 0
        enlarged = one - one / sum(w)
        if exact:
            assert all(isinstance(x, Fraction) for x in z + w + [reduced, direct, enlarged])
            for matrix, solution in ((boundary, z), (full, w)):
                assert all(sum(x * y for x, y in zip(row, solution)) == 1 for row in matrix)
            assert enlarged == reduced == direct
            assert (enlarged > V) == (R > 0)
        else:
            assert abs(reduced - direct) < 1e-12 and abs(enlarged - reduced) < 1e-12

    middle_float = middle_exact = 0
    for N in range(1, 7):
        L = N + 1
        bL = chebyshev_alpha(L)
        # Exact s keeps the equality case 2Ls = 1 distinct from the two open sides.
        for s, expected_R in ((Fraction(2, 4 * L - 1), 0), (Fraction(1, 2 * L), 1),
                              (Fraction(2, 4 * L + 5), 3)):
            t = 1 - N * s
            assert 0 < s <= 2 * t - 1 and (1 - t) // s == N
            R = 1 // s + 1 - 2 * L
            assert R == expected_R and (R > 0) == (2 * L * s <= 1)
            for alpha in (0.3 * bL, 0.8 * bL):
                check_middle_gap(L, R, alpha)
                middle_float += 1
            # Each row of the triangular adjacency matrix has sum at most L,
            # so alpha < 1/L puts both rational inputs strictly below beta_L.
            for alpha in (Fraction(1, 2 * L), Fraction(1, L + 1)):
                assert 0 < alpha * L < 1
                check_middle_gap(L, R, alpha)
                middle_exact += 1
    assert middle_float == middle_exact == 36

    # (9b) Theorem 4.8. Compare the trigonometric rule with prefix KKT solves on beta_{N+1} < alpha < 1
    def rule_low_weight(N, alpha):
        theta = math.asin(alpha / 2.0)
        u = math.tan(theta)
        R0 = 1.0 / (2.0 * u)
        def b_l(l): return math.pi / 4.0 - (l + 0.5) * theta
        def H_l(l): return (N + 2 - l) / 2.0
        def A_l(l): return (H_l(l) - 0.5) + 1.0 / alpha - R0 * math.tan(b_l(l))
        def B_l(l): return (H_l(l) - 0.5) + R0 / math.tan(b_l(l))
        for n in range(1, N + 1):
            bn_val = chebyshev_alpha(n)
            if abs(alpha - bn_val) < 1e-12:
                l = n if (N - n) % 2 == 0 else n - 1
                U = A_l(l)
                hl = int(round(H_l(l) + l))
                return 1.0 + (alpha - 1.0 / U) / 2.0, [(hl, hl)]
            if chebyshev_alpha(n + 1) < alpha < bn_val:
                x = math.tan(b_l(n))
                D = (N - n) * u - (N + 1 - n) * x - 1.0 / u
                if (N - n) % 2 == 0:
                    U = A_l(n)
                    hl = int(round(H_l(n) + n))
                    return 1.0 + (alpha - 1.0 / U) / 2.0, [(hl, hl)]
                U1 = A_l(n) - 1.0 / (4.0 * B_l(n))
                U2 = A_l(n + 1)
                assert abs((U1 - U2) - x * D / (4.0 * B_l(n) * (1.0 + u * x))) < 1e-11
                if abs(D) < 1e-10:
                    p1 = (int(round(H_l(n) + n + 0.5)), int(round(H_l(n) + n - 0.5)))
                    p2 = (int(round(H_l(n + 1) + n + 1)), int(round(H_l(n + 1) + n + 1)))
                    return 1.0 + (alpha - 1.0 / U1) / 2.0, sorted([p1, p2])
                if D > 0.0:
                    p1 = (int(round(H_l(n) + n + 0.5)), int(round(H_l(n) + n - 0.5)))
                    return 1.0 + (alpha - 1.0 / U1) / 2.0, [p1]
                p2 = (int(round(H_l(n + 1) + n + 1)), int(round(H_l(n + 1) + n + 1)))
                return 1.0 + (alpha - 1.0 / U2) / 2.0, [p2]
        raise AssertionError(f"alpha={alpha} out of range for N={N}")

    def brute_Q_N(N, alpha):
        L = N + 1
        best_v = -1.0
        best_p = []
        for I in range(L):
            for J in range(I, L):
                if I + J < N:
                    continue
                na, nb = I + 1, J + 1
                nt = na + nb
                K = [[0.0] * (nt + 1) for _ in range(nt + 1)]
                for r_i in range(nt):
                    K[r_i][r_i] = 1.0
                    K[r_i][nt] = -1.0
                    K[nt][r_i] = 1.0
                for i in range(na):
                    for j in range(nb):
                        if i + j <= N:
                            K[i][na + j] = -alpha
                            K[na + j][i] = -alpha
                sol = solve_linear(K, [0.0] * nt + [1.0])
                if sol is None and na == nb:
                    # At exact re-entrant crossing D = 0, B_{n+1} = 0 makes the antisymmetric block singular;
                    # solve the non-singular symmetric subsystem (I - alpha T) p = c * 1 directly.
                    Ks = [[0.0] * (na + 1) for _ in range(na + 1)]
                    for ri in range(na):
                        Ks[ri][ri] = 1.0
                        Ks[ri][na] = -1.0
                        Ks[na][ri] = 2.0
                    for i in range(na):
                        for j in range(na):
                            if i + j <= N:
                                Ks[i][j] -= alpha
                    sol_s = solve_linear(Ks, [0.0] * na + [1.0])
                    if sol_s is None:
                        continue
                    sol = sol_s[:na] + sol_s[:na] + [sol_s[na]]
                if sol is None:
                    continue
                w = sol[:nt]
                if min(w) <= 1e-11:
                    continue
                p_vec = w[:na] + [0.0] * (L - na)
                q_vec = w[na:] + [0.0] * (L - nb)
                val = Q_tri(N, alpha, p_vec, q_vec)
                if val > best_v + 1e-9:
                    best_v = val
                    best_p = [(nb, na)]
                elif abs(val - best_v) <= 1e-9:
                    best_p.append((nb, na))
        return best_v, sorted(set(best_p))

    q9b_cnt = 0
    for N in range(1, 11):
        test_as = []
        for n in range(1, N + 1):
            lo, hi = chebyshev_alpha(n + 1), chebyshev_alpha(n)
            test_as.extend([lo + 0.2 * (hi - lo), lo + 0.8 * (hi - lo)])
            if n >= 2:
                test_as.append(hi)
        for alpha in test_as:
            vr, pr = rule_low_weight(N, alpha)
            vb, pb = brute_Q_N(N, alpha)
            assert abs(vr - vb) < 1e-8 and pr == pb, f"Theorem 4.8 mismatch N={N}, a={alpha}: {(vr,pr)} vs {(vb,pb)}"
            q9b_cnt += 1
    # Bisect D = 0 for N = 15, n = 2 and compare one-sided differences at beta_2 = 1/phi
    lo15, hi15 = chebyshev_alpha(3), chebyshev_alpha(2)
    for _ in range(80):
        mid15 = 0.5 * (lo15 + hi15)
        th15 = math.asin(mid15 / 2.0)
        u15 = math.tan(th15)
        x15 = math.tan(math.pi / 4.0 - 2.5 * th15)
        D15 = 13.0 * u15 - 14.0 * x15 - 1.0 / u15
        if D15 < 0.0:
            lo15 = mid15
        else:
            hi15 = mid15
    a_tie15 = 0.5 * (lo15 + hi15)
    assert abs(a_tie15 - 0.58184762634) < 1e-10
    vt15, pt15 = brute_Q_N(15, a_tie15)
    vr15, pr15 = rule_low_weight(15, a_tie15)
    assert pt15 == pr15 == [(10, 9), (10, 10)] and abs(vt15 - vr15) < 1e-8
    vm15, _ = brute_Q_N(15, phi_inv - 1e-6)
    v015, _ = brute_Q_N(15, phi_inv)
    vp15, _ = brute_Q_N(15, phi_inv + 1e-6)
    assert abs(((vp15 - v015) - (v015 - vm15)) / 1e-6) < 1e-5
    assert q9b_cnt == 155

    # (9c) Corollary 4.9: Closed segment of all optimal binned weights at every crossing D_n(alpha) = 0
    crossing_cases = [(6, 1), (8, 1), (15, 2), (24, 3)]
    for Nc, nc in crossing_cases:
        assert (Nc - nc) % 2 == 1
        lo_c, hi_c = chebyshev_alpha(nc + 1) + 1e-13, chebyshev_alpha(nc) - 1e-13
        def Dn_val(a_v):
            th_v = math.asin(a_v / 2.0)
            u_v = math.tan(th_v)
            x_v = math.tan(math.pi / 4.0 - (nc + 0.5) * th_v)
            return (Nc - nc) * u_v - (Nc + 1 - nc) * x_v - 1.0 / u_v
        assert Dn_val(lo_c) < 0.0 and Dn_val(hi_c) > 0.0
        for _ in range(100):
            mid_c = 0.5 * (lo_c + hi_c)
            if Dn_val(mid_c) < 0.0:
                lo_c = mid_c
            else:
                hi_c = mid_c
        ac = 0.5 * (lo_c + hi_c)
        th_c = math.asin(ac / 2.0)
        u_c = math.tan(th_c)
        R0_c = 1.0 / (2.0 * u_c)
        lc = nc + 1
        bl_c = math.pi / 4.0 - (lc + 0.5) * th_c
        Hl_c = (Nc + 2 - lc) / 2.0
        hpl_c = (Nc + 1 - lc) / 2.0
        Al_c = hpl_c + 1.0 / ac - R0_c * math.tan(bl_c)
        Bl_c = hpl_c + R0_c / math.tan(bl_c)
        assert abs(Bl_c) < 1e-12
        Xc = 1.0 / Al_c
        T_star = Xc * math.tan(bl_c + th_c) / math.cos(bl_c)
        kc = (Nc + nc + 3) // 2
        h_core = int(round(Hl_c))
        assert h_core + lc == kc and kc <= Nc + 1
        Vc = 1.0 + (ac - Xc) / 2.0
        def seg_weights(Tv):
            Yv = Tv * math.sin(bl_c)
            pv = [0.5 * (Xc + Yv)] * h_core
            qv = [0.5 * (Xc - Yv)] * h_core
            for j in range(lc):
                zj = Xc * math.cos(bl_c + 2 * (j + 1) * th_c) / math.cos(bl_c)
                dj = Tv * math.sin(bl_c + 2 * (j + 1) * th_c)
                pv.append(0.5 * (zj + dj))
                qv.append(0.5 * (zj - dj))
            pv += [0.0] * (Nc + 1 - kc)
            qv += [0.0] * (Nc + 1 - kc)
            return pv, qv
        for frac in (-1.0, -0.6, 0.0, 0.45, 1.0):
            ps, qs = seg_weights(frac * T_star)
            assert abs(sum(ps) + sum(qs) - 1.0) < 1e-12
            assert abs(Q_tri(Nc, ac, ps, qs) - Vc) < 1e-12
            if abs(frac) < 1.0:
                assert min(ps[:kc]) > 1e-10 and min(qs[:kc]) > 1e-10
                assert (max(abs(ps[i] - qs[i]) for i in range(kc)) < 1e-14) == (frac == 0.0)
            elif frac == 1.0:
                assert abs(qs[kc - 1]) < 1e-12 and min(ps[:kc]) > 1e-10 and min(qs[:kc - 1]) > 1e-10
            else:
                assert abs(ps[kc - 1]) < 1e-12 and min(ps[:kc - 1]) > 1e-10 and min(qs[:kc]) > 1e-10
            cc = 1.0 - Vc
            for idx in range(Nc + 1):
                rp = cc + ac * sum(qs[j] for j in range(Nc + 1 - idx))
                rq = cc + ac * sum(ps[j] for j in range(Nc + 1 - idx))
                assert (abs(rp - ps[idx]) < 1e-11) if ps[idx] > 1e-11 else (rp <= 1e-11)
                assert (abs(rq - qs[idx]) < 1e-11) if qs[idx] > 1e-11 else (rq <= 1e-11)
        # Verify strict positive alpha-slope jump from symmetric midpoint to asymmetric endpoints
        p0, q0 = seg_weights(0.0)
        pe, qe = seg_weights(T_star)
        sl0 = 2.0 * sum(p0[i] * q0[j] for i in range(Nc + 1) for j in range(Nc + 1 - i))
        sle = 2.0 * sum(pe[i] * qe[j] for i in range(Nc + 1) for j in range(Nc + 1 - i))
        assert sle > sl0 + 1e-7
        if (Nc, nc) == (6, 1):
            assert abs(3 * ac**3 + 3 * ac**2 - 4 * ac - 1) < 1e-13
        if (Nc, nc) == (15, 2):
            assert abs(7 * ac**4 - 7 * ac**3 - 15 * ac**2 + 8 * ac + 1) < 1e-13
    # Exact rational root sign brackets for (6,1) cubic and (15,2) quartic
    def poly6(a_q): return 3 * a_q**3 + 3 * a_q**2 - 4 * a_q - 1
    def poly15(a_q): return 7 * a_q**4 - 7 * a_q**3 - 15 * a_q**2 + 8 * a_q + 1
    assert poly6(Fraction(8980, 10000)) < 0 < poly6(Fraction(8981, 10000))
    assert poly15(Fraction(5819, 10000)) < 0 < poly15(Fraction(5818, 10000))
    print(f"[PASS] 9. Middle-gap formula ({middle_float} floating-point cases, "
          f"{middle_exact} exact rational cases), {q9b_cnt} floating-point KKT comparisons, "
          f"Corollary 4.9 crossing segments ({len(crossing_cases)} crossings + exact root brackets), "
          f"N=15 tie near {a_tie15:.11f} and beta_2 finite differences.")

    print("\n============================================================")
    print("[T01 INDEPENDENT VERIFY 100% PASS - ALL 9 SUITES (ZERO DEPS)]")
    print("============================================================")


if __name__ == "__main__":
    main()
