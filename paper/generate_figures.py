#!/usr/bin/env python3
"""Generate 4 Publication-Grade Vector Figures (PDF + 240-DPI PNG)
for the manuscript:
  'Maximizers of Two-Threshold Distance Energies on the Interval, the Circle, and Spheres'

Outputs (written into ./figures relative to this script):
  1. fig1_interval_phase_diagram.{pdf,png}
  2. fig2_star_folding_and_rigidity.{pdf,png}
  3. fig3_circle_cascade_and_latent_heat.{pdf,png}
  4. fig4_coexistence_polytopes_and_even.{pdf,png}
"""
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
import numpy as np

FIG_DIR = Path(__file__).resolve().parent / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

# Clean academic journal styling sized so print-scaled text remains >= 7.5-8 pt at \textwidth
plt.rcParams.update({
    "font.family": "STIXGeneral",
    "mathtext.fontset": "stix",
    "font.size": 11.0,
    "axes.titlesize": 11.5,
    "axes.labelsize": 11.0,
    "xtick.labelsize": 10.0,
    "ytick.labelsize": 10.0,
    "legend.fontsize": 8.9,
    "axes.linewidth": 0.9,
    "lines.linewidth": 1.8,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

NAVY = "#1B365D"
CRIMSON = "#A61C3C"
TEAL = "#1F6E7A"
AMBER = "#C26D1F"
SLATE = "#4A5568"
LIGHT_NAVY = "#DCE6F2"
LIGHT_CRIMSON = "#F8D7DF"
LIGHT_TEAL = "#D7EFF2"
LIGHT_AMBER = "#FCEAD2"

PHI = 0.5 * (1.0 + math.sqrt(5.0))
PHI_INV = 1.0 / PHI


def save_fig(fig, stem):
    pdf_path = FIG_DIR / f"{stem}.pdf"
    png_path = FIG_DIR / f"{stem}.png"
    fig.savefig(pdf_path, bbox_inches="tight", pad_inches=0.06)
    fig.savefig(png_path, dpi=240, bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)
    print(f"Saved {pdf_path.name} ({pdf_path.stat().st_size:,} B) & {png_path.name}", flush=True)


def solve_reentrant_root(m):
    """Approximate the unique root of g_m(a) = (m-1)*a^3 + (m-1)*a^2 - m*a - 1 = 0 in (1/phi, 1) by bisection."""
    lo, hi = PHI_INV, 1.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        val = (m - 1) * mid ** 3 + (m - 1) * mid ** 2 - m * mid - 1.0
        if val < 0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


# ==============================================================================
# FIGURE 1: BOUNDED INTERVAL [0, 1] PHASE DIAGRAM & SPECTRAL REDUCTION THRESHOLD
# ==============================================================================
def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 4.35))
    fig.subplots_adjust(wspace=0.28)

    # --- Panel (a): Odd Critical Weight vs. Even Symmetric Region & Global Re-Entrant Bubble ---
    ks = np.arange(1, 13)
    ac_k = 0.5 * (1.0 + np.sqrt(1.0 + 4.0 / ks))
    ms = np.arange(4, 13)
    are_m = np.array([solve_reentrant_root(int(m)) for m in ms])

    ax1.fill_between(ks, ac_k, 2.25, color=LIGHT_CRIMSON, alpha=0.52,
                     label=r"Odd $N=2k-1$: asymmetric $(k\!+\!1,k)$")
    ax1.fill_between(ks, 1.0, ac_k, color=LIGHT_NAVY, alpha=0.52,
                     label=r"Odd $N=2k-1$: symmetric $(k\!+\!1,k\!+\!1)$")
    ax1.fill_between(ms, are_m, 1.0, color=LIGHT_AMBER, alpha=0.72,
                     label=r"Even $N\geq 6$: global asymmetric bubble")

    ax1.axhline(1.0, color=NAVY, lw=1.4, ls="-", zorder=3)
    ax1.axhline(PHI_INV, color=TEAL, lw=1.2, ls="--", zorder=3)
    # Discrete integer values with dashed visual guide lines
    ax1.plot(ks, ac_k, color=CRIMSON, marker="o", ms=5.0, lw=1.3, ls="--", zorder=5,
             label=r"$\alpha_c(k) = (1+\sqrt{1+4/k})/2$")
    ax1.plot(ms, are_m, color=AMBER, marker="s", ms=4.8, lw=1.3, ls="--", zorder=5,
             label=r"$\alpha_{\mathrm{re}}(m)$ (root of $g_m$, $\to 1/\varphi$)")

    ax1.plot([1], [PHI], marker="*", ms=11.5, color=CRIMSON, markeredgecolor="white", markeredgewidth=0.6, zorder=6)
    ax1.annotate(r"$k=1:\ \alpha_c(1)=\varphi$",
                 xy=(1.12, PHI - 0.01), xytext=(2.15, 1.48),
                 arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=1.0),
                 fontsize=9.2, color=CRIMSON, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.16", fc="white", ec="none", alpha=0.82))

    ax1.plot([3], [1.0], marker="D", ms=6.8, color=TEAL, markeredgecolor="white", markeredgewidth=0.7, zorder=6)
    ax1.annotate(r"$m=3\ (N=4):\ g_3(1)=0$",
                 xy=(3.0, 0.98), xytext=(1.1, 0.72),
                 arrowprops=dict(arrowstyle="->", color=TEAL, lw=1.0),
                 fontsize=8.9, color=TEAL, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.14", fc="white", ec="none", alpha=0.80))

    ax1.text(6.1, 1.024, r"Even $N=2r$: symmetric maximizer exists ($\alpha\geq 1$)",
             fontsize=7.9, color=NAVY, ha="center")
    ax1.text(12.2, PHI_INV - 0.065, r"$1/\varphi \approx 0.618$", fontsize=8.9, color=TEAL, ha="right")

    ax1.set_xlim(0.6, 12.4)
    ax1.set_ylim(0.50, 2.25)
    ax1.set_xticks(range(1, 13))
    ax1.set_xlabel(r"Integer $k$ (odd $N = 2k - 1$) or $m$ (even $N = 2m - 2$)")
    ax1.set_ylabel(r"Coupling $\alpha$")
    ax1.set_title(r"(a) Interval $[0,1]$: Parity Phases & Re-Entrant Bubble", pad=8)
    ax1.grid(True, ls=":", alpha=0.4)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.94, edgecolor="#CCCCCC", fontsize=8.0)

    # --- Panel (b): Spectral Threshold beta_{N+1} for Exact Two-Sided Reduction ---
    Ls = np.arange(1, 11)
    alpha_L = 2.0 * np.cos(Ls * np.pi / (2.0 * Ls + 1.0))

    ax2.fill_between(Ls, 0.0, alpha_L, color=LIGHT_CRIMSON, alpha=0.52,
                     label=r"$\alpha < \beta_{N+1}$: $M_N(\alpha) < 1$ (reduction can fail)")
    ax2.fill_between(Ls, alpha_L, 1.14, color=LIGHT_TEAL, alpha=0.46,
                     label=r"$\alpha \geq \beta_{N+1}$: exact folding ($M_N(\alpha) \geq 1$)")
    ax2.plot(Ls, alpha_L, color=NAVY, marker="o", ms=5.5, lw=1.4, ls="--", zorder=5,
             label=r"$\beta_L = 2\cos\!\left(\frac{L\pi}{2L+1}\right)$")

    ax2.annotate(r"$\beta_1 = 1$", xy=(1.05, alpha_L[0]), xytext=(1.9, 1.03),
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.95), fontsize=9.4, color=NAVY)
    ax2.annotate(r"$\beta_2 = 1/\varphi$", xy=(2.05, alpha_L[1]), xytext=(3.1, 0.72),
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.95), fontsize=9.4, color=NAVY)
    ax2.annotate(r"$\beta_3 = 2\cos\frac{3\pi}{7} \approx 0.445$", xy=(3.05, alpha_L[2]), xytext=(4.3, 0.50),
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.95), fontsize=9.1, color=NAVY)

    ax2.text(5.8, 0.11, r"Reduction can fail for some $(s,t)$", fontsize=9.2, color=CRIMSON, ha="center")
    ax2.set_xlim(0.6, 10.4)
    ax2.set_ylim(0.0, 1.14)
    ax2.set_xticks(range(1, 11))
    ax2.set_xlabel(r"Matrix order $L = N + 1$")
    ax2.set_ylabel(r"Coupling $\alpha$")
    ax2.set_title(r"(b) Spectral Threshold $\beta_{N+1}$ for $M_N(\alpha) = \mathrm{max}_\Delta Q_N$", pad=10)
    ax2.grid(True, ls=":", alpha=0.4)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.94, edgecolor="#CCCCCC", fontsize=8.2)

    save_fig(fig, "fig1_interval_phase_diagram")


# ==============================================================================
# FIGURE 2: STAR-POLYGON FOLDING, 3-CYCLE ATOMIC LOCK, & PERTURBATION PAST 2t+s=1
# ==============================================================================
def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 4.55))
    fig.subplots_adjust(wspace=0.14)

    # --- Panel (a): m = 7 Star-Polygon Folding & 3-Cycle Atomic Lock ---
    ax1.set_aspect("equal")
    ax1.axis("off")
    m, k = 7, 3
    R = 1.0

    ax1.add_patch(patches.Circle((0, 0), R, fill=False, edgecolor=SLATE, lw=1.3))

    active_raw = {0: (0, LIGHT_CRIMSON), 3: (1, LIGHT_AMBER), 6: (2, LIGHT_TEAL)}
    for j in range(m):
        ang0 = 90.0 - 360.0 * j / m
        ang1 = 90.0 - 360.0 * (j + 1) / m
        if j in active_raw:
            wedge = patches.Wedge((0, 0), R, ang1, ang0, width=0.12,
                                  facecolor=active_raw[j][1], edgecolor="none", alpha=0.95, zorder=1)
            ax1.add_patch(wedge)
        th_rad = math.radians(ang0)
        ax1.plot([0.88 * R * math.cos(th_rad), 1.05 * R * math.cos(th_rad)],
                 [0.88 * R * math.sin(th_rad), 1.05 * R * math.sin(th_rad)], color=SLATE, lw=0.9)

    rho = 0.35
    pts_raw = {}
    for j in range(m):
        ang = math.radians(90.0 - 360.0 * (j + rho) / m)
        pts_raw[j] = (R * math.cos(ang), R * math.sin(ang))
        ell = ((2 * k - 1) * j) % m
        ang_lbl = math.radians(90.0 - 360.0 * (j + 0.5) / m)
        lx, ly = 1.27 * R * math.cos(ang_lbl), 1.27 * R * math.sin(ang_lbl)
        clr = CRIMSON if ell in (0, 1, 2) else SLATE
        wt = "bold" if ell in (0, 1, 2) else "normal"
        ax1.text(lx, ly, rf"$B_{j}$" + "\n" + rf"($\ell={ell}$)",
                 ha="center", va="center", fontsize=8.8, color=clr, fontweight=wt)

    for ell in range(m):
        j1 = (k * ell) % m
        j2 = (k * ((ell + 1) % m)) % m
        ax1.plot([pts_raw[j1][0], pts_raw[j2][0]], [pts_raw[j1][1], pts_raw[j2][1]],
                 color=NAVY, lw=0.95, alpha=0.28, zorder=2)

    def draw_arrow(p1, p2, color, rad=0.0, ls="-", lw=2.2):
        arr = patches.FancyArrowPatch(
            p1, p2, connectionstyle=f"arc3,rad={rad}",
            arrowstyle="-|>,head_length=6.5,head_width=3.6",
            color=color, lw=lw, ls=ls, shrinkA=6, shrinkB=6, zorder=5
        )
        ax1.add_patch(arr)

    draw_arrow(pts_raw[0], pts_raw[3], CRIMSON, rad=0.0, lw=2.3)
    draw_arrow(pts_raw[3], pts_raw[6], CRIMSON, rad=0.0, lw=2.3)
    draw_arrow(pts_raw[6], pts_raw[0], AMBER, rad=-0.22, ls="--", lw=2.3)

    ax1.text(0.57, -0.02, r"$+k$ ($t$-edge)" + "\n" + r"$u_0 \leq u_1$", fontsize=8.5, color=CRIMSON, ha="center",
             bbox=dict(boxstyle="round,pad=0.18", fc="white", ec=CRIMSON, lw=0.55, alpha=0.94), zorder=7)
    ax1.text(-0.57, -0.22, r"$+k$ ($t$-edge)" + "\n" + r"$u_1 \leq u_2$", fontsize=8.5, color=CRIMSON, ha="center",
             bbox=dict(boxstyle="round,pad=0.18", fc="white", ec=CRIMSON, lw=0.55, alpha=0.94), zorder=7)
    ax1.text(-0.20, 0.67, r"$+1$ ($s$-edge)" + "\n" + r"$u_2 \leq u_0$", fontsize=8.5, color=AMBER, ha="center",
             bbox=dict(boxstyle="round,pad=0.18", fc="white", ec=AMBER, lw=0.55, alpha=0.94), zorder=7)

    for j in range(m):
        ell = ((2 * k - 1) * j) % m
        c = CRIMSON if ell in (0, 1, 2) else NAVY
        sz = 56 if ell in (0, 1, 2) else 24
        ax1.scatter([pts_raw[j][0]], [pts_raw[j][1]], color=c, s=sz, zorder=6, edgecolors="white", linewidths=0.7)

    ax1.text(0.0, -1.56,
             r"3-Cycle Lock: $u_0 \leq u_1 \leq u_2 \leq u_0 \;\Longrightarrow\; u_0 = u_1 = u_2 = \rho$",
             ha="center", va="center", fontsize=8.8, color=NAVY,
             bbox=dict(boxstyle="round,pad=0.28", fc=LIGHT_NAVY, ec=NAVY, lw=0.8))

    ax1.set_xlim(-1.62, 1.62)
    ax1.set_ylim(-1.72, 1.56)
    ax1.set_title(r"(a) Star-Polygon Folding ($m=7$) & 3-Cycle Atomic Lock", pad=10)

    # --- Panel (b): Loss of Atomic Rigidity Across 2t + s = 1 (m = 7, alpha = 5/2) ---
    ax2.set_aspect("equal")
    ax2.axis("off")

    # Left sub-circle: eps = 0, rigid 3-atom P_3 at alpha = 5/2
    cx1, cy1, r1 = -0.88, 0.08, 0.56
    ax2.add_patch(patches.Circle((cx1, cy1), r1, fill=False, edgecolor=SLATE, lw=1.2))
    alpha_ex = 2.5
    w_mid = (2 * alpha_ex + 1) / (4 * alpha_ex + 3)   # 6/13 ≈ 0.462
    w_end = (alpha_ex + 1) / (4 * alpha_ex + 3)       # 7/26 ≈ 0.269
    star_pos = [(0.0, w_end, r"$w_0$"), (3.0 / 7.0, w_mid, r"$w_1$"), (6.0 / 7.0, w_end, r"$w_2$")]
    coords_p3 = []
    for pos, wt_val, lbl in star_pos:
        ang = math.radians(90.0 - 360.0 * pos)
        px, py = cx1 + r1 * math.cos(ang), cy1 + r1 * math.sin(ang)
        coords_p3.append((px, py))
        ax2.scatter([px], [py], s=390 * wt_val, color=NAVY, zorder=6, edgecolors="white", linewidths=0.9)
        ox, oy = cx1 + (r1 + 0.23) * math.cos(ang), cy1 + (r1 + 0.23) * math.sin(ang)
        ax2.text(ox, oy, f"{lbl}={wt_val:.2f}", ha="center", va="center", fontsize=8.4, color=NAVY, fontweight="bold")
    ax2.plot([coords_p3[0][0], coords_p3[1][0]], [coords_p3[0][1], coords_p3[1][1]], color=CRIMSON, lw=1.9, zorder=4)
    ax2.plot([coords_p3[1][0], coords_p3[2][0]], [coords_p3[1][1], coords_p3[2][1]], color=CRIMSON, lw=1.9, zorder=4)
    ax2.plot([coords_p3[2][0], coords_p3[0][0]], [coords_p3[2][1], coords_p3[0][1]], color=AMBER, lw=1.6, ls="--", zorder=4)
    ax2.text(cx1, cy1 + r1 + 0.34, r"Example: $\alpha = 5/2$", ha="center", va="bottom",
             fontsize=8.6, color=SLATE, style="italic")
    ax2.text(cx1, cy1 - r1 - 0.36,
             r"$\varepsilon = 0\ (2t+s=1)$:" + "\n" + r"Rigid 3-atom $P_3$" + "\n" + r"$V = \frac{2(\alpha+1)^2}{4\alpha+3}$",
             ha="center", va="top", fontsize=8.8, color=NAVY,
             bbox=dict(boxstyle="round,pad=0.28", fc=LIGHT_NAVY, ec=NAVY, lw=0.75))

    # Right sub-circle: eps = 1/140 > 0, exact arc length 1/2 - k/m - eps = 9/140 (23.143 deg < 25.714 deg)
    cx2, cy2, r2 = 0.88, 0.08, 0.56
    eps = 1.0 / 140.0
    t_pert = k / m + eps
    arc_len = 0.5 - k / m - eps
    assert 2.0 * t_pert + 1.0 / m > 1.0 and arc_len > 0.0 and arc_len < 0.5 - k / m
    arc_deg = 360.0 * arc_len

    ax2.add_patch(patches.Circle((cx2, cy2), r2, fill=False, edgecolor=SLATE, lw=1.2))
    for start_ang in (90.0 - arc_deg, -90.0 - arc_deg):
        arc_w = patches.Wedge((cx2, cy2), r2 + 0.055, start_ang, start_ang + arc_deg, width=0.11,
                              facecolor=TEAL, edgecolor=NAVY, lw=0.9, alpha=0.84, zorder=5)
        ax2.add_patch(arc_w)
    # Land double-headed arrow directly at antipodal midpoints inside the two teal arcs
    ang_mid = math.radians(90.0 - 0.5 * arc_deg)
    p_top = (cx2 + r2 * math.cos(ang_mid), cy2 + r2 * math.sin(ang_mid))
    p_bot = (cx2 - r2 * math.cos(ang_mid), cy2 - r2 * math.sin(ang_mid))
    ax2.annotate("", xy=p_top, xytext=p_bot,
                 arrowprops=dict(arrowstyle="<->", color=CRIMSON, lw=1.4, shrinkA=3, shrinkB=3), zorder=7)
    ax2.text(cx2 + 0.10, cy2, r"$d \geq t$", fontsize=8.8, color=CRIMSON, va="center", ha="left", fontweight="bold")
    ax2.text(cx2 + 0.14, cy2 + r2 + 0.14, r"Arc $(0, \frac{1}{2}\!-\!t)$" + "\n" + r"(mass $\frac{1}{2}$, atomless)",
             fontsize=8.3, color=TEAL, ha="center", va="bottom")
    ax2.text(cx2 - 0.16, cy2 - r2 - 0.10, r"Arc $(\frac{1}{2}, 1\!-\!t)$", fontsize=8.3, color=TEAL, ha="center", va="top")

    ax2.text(cx2, cy2 - r2 - 0.36,
             r"$\varepsilon > 0\ (2t+s>1)$:" + "\n" + r"Atomless 2-arc laws" + "\n" + r"$V = \frac{1+\alpha}{2}$ (drop $> \frac{1}{8}$)",
             ha="center", va="top", fontsize=8.8, color=CRIMSON,
             bbox=dict(boxstyle="round,pad=0.28", fc=LIGHT_CRIMSON, ec=CRIMSON, lw=0.75))

    ax2.annotate("", xy=(0.18, 0.08), xytext=(-0.18, 0.08),
                 arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=2.1, mutation_scale=15))
    ax2.text(0.0, 0.20, r"$0 \mapsto \varepsilon > 0$", ha="center", va="bottom",
             fontsize=9.2, color=CRIMSON, fontweight="bold")

    ax2.set_xlim(-1.74, 1.74)
    ax2.set_ylim(-1.72, 1.56)
    ax2.set_title(r"(b) Perturbation Past $2t + s = 1$ ($\alpha \geq \varphi$)", pad=10)

    save_fig(fig, "fig2_star_folding_and_rigidity")


# ==============================================================================
# FIGURE 3: CIRCLE CHEBYSHEV PATH CASCADE & DERIVATIVE-JUMP SCALING
# ==============================================================================
def V_path_trig(r, alpha):
    th = math.acos(1.0 / (2.0 * alpha))
    cot_h = math.cos(0.5 * th) / math.sin(0.5 * th)
    S = (r + 1.0 - cot_h * math.tan(0.5 * (r + 1) * th)) / (1.0 - 2.0 * alpha)
    return 1.0 - 1.0 / S


def make_fig3():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.8, 4.45))
    fig.subplots_adjust(wspace=0.33)

    # --- Panel (a): Exact Cascade for m = 9 on S^1 + Collapse Bound ---
    m = 9
    thresh = {r: 1.0 / (2.0 * math.cos(2.0 * math.pi / (r + 1))) for r in range(4, m)}
    # Exact ordered transition thresholds: alpha_*(9) < alpha_7 < alpha_6 < alpha_5=1 < alpha_4=phi
    edges = [0.35, thresh[8], thresh[7], thresh[6], thresh[5], thresh[4], 2.55]
    supp_vals = [9, 7, 6, 5, 4, 3]

    # Sample V_9(alpha) piecewise on each open interval so kinks lie at exact thresholds
    a_list, v_list = [], []
    for idx, r_act in enumerate(supp_vals):
        lo, hi = edges[idx], edges[idx + 1]
        grid = np.linspace(lo, hi, 120)
        for av in grid:
            if r_act == 9:
                v_val = 1.0 + (2.0 * av - 1.0) / m
            elif r_act == 3:
                v_val = 2.0 * (av + 1.0) ** 2 / (4.0 * av + 3.0)
            else:
                v_val = V_path_trig(r_act, av)
            a_list.append(av)
            v_list.append(v_val)
    alphas = np.array(a_list)
    V_m9 = np.array(v_list)

    # Perturbed bound (1 + alpha)/2 valid for alpha >= 1
    a_col = np.linspace(1.0, 2.55, 200)
    V_col = 0.5 * (1.0 + a_col)
    a_term = np.linspace(PHI, 2.55, 120)
    V_term_top = 2.0 * (a_term + 1.0) ** 2 / (4.0 * a_term + 3.0)
    V_term_bot = 0.5 * (1.0 + a_term)

    ax1.plot(alphas, V_m9, color=NAVY, lw=2.2, label=r"$V_9(\alpha)$ ($2t+s=1$)", zorder=5)
    ax1.plot(a_col, V_col, color=CRIMSON, lw=1.8, ls="--", label=r"$\frac{1+\alpha}{2}$ ($2t+s>1,\ \alpha\geq 1$)", zorder=4)
    ax1.fill_between(a_term, V_term_bot, V_term_top, color=LIGHT_CRIMSON, alpha=0.55, zorder=2)

    for r_k in (8, 7, 6, 5, 4):
        ax1.axvline(thresh[r_k], color=SLATE, lw=0.75, ls=":", alpha=0.65)

    # Clean non-overlapping drop annotation at alpha = 2.38
    a_ar = 2.38
    v_top = 2.0 * (a_ar + 1.0) ** 2 / (4.0 * a_ar + 3.0)
    v_bot = 0.5 * (1.0 + a_ar)
    ax1.annotate("", xy=(a_ar, v_top), xytext=(a_ar, v_bot),
                 arrowprops=dict(arrowstyle="<->", color=CRIMSON, lw=1.4))
    ax1.annotate(r"Drop $> 1/8$" + "\n" + r"($\alpha \geq \varphi$)",
                 xy=(a_ar - 0.03, 0.5 * (v_top + v_bot)), xytext=(2.05, 1.33),
                 arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=1.0),
                 fontsize=8.6, color=CRIMSON, ha="center", va="center",
                 bbox=dict(boxstyle="round,pad=0.18", fc="white", ec=CRIMSON, lw=0.65, alpha=0.95))

    # Twin axis with EXACT-threshold staircase
    ax1r = ax1.twinx()
    ax1r.stairs(supp_vals, edges, color=TEAL, lw=1.9, alpha=0.92, baseline=None,
                label=r"Support size (away from jumps)")
    # Draw vertical jump connectors at exact thresholds
    for idx in range(len(supp_vals) - 1):
        ax1r.plot([edges[idx + 1], edges[idx + 1]], [supp_vals[idx], supp_vals[idx + 1]],
                  color=TEAL, lw=1.4, alpha=0.85)
    ax1r.set_ylabel(r"Support size $|\mathrm{supp}(w^*)|$", color=TEAL)
    ax1r.tick_params(axis="y", colors=TEAL)
    ax1r.set_ylim(1.5, 10.6)
    ax1r.set_yticks([3, 4, 5, 6, 7, 8, 9])

    ax1r.annotate(r"$P_8$ has no open window" + "\n" + r"($9 \to 7$ at $\alpha_*(9)$)",
                  xy=(thresh[8] + 0.015, 8.0), xytext=(1.42, 7.85),
                  arrowprops=dict(arrowstyle="->", color=AMBER, lw=1.1),
                  fontsize=8.6, color=AMBER, fontweight="bold", ha="center",
                  bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="none", alpha=0.88))
    ax1r.text(2.08, 2.40, r"Terminal $P_3$ ($\alpha > \varphi$)", fontsize=8.8, color=TEAL, ha="center", fontweight="bold")

    ax1.set_xlim(0.35, 2.55)
    ax1.set_ylim(0.92, 2.12)
    ax1.set_xlabel(r"Coupling $\alpha$")
    ax1.set_ylabel(r"Optimal energy $V(\alpha)$", color=NAVY)
    ax1.tick_params(axis="y", colors=NAVY)
    ax1.set_title(r"(a) Circle $S^1$ Cascade ($m=9$) & Drop Past $2t+s=1$", pad=8)

    h1, l1 = ax1.get_legend_handles_labels()
    h2, l2 = ax1r.get_legend_handles_labels()
    ax1.legend(h1 + h2, l1 + l2, loc="upper left", frameon=True, framealpha=0.95, edgecolor="#CCCCCC", fontsize=7.9)

    # --- Panel (b): Exact Derivative-Jump Scaling Laws (Log-Log) ---
    ms_odd = np.arange(5, 33, 2)
    dv_ssb = (1.0 - np.tan(np.pi / ms_odd) ** 2) / ms_odd
    asym_ssb = 1.0 / ms_odd

    rs = np.arange(4, 31)
    u_r = 1.0 / (rs + 1.0)
    dv_r = np.cos(2.0 * np.pi * u_r) * (np.tan(np.pi * u_r) ** 2) * u_r
    asym_r = (np.pi ** 2) * (u_r ** 3)

    ax2.loglog(ms_odd, dv_ssb, "o-", color=NAVY, ms=4.8, lw=1.8,
               label=r"First jump $\Delta E_*(m)$")
    ax2.loglog(ms_odd, asym_ssb, "--", color=NAVY, lw=1.1, alpha=0.65,
               label=r"Asymptotic $m^{-1}$")

    ax2.loglog(rs + 1, dv_r, "s-", color=CRIMSON, ms=4.5, lw=1.8,
               label=r"Cascade jump $\Delta E(\alpha_r)$")
    ax2.loglog(rs + 1, asym_r, "--", color=CRIMSON, lw=1.1, alpha=0.65,
               label=r"Asymptotic $\pi^2(r+1)^{-3}$")

    ax2.plot([6], [1.0 / 36.0], marker="*", ms=11, color=AMBER, markeredgecolor="white", markeredgewidth=0.5, zorder=6)
    ax2.annotate(r"$r=5\ (\alpha_5=1):\ \Delta E = 1/36$",
                 xy=(6.2, 1.0 / 36.0), xytext=(9.4, 0.036),
                 arrowprops=dict(arrowstyle="->", color=AMBER, lw=1.0),
                 fontsize=8.8, color=AMBER, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.16", fc="white", ec="none", alpha=0.88))

    ax2.set_xlabel(r"Scale $m$ (for $\Delta E_*$) or $r + 1$ (for $\Delta E(\alpha_r)$)")
    ax2.set_ylabel(r"One-sided derivative jump $\Delta E$")
    ax2.set_title(r"(b) Exact Derivative-Jump Scaling Laws", pad=8)
    ax2.grid(True, which="both", ls=":", alpha=0.4)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.94, edgecolor="#CCCCCC", fontsize=8.3)

    save_fig(fig, "fig3_circle_cascade_and_latent_heat")


# ==============================================================================
# FIGURE 4: REGULAR m-GON COEXISTENCE POLYGON & EVEN-m M_8 COEXISTENCE SQUARE
# ==============================================================================
def make_fig4():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 4.45))
    fig.subplots_adjust(wspace=0.30)

    # --- Panel (a): m = 5 Regular Pentagon Coexistence Polygon in (m c1, m c2) ---
    ax1.set_aspect("equal")
    m = 5
    # Inequalities: 1 + x cos(2pi j/5) + y sin(2pi j/5) >= 0 for j = 0..4.
    # Vertices lie at angle pi + pi/5 + 2pi k/5 with radius sec(pi/5) = 1 / cos(pi/5).
    r_circ = 1.0 / math.cos(math.pi / m)
    verts = []
    mids = []
    for k_i in range(m):
        ang_v = math.pi + math.pi / m + 2.0 * math.pi * k_i / m
        verts.append((r_circ * math.cos(ang_v), r_circ * math.sin(ang_v)))
        ang_m = math.pi + 2.0 * math.pi * k_i / m
        mids.append((math.cos(ang_m), math.sin(ang_m)))

    poly = patches.Polygon(verts, closed=True, facecolor=LIGHT_NAVY, edgecolor=NAVY, lw=2.0, alpha=0.75, zorder=2)
    ax1.add_patch(poly)
    ax1.add_patch(patches.Circle((0, 0), 1.0, fill=False, edgecolor=TEAL, lw=1.2, ls="--", zorder=3,
                                 label=r"Incircle ($r_{\mathrm{in}} = 1$, $P_{m-1}$ midpoints)"))
    ax1.add_patch(patches.Circle((0, 0), r_circ, fill=False, edgecolor=CRIMSON, lw=1.2, ls=":", zorder=3,
                                 label=r"Circumcircle ($R_{\mathrm{out}} = \sec(\pi/m)$, $P_{m-2}$ vertices)"))

    ax1.scatter([0], [0], color=NAVY, s=66, zorder=6, label=r"Uniform center ($C_5$)")
    mx, my = zip(*mids)
    vx, vy = zip(*verts)
    ax1.scatter(mx, my, color=TEAL, s=48, marker="s", zorder=6)
    ax1.scatter(vx, vy, color=CRIMSON, s=56, marker="D", zorder=6)

    # Place midpoint and vertex callouts cleanly outside the circumcircle without overlap
    ax1.annotate(r"Midpoint $(-1, 0)$" + "\n" + r"$w_0=0 \Rightarrow P_4$",
                 xy=(-1.02, 0.03), xytext=(-2.12, 0.92),
                 arrowprops=dict(arrowstyle="->", color=TEAL, lw=1.1),
                 fontsize=8.6, color=TEAL, fontweight="bold", ha="left",
                 bbox=dict(boxstyle="round,pad=0.14", fc="white", ec="none", alpha=0.82))
    ax1.annotate(r"Vertex $(-1, -\tan\frac{\pi}{5})$" + "\n" + r"$w_0=w_1=0 \Rightarrow P_3$",
                 xy=(-1.02, -math.tan(math.pi / 5) - 0.04), xytext=(-2.12, -1.48),
                 arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=1.1),
                 fontsize=8.6, color=CRIMSON, fontweight="bold", ha="left",
                 bbox=dict(boxstyle="round,pad=0.14", fc="white", ec="none", alpha=0.82))
    ax1.text(0.09, 0.09, r"$C_5$", fontsize=9.6, color=NAVY, fontweight="bold")

    ax1.set_xlim(-2.22, 1.66)
    ax1.set_ylim(-1.66, 2.20)
    ax1.axhline(0, color=SLATE, lw=0.5, alpha=0.35)
    ax1.axvline(0, color=SLATE, lw=0.5, alpha=0.35)
    ax1.set_xlabel(r"Normalized Fourier mode $m c_1$")
    ax1.set_ylabel(r"Normalized Fourier mode $m c_2$")
    ax1.set_title(r"(a) Coexistence Polygon ($m=5$, $\alpha = \alpha_*(5)$)", pad=8)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95, edgecolor="#CCCCCC", fontsize=7.9)

    # --- Panel (b): Even m = 8 Mobius Ladder M_8 2D Coexistence Square [0, 1/4]^2 ---
    ax2.set_aspect("equal")
    aa = np.linspace(0.0, 0.25, 161)
    bb = np.linspace(0.0, 0.25, 161)
    AA, BB = np.meshgrid(aa, bb)
    # Exact quadratic form w^T A_{M_8} w = 1/2 - 4*(a*(1/4 - a) + b*(1/4 - b))
    ZZ = 0.5 - 4.0 * (AA * (0.25 - AA) + BB * (0.25 - BB))

    ax2.contourf(AA, BB, ZZ, levels=16, cmap="YlGnBu", alpha=0.65)
    cs = ax2.contour(AA, BB, ZZ, levels=[0.40, 0.425, 0.45, 0.475], colors=NAVY, linewidths=0.85, alpha=0.78)
    # Exact points on the concentric circles ZZ = 0.375 + 4*((a-1/8)^2 + (b-1/8)^2)
    manual_pos = [(0.125, 0.046), (0.217, 0.061), (0.028, 0.222)]
    ax2.clabel(cs, levels=[0.40, 0.425, 0.45], inline=True, fontsize=8.4, fmt=r"$%.3f$", manual=manual_pos)

    sq = patches.Rectangle((0, 0), 0.25, 0.25, fill=False, edgecolor=NAVY, lw=2.0, zorder=4)
    ax2.add_patch(sq)

    ax2.scatter([0.125], [0.125], color=NAVY, s=72, zorder=6)
    ax2.text(0.125, 0.146, r"Uniform weights on $M_8$" + "\n" + r"($w^\top A w = 3/8$)",
             ha="center", va="bottom", fontsize=8.4, color=NAVY, fontweight="bold",
             bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="none", alpha=0.86))

    corners = [
        (0.0, 0.0, r"$C_4^{(2,3,6,7)}$", (0.012, -0.038), "left"),
        (0.25, 0.0, r"$C_4^{(0,3,4,7)}$", (0.238, -0.038), "right"),
        (0.0, 0.25, r"$C_4^{(1,2,5,6)}$", (0.012, 0.278), "left"),
        (0.25, 0.25, r"$C_4^{(0,1,4,5)}$", (0.238, 0.278), "right"),
    ]
    for cx, cy, lbl, (tx, ty), ha_al in corners:
        ax2.scatter([cx], [cy], color=CRIMSON, s=68, marker="D", zorder=7, edgecolors="white", linewidths=0.8)
        ax2.text(tx, ty, lbl, ha=ha_al, va="center", fontsize=8.7, color=CRIMSON, fontweight="bold")

    ax2.set_xlim(-0.045, 0.295)
    ax2.set_ylim(-0.058, 0.312)
    ax2.set_xticks([0.0, 0.0625, 0.125, 0.1875, 0.25])
    ax2.set_xticklabels([r"$0$", r"$\frac{1}{16}$", r"$\frac{1}{8}$", r"$\frac{3}{16}$", r"$\frac{1}{4}$"])
    ax2.set_yticks([0.0, 0.0625, 0.125, 0.1875, 0.25])
    ax2.set_yticklabels([r"$0$", r"$\frac{1}{16}$", r"$\frac{1}{8}$", r"$\frac{3}{16}$", r"$\frac{1}{4}$"])
    ax2.set_xlabel(r"Square coordinate $a = w_0 = w_4$   (contours of $w^\top A_{M_8} w$)")
    ax2.set_ylabel(r"Square coordinate $b = w_1 = w_5$")
    ax2.set_title(r"(b) Even $m=8$ Möbius Ladder $M_8$: Coexistence Square ($\alpha=1$)", pad=8)

    save_fig(fig, "fig4_coexistence_polytopes_and_even")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    make_fig4()
    print("[ALL 4 VECTOR FIGURES GENERATED SUCCESSFULLY]", flush=True)
