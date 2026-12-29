# Maximizers of Two-Threshold Distance Energies on the Interval, the Circle, and Spheres

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25742794.svg)](https://doi.org/10.5281/zenodo.25742794) [![ORCID](https://img.shields.io/badge/ORCID-0009--0003--9977--8049-A6CE39?logo=orcid&logoColor=white)](https://orcid.org/0009-0003-9977-8049) [![Lean 4](https://img.shields.io/badge/Lean-4.37.1-blue)](lean/lean-toolchain) [![License: MIT / CC BY 4.0](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0-lightgrey)](LICENSE)

**Manuscript (v3.3, 47 Pages), Lean 4 Formalization (11 Modules, 21,181 Lines, 169 Source-Declared Public Theorems and Lemmas, 0 `sorry`), and Independent Numerical Verification**

## Overview

This repository contains the self-contained LaTeX manuscript, machine-checked Lean 4.37.1 / Mathlib4 formalization, reproducible figure-generation code, and standalone zero-dependency numerical verification suites accompanying the paper:

> **Maximizers of Two-Threshold Distance Energies on the Interval, the Circle, and Spheres**

For independent random points $X, Y \sim \mu$ on a nonempty compact metric space $(X,d)$ with thresholds $0 < s \le t$ and weight $\alpha > 0$, we maximize the two-threshold indicator distance energy

$$
I_{s,t,\alpha}(\mu) := (\mu \otimes \mu)\{d(x,y) \ge s\} + \alpha\,(\mu \otimes \mu)\{d(x,y) \ge t\}
$$

over all Borel probability measures $\mu \in \mathcal{P}(X)$.

### Main Results
1. **Unit Circle $S^1 = \mathbb{R}/\mathbb{Z}$ (`T02_ChebyshevCascade`, `T02_CoexistenceAndEven`, `T02_CircleBorelRigidity`, `T02_EvenCircleUnification`, with analytic arguments in Sections 6.4–6.6)**:
   - **Odd commensurate boundary** ($m = 2k+1 \ge 5$, $s = 1/m$, $t = k/m$, $2t+s=1$): Zero-loss star-polygon Borel folding onto $C_m$ and a three-edge essential-endpoint comparison chain prove that every global Borel maximizer at every $\alpha > 0$ is purely atomic on a uniquely rotated regular $m$-gon lattice ($`\exists!\,\rho \in [0,1)`$). At $`\alpha_\ast(m) = (2\cos(2\pi/m))^{-1}`$, the optimal weight set is a regular $m$-gon; as $\alpha$ increases past $`\alpha_\ast(m)`$, support size drops from $m$ to $m-2$ (skipping $P_{m-1}$) and decreases one vertex at a time through $\alpha_r = (2\cos(2\pi/(r+1)))^{-1}$ down to $P_3$ for $\alpha > \varphi = (1+\sqrt{5})/2$, with explicit transition polytopes and strictly positive one-sided derivative jumps.
   - **Even commensurate family** ($m = 2k \ge 6$, $s = 1/(2k)$, $t = (k-1)/(2k)$, so $2t+s = 1 - 1/(2k)$): The folded $t$-graph is the $3$-regular circulant $`G_{2k} = \mathrm{Cay}(\mathbb{Z}/(2k)\mathbb{Z}, \{k-1,k,k+1\})`$ (the $k$-gonal prism $C_k \square K_2$ for odd $k \ge 3$ and the Möbius ladder $M_{2k}$ for even $k \ge 4$). For every $k\ge5$, an antipodal sum–difference decomposition reduces $0<\alpha<1$ to the finite cycle $C_k$ at $\beta=\alpha/(1-\alpha)$. The doubled $P_3$ phase on $(\varphi^{-1},1)$ has value $(1+\alpha)/2+1/(3+\alpha)$. For $k\ge5$, the slope jump at $\alpha=1$ is $1/16$, and for $\alpha>1$ each fixed lattice offset admits $k$ uniform $4$-cycles of value $(3+2\alpha)/4$. The exceptional cases $k=3,4$ have jumps $1/6,1/8$, respectively. For every $k\ge3$ and every $\alpha>0$, each maximizing measure has a unique lattice offset $\rho\in[0,1)$. The perfect matching $kK_2$ ($t=1/2$) is also classified.
   - **Higher-degree circulants** ($s = 1/m$, $t = q/m$, $2 \le q$, $2q+1 < m$; Section 6.6): Proposition 6.9 characterizes single-offset lattice locking completely via strong connectivity of active directed $+1,+q$ arcs $D(w)$ for every finite maximizer $w$, and exhibits at $(m,q,\alpha) = (14,3,4)$ ($\gcd(14,3)=1$) an exact $21$-support optimal set (max $145/38$) obstructing contiguous-interval representations in any single fixed cyclic ordering while still locking every Borel maximizer to a single offset. Theorem 6.10 classifies all optimal supports, weights, and universal single-offset Borel locking across every admissible $(m,q)$ throughout $\alpha > 3$ via the balanced score $S_b(\alpha)$ (piecewise affine in $b$), proving unique maximum block count $b = \lfloor m/q \rfloor$ whenever $q \le 7$, unbounded-multiplicity block-count coexistence at $(m,q,\alpha) = (72n,8,7/2)$ (where all $n+1$ counts $b = 8n,\dots,9n$ tie at $S_b = 2n$, $\max F = \frac{9}{2} - \frac{1}{2n}$, plus an earlier irrational tie at $(63,9)$, $\alpha_0 = (4+2\sqrt{7})/3$), and low-weight uniform locking for $0 < \alpha < 1/\lambda$.
2. **Unit Interval $[0,1]$ (`T01_AlgebraCore`, `T01_TwoThresholdSSB`, `T01_CompleteExt`, `T01_Closure`, `T01_GlobalLowWeight`, 99 source-declared public theorems and lemmas, plus analytic Section 4.5)**:
   - For $0<s\le2t-1$ and $t\le1$, let $N=\lfloor(1-t)/s\rfloor$. When $\alpha\ge1$, the triangular graph $G_N(\alpha)$ admits a symmetric maximizer for even $N=2r$. For odd $N=2k-1$ the critical weight is $\alpha_c(k)=(1+\sqrt{1+4/k})/2$, with $\alpha_c(1)=\varphi$. Lean proves uniqueness of the binned weights for $1\le\alpha<\alpha_c(k)$ and uniqueness up to reflection for $\alpha>\alpha_c(k)$. The manuscript derives the full segment of maximizers at equality and the derivative jump from the value formulas.
   - Below one, the Chebyshev spectrum $\beta_L=2\cos(L\pi/(2L+1))$ gives $Q_N\le1$ on the simplex for $0\le\alpha\le\beta_{N+1}$. Lean verifies the unrestricted maximum on $[\beta_3,1)$ for even $N\ge2$ and $[\beta_2,1)$ for odd $N\ge1$. For even $N\ge6$ ($m=r+1\ge4$), the re-entrant asymmetric interval is $(\alpha_{\mathrm{re}}(m),1)$. Lean establishes bounds on its lower endpoint, from which the manuscript deduces $\alpha_{\mathrm{re}}(m)\to\varphi^{-1}$. At $r=29$, $N=58$ and $\alpha=4/5$, the Lean theorem `skewed_kkt_counterexample_r29` verifies the simplex KKT conditions with nonpositive inactive scores and proves strict suboptimality. Direct rational evaluation gives the two inactive maxima $-3139/386005$ and $-7/386005$.
   - **Complete resolution across all $\alpha > 0$ (Section 4.5, analytic)**: For $0 < \alpha < \beta_{N+1}$, Theorem 4.7 proves the exact Borel maximum $1 - \frac{1-V}{1+R(1-V)}$ where $V = \max_{\Delta_{2N+2}} Q_N < 1$ and $R = \lfloor 1/s \rfloor + 1 - 2(N+1)$ (strictly exceeding $V$ iff $(2N+2)s \le 1$, with zero middle-gap charging when $R = 0$). Across every remaining band $\beta_{n+1} < \alpha < \beta_n$ ($1 \le n \le N$) and internal boundary $\alpha = \beta_n$ ($2 \le n \le N$), Theorem 4.8 classifies all optimal prefix lengths $(I+1, J+1)$ and energies in closed trigonometric form, establishing an infinite tower of first-order re-entrant asymmetric bubbles whenever $N - n$ is odd and $N - n > \cot^2(\frac{\pi}{4n+2})$ (recovering $n=1$, even $N \ge 6$, and extending to $n=2$, odd $N \ge 13$, etc.) with continuous zero-jump re-entry across every internal boundary $\beta_n$ ($2 \le n \le N$); Corollary 4.9 further shows that at every interior crossing $D_n(\alpha) = 0$, the set of all optimal binned weight profiles on $G_N(\alpha)$ is a single closed line segment joining the two mirror-image asymmetric endpoints through the symmetric midpoint.
3. **General Metric Spaces, Perturbed Circles, and Spheres (`T02_MetricCollapse`, `T02_SphereGreatCircle`, plus analytic Lemmas 2.7–2.8 & Theorems 2.11, 2.13)**:
   - A general inequality for measurable relations proves $I_{s,t,\alpha}(\mu) \le (1+\alpha)/2$ for $\alpha \ge 1$ whenever $(t,t,s)$-triples are forbidden ($t+s > 1$ on $[0,1]$, $2t+s > 1$ on $S^1$, $2t+s > 2\pi$ on geodesic $S^d$).
   - On perturbed odd circles ($s = 1/m$, $t = k/m + \varepsilon$, $m = 2k+1 \ge 5$, $0 < \varepsilon < 1/(2m)$), $\alpha \ge 1$ admits atomless two-arc Lebesgue maximizers alongside the antipodal dipole (with discontinuous drop $> 1/8$ for $\alpha \ge \varphi$), while for $0 < \alpha < 1$ finite $s$-separated configurations switch sharply at $\alpha = 1/m$ between the regular $m$-gon and regular $(m-1)$-gon (and finite-sampling merging yields the same exact optimal value over $\mathcal{P}(S^1)$).
   - On the unit sphere $S(E)$ of any real inner product space at the kissing boundary $2t+s = 2\pi$ ($0 < s < t < \pi$), every non-backtracking $t$-walk in an $s$-separated subset lies in a linear subspace of dimension at most $2$, the active support of every optimal weight vector on a finite $s$-separated configuration with support size $\ge 3$ and energy $> 1$ lies in a linear subspace of dimension at most $2$ (a single great circle when $\dim E \ge 2$), and whenever $\dim E \ge 2$ an explicit $3$-point great-circle configuration attains $2(\alpha+1)^2/(4\alpha+3) > 1$ iff $\alpha > 1/\sqrt{2}$. On compact spheres $S^d$ ($d \ge 2$), combining this finite collapse with the cell-pooling equality lemma (Lemma 2.8) proves **universal great-circle rigidity** (Theorem 2.11): whenever $`M := \max_{\mathcal{P}(S^d)} I_{s,t,\alpha} > 1`$, *every* global Borel maximizer $\mu \in \mathcal{P}(S^d)$ is purely finite atomic, $s$-separated, and supported on a single great circle, with exact high-energy onset $`M > 1 \iff \alpha > 1/\rho_\ast`$ determined explicitly by $h = 2\pi/s$ (while below $M = 1$, at $s = 2\pi/5$ an $8$-point square antiprism on $S^2$ strictly beats all great-circle configurations throughout $0 < \alpha < 3/16$).
   - **Complete all-$\alpha > 0$ resolution of $S^2$ at $h = 5$** (Theorem 2.13 & Remark 2.14, analytic): Combining the nine-point Tammes theorem of Schütte and van der Waerden (1951) with orthogonal punctured-pentagon realizations yields the complete phase diagram and complete Borel maximizer classification across four regimes ($P_4 \sqcup P_4 \to C_5 \sqcup K_2 \to C_5 \to P_3$), featuring the cubic transition $`\alpha_{\mathrm{sp}} \approx 0.2848`$ ($a^3 - 2a^2 + 4a - 1 = 0$), mixed atomic--diffuse equatorial-plus-polar maximizers throughout $`(\alpha_{\mathrm{sp}}, 1/2)`$ (explicitly attained by $18^\circ$ polar caps, e.g. $238/243$ at $\alpha = 4/9$), and a **second-order phase transition** at $\alpha = 1/2$ ($`M'_-(1/2) = M'_+(1/2) = 2/5`$, $`M''_-(1/2) = 32/25`$, $`M''_+(1/2) = 0`$). Remark 2.14 provides a self-contained elementary spherical-cap proof on $[3/8, 1/2)$ without external Tammes bounds.

---

## Repository Structure

```text
.
├── paper/
│   ├── main.tex                  # Complete AMS-style LaTeX manuscript (8 sections + Appendices A-B, 47 pages)
│   ├── references.bib            # 34 verified bibliographic entries
│   ├── main.pdf                  # Compiled publication PDF (v3.3, 47 pages)
│   ├── generate_figures.py       # Reproducible script generating Figures 1-4 (vector PDF and 240-DPI PNG)
│   └── figures/                  # Publication figures (fig1-fig4, .pdf and .png)
├── lean/
│   ├── lean-toolchain            # leanprover/lean4:v4.37.1
│   ├── lakefile.toml             # Mathlib4 v4.37.1 configuration (Lean package version 0.1.0; sources unchanged since v2.0)
│   ├── lake-manifest.json        # Pinned dependency revisions
│   ├── TheoremataNoctis.lean     # Root library importing all 11 modules
│   ├── TheoremataNoctis/         # 11 formalization modules (21,181 lines, 169 source-declared public theorems and lemmas)
│   │   ├── T01_AlgebraCore.lean
│   │   ├── T01_TwoThresholdSSB.lean
│   │   ├── T01_CompleteExt.lean
│   │   ├── T01_Closure.lean
│   │   ├── T01_GlobalLowWeight.lean
│   │   ├── T02_MetricCollapse.lean
│   │   ├── T02_ChebyshevCascade.lean
│   │   ├── T02_CoexistenceAndEven.lean
│   │   ├── T02_CircleBorelRigidity.lean
│   │   ├── T02_SphereGreatCircle.lean
│   │   └── T02_EvenCircleUnification.lean
│   ├── scripts/
│   │   └── audit_lean_theorem.py # Automated hygiene, lake build, and #print axioms auditor
│   └── verification_log.txt      # Condensed build output, SHA-256 digests and all 169 named axiom results
├── verify/
│   ├── verify_T01.py             # Standalone zero-dependency numerical verification for T01 (9 suites)
│   └── verify_T02.py             # Standalone zero-dependency numerical verification for T02 (10 suites, 61,578 checks)
├── CITATION.cff                  # Archive release metadata (version 3.3.0)
└── LICENSE                       # MIT license text for code (see License section for CC BY 4.0 manuscript/figures)
```

---

## Verification & Reproduction Instructions

### 1. Machine-Checked Lean 4 Proof Verification (Lean 4.37.1 / Mathlib4 v4.37.1)

Requires [elan](https://github.com/leanprover/elan) (`lake` on `PATH`). Note that `lean/lakefile.toml` keeps Lean package version `0.1.0` because all 11 Lean source modules have remained byte-identical since archive release v2.0, while the manuscript and verification archive is at release `3.3.0`. Run from the `lean/` directory:

```bash
cd lean
lake exe cache get
lake build TheoremataNoctis
python scripts/audit_lean_theorem.py --all
```

The auditor scans the 11 modules for public theorem and lemma names declared in source. The root import file is excluded from these counts.

| Sources | Modules | Lines | Named theorems and lemmas |
| --- | ---: | ---: | ---: |
| T01 | 5 | 8,708 | 99 |
| T02 | 6 | 12,473 | 70 |
| Total | 11 | 21,181 | 169 |

- **Source scan.** The scan found no `sorry`, `admit`, custom `axiom`, `unsafe`, `implemented_by`, `native_decide` or `sorryAx`.
- **Recorded build.** `lake build TheoremataNoctis` exited with code 0. The 31 distinct warnings concern legacy module imports. The build had no proof, tactic or linter warnings.
- **Axiom dependencies.** `--all` issues `#print axioms` for each of the 169 names discovered in source. All 169 results use only `propext`, `Classical.choice` and `Quot.sound`. The script does not enumerate generated lemmas or other constants in the compiled environment.
- **Archive record.** [`lean/verification_log.txt`](lean/verification_log.txt) lists pinned dependencies, the SHA-256 digests of all 16 build and audit inputs, condensed build output and the complete set of 169 named axiom results.

### Reading the Lean references

Section 7 and Table 2 map the mathematical statements to the formal results used in their proofs. An individual citation covers the hypotheses and conclusion of the named Lean declaration.

- **Circles.** The finite-graph results in Theorems 6.5 and 6.7(ii) include exact differences of coefficients of $\alpha$ for specific competing profiles. The paper uses Danskin's theorem to identify one-sided derivatives. It also supplies the polygon geometry, limits and Taylor expansions. Proposition 6.9 and Theorem 6.10 are proved analytically.
- **Intervals.** Theorems 4.7 and 4.8 and Corollary 4.9 are analytic, including the additional low-weight band crossings, closed crossing segments, positive interior jumps and zero jumps at internal band boundaries ($2 \le n \le N$).
- **Spheres.** The great-circle collapse in Theorem 2.10(iii) is formalized for finite separated configurations. The manuscript proves Lemmas 2.7–2.8 and uses them in Theorems 2.11 and 2.13 to treat general Borel maximizers, determine the exact onset of $M>1$, and classify all maximizers and phase transitions on $S^2$ at $h=5$ (with Remark 2.14 providing a self-contained elementary cap proof on $[3/8, 1/2)$).

### 2. Independent Zero-Dependency Numerical Verification (Python 3.10+)

Both scripts use only the Python standard library. Run from the repository root with assertions enabled (omit `-O` and `-OO`).

```bash
python verify/verify_T01.py
python verify/verify_T02.py
```

- **T01 (9 suites).** Suite 8 checks the skewed KKT example with rational arithmetic. Suite 9 compares the middle-gap formula with the enlarged system at 36 floating-point inputs and 36 additional rational inputs, including the equality case $(2N+2)s=1$, verifies the Corollary 4.9 crossing segments across four crossings (with exact rational root brackets for `(6,1)` and `(15,2)`), and runs 155 floating-point prefix comparisons, the $N=15$ tie and finite differences at $\beta_2$.
- **T02 (10 suites, 61,578 checks).** Suites 7 and 8 use integer distances on a grid of size $20m$ and rational weights in 16 odd and 8 even lattice controls. Each control checks equality at zero displacement and strict loss after shifting bin 0 by $1/(10m)$. At $`\alpha_\ast`$ the script compares the two rational coefficients of $P_s+\alpha P_t$ separately. Suite 10 checks the full edge sets of the sampled great-circle paths and cycles in rational turns, the exact $(14,3,4)$ circulant supports, selected identities and examples from Theorem 2.13 on $S^2$ at $h = 5$ (exact $\mathbb{Q}(\sqrt{5})$ arithmetic for all $28$ pairs of the orthogonal $P_4 \sqcup P_4$ configuration, all $52$ forest partitions on $\le 8$ vertices across $10$ rationals, exact cubic root bracket $`\alpha_{\mathrm{sp}}`$, $18^\circ$ polar-cap turn inequalities, exact second-order contact identity $2(1-2a)^2/(5(7-9a))$, and Remark 2.14's self-contained $\le 10$-vertex forest bound on $[3/8, 1/2)$), and the Theorem 6.10 general circulant classification (brute-force enumeration of all $2^m-1$ subsets for $6 \le m \le 13$, closed $S_b$ identity and $q \le 7$ uniqueness across $6 \le m \le 60$, the $(72n,8,7/2)$ unbounded coexistence family for $n = 1,\dots,25$, the $(63,9)$ irrational bracket, and low-weight uniform locking).

Random sampling, numerical optimization and trigonometric comparisons use floating point. The checks cover the specified cases.

### 3. Rebuilding the Figures and LaTeX Manuscript

Figures require `numpy` and `matplotlib` (outputs both vector `.pdf` and 240-DPI `.png` previews in `paper/figures/`); manuscript compilation uses `tectonic` (or `pdflatex` + `bibtex`). Run from the `paper/` directory:

```bash
cd paper
python generate_figures.py
tectonic -X compile main.tex
```

---

## Archival Preprint & Citation

The permanent archival release (v3.3.0) is hosted on CERN Zenodo:

- **Version 3.3.0 DOI**: [10.5281/zenodo.25742794](https://doi.org/10.5281/zenodo.25742794)
- **All-Versions Concept DOI**: [10.5281/zenodo.25742793](https://doi.org/10.5281/zenodo.25742793)
- **Author**: Zijian Zeng ([ORCID: 0009-0003-9977-8049](https://orcid.org/0009-0003-9977-8049))

```bibtex
@misc{zeng_2026_25742794,
  author       = {Zeng, Zijian},
  title        = {Maximizers of Two-Threshold Distance Energies on the Interval, the Circle, and Spheres},
  month        = dec,
  year         = 2026,
  publisher    = {Zenodo},
  version      = {3.3.0},
  doi          = {10.5281/zenodo.25742794},
  url          = {https://doi.org/10.5281/zenodo.25742794}
}
```

---

## License

- **Code (`lean/`, `verify/`, `paper/generate_figures.py`)**: MIT License (full text in [`LICENSE`](LICENSE)).
- **Manuscript, Bibliography, and Figures (`paper/main.tex`, `paper/references.bib`, `paper/main.pdf`, `paper/figures/*.pdf`, `paper/figures/*.png`)**: Creative Commons Attribution 4.0 International (CC BY 4.0).
