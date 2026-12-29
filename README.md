<div align="center">

# Maximizers of Two-Threshold Distance Energies<br>on the Interval, the Circle, and Spheres

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25742794.svg)](https://doi.org/10.5281/zenodo.25742794)
[![Interactive Atlas](https://img.shields.io/badge/Interactive%20Atlas-Launch%20Web%20App-4d1e4f?style=flat)](https://zijian-zeng567.github.io/two-threshold-distance-energies/)
[![Python & Ledger CI](https://github.com/Zijian-Zeng567/two-threshold-distance-energies/actions/workflows/verify.yml/badge.svg)](https://github.com/Zijian-Zeng567/two-threshold-distance-energies/actions/workflows/verify.yml)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0003--9977--8049-A6CE39?logo=orcid&logoColor=white)](https://orcid.org/0009-0003-9977-8049)
[![Lean 4](https://img.shields.io/badge/Lean-4.37.1%20%7C%20169%20Decls%20%7C%200%20sorry-0e7c66)](lean/verification_log.txt)
[![License](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0-526178)](LICENSE)

**Zijian Zeng** · *Independent Researcher*  
**47-Page Preprint (v3.3.0)** · **11 Lean 4 Modules (21,181 Lines, 0 `sorry`)** · **61,578+ Verified Checks**

[Interactive Phase-Transition Atlas](https://zijian-zeng567.github.io/two-threshold-distance-energies/) · [47-Page PDF (`paper/main.pdf`)](paper/main.pdf) · [CERN Zenodo Archive](https://doi.org/10.5281/zenodo.25742794) · [Lean 4 Axiom Log](lean/verification_log.txt)

</div>

---

## Overview

*Intuitively:* distribute probability mass on an interval, a circle, or a sphere so that two independent random points $`X, Y \sim \mu`$ land at least distance $`s`$ apart as often as possible, earning an extra reward $`\alpha > 0`$ whenever they land at least distance $`t \ge s`$ apart.

Formally, on any nonempty compact metric space $`(X, d)`$ with thresholds $`0 < s \le t`$ and coupling weight $`\alpha > 0`$, we maximize the two-threshold indicator distance energy

$$
I_{s,t,\alpha}(\mu) := (\mu \otimes \mu)\lbrace d(x,y) \ge s \rbrace + \alpha\,(\mu \otimes \mu)\lbrace d(x,y) \ge t \rbrace
$$

over all Borel probability measures $`\mu \in \mathcal{P}(X)`$.

### Publication Figures at a Glance

<table>
  <tr>
    <td width="50%" align="center">
      <img src="paper/figures/fig1_interval_phase_diagram.png" alt="Interval phase diagram" width="100%"/><br>
      <sub><b>Figure 1.</b> Unit interval [0,1]: metallic-ratio symmetry breaking &amp; re-entrant bubbles.</sub>
    </td>
    <td width="50%" align="center">
      <img src="paper/figures/fig2_star_folding_and_rigidity.png" alt="Star-polygon folding and rigidity" width="100%"/><br>
      <sub><b>Figure 2.</b> Circle S¹: three-edge atomic rigidity lock vs. atomless two-arc collapse.</sub>
    </td>
  </tr>
  <tr>
    <td width="50%" align="center">
      <img src="paper/figures/fig3_circle_cascade_and_latent_heat.png" alt="Chebyshev path cascade" width="100%"/><br>
      <sub><b>Figure 3.</b> Odd circle Chebyshev cascade skipping P<sub>m−1</sub> &amp; positive slope jumps.</sub>
    </td>
    <td width="50%" align="center">
      <img src="paper/figures/fig4_coexistence_polytopes_and_even.png" alt="Coexistence polytopes and even unification" width="100%"/><br>
      <sub><b>Figure 4.</b> Coexistence polytopes &amp; even-m prism / Möbius ladder unification.</sub>
    </td>
  </tr>
</table>

---

## Main Results

| Geometry | Paper Section | Key Classification &amp; Phenomena | Verification |
| :--- | :---: | :--- | :---: |
| **Odd Circle $`S^1`$** ($`2t+s=1`$, $`m=2k+1\ge 5`$) | §§5–6.4 | Zero-loss star-polygon folding onto $`C_m`$ &amp; three-edge chain lock **every** Borel maximizer for all $`\alpha > 0`$ to a uniquely rotated regular $`m`$-gon ($`\exists!\,\rho \in [0,1)`$). Crossing $`\alpha_\ast(m) = (2\cos(2\pi/m))^{-1}`$ skips $`P_{m-1}`$ directly to $`P_{m-2}`$ and cascades via $`\alpha_r = (2\cos(2\pi/(r+1)))^{-1}`$ to $`P_3`$ for $`\alpha > \varphi`$, with explicit coexistence polytopes and positive slope jumps. | **Lean 4 (0 `sorry`)** + Analytic |
| **Even Circle $`S^1`$** ($`2t+s=1-\frac{1}{2k}`$, $`k\ge 3`$) | §6.5 | Folded graph is $`G_{2k} = \mathrm{Cay}(\mathbb{Z}/(2k)\mathbb{Z}, \{k-1,k,k+1\})`$ (prism $`C_k \square K_2`$ for odd $`k`$, Möbius ladder $`M_{2k}`$ for even $`k`$). Antipodal decomposition reduces $`0 < \alpha < 1`$ to $`C_k`$ at $`\beta = \alpha/(1-\alpha)`$; for $`k \ge 5`$, universal slope jump $`1/16`$ at $`\alpha = 1`$ enters $`k`$ uniform 4-cycles, with 4-edge chains locking unique $`\rho`$ for all $`\alpha > 0`$. | **Lean 4 (0 `sorry`)** + Analytic |
| **Higher-Degree Circulants** ($`H_{m,q}`$, $`2q+1<m`$) | §6.6 | **Prop. 6.9:** Single-offset locking holds iff active directed $`+1, +q`$ arcs $`D(w)`$ are strongly connected for every finite maximizer; coprime $`(14,3,4)`$ has 21 optimal 6-supports (max $`145/38`$) obstructing any fixed contiguous cyclic ordering. **Thm. 6.10:** Complete $`\alpha > 3`$ classification &amp; universal locking via balanced score $`S_b(\alpha)`$ (piecewise affine in $`b`$): unique $`b = \lfloor m/q \rfloor`$ for $`q \le 7`$, **unbounded $`(n+1)`$-way block-count coexistence** at $`(72n, 8, 7/2)`$ ($`S_b = 2n`$, $`\max F = \frac{9}{2} - \frac{1}{2n}`$; earlier irrational tie at $`(63,9)`$, $`\alpha_0 = (4+2\sqrt{7})/3`$), plus low-weight uniform locking for $`0 < \alpha < 1/\lambda`$. | Analytic + **Python Suite 10** |
| **Unit Interval $`[0,1]`$** ($`0 < s \le 2t-1`$, all $`\alpha > 0`$) | §§3–4 | Folded triangular graph $`G_N(\alpha)`$ ($`N = \lfloor (1-t)/s \rfloor`$): for $`\alpha \ge 1`$, even $`N`$ locks reflection symmetry while odd $`N=2k-1`$ breaks symmetry at metallic ratios $`\alpha_c(k) = (1+\sqrt{1+4/k})/2`$ ($`\alpha_c(1)=\varphi`$). Below 1, anti-triangular Chebyshev spectrum $`\beta_L = 2\cos(\frac{L\pi}{2L+1})`$ yields exact middle-gap formula $`1 - \frac{1-V}{1+R(1-V)}`$ on $`0 < \alpha < \beta_{N+1}`$ (Thm. 4.7), an **infinite tower of first-order re-entrant asymmetric bubbles** whenever $`N-n`$ is odd and $`N-n > \cot^2(\frac{\pi}{4n+2})`$ (starting at even $`N \ge 6`$ and odd $`N \ge 13`$) with zero-jump re-entry at $`\beta_n`$ and closed crossing segments (Thm. 4.8, Cor. 4.9), plus a Lean-verified skewed KKT counterexample at $`r=29, N=58, \alpha=4/5`$. | **Lean 4 (0 `sorry`)** + Analytic |
| **Metric Spaces &amp; Perturbed $`S^1`$** | §§2.1–2.3 | Forbidden $`(t,t,s)`$-triples force $`I_{s,t,\alpha}(\mu) \le (1+\alpha)/2`$ for $`\alpha \ge 1`$. On perturbed odd circles ($`2t+s > 1`$), atomless two-arc Lebesgue maximizers appear alongside the dipole (discontinuous drop $`> 1/8`$ for $`\alpha \ge \varphi`$), while $`0 < \alpha < 1`$ switches sharply at $`\alpha = 1/m`$. | **Lean 4 (0 `sorry`)** + Analytic |
| **Compact Spheres $`S^d`$** ($`2t+s = 2\pi`$) | §2.4 | **Thm. 2.10 &amp; 2.11:** Hilbert-sphere identity $`u+w = (2\cos t)v`$ + cell-pooling equality lemma (Lem. 2.8) prove **universal great-circle rigidity**: whenever $`M > 1 \iff \alpha > 1/\rho_\ast`$, *every* global Borel maximizer on $`S^d`$ is finite atomic, $`s`$-separated, and supported on a single great circle (while below $`M=1`$, an 8-point square antiprism on $`S^2`$ strictly beats all great circles on $`0 < \alpha < 3/16`$). | **Lean 4 (0 `sorry`)** + Analytic |
| **Complete $`S^2`$, $`h=5`$** ($`s=\frac{2\pi}{5}, t=\frac{4\pi}{5}`$) | §2.4 (Thm. 2.13) | Via Schütte–van der Waerden (1951) 9-point Tammes bound + orthogonal punctured pentagons: complete all-$`\alpha > 0`$ phase diagram &amp; Borel classification across four regimes ($`P_4 \sqcup P_4 \to C_5 \sqcup K_2 \to C_5 \to P_3`$), cubic transition $`\alpha_{\mathrm{sp}} \approx 0.2848`$ ($`a^3 - 2a^2 + 4a - 1 = 0`$), **mixed atomic–diffuse polar maximizers** on $`(\alpha_{\mathrm{sp}}, 1/2)`$ (attained by 18° polar caps, e.g. $`238/243`$ at $`\alpha=4/9`$), and a **second-order phase transition** at $`\alpha = 1/2`$ ($`M'_-(1/2) = M'_+(1/2) = 2/5`$, $`M''_-(1/2) = 32/25`$, $`M''_+(1/2) = 0`$). Remark 2.14 gives a self-contained elementary cap proof on $`[3/8, 1/2)`$. | Analytic + **Python Suite 10C** |

---

## Repository Structure

```text
.
├── .github/workflows/
│   └── verify.yml                # GitHub Actions CI: Python suites (rational & numerical) + Lean SHA-256/hygiene ledger
├── docs/
│   └── index.html                # Interactive bilingual phase-transition atlas (GitHub Pages)
├── paper/
│   ├── main.tex                  # Complete AMS-style LaTeX manuscript (8 sections + Appendices A-B, 47 pages)
│   ├── references.bib            # 34 verified bibliographic entries
│   ├── main.pdf                  # Compiled publication PDF (v3.3.0, 47 pages)
│   ├── generate_figures.py       # Reproducible script generating Figures 1-4 (vector PDF and 240-DPI PNG)
│   └── figures/                  # Publication figures (fig1-fig4, .pdf and .png)
├── lean/
│   ├── lean-toolchain            # leanprover/lean4:v4.37.1
│   ├── lakefile.toml             # Mathlib4 v4.37.1 configuration (Lean package version 0.1.0; unchanged since v2.0)
│   ├── lake-manifest.json        # Pinned dependency revisions
│   ├── TheoremataNoctis.lean     # Root library importing all 11 modules
│   ├── TheoremataNoctis/         # 11 formalization modules (21,181 lines, 169 public theorems and lemmas)
│   ├── scripts/
│   │   └── audit_lean_theorem.py # Automated hygiene, lake build, and #print axioms auditor
│   └── verification_log.txt      # Condensed build output, SHA-256 digests and all 169 named axiom results
├── verify/
│   ├── verify_T01.py             # Standalone zero-dependency numerical verification for T01 (9 suites)
│   └── verify_T02.py             # Standalone zero-dependency numerical verification for T02 (10 suites, 61,578 checks)
├── CITATION.cff                  # Machine-readable citation metadata (v3.3.0, DOI: 10.5281/zenodo.25742794)
└── LICENSE                       # MIT (code) / CC BY 4.0 (manuscript & figures)
```

---

## Verification & Reproduction

### 1. Machine-Checked Lean 4 Verification (Lean 4.37.1 / Mathlib4 v4.37.1)

Requires [elan](https://github.com/leanprover/elan) (`lake` on `PATH`). Run from `lean/`:

```bash
cd lean
lake exe cache get
lake build TheoremataNoctis
python scripts/audit_lean_theorem.py --all
```

| Track | Modules | Physical Lines | Named Public Theorems &amp; Lemmas | Axioms |
| :--- | ---: | ---: | ---: | :--- |
| Interval (`T01_*`) | 5 | 8,708 | 99 | `propext`, `Classical.choice`, `Quot.sound` |
| Circle, Metric &amp; Sphere (`T02_*`) | 6 | 12,473 | 70 | `propext`, `Classical.choice`, `Quot.sound` |
| **Total** | **11** | **21,181** | **169 (0 `sorry`)** | **Standard axioms only** |

- **Scope discipline (Section 7 &amp; Table 2):** Every Lean citation covers the exact formalized statement. Analytic extensions proved in the manuscript (Danskin derivatives, polygon geometry/limits, Lemmas 2.7–2.8, Theorems 2.11 &amp; 2.13, Remark 2.14, Theorems 4.7–4.8, Corollary 4.9, Proposition 6.9, and Theorem 6.10) are explicitly distinguished from formalized declarations. Full SHA-256 digests and all 169 `#print axioms` results are archived in [`lean/verification_log.txt`](lean/verification_log.txt).

### 2. Independent Zero-Dependency Python Verification (Python 3.10+)

Uses only the Python standard library; run with assertions enabled (omit `-O` and `-OO`):

```bash
python verify/verify_T01.py
python verify/verify_T02.py
```

- **`verify_T01.py` (9 suites):** Exact rational KKT verification for the $`r=29`$ counterexample, middle-gap formula across 36 floating-point and 36 exact rational cases, Corollary 4.9 crossing segments and root brackets, and 155 low-weight prefix KKT comparisons.
- **`verify_T02.py` (10 suites, 61,578 counted checks):** Exact integer-grid lattice rigidity controls, rational-turn great-circle edge sets, exact $`(14,3,4)`$ 21-support check, selected identities and examples from Theorem 2.13 on $`S^2`$ at $`h=5`$ (exact $`\mathbb{Q}(\sqrt{5})`$ 28-pair $`P_4 \sqcup P_4`$ geometry, all 52 forest partitions on $`\le 8`$ vertices across 10 rationals, cubic root bracket $`\alpha_{\mathrm{sp}}`$, 18° polar-cap turn inequalities, second-order contact identity $`2(1-2a)^2/(5(7-9a))`$, Remark 2.14 $`\le 10`$-vertex bound), and Theorem 6.10 general circulants (brute-force $`2^m-1`$ subset enumeration for $`6 \le m \le 13`$, $`S_b`$ &amp; $`q \le 7`$ across $`6 \le m \le 60`$, $`(72n,8,7/2)`$ tie family for $`n = 1,\dots,25`$, $`(63,9)`$ irrational bracket, and low-weight locking).

### 3. Rebuilding the Figures and LaTeX Manuscript

```bash
cd paper
python generate_figures.py   # requires numpy, matplotlib
tectonic -X compile main.tex # or pdflatex + bibtex
```

---

## Archival Preprint & Citation

The permanent archival release (v3.3.0) is hosted on CERN Zenodo and indexed in OpenAIRE:

- **Version 3.3.0 DOI:** [10.5281/zenodo.25742794](https://doi.org/10.5281/zenodo.25742794)
- **All-Versions Concept DOI:** [10.5281/zenodo.25742793](https://doi.org/10.5281/zenodo.25742793)
- **Author:** Zijian Zeng ([ORCID: 0009-0003-9977-8049](https://orcid.org/0009-0003-9977-8049))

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

## AI Assistance & Verification Disclosure

Large language models were used as drafting, numerical-exploration, and Lean 4 tactic-search assistants during proof engineering, code generation, and presentation of the companion atlas. All mathematical statements, proof structures, literature attributions, and formalization boundaries were audited by the author. Every claim cited as Lean-verified is independently checked by the Lean 4.37.1 kernel (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only; 16-file SHA-256 ledger and zero-sorry hygiene verified in CI via [`lean/verification_log.txt`](lean/verification_log.txt)), and the analytic extensions are backed by standalone zero-dependency Python verification suites (combining exact rational/combinatorial checks and numerical stress tests) run automatically in CI ([`verify/`](verify/)).

---

## License

- **Code (`lean/`, `verify/`, `paper/generate_figures.py`, `docs/`):** MIT License (full text in [`LICENSE`](LICENSE)).
- **Manuscript, Bibliography, and Figures (`paper/main.tex`, `paper/references.bib`, `paper/main.pdf`, `paper/figures/*`):** Creative Commons Attribution 4.0 International (CC BY 4.0).
