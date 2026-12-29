import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-!
# Theoremata Noctis — T02 Module 2: Exact Chebyshev Path Cascade on the Cycle `C_m`
## Zero-Matrix-Spectrum Proof via Explicit Discrete Fourier/Sine Orthogonality & 3-Line Cauchy–Schwarz
## Covers:
- Cycle & Path quadratic energies `F_cycle m α w` and `F_path r α w`;
- Disconnected-Path Convexity Collapse Lemma (`α > 1/2`) and `P_3 > P_2` by `1/8` (ruling out `P_2` maximizers;
  universal `|supp(w)| ≥ 3` for all `C_m` maximizers is established in Module 4);
- Exact Chebyshev tridiagonal solution `u_path_trig`, closed-form `S_path_trig`, tetrahedral limit
  `S_r(1/2) = Nat.choose (r + 2) 3`, and explicit rational closed forms for `r = 2, 3, 4`;
- Crown-jewel trigonometric difference identity `S_s - S_{s-1} = tan((s+1)θ/2) tan(sθ/2) / (2α - 1)`;
- Explicit discrete Fourier (`C_m`) and discrete sine (`P_s`) Parseval diagonalizations;
- Complete Global Phase Diagram for ALL `m ≥ 5` and ALL `α > 0`:
  `C_m` unique on `(0, α_ssb m)`, exact triple point `V(C_m) = V(P_{m-1}) = V(P_{m-2})` skipping `P_{m-1}`
  with ZERO phase width, symmetric `P_r` cascade on `(α_{r+1}, α_r)` (`4 ≤ r ≤ m - 2`),
  and immortal `P_3` terminal phase on `(φ, ∞)`!

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, standard axioms only.
-/

namespace TheoremataNoctis.T02

open scoped BigOperators Classical

/-! =========================================================================
    PART 1: CYCLE & PATH QUADRATIC ENERGIES, UNIFORM STATE, & `P_3 > P_2`
    ========================================================================= -/

/-- Cycle graph `C_m` quadratic energy `F_cycle m α w = 1 - ∑ w_i^2 + 2 α ∑ w_i w_{i+1 mod m}`
    (valid without double-counting for all `m ≥ 3`). -/
noncomputable def F_cycle (m : ℕ) (α : ℝ) (w : Fin m → ℝ) : ℝ :=
  1 - ∑ i : Fin m, (w i) ^ 2 +
    2 * α * ∑ i : Fin m, w i * w ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩

/-- Path graph `P_r` quadratic energy `F_path r α w = 1 - ∑ w_i^2 + 2 α ∑_{i < r-1} w_i w_{i+1}`. -/
noncomputable def F_path (r : ℕ) (α : ℝ) (w : Fin r → ℝ) : ℝ :=
  1 - ∑ i : Fin r, (w i) ^ 2 +
    2 * α * ∑ i : Fin r, if h : i.val + 1 < r then w i * w ⟨i.val + 1, h⟩ else 0

/-- Critical Chebyshev path thresholds `α_path r := 1 / (2 cos(2π / (r + 1)))`. -/
noncomputable def α_path (r : ℕ) : ℝ :=
  1 / (2 * Real.cos (2 * Real.pi / ((r + 1 : ℕ) : ℝ)))

/-- Symmetry-breaking threshold on `C_m`: `α_ssb m := 1 / (2 cos(2π / m))`. -/
noncomputable def α_ssb (m : ℕ) : ℝ :=
  1 / (2 * Real.cos (2 * Real.pi / (m : ℝ)))

/-- Golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def φ_gold : ℝ := (1 + Real.sqrt 5) / 2

lemma α_ssb_eq_α_path_pred (m : ℕ) (hm : 1 ≤ m) : α_ssb m = α_path (m - 1) := by
  unfold α_ssb α_path
  have : m - 1 + 1 = m := by omega
  rw [this]

lemma α_path_four_eq_φ : α_path 4 = φ_gold := by
  unfold α_path φ_gold
  have hcos : Real.cos (2 * Real.pi / ((4 + 1 : ℕ) : ℝ)) = (Real.sqrt 5 - 1) / 4 := by
    have h1 : (2 * Real.pi / ((4 + 1 : ℕ) : ℝ)) = 2 * (Real.pi / 5) := by push_cast; ring
    rw [h1, Real.cos_two_mul, Real.cos_pi_div_five]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  rw [hcos]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne1 : (Real.sqrt 5 - 1) ≠ 0 := by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
  field_simp [hne1]
  nlinarith

lemma α_path_five_eq_one : α_path 5 = 1 := by
  unfold α_path
  have h1 : (2 * Real.pi / ((5 + 1 : ℕ) : ℝ)) = Real.pi / 3 := by push_cast; ring
  rw [h1, Real.cos_pi_div_three]; norm_num

lemma α_path_pos (r : ℕ) (hr : 4 ≤ r) : 1 / 2 < α_path r := by
  unfold α_path
  have hpi := Real.pi_pos
  have hr5 : (5 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ r + 1)
  have hpos_arg : 0 < 2 * Real.pi / ((r + 1 : ℕ) : ℝ) := by positivity
  have hlt_half : 2 * Real.pi / ((r + 1 : ℕ) : ℝ) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  have hcos_pos : 0 < Real.cos (2 * Real.pi / ((r + 1 : ℕ) : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt_half⟩
  have hcos_lt1 : Real.cos (2 * Real.pi / ((r + 1 : ℕ) : ℝ)) < 1 := by
    have hlt := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hpos_arg.le, by linarith⟩ hpos_arg
    simpa [Real.cos_zero] using hlt
  rw [div_lt_div_iff₀ two_pos (by positivity)]
  linarith

lemma α_path_strictAnti (r : ℕ) (hr : 4 ≤ r) : α_path (r + 1) < α_path r := by
  unfold α_path
  have hpi := Real.pi_pos
  have hr5 : (5 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ r + 1)
  have hlt_arg : 2 * Real.pi / ((r + 2 : ℕ) : ℝ) < 2 * Real.pi / ((r + 1 : ℕ) : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast; nlinarith
  have hlt_half : 2 * Real.pi / ((r + 1 : ℕ) : ℝ) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  have hcos_lt : Real.cos (2 * Real.pi / ((r + 1 : ℕ) : ℝ)) <
      Real.cos (2 * Real.pi / ((r + 2 : ℕ) : ℝ)) :=
    Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩ hlt_arg
  have hcos_pos : 0 < Real.cos (2 * Real.pi / ((r + 1 : ℕ) : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [show (0 : ℝ) < 2 * Real.pi / ((r + 1 : ℕ) : ℝ) by positivity], hlt_half⟩
  have hcos_pos2 : 0 < Real.cos (2 * Real.pi / ((r + 2 : ℕ) : ℝ)) := lt_trans hcos_pos hcos_lt
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- **Theorem T02-B1 (Uniform Cycle Value)**:
    For every `m ≥ 1` (representing the simple cycle `C_m` when `m ≥ 3`), the uniform weight `1/m`
    achieves `F_cycle m α (1/m) = 1 + (2α - 1)/m`. -/
theorem F_cycle_uniform (m : ℕ) (hm : 1 ≤ m) (α : ℝ) :
    F_cycle m α (fun _ => 1 / (m : ℝ)) = 1 + (2 * α - 1) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  unfold F_cycle
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm_pos.ne']; ring

/-- **Theorem T02-B2 (`P_2` Exact Bound & Universal `P_3 > P_2` by `1/8`)**:
    On `P_2`, `F_path 2 α w ≤ (1 + α) / 2` for all `w_0 + w_1 = 1` and `α ≥ -1`; on `P_3`, `(1/4, 1/2, 1/4)`
    achieves `5/8 + α/2 = (1 + α)/2 + 1/8 > (1 + α)/2` for EVERY `α : ℝ`! -/
theorem F_path_two_le_and_three_beats (α : ℝ) (hα : -1 ≤ α) :
    (∀ w : Fin 2 → ℝ, w 0 + w 1 = 1 → F_path 2 α w ≤ (1 + α) / 2) ∧
    (F_path 3 α ![1 / 4, 1 / 2, 1 / 4] = (1 + α) / 2 + 1 / 8) := by
  constructor
  · intro w hw
    unfold F_path
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.reduceAdd, Nat.one_lt_ofNat,
      ↓reduceDIte, lt_self_iff_false, add_zero]
    change 1 - (w 0 ^ 2 + w 1 ^ 2) + 2 * α * (w 0 * w 1) ≤ (1 + α) / 2
    have hsq : 0 ≤ (1 + α) / 2 * (w 0 - w 1) ^ 2 := by
      have : 0 ≤ (1 + α) / 2 := by linarith
      positivity
    have hid : (1 + α) / 2 - (1 - (w 0 ^ 2 + w 1 ^ 2) + 2 * α * (w 0 * w 1)) =
        (1 + α) / 2 * (w 0 - w 1) ^ 2 + ((w 0 + w 1) ^ 2 - 1) * ((1 - α) / 2) := by ring
    rw [hw, one_pow, sub_self, zero_mul, add_zero] at hid
    linarith
  · unfold F_path
    simp [Fin.sum_univ_three]
    ring

/-! =========================================================================
    PART 2: DISCONNECTED-PATH CONVEXITY COLLAPSE LEMMA (`α > 1/2`)
    ========================================================================= -/

/-- **Theorem T02-B3 (Disconnected-Path Convexity Collapse Lemma)**:
    If `w = wA + wB` is a disjoint-support split of `w` on `C_m` with NO cycle edge between
    `supp(wA)` and `supp(wB)`, positive block masses `MA, MB > 0` (`MA + MB = 1`), and
    `F_cycle m α w > 1`, then strictly `F_cycle m α w < max (F_cycle m α (wA / MA)) (F_cycle m α (wB / MB))`! -/
theorem F_cycle_disconnected_collapse (m : ℕ) (α : ℝ) (w wA wB : Fin m → ℝ)
    (hsplit : ∀ i, w i = wA i + wB i)
    (hdisj : ∀ i, wA i = 0 ∨ wB i = 0)
    (hno_edge : ∀ i : Fin m,
      wA i * wB ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩ = 0 ∧
      wB i * wA ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩ = 0)
    (MA MB : ℝ) (hMA : 0 < MA) (hMB : 0 < MB) (hM1 : MA + MB = 1)
    (hFgt1 : 1 < F_cycle m α w) :
    F_cycle m α w <
      max (F_cycle m α (fun i => wA i / MA)) (F_cycle m α (fun i => wB i / MB)) := by
  let uA : Fin m → ℝ := fun i => wA i / MA
  let uB : Fin m → ℝ := fun i => wB i / MB
  let QA : ℝ := 1 - F_cycle m α uA
  let QB : ℝ := 1 - F_cycle m α uB
  have hQ_decomp : 1 - F_cycle m α w = MA ^ 2 * QA + MB ^ 2 * QB := by
    dsimp [QA, QB, uA, uB]
    unfold F_cycle
    have hsq : ∑ i : Fin m, (w i) ^ 2 =
        MA ^ 2 * (∑ i : Fin m, (wA i / MA) ^ 2) + MB ^ 2 * (∑ i : Fin m, (wB i / MB) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsplit i]
      rcases hdisj i with h0 | h0 <;> (rw [h0]; field_simp [hMA.ne', hMB.ne']; ring)
    have hcross : ∑ i : Fin m, w i * w ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩ =
        MA ^ 2 * (∑ i : Fin m, (wA i / MA) * (wA ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩ / MA)) +
        MB ^ 2 * (∑ i : Fin m, (wB i / MB) * (wB ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩ / MB)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsplit i, hsplit ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩]
      have ⟨he1, he2⟩ := hno_edge i
      have h1 : MA ^ 2 * (wA i / MA * (wA ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩ / MA)) =
          wA i * wA ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩ := by field_simp [hMA.ne']
      have h2 : MB ^ 2 * (wB i / MB * (wB ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩ / MB)) =
          wB i * wB ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩ := by field_simp [hMB.ne']
      rw [h1, h2]; linarith
    rw [hsq, hcross]; ring
  have hMsq_lt : MA ^ 2 + MB ^ 2 < 1 := by nlinarith
  have hQmin_neg : min QA QB < 0 := by
    have hle : (MA ^ 2 + MB ^ 2) * min QA QB ≤ MA ^ 2 * QA + MB ^ 2 * QB := by
      have h1 : MA ^ 2 * min QA QB ≤ MA ^ 2 * QA := mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
      have h2 : MB ^ 2 * min QA QB ≤ MB ^ 2 * QB := mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
      linarith
    have hpos : 0 < MA ^ 2 + MB ^ 2 := by positivity
    nlinarith
  have hlt : 1 - max (F_cycle m α uA) (F_cycle m α uB) < 1 - F_cycle m α w := by
    have hmax_eq : 1 - max (F_cycle m α uA) (F_cycle m α uB) = min QA QB := by
      dsimp [QA, QB]; rcases le_total (F_cycle m α uA) (F_cycle m α uB) with h | h
      · rw [max_eq_right h, min_eq_right (by linarith)]
      · rw [max_eq_left h, min_eq_left (by linarith)]
    rw [hmax_eq, hQ_decomp]
    have h1 : MA ^ 2 * min QA QB ≤ MA ^ 2 * QA := mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
    have h2 : MB ^ 2 * min QA QB ≤ MB ^ 2 * QB := mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
    nlinarith
  linarith

/-! =========================================================================
    PART 3: EXACT CHEBYSHEV PATH SOLUTION, TETRAHEDRAL LIMIT & RATIONAL FORMS
    ========================================================================= -/

/-- Exact trigonometric solution `u_j` to `(I_r - α A_{P_r}) u = 1` at `α = 1 / (2 cos θ)`. -/
noncomputable def u_path_trig (r : ℕ) (θ : ℝ) (j : Fin r) : ℝ :=
  (1 - Real.cos ((((j.val + 1 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ) / 2) * θ) /
    Real.cos (((r + 1 : ℕ) : ℝ) * θ / 2)) / (1 - 1 / Real.cos θ)

/-- Exact closed-form sum `S_r(α) = ∑ u_j` at `α = 1 / (2 cos θ)`. -/
noncomputable def S_path_trig (r : ℕ) (θ : ℝ) : ℝ :=
  (((r + 1 : ℕ) : ℝ) - (Real.cos (θ / 2) / Real.sin (θ / 2)) *
    Real.tan (((r + 1 : ℕ) : ℝ) * θ / 2)) / (1 - 1 / Real.cos θ)

/-- Exact closed-form path energy `V(P_r; α) = 1 - 1 / S_r(α)` at `α = 1 / (2 cos θ)`. -/
noncomputable def V_path_trig (r : ℕ) (θ : ℝ) : ℝ :=
  1 - 1 / S_path_trig r θ

/-- Exact normalized weights `w_j^{(r)}(α) = u_j / S_r(α)` at `α = 1 / (2 cos θ)`. -/
noncomputable def w_path_trig (r : ℕ) (θ : ℝ) (j : Fin r) : ℝ :=
  u_path_trig r θ j / S_path_trig r θ

/-- **Theorem T02-B4 (Exact Tridiagonal Chebyshev Path Solution & Closed-Form Sum)**:
    For every `r ≥ 1` and `θ ∈ (0, π/2)` with `cos(((r+1)/2) θ) ≠ 0`, setting `α = 1 / (2 cos θ)`:
    (1) `u = u_path_trig r θ` solves `(I_r - α A_{P_r}) u = 1` entrywise;
    (2) `∑ j : Fin r, u_path_trig r θ j = S_path_trig r θ`;
    (3) Whenever `S_path_trig r θ ≠ 0`, `F_path r α (w_path_trig r θ) = V_path_trig r θ`. -/
theorem path_tridiagonal_solve (r : ℕ) (_hr : 1 ≤ r) (θ : ℝ)
    (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (hcos_end : Real.cos (((r + 1 : ℕ) : ℝ) * θ / 2) ≠ 0) :
    let α : ℝ := 1 / (2 * Real.cos θ)
    let u := u_path_trig r θ
    (∀ j : Fin r,
      u j - α * ((if hL : 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0) +
                 (if hR : j.val + 1 < r then u ⟨j.val + 1, hR⟩ else 0)) = 1) ∧
    (∑ j : Fin r, u j = S_path_trig r θ) ∧
    (S_path_trig r θ ≠ 0 → F_path r α (w_path_trig r θ) = V_path_trig r θ) := by
  intro α u
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hcos_lt1 : Real.cos θ < 1 := by
    have hlt := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hθ0.le, by linarith⟩ hθ0
    simpa [Real.cos_zero] using hlt
  have hcos_ne1 : Real.cos θ - 1 ≠ 0 := by linarith
  have hden_ne : 1 - 1 / Real.cos θ ≠ 0 := by
    intro h
    have : Real.cos θ = 1 := by field_simp [hcos_pos.ne'] at h; linarith
    linarith
  have hsin_half_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- Helper extended function `U_ext (n : ℕ)` vanishing at `n = 0` and `n = r + 1`!
  let U_ext : ℕ → ℝ := fun n =>
    (1 - Real.cos (((n : ℝ) - ((r + 1 : ℕ) : ℝ) / 2) * θ) /
      Real.cos (((r + 1 : ℕ) : ℝ) * θ / 2)) / (1 - 1 / Real.cos θ)
  have hU0 : U_ext 0 = 0 := by
    dsimp [U_ext]
    have : ((0 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ) / 2 = -(((r + 1 : ℕ) : ℝ) / 2) := by simp
    rw [this, neg_mul, Real.cos_neg, show ((r + 1 : ℕ) : ℝ) / 2 * θ = ((r + 1 : ℕ) : ℝ) * θ / 2 by ring,
        div_self hcos_end, sub_self, zero_div]
  have hUr1 : U_ext (r + 1) = 0 := by
    dsimp [U_ext]
    have : (((r + 1 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ) / 2) * θ = ((r + 1 : ℕ) : ℝ) * θ / 2 := by ring
    rw [this, div_self hcos_end, sub_self, zero_div]
  have hU_rec : ∀ n : ℕ, 1 ≤ n →
      U_ext n - α * (U_ext (n - 1) + U_ext (n + 1)) = 1 := by
    intro n hn
    dsimp [U_ext, α]
    have hcast_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub hn
    have hcast_add : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast_sub, hcast_add]
    set A : ℝ := ((n : ℝ) - ((r + 1 : ℕ) : ℝ) / 2) * θ
    have h1 : (((n : ℝ) - 1 - ((r + 1 : ℕ) : ℝ) / 2) * θ) = A - θ := by dsimp [A]; ring
    have h2 : (((n : ℝ) + 1 - ((r + 1 : ℕ) : ℝ) / 2) * θ) = A + θ := by dsimp [A]; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    field_simp [hcos_pos.ne', hcos_end, hden_ne, hcos_ne1]
    ring
  have htrid : ∀ j : Fin r,
      u j - α * ((if hL : 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0) +
                 (if hR : j.val + 1 < r then u ⟨j.val + 1, hR⟩ else 0)) = 1 := by
    intro j
    have hu_eq : ∀ (k : Fin r), u k = U_ext (k.val + 1) := fun _ => rfl
    have hL_eq : (if hL : 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0) = U_ext j.val := by
      by_cases hL : 0 < j.val
      · simp only [hL, ↓reduceDIte, hu_eq]; congr 1; omega
      · have hj0 : j.val = 0 := by omega
        split_ifs
        rw [hj0, hU0]
    have hR_eq : (if hR : j.val + 1 < r then u ⟨j.val + 1, hR⟩ else 0) = U_ext (j.val + 2) := by
      by_cases hR : j.val + 1 < r
      · simp only [hR, ↓reduceDIte, hu_eq]
      · have hjr : j.val + 1 = r := by omega
        simp only [hR, ↓reduceDIte, show j.val + 2 = r + 1 by omega, hUr1]
    rw [hu_eq j, hL_eq, hR_eq]
    exact hU_rec (j.val + 1) (Nat.succ_pos _)
  -- Part 2: Exact telescoping sum `∑ u j = S_path_trig r θ`!
  have hsum_u : ∑ j : Fin r, u j = S_path_trig r θ := by
    have hcos_sum : 2 * Real.sin (θ / 2) *
        ∑ j : Fin r, Real.cos ((((j.val + 1 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ) / 2) * θ) =
        2 * Real.sin ((r : ℝ) * θ / 2) := by
      rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun n => 2 * Real.sin (θ / 2) *
          Real.cos ((((n + 1 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ) / 2) * θ)) r]
      have htel : ∀ n : ℕ,
          2 * Real.sin (θ / 2) * Real.cos ((((n + 1 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ) / 2) * θ) =
          Real.sin ((((n + 1 : ℕ) : ℝ) - (r : ℝ) / 2) * θ) -
          Real.sin (((n : ℝ) - (r : ℝ) / 2) * θ) := by
        intro n
        push_cast
        have h1 : ((n : ℝ) + 1 - (r : ℝ) / 2) * θ =
            ((n : ℝ) + 1 - ((r : ℝ) + 1) / 2) * θ + θ / 2 := by ring
        have h2 : ((n : ℝ) - (r : ℝ) / 2) * θ =
            ((n : ℝ) + 1 - ((r : ℝ) + 1) / 2) * θ - θ / 2 := by ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
      simp_rw [htel]
      rw [Finset.sum_range_sub (fun n => Real.sin (((n : ℝ) - (r : ℝ) / 2) * θ)) r]
      have h1 : ((r : ℝ) - (r : ℝ) / 2) * θ = (r : ℝ) * θ / 2 := by ring
      have h2 : (((0 : ℕ) : ℝ) - (r : ℝ) / 2) * θ = -((r : ℝ) * θ / 2) := by simp; ring
      rw [h1, h2, Real.sin_neg]; ring
    have hcos_sum' : ∑ j : Fin r, Real.cos ((((j.val + 1 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ) / 2) * θ) =
        Real.sin ((r : ℝ) * θ / 2) / Real.sin (θ / 2) := by
      rw [eq_div_iff hsin_half_pos.ne']; linarith
    have hsin_r : Real.sin ((r : ℝ) * θ / 2) =
        Real.sin (((r + 1 : ℕ) : ℝ) * θ / 2) * Real.cos (θ / 2) -
        Real.cos (((r + 1 : ℕ) : ℝ) * θ / 2) * Real.sin (θ / 2) := by
      have : (r : ℝ) * θ / 2 = ((r + 1 : ℕ) : ℝ) * θ / 2 - θ / 2 := by push_cast; ring
      rw [this, Real.sin_sub]
    dsimp [u, u_path_trig, S_path_trig]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div, hcos_sum', hsin_r, Real.tan_eq_sin_div_cos]
    have hr_cast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
    field_simp [hden_ne, hcos_ne1, hcos_end, hsin_half_pos.ne']
    rw [hr_cast]; ring
  refine ⟨htrid, hsum_u, ?_⟩
  intro hS_ne
  -- Part 3: Compute `F_path r α (u / S) = 1 - u^T (I - α A) u / S^2 = 1 - S / S^2 = 1 - 1 / S`!
  have hquad : ∑ j : Fin r, (u j) ^ 2 -
      2 * α * ∑ j : Fin r, (if h : j.val + 1 < r then u j * u ⟨j.val + 1, h⟩ else 0) =
      S_path_trig r θ := by
    have hsym_edge : ∑ j : Fin r, u j * (if hL : 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0) =
        ∑ j : Fin r, if h : j.val + 1 < r then u j * u ⟨j.val + 1, h⟩ else 0 := by
      have hpull : ∀ j : Fin r,
          u j * (if hL : 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0) =
          if hL : 0 < j.val then u j * u ⟨j.val - 1, by omega⟩ else 0 := fun j => by
        split_ifs <;> ring
      simp_rw [hpull]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r => 0 < j.val),
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r => j.val + 1 < r)]
      have hzeroL : ∑ x ∈ Finset.univ.filter (fun j : Fin r => ¬ 0 < j.val),
          (if hL : 0 < x.val then u x * u ⟨x.val - 1, by omega⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
      have hzeroR : ∑ x ∈ Finset.univ.filter (fun j : Fin r => ¬ j.val + 1 < r),
          (if h : x.val + 1 < r then u x * u ⟨x.val + 1, h⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
      rw [hzeroL, hzeroR, add_zero, add_zero]
      refine Finset.sum_bij (fun j hj => ⟨j.val - 1, by have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hj).2; have := j.isLt; dsimp; omega⟩)
        (fun a ha b hb h => Fin.ext (by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hv := congrArg Fin.val h; dsimp at hv; omega))
        (fun j hj => ⟨⟨j.val + 1, (Finset.mem_filter.mp hj).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by simp)⟩)
        (fun j hj => by
          have hj' := (Finset.mem_filter.mp hj).2
          have hj_lt : j.val - 1 + 1 < r := by have := j.isLt; omega
          simp only [hj', hj_lt, ↓reduceDIte]
          have heq_idx : (⟨j.val - 1 + 1, hj_lt⟩ : Fin r) = j := Fin.ext (by dsimp; omega)
          rw [heq_idx, mul_comm])
    have hdot : ∑ j : Fin r, u j * (u j - α * ((if hL : 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0) +
        (if hR : j.val + 1 < r then u ⟨j.val + 1, hR⟩ else 0))) = ∑ j : Fin r, u j := by
      refine Finset.sum_congr rfl fun j _ => by rw [htrid j, mul_one]
    have hexp : ∀ j : Fin r,
        u j * (u j - α * ((if hL : 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0) +
          (if hR : j.val + 1 < r then u ⟨j.val + 1, hR⟩ else 0))) =
        (u j) ^ 2 - α * (u j * (if hL : 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0)) -
        α * (if hR : j.val + 1 < r then u j * u ⟨j.val + 1, hR⟩ else 0) := fun j => by
      by_cases hR : j.val + 1 < r <;> simp only [hR, ↓reduceDIte] <;> ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum] at hdot
    rw [hsym_edge, hsum_u] at hdot
    linarith
  unfold F_path V_path_trig w_path_trig
  have h1 : ∑ j : Fin r, (u j / S_path_trig r θ) ^ 2 = (∑ j : Fin r, (u j) ^ 2) / (S_path_trig r θ) ^ 2 := by
    simp_rw [div_pow]; rw [← Finset.sum_div]
  have h2 : ∑ j : Fin r, (if h : j.val + 1 < r then u j / S_path_trig r θ * (u ⟨j.val + 1, h⟩ / S_path_trig r θ) else 0) =
      (∑ j : Fin r, if h : j.val + 1 < r then u j * u ⟨j.val + 1, h⟩ else 0) / (S_path_trig r θ) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [h1, h2]
  field_simp [hS_ne]
  nlinarith [hquad]

/-- **Theorem T02-B5 (Exact Tetrahedral Limit at `α = 1/2`: `S_r(1/2) = C(r+2, 3)`)**:
    At `α = 1/2`, the discrete parabola `u_j = (j+1)(r - j)` solves `(I_r - (1/2) A_{P_r}) u = 1`
    and sums to `Nat.choose (r + 2) 3` for EVERY `r ≥ 1`! -/
theorem path_tetrahedral_limit_half (r : ℕ) (_hr : 1 ≤ r) :
    let u : Fin r → ℝ := fun j => ((j.val + 1 : ℕ) : ℝ) * ((r - j.val : ℕ) : ℝ)
    (∀ j : Fin r,
      u j - (1 / 2 : ℝ) * ((if hL : 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0) +
                           (if hR : j.val + 1 < r then u ⟨j.val + 1, hR⟩ else 0)) = 1) ∧
    (∑ j : Fin r, u j = (Nat.choose (r + 2) 3 : ℝ)) := by
  intro u
  constructor
  · intro j
    have hj_lt := j.isLt
    have hu_cast : ∀ k : Fin r, u k = ((k.val : ℝ) + 1) * ((r : ℝ) - (k.val : ℝ)) := fun k => by
      dsimp [u]; rw [Nat.cast_sub (Nat.le_of_lt k.isLt)]; push_cast; ring
    have hL : (if hL : 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0) =
        (j.val : ℝ) * ((r : ℝ) - (j.val : ℝ) + 1) := by
      by_cases h : 0 < j.val
      · simp only [h, ↓reduceDIte, hu_cast, Nat.cast_sub (by omega : 1 ≤ j.val), Nat.cast_one]; ring
      · have hj0 : j.val = 0 := by omega
        simp [hj0]
    have hR : (if hR : j.val + 1 < r then u ⟨j.val + 1, hR⟩ else 0) =
        ((j.val : ℝ) + 2) * ((r : ℝ) - (j.val : ℝ) - 1) := by
      by_cases h : j.val + 1 < r
      · simp only [h, ↓reduceDIte, hu_cast]; push_cast; ring
      · have hjr : j.val + 1 = r := by omega
        have hjr_r : (r : ℝ) = (j.val : ℝ) + 1 := by exact_mod_cast hjr.symm
        simp only [h, ↓reduceDIte]; rw [hjr_r]; ring
    rw [hu_cast j, hL, hR]; ring
  · -- Prove exact sum `∑_{j=0}^{r-1} (j+1)(r-j) = C(r+2, 3)` by induction on `r`!
    have hnat : ∀ n : ℕ, ∑ j ∈ Finset.range n, (j + 1) * (n - j) = Nat.choose (n + 2) 3 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, show n + 1 - n = 1 by omega, mul_one]
        have hstep : ∑ j ∈ Finset.range n, (j + 1) * (n + 1 - j) =
            ∑ j ∈ Finset.range n, ((j + 1) * (n - j) + (j + 1)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjn : j < n := Finset.mem_range.mp hj
          rw [show n + 1 - j = (n - j) + 1 by omega]; ring
        rw [hstep, Finset.sum_add_distrib, ih]
        have htri : ∑ j ∈ Finset.range n, (j + 1) = Nat.choose (n + 1) 2 := by
          clear ih hstep
          induction n with
          | zero => simp
          | succ k ihk =>
            rw [Finset.sum_range_succ, ihk]
            have hc : Nat.choose (k + 2) 2 = Nat.choose (k + 1) 1 + Nat.choose (k + 1) 2 :=
              Nat.choose_succ_succ (k + 1) 1
            rw [Nat.choose_one_right] at hc
            rw [show k + 1 + 1 = k + 2 by omega]; omega
        have hc3 : Nat.choose (n + 3) 3 = Nat.choose (n + 2) 2 + Nat.choose (n + 2) 3 :=
          Nat.choose_succ_succ (n + 2) 2
        have hc2 : Nat.choose (n + 2) 2 = Nat.choose (n + 1) 1 + Nat.choose (n + 1) 2 :=
          Nat.choose_succ_succ (n + 1) 1
        rw [Nat.choose_one_right] at hc2
        rw [htri, show n + 1 + 2 = n + 3 by omega]; omega
    rw [Fin.sum_univ_eq_sum_range (fun j => ((j + 1 : ℕ) : ℝ) * ((r - j : ℕ) : ℝ)) r]
    have hcast : (∑ j ∈ Finset.range r, ((j + 1 : ℕ) : ℝ) * ((r - j : ℕ) : ℝ)) =
        ((∑ j ∈ Finset.range r, (j + 1) * (r - j) : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast, hnat r]

/-! =========================================================================
    PART 4: CROWN-JEWEL TRIGONOMETRIC DIFFERENCE IDENTITY & STRICT MONOTONICITY
    ========================================================================= -/

/-- **Theorem T02-B6 (Exact Trigonometric Path-Difference Identity)**:
    For ALL `s ≥ 2` and `0 < θ < π/2` with `cos((s+1)θ/2) ≠ 0` and `cos(sθ/2) ≠ 0`, setting `α = 1 / (2 cos θ)`:
      `S_path_trig s θ - S_path_trig (s - 1) θ = tan((s+1)θ/2) * tan(sθ/2) / (2α - 1)`! -/
theorem S_path_trig_diff (s : ℕ) (hs : 2 ≤ s) (θ : ℝ)
    (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (hc1 : Real.cos (((s + 1 : ℕ) : ℝ) * θ / 2) ≠ 0)
    (hc0 : Real.cos ((s : ℝ) * θ / 2) ≠ 0) :
    let α : ℝ := 1 / (2 * Real.cos θ)
    S_path_trig s θ - S_path_trig (s - 1) θ =
      Real.tan (((s + 1 : ℕ) : ℝ) * θ / 2) * Real.tan ((s : ℝ) * θ / 2) / (2 * α - 1) := by
  intro α
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hcos_lt1 : Real.cos θ < 1 := by
    have hlt := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hθ0.le, by linarith⟩ hθ0
    simpa [Real.cos_zero] using hlt
  have hsin_half_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_ne1 : Real.cos θ - 1 ≠ 0 := by linarith
  have hden_ne : 1 - 1 / Real.cos θ ≠ 0 := by
    intro h; have : Real.cos θ = 1 := by field_simp [hcos_pos.ne'] at h; linarith
    linarith
  have h2a1 : 2 * α - 1 = -(1 - 1 / Real.cos θ) := by dsimp [α]; field_simp [hcos_pos.ne']; ring
  unfold S_path_trig
  have hs_pred : s - 1 + 1 = s := by omega
  rw [hs_pred, h2a1, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  set A : ℝ := ((s + 1 : ℕ) : ℝ) * θ / 2
  set B : ℝ := (s : ℝ) * θ / 2
  have hAB : A - B = θ / 2 := by dsimp [A, B]; push_cast; ring
  have hsin_sub : Real.sin (θ / 2) = Real.sin A * Real.cos B - Real.cos A * Real.sin B := by
    rw [← hAB, Real.sin_sub]
  have hcos_sub : Real.cos (θ / 2) = Real.cos A * Real.cos B + Real.sin A * Real.sin B := by
    rw [← hAB, Real.cos_sub]
  have hs1_cast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
  field_simp [hden_ne, hcos_ne1, hsin_half_pos.ne', hc1, hc0]
  rw [hsin_sub, hcos_sub, hs1_cast]; ring

/-- **Corollary T02-B7 (Strict Monotonicity of Active Paths `V(P_{s-1}) < V(P_s)`)**:
    Whenever `π / s < θ < 2π / (s + 1)` (`s ≥ 3`), both `S_path_trig (s-1) θ < 0` and
    `S_path_trig s θ < 0` with `S_path_trig (s-1) θ < S_path_trig s θ`, hence strictly
      `V_path_trig (s - 1) θ < V_path_trig s θ`! -/
theorem V_path_trig_strict_mono (s : ℕ) (hs : 3 ≤ s) (θ : ℝ)
    (hlo : Real.pi / (s : ℝ) < θ) (hhi : θ < 2 * Real.pi / ((s + 1 : ℕ) : ℝ)) :
    S_path_trig (s - 1) θ < 0 ∧ S_path_trig s θ < 0 ∧
      V_path_trig (s - 1) θ < V_path_trig s θ := by
  have hpi := Real.pi_pos
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
  have hθ0 : 0 < θ := lt_trans (by positivity) hlo
  have hθ1 : θ < Real.pi / 2 := by
    have hs4 : (4 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ s + 1)
    have h1 : 2 * Real.pi / ((s + 1 : ℕ) : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hs1_pos two_pos]; nlinarith
    linarith
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hcos_lt1 : Real.cos θ < 1 := by
    have hlt := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr hpi.le) ⟨hθ0.le, by linarith⟩ hθ0
    simpa [Real.cos_zero] using hlt
  have hden_neg : 1 - 1 / Real.cos θ < 0 := by
    have : 1 < 1 / Real.cos θ := by rw [lt_div_iff₀ hcos_pos]; linarith
    linarith
  have hA_lo : Real.pi / 2 < ((s + 1 : ℕ) : ℝ) * θ / 2 := by
    have h1 : Real.pi / 2 < (s : ℝ) * θ / 2 := by
      rw [div_lt_div_iff₀ two_pos two_pos]; nlinarith [(div_lt_iff₀ hs_pos).mp hlo]
    have h2 : (s : ℝ) * θ / 2 < ((s + 1 : ℕ) : ℝ) * θ / 2 := by push_cast; nlinarith
    linarith
  have hA_hi : ((s + 1 : ℕ) : ℝ) * θ / 2 < Real.pi := by
    have h := (lt_div_iff₀ hs1_pos).mp hhi
    linarith
  have hB_lo : Real.pi / 2 < (s : ℝ) * θ / 2 := by
    rw [div_lt_div_iff₀ two_pos two_pos]; nlinarith [(div_lt_iff₀ hs_pos).mp hlo]
  have hB_hi : (s : ℝ) * θ / 2 < Real.pi := by
    have : (s : ℝ) * θ / 2 < ((s + 1 : ℕ) : ℝ) * θ / 2 := by push_cast; nlinarith
    linarith
  have htanA_neg : Real.tan (((s + 1 : ℕ) : ℝ) * θ / 2) < 0 := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_neg_of_pos_of_neg
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) hA_hi)
      (Real.cos_neg_of_pi_div_two_lt_of_lt hA_lo (by linarith))
  have htanB_neg : Real.tan ((s : ℝ) * θ / 2) < 0 := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_neg_of_pos_of_neg
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) hB_hi)
      (Real.cos_neg_of_pi_div_two_lt_of_lt hB_lo (by linarith))
  have hcot_pos : 0 < Real.cos (θ / 2) / Real.sin (θ / 2) :=
    div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hS_neg : S_path_trig s θ < 0 := by
    unfold S_path_trig
    exact div_neg_of_pos_of_neg (by nlinarith) hden_neg
  have hSm1_neg : S_path_trig (s - 1) θ < 0 := by
    unfold S_path_trig
    rw [show s - 1 + 1 = s by omega]
    exact div_neg_of_pos_of_neg (by nlinarith) hden_neg
  have hc1 : Real.cos (((s + 1 : ℕ) : ℝ) * θ / 2) ≠ 0 :=
    (Real.cos_neg_of_pi_div_two_lt_of_lt hA_lo (by linarith)).ne
  have hc0 : Real.cos ((s : ℝ) * θ / 2) ≠ 0 :=
    (Real.cos_neg_of_pi_div_two_lt_of_lt hB_lo (by linarith)).ne
  have hdiff := S_path_trig_diff s (by omega) θ hθ0 hθ1 hc1 hc0
  dsimp only at hdiff
  have h2a1_pos : 0 < 2 * (1 / (2 * Real.cos θ)) - 1 := by
    have : 2 * (1 / (2 * Real.cos θ)) - 1 = -(1 - 1 / Real.cos θ) := by field_simp [hcos_pos.ne']; ring
    linarith
  have hdiff_pos : 0 < S_path_trig s θ - S_path_trig (s - 1) θ := by
    rw [hdiff]
    exact div_pos (mul_pos_of_neg_of_neg htanA_neg htanB_neg) h2a1_pos
  refine ⟨hSm1_neg, hS_neg, ?_⟩
  unfold V_path_trig
  have hprod_pos : 0 < S_path_trig s θ * S_path_trig (s - 1) θ := mul_pos_of_neg_of_neg hS_neg hSm1_neg
  have : (1 - 1 / S_path_trig s θ) - (1 - 1 / S_path_trig (s - 1) θ) =
      (S_path_trig s θ - S_path_trig (s - 1) θ) / (S_path_trig s θ * S_path_trig (s - 1) θ) := by
    field_simp [hS_neg.ne, hSm1_neg.ne]; ring
  linarith [div_pos hdiff_pos hprod_pos]

/-! =========================================================================
    PART 5: EXPLICIT DISCRETE FOURIER (`C_m`) & SINE (`P_s`) DIAGONALIZATIONS
            (ZERO `Matrix.Spectrum` NEEDED!)
    ========================================================================= -/

/-- Exact discrete cosine sum on `Fin m`: `∑_{q=0}^{m-1} cos(2π q d / m) = m` if `m ∣ d`, else `0`. -/
lemma sum_cos_two_pi_div (m : ℕ) (hm : 1 ≤ m) (d : ℤ) :
    ∑ q : Fin m, Real.cos (2 * Real.pi * (q.val : ℝ) * (d : ℝ) / (m : ℝ)) =
      if (m : ℤ) ∣ d then (m : ℝ) else 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  by_cases hdvd : (m : ℤ) ∣ d
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨k, rfl⟩
    have hterm : ∀ q : Fin m, Real.cos (2 * Real.pi * (q.val : ℝ) * (((m : ℤ) * k : ℤ) : ℝ) / (m : ℝ)) = 1 := by
      intro q
      push_cast
      have : 2 * Real.pi * (q.val : ℝ) * ((m : ℝ) * (k : ℝ)) / (m : ℝ) =
          (((q.val : ℤ) * k : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp [hm_pos.ne']
      rw [this, Real.cos_int_mul_two_pi]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · simp only [hdvd, ↓reduceIte]
    set ω : ℝ := 2 * Real.pi * (d : ℝ) / (m : ℝ)
    have hsin_ne : Real.sin (ω / 2) ≠ 0 := by
      intro h0
      rw [Real.sin_eq_zero_iff] at h0
      rcases h0 with ⟨n, hn⟩
      have hdm : (d : ℝ) = (n : ℝ) * (m : ℝ) := by
        have h1 : (n : ℝ) * Real.pi = Real.pi * (d : ℝ) / (m : ℝ) := by
          dsimp [ω] at hn
          have hhalf : 2 * Real.pi * (d : ℝ) / (m : ℝ) / 2 = Real.pi * (d : ℝ) / (m : ℝ) := by ring
          linarith
        have h2 := mul_left_cancel₀ Real.pi_pos.ne' (show Real.pi * (n : ℝ) = Real.pi * ((d : ℝ) / (m : ℝ)) by
          have : Real.pi * (d : ℝ) / (m : ℝ) = Real.pi * ((d : ℝ) / (m : ℝ)) := by ring
          linarith)
        field_simp [hm_pos.ne'] at h2; linarith
      have hd_int : d = (m : ℤ) * n := by
        have : (d : ℝ) = (((m : ℤ) * n : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      exact hdvd ⟨n, hd_int⟩
    have hmul : 2 * Real.sin (ω / 2) * ∑ q : Fin m, Real.cos ((q.val : ℝ) * ω) = 0 := by
      rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun q => 2 * Real.sin (ω / 2) * Real.cos ((q : ℝ) * ω)) m]
      have htel : ∀ q : ℕ, 2 * Real.sin (ω / 2) * Real.cos ((q : ℝ) * ω) =
          Real.sin (((q + 1 : ℕ) : ℝ) * ω - ω / 2) - Real.sin ((q : ℝ) * ω - ω / 2) := by
        intro q; push_cast
        rw [show ((q : ℝ) + 1) * ω - ω / 2 = (q : ℝ) * ω + ω / 2 by ring,
            Real.sin_add, Real.sin_sub]; ring
      simp_rw [htel]
      rw [Finset.sum_range_sub (fun q => Real.sin ((q : ℝ) * ω - ω / 2)) m]
      have hper : (m : ℝ) * ω - ω / 2 = (-ω / 2) + (d : ℝ) * (2 * Real.pi) := by
        dsimp [ω]; field_simp [hm_pos.ne']; ring
      rw [hper, Real.sin_add_int_mul_two_pi]
      simp [show -ω / 2 = 0 * ω - ω / 2 by ring]
    have hsum_eq : ∑ q : Fin m, Real.cos (2 * Real.pi * (q.val : ℝ) * (d : ℝ) / (m : ℝ)) =
        ∑ q : Fin m, Real.cos ((q.val : ℝ) * ω) :=
      Finset.sum_congr rfl fun q _ => by congr 1; dsimp [ω]; ring
    rw [hsum_eq]
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hsin_ne)

/-- **Theorem T02-B8 (Exact Discrete Fourier Diagonalization of `F_cycle m α`)**:
    For EVERY `m ≥ 3`, EVERY `α : ℝ`, and EVERY `h : Fin m → ℝ` with `∑ h = 0`:
      `m * (F_cycle m α (1/m) - F_cycle m α (1/m + h)) = ∑_{q : Fin m} (1 - 2α cos(2πq/m)) (C_q^2 + S_q^2)`
    (where the `q = 0` term vanishes identically since `C_0 = ∑ h = 0` and `S_0 = 0`)! -/
theorem cycle_fourier_quad_form (m : ℕ) (hm : 3 ≤ m) (α : ℝ) (h : Fin m → ℝ)
    (hsum0 : ∑ i : Fin m, h i = 0) :
    let C : Fin m → ℝ := fun q => ∑ j : Fin m, h j * Real.cos (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ))
    let S : Fin m → ℝ := fun q => ∑ j : Fin m, h j * Real.sin (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ))
    (m : ℝ) * (F_cycle m α (fun _ => 1 / (m : ℝ)) - F_cycle m α (fun i => 1 / (m : ℝ) + h i)) =
      ∑ q : Fin m, (1 - 2 * α * Real.cos (2 * Real.pi * (q.val : ℝ) / (m : ℝ))) * ((C q) ^ 2 + (S q) ^ 2) := by
  intro C S
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  -- Step 1: Quadratic expansion `F(1/m) - F(1/m + h) = ∑ h_i^2 - 2α ∑ h_i h_{i+1}`.
  have hdiff : F_cycle m α (fun _ => 1 / (m : ℝ)) - F_cycle m α (fun i => 1 / (m : ℝ) + h i) =
      ∑ i : Fin m, (h i) ^ 2 -
        2 * α * ∑ i : Fin m, h i * h ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩ := by
    have hshift : ∑ i : Fin m, h ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩ = ∑ i : Fin m, h i := by
      refine Finset.sum_bij (fun i _ => ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => Fin.ext (by
          have ha := a.isLt; have hb := b.isLt
          have hv := congrArg Fin.val heq; dsimp at hv
          by_cases ha1 : a.val + 1 < m <;> by_cases hb1 : b.val + 1 < m
          · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hv; omega
          · rw [Nat.mod_eq_of_lt ha1, show b.val + 1 = m by omega, Nat.mod_self] at hv; omega
          · rw [show a.val + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hv; omega
          · omega))
        (fun j _ => ⟨⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, Fin.ext (by
          have hj := j.isLt; dsimp
          by_cases hj0 : j.val = 0
          · rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
              show m - 1 + 1 = m by omega, Nat.mod_self]
          · rw [show j.val + m - 1 = (j.val - 1) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : j.val - 1 < m), show j.val - 1 + 1 = j.val by omega,
              Nat.mod_eq_of_lt hj])⟩)
        (fun _ _ => rfl)
    unfold F_cycle
    have h1 : ∑ i : Fin m, (1 / (m : ℝ) + h i) ^ 2 =
        ∑ i : Fin m, (1 / (m : ℝ)) ^ 2 + 2 * (1 / (m : ℝ)) * (∑ i : Fin m, h i) + ∑ i : Fin m, (h i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i : Fin m, (1 / (m : ℝ) + h i) * (1 / (m : ℝ) + h ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩) =
        ∑ i : Fin m, (1 / (m : ℝ)) * (1 / (m : ℝ)) +
        (1 / (m : ℝ)) * (∑ i : Fin m, h i) +
        (1 / (m : ℝ)) * (∑ i : Fin m, h ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩) +
        ∑ i : Fin m, h i * h ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2, hshift, hsum0]; ring
  -- Step 2: General discrete Fourier Parseval lemma for shift `δ : ℤ`!
  have hparseval : ∀ δ : ℤ,
      ∑ q : Fin m, Real.cos (2 * Real.pi * (q.val : ℝ) * (δ : ℝ) / (m : ℝ)) * ((C q) ^ 2 + (S q) ^ 2) =
      (m : ℝ) * ∑ i : Fin m, h i * h ⟨(((i.val : ℤ) + δ) % (m : ℤ)).toNat, by
        have hpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
        have h0 := Int.emod_nonneg ((i.val : ℤ) + δ) hpos.ne'
        have hlt := Int.emod_lt_of_pos ((i.val : ℤ) + δ) hpos
        omega⟩ := by
    intro δ
    have hCS_exp : ∀ q : Fin m, (C q) ^ 2 + (S q) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, h i * h j *
          Real.cos (2 * Real.pi * (q.val : ℝ) * (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (m : ℝ)) := by
      intro q
      dsimp [C, S]
      rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      rw [show 2 * Real.pi * (q.val : ℝ) * ((i.val : ℝ) - (j.val : ℝ)) / (m : ℝ) =
            2 * Real.pi * (q.val : ℝ) * (i.val : ℝ) / (m : ℝ) -
            2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ) by ring,
          Real.cos_sub]
      ring
    simp_rw [hCS_exp, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap2 : ∀ i : Fin m,
        ∑ q : Fin m, ∑ j : Fin m,
          Real.cos (2 * Real.pi * (q.val : ℝ) * (δ : ℝ) / (m : ℝ)) *
          (h i * h j * Real.cos (2 * Real.pi * (q.val : ℝ) * (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (m : ℝ))) =
        ∑ j : Fin m, h i * h j *
          ∑ q : Fin m, Real.cos (2 * Real.pi * (q.val : ℝ) * (δ : ℝ) / (m : ℝ)) *
            Real.cos (2 * Real.pi * (q.val : ℝ) * (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (m : ℝ)) := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    simp_rw [hswap2]
    have hinner : ∀ i j : Fin m,
        ∑ q : Fin m, Real.cos (2 * Real.pi * (q.val : ℝ) * (δ : ℝ) / (m : ℝ)) *
          Real.cos (2 * Real.pi * (q.val : ℝ) * (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (m : ℝ)) =
        ((if (m : ℤ) ∣ ((i.val : ℤ) - (j.val : ℤ) + δ) then (m : ℝ) else 0) +
         (if (m : ℤ) ∣ ((i.val : ℤ) - (j.val : ℤ) - δ) then (m : ℝ) else 0)) / 2 := by
      intro i j
      have h2 := congrArg (fun x => x / 2) (by
        have h1 : ∑ q : Fin m, 2 * (Real.cos (2 * Real.pi * (q.val : ℝ) * (δ : ℝ) / (m : ℝ)) *
            Real.cos (2 * Real.pi * (q.val : ℝ) * (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (m : ℝ))) =
            ∑ q : Fin m, (Real.cos (2 * Real.pi * (q.val : ℝ) * (((i.val : ℤ) - (j.val : ℤ) + δ : ℤ) : ℝ) / (m : ℝ)) +
              Real.cos (2 * Real.pi * (q.val : ℝ) * (((i.val : ℤ) - (j.val : ℤ) - δ : ℤ) : ℝ) / (m : ℝ))) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          push_cast
          rw [show 2 * Real.pi * (q.val : ℝ) * ((i.val : ℝ) - (j.val : ℝ) + (δ : ℝ)) / (m : ℝ) =
                2 * Real.pi * (q.val : ℝ) * ((i.val : ℝ) - (j.val : ℝ)) / (m : ℝ) +
                2 * Real.pi * (q.val : ℝ) * (δ : ℝ) / (m : ℝ) by ring,
              show 2 * Real.pi * (q.val : ℝ) * ((i.val : ℝ) - (j.val : ℝ) - (δ : ℝ)) / (m : ℝ) =
                2 * Real.pi * (q.val : ℝ) * ((i.val : ℝ) - (j.val : ℝ)) / (m : ℝ) -
                2 * Real.pi * (q.val : ℝ) * (δ : ℝ) / (m : ℝ) by ring,
              Real.cos_add, Real.cos_sub]
          ring
        rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_cos_two_pi_div m hm1, sum_cos_two_pi_div m hm1] at h1
        exact h1 :
          2 * ∑ q : Fin m, Real.cos (2 * Real.pi * (q.val : ℝ) * (δ : ℝ) / (m : ℝ)) *
            Real.cos (2 * Real.pi * (q.val : ℝ) * (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / (m : ℝ)) =
          (if (m : ℤ) ∣ ((i.val : ℤ) - (j.val : ℤ) + δ) then (m : ℝ) else 0) +
          (if (m : ℤ) ∣ ((i.val : ℤ) - (j.val : ℤ) - δ) then (m : ℝ) else 0))
      linarith
    simp_rw [hinner]
    have hsplit_sum : ∀ i : Fin m,
        ∑ j : Fin m, h i * h j *
          (((if (m : ℤ) ∣ ((i.val : ℤ) - (j.val : ℤ) + δ) then (m : ℝ) else 0) +
            (if (m : ℤ) ∣ ((i.val : ℤ) - (j.val : ℤ) - δ) then (m : ℝ) else 0)) / 2) =
        ((m : ℝ) / 2) * (h i * h ⟨(((i.val : ℤ) + δ) % (m : ℤ)).toNat, by
          have hpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
          have h0 := Int.emod_nonneg ((i.val : ℤ) + δ) hpos.ne'
          have hlt := Int.emod_lt_of_pos ((i.val : ℤ) + δ) hpos; omega⟩ +
          h i * h ⟨(((i.val : ℤ) - δ) % (m : ℤ)).toNat, by
          have hpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
          have h0 := Int.emod_nonneg ((i.val : ℤ) - δ) hpos.ne'
          have hlt := Int.emod_lt_of_pos ((i.val : ℤ) - δ) hpos; omega⟩) := by
      intro i
      have hpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
      have heval : ∀ (a : ℤ),
          ∑ j : Fin m, h i * h j * (if (m : ℤ) ∣ (a - (j.val : ℤ)) then (m : ℝ) else 0) =
          (m : ℝ) * (h i * h ⟨(a % (m : ℤ)).toNat, by
            have h0 := Int.emod_nonneg a hpos.ne'
            have hlt := Int.emod_lt_of_pos a hpos; omega⟩) := by
        intro a
        let j0 : Fin m := ⟨(a % (m : ℤ)).toNat, by
          have h0 := Int.emod_nonneg a hpos.ne'
          have hlt := Int.emod_lt_of_pos a hpos; omega⟩
        have hj0_int : (j0.val : ℤ) = a % (m : ℤ) := by
          dsimp [j0]; exact Int.toNat_of_nonneg (Int.emod_nonneg a hpos.ne')
        rw [Finset.sum_eq_single j0]
        · have hdvd0 : (m : ℤ) ∣ (a - (j0.val : ℤ)) := by
            rw [hj0_int]
            exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod])
          simp [hdvd0]; ring
        · intro j _ hne
          have hndvd : ¬ ((m : ℤ) ∣ (a - (j.val : ℤ))) := by
            intro ⟨q, hq⟩
            apply hne; apply Fin.ext
            have hj_lt := j.isLt
            have hmod_eq : a % (m : ℤ) = (j.val : ℤ) := by
              rw [show a = (j.val : ℤ) + (m : ℤ) * q by linarith,
                  Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hj_lt)]
            have : (j.val : ℤ) = (j0.val : ℤ) := by linarith [hj0_int, hmod_eq]
            exact_mod_cast this
          simp [hndvd]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      have hrewrite : ∀ j : Fin m,
          h i * h j * (((if (m : ℤ) ∣ ((i.val : ℤ) - (j.val : ℤ) + δ) then (m : ℝ) else 0) +
            (if (m : ℤ) ∣ ((i.val : ℤ) - (j.val : ℤ) - δ) then (m : ℝ) else 0)) / 2) =
          (h i * h j * (if (m : ℤ) ∣ (((i.val : ℤ) + δ) - (j.val : ℤ)) then (m : ℝ) else 0)) / 2 +
          (h i * h j * (if (m : ℤ) ∣ (((i.val : ℤ) - δ) - (j.val : ℤ)) then (m : ℝ) else 0)) / 2 := by
        intro j
        have h1 : (i.val : ℤ) - (j.val : ℤ) + δ = ((i.val : ℤ) + δ) - (j.val : ℤ) := by ring
        have h2 : (i.val : ℤ) - (j.val : ℤ) - δ = ((i.val : ℤ) - δ) - (j.val : ℤ) := by ring
        rw [h1, h2]; ring
      simp_rw [hrewrite, Finset.sum_add_distrib, ← Finset.sum_div, heval]
      ring
    simp_rw [hsplit_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hsym_shift : ∑ i : Fin m, h i * h ⟨(((i.val : ℤ) - δ) % (m : ℤ)).toNat, by
        have hpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
        have h0 := Int.emod_nonneg ((i.val : ℤ) - δ) hpos.ne'
        have hlt := Int.emod_lt_of_pos ((i.val : ℤ) - δ) hpos; omega⟩ =
      ∑ i : Fin m, h i * h ⟨(((i.val : ℤ) + δ) % (m : ℤ)).toNat, by
        have hpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
        have h0 := Int.emod_nonneg ((i.val : ℤ) + δ) hpos.ne'
        have hlt := Int.emod_lt_of_pos ((i.val : ℤ) + δ) hpos; omega⟩ := by
      have hpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
      refine Finset.sum_bij (fun i _ => ⟨(((i.val : ℤ) - δ) % (m : ℤ)).toNat, by
          have h0 := Int.emod_nonneg ((i.val : ℤ) - δ) hpos.ne'
          have hlt := Int.emod_lt_of_pos ((i.val : ℤ) - δ) hpos; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => Fin.ext (by
          have hv := congrArg Fin.val heq; dsimp at hv
          have ha := Int.toNat_of_nonneg (Int.emod_nonneg ((a.val : ℤ) - δ) hpos.ne')
          have hb := Int.toNat_of_nonneg (Int.emod_nonneg ((b.val : ℤ) - δ) hpos.ne')
          have hmod : ((a.val : ℤ) - δ) % (m : ℤ) = ((b.val : ℤ) - δ) % (m : ℤ) := by
            have : ((((a.val : ℤ) - δ) % (m : ℤ)).toNat : ℤ) = ((((b.val : ℤ) - δ) % (m : ℤ)).toNat : ℤ) := by
              exact_mod_cast hv
            linarith
          have hdvd : (m : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ)) := by
            have hsub0 : ((a.val : ℤ) - (b.val : ℤ)) % (m : ℤ) = 0 := by
              rw [show (a.val : ℤ) - (b.val : ℤ) = ((a.val : ℤ) - δ) - ((b.val : ℤ) - δ) by ring,
                  Int.sub_emod, hmod, sub_self, Int.zero_emod]
            exact Int.dvd_of_emod_eq_zero hsub0
          rcases hdvd with ⟨q, hq⟩
          have ha_lt := a.isLt; have hb_lt := b.isLt
          have hq0 : q = 0 := by nlinarith
          subst hq0; omega))
        (fun j _ => ⟨⟨(((j.val : ℤ) + δ) % (m : ℤ)).toNat, by
          have h0 := Int.emod_nonneg ((j.val : ℤ) + δ) hpos.ne'
          have hlt := Int.emod_lt_of_pos ((j.val : ℤ) + δ) hpos; omega⟩, Finset.mem_univ _, Fin.ext (by
          dsimp
          have h1 := Int.toNat_of_nonneg (Int.emod_nonneg ((j.val : ℤ) + δ) hpos.ne')
          have h2 : ((((j.val : ℤ) + δ) % (m : ℤ)) - δ) % (m : ℤ) = (j.val : ℤ) := by
            rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod, add_sub_cancel_right,
                Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.isLt)]
          rw [h1, h2]; exact Int.toNat_natCast j.val)⟩)
        (fun i _ => by
          dsimp
          have h1 := Int.toNat_of_nonneg (Int.emod_nonneg ((i.val : ℤ) - δ) hpos.ne')
          have h2 : ((((i.val : ℤ) - δ) % (m : ℤ)) + δ) % (m : ℤ) = (i.val : ℤ) := by
            rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, sub_add_cancel,
                Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.isLt)]
          have hidx : (⟨(((((i.val : ℤ) - δ) % (m : ℤ)).toNat : ℤ) + δ) % (m : ℤ) |>.toNat, by
            have h0 := Int.emod_nonneg (((((i.val : ℤ) - δ) % (m : ℤ)).toNat : ℤ) + δ) hpos.ne'
            have hlt := Int.emod_lt_of_pos (((((i.val : ℤ) - δ) % (m : ℤ)).toNat : ℤ) + δ) hpos; omega⟩ : Fin m) = i :=
            Fin.ext (by dsimp; rw [h1, h2]; exact Int.toNat_natCast i.val)
          rw [hidx, mul_comm])
    rw [hsym_shift]; ring
  -- Combine `δ = 0` and `δ = 1`!
  have hp0' : ∑ q : Fin m, ((C q) ^ 2 + (S q) ^ 2) = (m : ℝ) * ∑ i : Fin m, (h i) ^ 2 := by
    have h0' := hparseval 0
    have hl : ∑ q : Fin m, Real.cos (2 * Real.pi * (q.val : ℝ) * ((0 : ℤ) : ℝ) / (m : ℝ)) * ((C q) ^ 2 + (S q) ^ 2) =
        ∑ q : Fin m, ((C q) ^ 2 + (S q) ^ 2) :=
      Finset.sum_congr rfl fun q _ => by simp
    have hr : ∑ i : Fin m, h i * h ⟨(((i.val : ℤ) + 0) % (m : ℤ)).toNat, by
        have hpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
        have h0 := Int.emod_nonneg ((i.val : ℤ) + 0) hpos.ne'
        have hlt := Int.emod_lt_of_pos ((i.val : ℤ) + 0) hpos; omega⟩ = ∑ i : Fin m, (h i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by
        have hidx : (⟨(((i.val : ℤ) + 0) % (m : ℤ)).toNat, by
          have hpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
          have h0 := Int.emod_nonneg ((i.val : ℤ) + 0) hpos.ne'
          have hlt := Int.emod_lt_of_pos ((i.val : ℤ) + 0) hpos; omega⟩ : Fin m) = i :=
          Fin.ext (by dsimp; rw [add_zero, Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.isLt)]; exact Int.toNat_natCast i.val)
        rw [hidx, sq]
    rw [hl, hr] at h0'; exact h0'
  have hp1' : ∑ q : Fin m, Real.cos (2 * Real.pi * (q.val : ℝ) / (m : ℝ)) * ((C q) ^ 2 + (S q) ^ 2) =
      (m : ℝ) * ∑ i : Fin m, h i * h ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩ := by
    have h1' := hparseval 1
    have hl : ∑ q : Fin m, Real.cos (2 * Real.pi * (q.val : ℝ) * ((1 : ℤ) : ℝ) / (m : ℝ)) * ((C q) ^ 2 + (S q) ^ 2) =
        ∑ q : Fin m, Real.cos (2 * Real.pi * (q.val : ℝ) / (m : ℝ)) * ((C q) ^ 2 + (S q) ^ 2) :=
      Finset.sum_congr rfl fun q _ => by simp
    have hr : ∑ i : Fin m, h i * h ⟨(((i.val : ℤ) + 1) % (m : ℤ)).toNat, by
        have hpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
        have h0 := Int.emod_nonneg ((i.val : ℤ) + 1) hpos.ne'
        have hlt := Int.emod_lt_of_pos ((i.val : ℤ) + 1) hpos; omega⟩ =
        ∑ i : Fin m, h i * h ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩ :=
      Finset.sum_congr rfl fun i _ => by
        have hidx : (⟨(((i.val : ℤ) + 1) % (m : ℤ)).toNat, by
          have hpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
          have h0 := Int.emod_nonneg ((i.val : ℤ) + 1) hpos.ne'
          have hlt := Int.emod_lt_of_pos ((i.val : ℤ) + 1) hpos; omega⟩ : Fin m) =
          ⟨(i.val + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩ :=
          Fin.ext (by dsimp; norm_cast)
        rw [hidx]
    rw [hl, hr] at h1'; exact h1'
  rw [hdiff]
  have hrhs : ∑ q : Fin m, (1 - 2 * α * Real.cos (2 * Real.pi * (q.val : ℝ) / (m : ℝ))) * ((C q) ^ 2 + (S q) ^ 2) =
      (∑ q : Fin m, ((C q) ^ 2 + (S q) ^ 2)) -
      2 * α * (∑ q : Fin m, Real.cos (2 * Real.pi * (q.val : ℝ) / (m : ℝ)) * ((C q) ^ 2 + (S q) ^ 2)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [hrhs, hp0', hp1']; ring


/-! =========================================================================
    PART 6: DISCRETE SINE PARSEVAL DIAGONALIZATION (`P_s`) & SIMPLEX UNIQUENESS
    ========================================================================= -/

/-- Discrete sine transform of `h : Fin s → ℝ` on the path `P_s`. -/
noncomputable def pathSineD (s : ℕ) (h : Fin s → ℝ) (q : Fin s) : ℝ :=
  ∑ j : Fin s, h j *
    Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ))

/-- Path quadratic form `Q_{P_s}(h) = 1 - F_path s α h = ∑ h_j^2 - 2 α ∑_{j < s-1} h_j h_{j+1}`. -/
noncomputable def pathQuadQ (s : ℕ) (α : ℝ) (h : Fin s → ℝ) : ℝ :=
  ∑ j : Fin s, (h j) ^ 2 -
    2 * α * ∑ j : Fin s, if hlt : j.val + 1 < s then h j * h ⟨j.val + 1, hlt⟩ else 0

lemma F_path_eq_one_sub_pathQuadQ (s : ℕ) (α : ℝ) (w : Fin s → ℝ) :
    F_path s α w = 1 - pathQuadQ s α w := by
  unfold F_path pathQuadQ; ring

/-- Exact discrete sine orthogonality on `Fin s`:
    `∑_{q : Fin s} sin(π(q+1)a/(s+1)) sin(π(q+1)b/(s+1)) = if a = b then (s+1)/2 else 0`
    for `1 ≤ a, b ≤ s`! Derived directly from `sum_cos_two_pi_div (2 * (s + 1))`. -/
private lemma sum_sin_orthog (s : ℕ) (_hs : 1 ≤ s) (a b : ℕ)
    (ha1 : 1 ≤ a) (has : a ≤ s) (hb1 : 1 ≤ b) (hbs : b ≤ s) :
    ∑ q : Fin s,
      Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * (a : ℝ) / ((s + 1 : ℕ) : ℝ)) *
      Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * (b : ℝ) / ((s + 1 : ℕ) : ℝ)) =
      if a = b then ((s + 1 : ℕ) : ℝ) / 2 else 0 := by
  have hN_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2N : 1 ≤ 2 * (s + 1) := by omega
  have hfold : ∀ d : ℤ,
      (if ((2 * (s + 1) : ℕ) : ℤ) ∣ d then ((2 * (s + 1) : ℕ) : ℝ) else 0) =
        1 + Real.cos (Real.pi * (d : ℝ)) +
        2 * ∑ q : Fin s, Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) * (d : ℝ) / ((s + 1 : ℕ) : ℝ)) := by
    intro d
    rw [← sum_cos_two_pi_div (2 * (s + 1)) h2N d]
    let f : ℕ → ℝ := fun k => Real.cos (2 * Real.pi * (k : ℝ) * (d : ℝ) / ((2 * (s + 1) : ℕ) : ℝ))
    have hf_eq : ∀ k : ℕ, f k = Real.cos (Real.pi * (k : ℝ) * (d : ℝ) / ((s + 1 : ℕ) : ℝ)) := by
      intro k; dsimp [f]; congr 1; push_cast; field_simp [hN_pos.ne']
    have hf_sym : ∀ k : ℕ, k ≤ 2 * (s + 1) → f (2 * (s + 1) - k) = f k := by
      intro k hk
      rw [hf_eq, hf_eq, Nat.cast_sub hk]
      have harg : Real.pi * (((2 * (s + 1) : ℕ) : ℝ) - (k : ℝ)) * (d : ℝ) / ((s + 1 : ℕ) : ℝ) =
          -(Real.pi * (k : ℝ) * (d : ℝ) / ((s + 1 : ℕ) : ℝ)) + (d : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp [hN_pos.ne']; ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
    rw [Fin.sum_univ_eq_sum_range f (2 * (s + 1))]
    have hsplit1 : ∑ k ∈ Finset.range (2 * (s + 1)), f k =
        (∑ k ∈ Finset.range (s + 1), f k) + (∑ k ∈ Finset.range (s + 1), f ((s + 1) + k)) := by
      rw [show 2 * (s + 1) = (s + 1) + (s + 1) by omega, Finset.sum_range_add]
    have hfirst : ∑ k ∈ Finset.range (s + 1), f k = f 0 + ∑ k ∈ Finset.range s, f (k + 1) := by
      rw [Finset.sum_range_succ']; ring
    have hsecond : ∑ k ∈ Finset.range (s + 1), f ((s + 1) + k) =
        f (s + 1) + ∑ k ∈ Finset.range s, f ((s + 1) + (k + 1)) := by
      rw [Finset.sum_range_succ']; simp only [add_zero]; ring
    have hrev : ∑ k ∈ Finset.range s, f ((s + 1) + (k + 1)) = ∑ k ∈ Finset.range s, f (k + 1) := by
      refine Finset.sum_bij (fun k _ => s - 1 - k)
        (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
        (fun k1 hk1 k2 hk2 h => by
          have := Finset.mem_range.mp hk1; have := Finset.mem_range.mp hk2; omega)
        (fun j hj => ⟨s - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
          by have := Finset.mem_range.mp hj; omega⟩)
        (fun k hk => by
          have hk' := Finset.mem_range.mp hk
          have heq : (s + 1) + (k + 1) = 2 * (s + 1) - (s - 1 - k + 1) := by omega
          rw [heq, hf_sym _ (by omega)])
    have hf0 : f 0 = 1 := by rw [hf_eq]; simp
    have hfN : f (s + 1) = Real.cos (Real.pi * (d : ℝ)) := by
      rw [hf_eq]; congr 1; field_simp [hN_pos.ne']
    have hsum_fin : ∑ q : Fin s, Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) * (d : ℝ) / ((s + 1 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.range s, f (k + 1) := by
      rw [Fin.sum_univ_eq_sum_range
        (fun k => Real.cos (Real.pi * ((k + 1 : ℕ) : ℝ) * (d : ℝ) / ((s + 1 : ℕ) : ℝ))) s]
      refine Finset.sum_congr rfl fun k _ => (hf_eq (k + 1)).symm
    rw [hsplit1, hfirst, hsecond, hrev, hf0, hfN, hsum_fin]; ring
  have hcos_par : Real.cos (Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ)) =
      Real.cos (Real.pi * (((a : ℤ) + (b : ℤ) : ℤ) : ℝ)) := by
    have : Real.pi * (((a : ℤ) + (b : ℤ) : ℤ) : ℝ) =
        Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) + ((b : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [this, Real.cos_add_int_mul_two_pi]
  have h1 := hfold ((a : ℤ) - (b : ℤ))
  have h2 := hfold ((a : ℤ) + (b : ℤ))
  have hprod : 2 * ∑ q : Fin s,
      Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * (a : ℝ) / ((s + 1 : ℕ) : ℝ)) *
      Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * (b : ℝ) / ((s + 1 : ℕ) : ℝ)) =
      (∑ q : Fin s, Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) / ((s + 1 : ℕ) : ℝ))) -
      (∑ q : Fin s, Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) * (((a : ℤ) + (b : ℤ) : ℤ) : ℝ) / ((s + 1 : ℕ) : ℝ))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    push_cast
    rw [show Real.pi * ((q.val : ℝ) + 1) * ((a : ℝ) - (b : ℝ)) / ((s : ℝ) + 1) =
          Real.pi * ((q.val : ℝ) + 1) * (a : ℝ) / ((s : ℝ) + 1) -
          Real.pi * ((q.val : ℝ) + 1) * (b : ℝ) / ((s : ℝ) + 1) by ring,
        show Real.pi * ((q.val : ℝ) + 1) * ((a : ℝ) + (b : ℝ)) / ((s : ℝ) + 1) =
          Real.pi * ((q.val : ℝ) + 1) * (a : ℝ) / ((s : ℝ) + 1) +
          Real.pi * ((q.val : ℝ) + 1) * (b : ℝ) / ((s : ℝ) + 1) by ring,
        Real.cos_sub, Real.cos_add]; ring
  have h4 : 4 * ∑ q : Fin s,
      Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * (a : ℝ) / ((s + 1 : ℕ) : ℝ)) *
      Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * (b : ℝ) / ((s + 1 : ℕ) : ℝ)) =
      (if ((2 * (s + 1) : ℕ) : ℤ) ∣ ((a : ℤ) - (b : ℤ)) then ((2 * (s + 1) : ℕ) : ℝ) else 0) -
      (if ((2 * (s + 1) : ℕ) : ℤ) ∣ ((a : ℤ) + (b : ℤ)) then ((2 * (s + 1) : ℕ) : ℝ) else 0) := by
    rw [h1, h2, hcos_par]
    linarith [hprod]
  have ha1z : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha1
  have hasz : (a : ℤ) ≤ (s : ℤ) := by exact_mod_cast has
  have hb1z : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb1
  have hbsz : (b : ℤ) ≤ (s : ℤ) := by exact_mod_cast hbs
  have h2Nz : ((2 * (s + 1) : ℕ) : ℤ) = 2 * (s : ℤ) + 2 := by push_cast; ring
  have hndvd_add : ¬ (((2 * (s + 1) : ℕ) : ℤ) ∣ ((a : ℤ) + (b : ℤ))) := by
    intro ⟨k, hk⟩
    rw [h2Nz] at hk
    have hk_pos : 1 ≤ k := by nlinarith
    nlinarith
  have hdvd_sub : (((2 * (s + 1) : ℕ) : ℤ) ∣ ((a : ℤ) - (b : ℤ))) ↔ a = b := by
    constructor
    · intro ⟨k, hk⟩
      rw [h2Nz] at hk
      have hk0 : k = 0 := by nlinarith
      subst hk0; omega
    · intro h; subst h; simp
  simp only [hndvd_add, ↓reduceIte, sub_zero, hdvd_sub] at h4
  split_ifs at h4 ⊢
  · push_cast at h4 ⊢; linarith
  · linarith

/-- **Theorem T02-B9 (Exact Discrete Sine Parseval Diagonalization of `I_s - α A_{P_s}`)**:
    For EVERY `s ≥ 1`, EVERY `α : ℝ`, and EVERY `h : Fin s → ℝ`:
      `((s+1)/2) * pathQuadQ s α h = ∑_q (1 - 2α cos(π(q+1)/(s+1))) * (pathSineD s h q)^2`!
    Zero `Matrix.Spectrum` required! -/
theorem path_sine_quad_form (s : ℕ) (hs : 1 ≤ s) (α : ℝ) (h : Fin s → ℝ) :
    ((s + 1 : ℕ) : ℝ) / 2 * pathQuadQ s α h =
      ∑ q : Fin s, (1 - 2 * α * Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ))) *
        (pathSineD s h q) ^ 2 := by
  have hN_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: Parseval identity `∑ (pathSineD s h q)^2 = ((s+1)/2) ∑ h_j^2`.
  have hP0 : ∑ q : Fin s, (pathSineD s h q) ^ 2 = (((s + 1 : ℕ) : ℝ) / 2) * ∑ j : Fin s, (h j) ^ 2 := by
    have hexp : ∀ q : Fin s, (pathSineD s h q) ^ 2 =
        ∑ i : Fin s, ∑ j : Fin s, h i * h j *
          (Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) *
           Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ))) := by
      intro q; unfold pathSineD; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : ∀ i : Fin s,
        ∑ q : Fin s, ∑ j : Fin s, h i * h j *
          (Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) *
           Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ))) =
        ∑ j : Fin s, h i * h j *
          ∑ q : Fin s, Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) *
            Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) := by
      intro i; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    simp_rw [hswap]
    have hinner : ∀ i : Fin s,
        ∑ j : Fin s, h i * h j *
          ∑ q : Fin s, Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) *
            Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) =
        (((s + 1 : ℕ) : ℝ) / 2) * (h i) ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [sum_sin_orthog s hs (i.val + 1) (i.val + 1) (by omega) (by omega) (by omega) (by omega)]
        simp only [↓reduceIte]; ring
      · intro j _ hji
        rw [sum_sin_orthog s hs (i.val + 1) (j.val + 1) (by omega) (by omega) (by omega) (by omega)]
        have hne : i.val + 1 ≠ j.val + 1 := fun h => hji (Fin.ext (by omega)).symm
        simp only [hne, ↓reduceIte, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    simp_rw [hinner, ← Finset.mul_sum]
  -- Step 2: Adjacency identity `∑ 2 cos(π(q+1)/(s+1)) D_q^2 = (s+1) * ∑_{j<s-1} h_j h_{j+1}`.
  have hP1 : ∑ q : Fin s, 2 * Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) * (pathSineD s h q) ^ 2 =
      ((s + 1 : ℕ) : ℝ) * ∑ j : Fin s, if hlt : j.val + 1 < s then h j * h ⟨j.val + 1, hlt⟩ else 0 := by
    have htrig_shift : ∀ (q : Fin s) (b : Fin s),
        2 * Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) *
          Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((b.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) =
        (if b.val + 1 < s then
          Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((b.val + 2 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) else 0) +
        (if 0 < b.val then
          Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * (b.val : ℝ) / ((s + 1 : ℕ) : ℝ)) else 0) := by
      intro q b
      have hid : 2 * Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) *
          Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((b.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) =
          Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((b.val + 2 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) +
          Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * (b.val : ℝ) / ((s + 1 : ℕ) : ℝ)) := by
        push_cast
        rw [show Real.pi * ((q.val : ℝ) + 1) * ((b.val : ℝ) + 2) / ((s : ℝ) + 1) =
              Real.pi * ((q.val : ℝ) + 1) * ((b.val : ℝ) + 1) / ((s : ℝ) + 1) +
              Real.pi * ((q.val : ℝ) + 1) / ((s : ℝ) + 1) by ring,
            show Real.pi * ((q.val : ℝ) + 1) * (b.val : ℝ) / ((s : ℝ) + 1) =
              Real.pi * ((q.val : ℝ) + 1) * ((b.val : ℝ) + 1) / ((s : ℝ) + 1) -
              Real.pi * ((q.val : ℝ) + 1) / ((s : ℝ) + 1) by ring,
            Real.sin_add, Real.sin_sub]; ring
      rw [hid]
      have hR0 : ¬ b.val + 1 < s →
          Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((b.val + 2 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) = 0 := by
        intro hnot
        have hbN : b.val + 2 = s + 1 := by have := b.isLt; omega
        rw [hbN, show Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ) =
            ((q.val + 1 : ℕ) : ℝ) * Real.pi by field_simp [hN_pos.ne']]
        exact Real.sin_nat_mul_pi (q.val + 1)
      have hL0 : ¬ 0 < b.val →
          Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * (b.val : ℝ) / ((s + 1 : ℕ) : ℝ)) = 0 := by
        intro hnot; have hb0 : b.val = 0 := by omega
        rw [hb0]; simp
      by_cases hR : b.val + 1 < s <;> by_cases hL : 0 < b.val
      · simp only [hR, hL, ↓reduceIte]
      · simp only [hR, hL, ↓reduceIte, hL0 hL]
      · simp only [hR, hL, ↓reduceIte, hR0 hR]
      · simp only [hR, hL, ↓reduceIte, hR0 hR, hL0 hL]
    have hexp : ∀ q : Fin s,
        2 * Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) * (pathSineD s h q) ^ 2 =
        ∑ i : Fin s, ∑ j : Fin s, h i * h j *
          (Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) *
            ((if j.val + 1 < s then
              Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((j.val + 2 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) else 0) +
             (if 0 < j.val then
              Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * (j.val : ℝ) / ((s + 1 : ℕ) : ℝ)) else 0))) := by
      intro q; unfold pathSineD; rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← htrig_shift q j]; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : ∀ i : Fin s,
        ∑ q : Fin s, ∑ j : Fin s, h i * h j *
          (Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) *
            ((if j.val + 1 < s then
              Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((j.val + 2 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) else 0) +
             (if 0 < j.val then
              Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * (j.val : ℝ) / ((s + 1 : ℕ) : ℝ)) else 0))) =
        ∑ j : Fin s, h i * h j *
          ((if j.val + 1 < s then
              ∑ q : Fin s, Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) *
                Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((j.val + 2 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) else 0) +
           (if 0 < j.val then
              ∑ q : Fin s, Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) *
                Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * (j.val : ℝ) / ((s + 1 : ℕ) : ℝ)) else 0)) := by
      intro i; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      have hite1 : (if j.val + 1 < s then
          ∑ q : Fin s, Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) *
            Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((j.val + 2 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) else 0) =
          ∑ q : Fin s, Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) *
            (if j.val + 1 < s then
              Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((j.val + 2 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) else 0) := by
        split_ifs <;> simp
      have hite2 : (if 0 < j.val then
          ∑ q : Fin s, Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) *
            Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * (j.val : ℝ) / ((s + 1 : ℕ) : ℝ)) else 0) =
          ∑ q : Fin s, Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) *
            (if 0 < j.val then
              Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * (j.val : ℝ) / ((s + 1 : ℕ) : ℝ)) else 0) := by
        split_ifs <;> simp
      rw [hite1, hite2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    simp_rw [hswap]
    have heval : ∀ i j : Fin s,
        (if j.val + 1 < s then
          ∑ q : Fin s, Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) *
            Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((j.val + 2 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) else 0) +
        (if 0 < j.val then
          ∑ q : Fin s, Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) *
            Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * (j.val : ℝ) / ((s + 1 : ℕ) : ℝ)) else 0) =
        ((if j.val + 1 < s then (if i.val = j.val + 1 then ((s + 1 : ℕ) : ℝ) / 2 else 0) else 0) +
         (if 0 < j.val then (if i.val + 1 = j.val then ((s + 1 : ℕ) : ℝ) / 2 else 0) else 0)) := by
      intro i j
      congr 1
      · by_cases hR : j.val + 1 < s
        · simp only [hR, ↓reduceIte]
          rw [sum_sin_orthog s hs (i.val + 1) (j.val + 2) (by omega) (by omega) (by omega) (by omega)]
          have : (i.val + 1 = j.val + 2) ↔ (i.val = j.val + 1) := by omega
          simp only [this]
        · simp only [hR, ↓reduceIte]
      · by_cases hL : 0 < j.val
        · simp only [hL, ↓reduceIte]
          rw [sum_sin_orthog s hs (i.val + 1) j.val (by omega) (by omega) (by omega) (by omega)]
        · simp only [hL, ↓reduceIte]
    simp_rw [heval]
    have hsplit : ∀ i : Fin s,
        ∑ j : Fin s, h i * h j *
          ((if j.val + 1 < s then (if i.val = j.val + 1 then ((s + 1 : ℕ) : ℝ) / 2 else 0) else 0) +
           (if 0 < j.val then (if i.val + 1 = j.val then ((s + 1 : ℕ) : ℝ) / 2 else 0) else 0)) =
        (((s + 1 : ℕ) : ℝ) / 2) * (if hL : 0 < i.val then h i * h ⟨i.val - 1, by omega⟩ else 0) +
        (((s + 1 : ℕ) : ℝ) / 2) * (if hR : i.val + 1 < s then h i * h ⟨i.val + 1, hR⟩ else 0) := by
      intro i
      have hexp' : ∀ j : Fin s,
          h i * h j *
            ((if j.val + 1 < s then (if i.val = j.val + 1 then ((s + 1 : ℕ) : ℝ) / 2 else 0) else 0) +
             (if 0 < j.val then (if i.val + 1 = j.val then ((s + 1 : ℕ) : ℝ) / 2 else 0) else 0)) =
          h i * h j * (if j.val + 1 < s then (if i.val = j.val + 1 then ((s + 1 : ℕ) : ℝ) / 2 else 0) else 0) +
          h i * h j * (if 0 < j.val then (if i.val + 1 = j.val then ((s + 1 : ℕ) : ℝ) / 2 else 0) else 0) :=
        fun j => by ring
      simp_rw [hexp', Finset.sum_add_distrib]
      congr 1
      · by_cases hL : 0 < i.val
        · simp only [hL, ↓reduceDIte]
          rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin s)]
          · have hlt : i.val - 1 + 1 < s := by have := i.isLt; omega
            have heq : i.val = i.val - 1 + 1 := by omega
            dsimp only
            rw [ite_eq_left hlt, ite_eq_left heq]; ring
          · intro j _ hne
            split_ifs with hR heq
            · exact absurd (Fin.ext (by dsimp; omega)) hne
            · ring
            · ring
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · simp only [hL, ↓reduceDIte, mul_zero]
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hR heq
          · omega
          · ring
          · ring
      · by_cases hR : i.val + 1 < s
        · simp only [hR, ↓reduceDIte]
          rw [Finset.sum_eq_single (⟨i.val + 1, hR⟩ : Fin s)]
          · have hpos : 0 < i.val + 1 := by omega
            dsimp only
            rw [ite_eq_left hpos, ite_eq_left rfl]; ring
          · intro j _ hne
            split_ifs with hL heq
            · exact absurd (Fin.ext (by dsimp; omega)) hne
            · ring
            · ring
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · simp only [hR, ↓reduceDIte, mul_zero]
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hL heq
          · have := j.isLt; omega
          · ring
          · ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsym_edge : ∑ i : Fin s, (if hL : 0 < i.val then h i * h ⟨i.val - 1, by omega⟩ else 0) =
        ∑ i : Fin s, if hR : i.val + 1 < s then h i * h ⟨i.val + 1, hR⟩ else 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin s => 0 < i.val),
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin s => i.val + 1 < s)]
      have hzL : ∑ x ∈ Finset.univ.filter (fun i : Fin s => ¬ 0 < i.val),
          (if hL : 0 < x.val then h x * h ⟨x.val - 1, by omega⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
      have hzR : ∑ x ∈ Finset.univ.filter (fun i : Fin s => ¬ i.val + 1 < s),
          (if hR : x.val + 1 < s then h x * h ⟨x.val + 1, hR⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
      rw [hzL, hzR, add_zero, add_zero]
      refine Finset.sum_bij (fun i hi => ⟨i.val - 1, by have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hi).2; have := i.isLt; dsimp; omega⟩)
        (fun a ha b hb heq => Fin.ext (by
          have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
          have hv := congrArg Fin.val heq; dsimp at hv; omega))
        (fun j hj => ⟨⟨j.val + 1, (Finset.mem_filter.mp hj).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by simp)⟩)
        (fun i hi => by
          have hi' := (Finset.mem_filter.mp hi).2
          have hi_lt : i.val - 1 + 1 < s := by have := i.isLt; omega
          simp only [hi', hi_lt, ↓reduceDIte]
          have hidx : (⟨i.val - 1 + 1, hi_lt⟩ : Fin s) = i := Fin.ext (by dsimp; omega)
          rw [hidx, mul_comm])
    rw [hsym_edge]; ring
  have hrhs : ∑ q : Fin s, (1 - 2 * α * Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ))) *
      (pathSineD s h q) ^ 2 =
      (∑ q : Fin s, (pathSineD s h q) ^ 2) -
      α * (∑ q : Fin s, 2 * Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) * (pathSineD s h q) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  unfold pathQuadQ
  rw [hrhs, hP0, hP1]; ring

/-- Injectivity of the discrete sine transform `pathSineD` (immediate Parseval corollary). -/
private lemma pathSineD_injective (s : ℕ) (hs : 1 ≤ s) (f : Fin s → ℝ)
    (hf0 : ∀ q : Fin s, pathSineD s f q = 0) : f = 0 := by
  have hP0 := path_sine_quad_form s hs 0 f
  have hsum0 : ∑ q : Fin s, (1 - 2 * (0 : ℝ) * Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ))) *
      (pathSineD s f q) ^ 2 = 0 :=
    Finset.sum_eq_zero fun q _ => by rw [hf0 q]; ring
  rw [hsum0] at hP0
  unfold pathQuadQ at hP0
  simp only [mul_zero, zero_mul, sub_zero] at hP0
  have hN_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) / 2 := by positivity
  have hsq0 : ∑ j : Fin s, (f j) ^ 2 = 0 := (mul_eq_zero.mp hP0).resolve_left hN_pos.ne'
  ext j
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (f i))).mp hsq0 j (Finset.mem_univ _))

/-- **Theorem T02-B10 (Exact Uniform Cycle Bound on `[0, α_ssb m]`, Uniqueness on `[0, α_ssb m)`, & Non-Fundamental Mode Vanishing)**:
    For every `m ≥ 5`, `0 ≤ α ≤ α_ssb m`, and `w : Fin m → ℝ` with `∑ w = 1`:
    (1) `F_cycle m α w ≤ F_cycle m α (1/m)`;
    (2) If `α < α_ssb m`, equality holds iff `w = fun _ => 1/m`;
    (3) Whenever equality holds, all non-fundamental Fourier modes vanish
        (`∀ q : Fin m, q.val ≠ 0 → q.val ≠ 1 → q.val ≠ m - 1 → C q = 0 ∧ S q = 0`; the full `↔`
        characterization of the 2D regular `m`-gon coexistence face at `α = α_ssb m` is proved in
        Module 3, `cycle_ssb_coexistence_polygon`). -/
theorem cycle_uniform_max_le_ssb (m : ℕ) (hm : 5 ≤ m) (α : ℝ) (hα0 : 0 ≤ α) (hαle : α ≤ α_ssb m)
    (w : Fin m → ℝ) (hw1 : ∑ i : Fin m, w i = 1) :
    let h : Fin m → ℝ := fun i => w i - 1 / (m : ℝ)
    let C : Fin m → ℝ := fun q => ∑ j : Fin m, h j * Real.cos (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ))
    let S : Fin m → ℝ := fun q => ∑ j : Fin m, h j * Real.sin (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ))
    F_cycle m α w ≤ F_cycle m α (fun _ => 1 / (m : ℝ)) ∧
    (α < α_ssb m → (F_cycle m α w = F_cycle m α (fun _ => 1 / (m : ℝ)) ↔ w = fun _ => 1 / (m : ℝ))) ∧
    (F_cycle m α w = F_cycle m α (fun _ => 1 / (m : ℝ)) →
      ∀ q : Fin m, q.val ≠ 0 → q.val ≠ 1 → q.val ≠ m - 1 → C q = 0 ∧ S q = 0) := by
  intro h C S
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum0 : ∑ i : Fin m, h i = 0 := by
    dsimp [h]; rw [Finset.sum_sub_distrib, hw1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; field_simp [hm_pos.ne']; ring
  have hw_eq : (fun i => 1 / (m : ℝ) + h i) = w := by ext i; dsimp [h]; ring
  have hF := cycle_fourier_quad_form m (by omega) α h hsum0
  dsimp only at hF; rw [hw_eq] at hF
  have hP0 := cycle_fourier_quad_form m (by omega) 0 h hsum0
  dsimp only at hP0; rw [hw_eq] at hP0
  have hC0 : C ⟨0, by omega⟩ = 0 := by dsimp [C]; simpa using hsum0
  have hS0 : S ⟨0, by omega⟩ = 0 := by dsimp [S]; simp
  have hpi := Real.pi_pos
  have hm5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2pi_le : 2 * Real.pi / (m : ℝ) ≤ Real.pi := by rw [div_le_iff₀ hm_pos]; nlinarith
  have hcos1_pos : 0 < Real.cos (2 * Real.pi / (m : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [show (0 : ℝ) < 2 * Real.pi / (m : ℝ) by positivity],
      by rw [div_lt_div_iff₀ hm_pos two_pos]; nlinarith⟩
  have h2α_le : 2 * α * Real.cos (2 * Real.pi / (m : ℝ)) ≤ 1 := by
    unfold α_ssb at hαle
    have h1 : α * (2 * Real.cos (2 * Real.pi / (m : ℝ))) ≤ 1 := (le_div_iff₀ (by positivity)).mp hαle
    linarith
  have hcos_le : ∀ q : Fin m, q.val ≠ 0 →
      Real.cos (2 * Real.pi * (q.val : ℝ) / (m : ℝ)) ≤ Real.cos (2 * Real.pi / (m : ℝ)) := by
    intro q hq0
    have hq1 : 1 ≤ q.val := by omega
    by_cases hhalf : 2 * q.val ≤ m
    · have h1 : 2 * Real.pi / (m : ℝ) ≤ 2 * Real.pi * (q.val : ℝ) / (m : ℝ) := by
        have hq1' : (1 : ℝ) ≤ (q.val : ℝ) := by exact_mod_cast hq1
        exact div_le_div_of_nonneg_right (by nlinarith) hm_pos.le
      have h2 : 2 * Real.pi * (q.val : ℝ) / (m : ℝ) ≤ Real.pi := by
        have : (2 : ℝ) * (q.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast hhalf
        rw [div_le_iff₀ hm_pos]; nlinarith
      exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, h2pi_le⟩ ⟨by positivity, h2⟩ h1
    · have h2' : 2 * Real.pi * ((m - q.val : ℕ) : ℝ) / (m : ℝ) ≤ Real.pi := by
        have : (2 : ℝ) * ((m - q.val : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * (m - q.val) ≤ m)
        rw [div_le_iff₀ hm_pos]; nlinarith
      have h1' : 2 * Real.pi / (m : ℝ) ≤ 2 * Real.pi * ((m - q.val : ℕ) : ℝ) / (m : ℝ) := by
        have : (1 : ℝ) ≤ ((m - q.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - q.val)
        exact div_le_div_of_nonneg_right (by nlinarith) hm_pos.le
      have hsym : Real.cos (2 * Real.pi * (q.val : ℝ) / (m : ℝ)) =
          Real.cos (2 * Real.pi * ((m - q.val : ℕ) : ℝ) / (m : ℝ)) := by
        rw [Nat.cast_sub (by omega : q.val ≤ m)]
        have : 2 * Real.pi * ((m : ℝ) - (q.val : ℝ)) / (m : ℝ) =
            -(2 * Real.pi * (q.val : ℝ) / (m : ℝ)) + 2 * Real.pi := by field_simp [hm_pos.ne']; ring
        rw [this, Real.cos_add_two_pi, Real.cos_neg]
      rw [hsym]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, h2pi_le⟩ ⟨by positivity, h2'⟩ h1'
  have hcos_lt : ∀ q : Fin m, q.val ≠ 0 → q.val ≠ 1 → q.val ≠ m - 1 →
      Real.cos (2 * Real.pi * (q.val : ℝ) / (m : ℝ)) < Real.cos (2 * Real.pi / (m : ℝ)) := by
    intro q hq0 hq1 hqm
    by_cases hhalf : 2 * q.val ≤ m
    · have h1 : 2 * Real.pi / (m : ℝ) < 2 * Real.pi * (q.val : ℝ) / (m : ℝ) := by
        have : (1 : ℝ) < (q.val : ℝ) := by exact_mod_cast (by omega : 1 < q.val)
        exact div_lt_div_of_pos_right (by nlinarith) hm_pos
      have h2 : 2 * Real.pi * (q.val : ℝ) / (m : ℝ) ≤ Real.pi := by
        have : (2 : ℝ) * (q.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast hhalf
        rw [div_le_iff₀ hm_pos]; nlinarith
      exact Real.strictAntiOn_cos ⟨by positivity, h2pi_le⟩ ⟨by positivity, h2⟩ h1
    · have h2' : 2 * Real.pi * ((m - q.val : ℕ) : ℝ) / (m : ℝ) ≤ Real.pi := by
        have : (2 : ℝ) * ((m - q.val : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * (m - q.val) ≤ m)
        rw [div_le_iff₀ hm_pos]; nlinarith
      have h1' : 2 * Real.pi / (m : ℝ) < 2 * Real.pi * ((m - q.val : ℕ) : ℝ) / (m : ℝ) := by
        have : (1 : ℝ) < ((m - q.val : ℕ) : ℝ) := by exact_mod_cast (by have := q.isLt; omega : 1 < m - q.val)
        exact div_lt_div_of_pos_right (by nlinarith) hm_pos
      have hsym : Real.cos (2 * Real.pi * (q.val : ℝ) / (m : ℝ)) =
          Real.cos (2 * Real.pi * ((m - q.val : ℕ) : ℝ) / (m : ℝ)) := by
        rw [Nat.cast_sub (by omega : q.val ≤ m)]
        have : 2 * Real.pi * ((m : ℝ) - (q.val : ℝ)) / (m : ℝ) =
            -(2 * Real.pi * (q.val : ℝ) / (m : ℝ)) + 2 * Real.pi := by field_simp [hm_pos.ne']; ring
        rw [this, Real.cos_add_two_pi, Real.cos_neg]
      rw [hsym]
      exact Real.strictAntiOn_cos ⟨by positivity, h2pi_le⟩ ⟨by positivity, h2'⟩ h1'
  have hterm_nn : ∀ q : Fin m,
      0 ≤ (1 - 2 * α * Real.cos (2 * Real.pi * (q.val : ℝ) / (m : ℝ))) * ((C q) ^ 2 + (S q) ^ 2) := by
    intro q
    by_cases hq0 : q.val = 0
    · have hqeq : q = ⟨0, by omega⟩ := Fin.ext hq0
      rw [hqeq, hC0, hS0]; simp
    · have hc := hcos_le q hq0
      have hlam : 0 ≤ 1 - 2 * α * Real.cos (2 * Real.pi * (q.val : ℝ) / (m : ℝ)) := by nlinarith
      positivity
  have hsum_nn : 0 ≤ ∑ q : Fin m, (1 - 2 * α * Real.cos (2 * Real.pi * (q.val : ℝ) / (m : ℝ))) * ((C q) ^ 2 + (S q) ^ 2) :=
    Finset.sum_nonneg fun q _ => hterm_nn q
  have hle : F_cycle m α w ≤ F_cycle m α (fun _ => 1 / (m : ℝ)) := by nlinarith [hF, hsum_nn]
  refine ⟨hle, ?_, ?_⟩
  · intro hαlt
    constructor
    · intro heq
      have h2α_lt : 2 * α * Real.cos (2 * Real.pi / (m : ℝ)) < 1 := by
        unfold α_ssb at hαlt
        have h1 : α * (2 * Real.cos (2 * Real.pi / (m : ℝ))) < 1 := (lt_div_iff₀ (by positivity)).mp hαlt
        linarith
      have hsum0' : ∑ q : Fin m, (1 - 2 * α * Real.cos (2 * Real.pi * (q.val : ℝ) / (m : ℝ))) * ((C q) ^ 2 + (S q) ^ 2) = 0 := by
        rw [← hF, heq, sub_self, mul_zero]
      have hall0 : ∀ q : Fin m, (C q) ^ 2 + (S q) ^ 2 = 0 := by
        intro q
        by_cases hq0 : q.val = 0
        · have hqeq : q = ⟨0, by omega⟩ := Fin.ext hq0; rw [hqeq, hC0, hS0]; ring
        · have hqterm := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm_nn i)).mp hsum0' q (Finset.mem_univ _)
          have hlam_pos : 0 < 1 - 2 * α * Real.cos (2 * Real.pi * (q.val : ℝ) / (m : ℝ)) := by
            nlinarith [hcos_le q hq0]
          exact (mul_eq_zero.mp hqterm).resolve_left hlam_pos.ne'
      have hP0_sum : ∑ q : Fin m, (1 - 2 * (0 : ℝ) * Real.cos (2 * Real.pi * (q.val : ℝ) / (m : ℝ))) * ((C q) ^ 2 + (S q) ^ 2) = 0 :=
        Finset.sum_eq_zero fun q _ => by rw [hall0 q, mul_zero]
      rw [hP0_sum] at hP0
      have hF0_eq : F_cycle m 0 (fun _ => 1 / (m : ℝ)) - F_cycle m 0 w = ∑ i : Fin m, (h i) ^ 2 := by
        unfold F_cycle
        have h1 : ∑ i : Fin m, (w i) ^ 2 - ∑ i : Fin m, (1 / (m : ℝ)) ^ 2 = ∑ i : Fin m, (h i) ^ 2 := by
          have : ∑ i : Fin m, (w i) ^ 2 = ∑ i : Fin m, ((1 / (m : ℝ)) ^ 2 + 2 * (1 / (m : ℝ)) * h i + (h i) ^ 2) :=
            Finset.sum_congr rfl fun i _ => by dsimp [h]; ring
          rw [this, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum0]; ring
        linarith
      have hsq0 : ∑ i : Fin m, (h i) ^ 2 = 0 := by nlinarith [hP0, hF0_eq]
      ext i
      have hi0 : (h i) ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (h j))).mp hsq0 i (Finset.mem_univ _)
      have : h i = 0 := sq_eq_zero_iff.mp hi0
      dsimp [h] at this; linarith
    · intro h'; rw [h']
  · intro heq q hq0 hq1 hqm
    have hsum0' : ∑ q' : Fin m, (1 - 2 * α * Real.cos (2 * Real.pi * (q'.val : ℝ) / (m : ℝ))) * ((C q') ^ 2 + (S q') ^ 2) = 0 := by
      rw [← hF, heq, sub_self, mul_zero]
    have hqterm := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm_nn i)).mp hsum0' q (Finset.mem_univ _)
    have hlam_pos : 0 < 1 - 2 * α * Real.cos (2 * Real.pi * (q.val : ℝ) / (m : ℝ)) := by
      rcases eq_or_lt_of_le hα0 with rfl | hαpos
      · simp
      · have hclt := hcos_lt q hq0 hq1 hqm
        nlinarith [h2α_le]
    have hcs0 : (C q) ^ 2 + (S q) ^ 2 = 0 := (mul_eq_zero.mp hqterm).resolve_left hlam_pos.ne'
    exact ⟨sq_eq_zero_iff.mp (by linarith [sq_nonneg (C q), sq_nonneg (S q), hcs0]),
           sq_eq_zero_iff.mp (by linarith [sq_nonneg (C q), sq_nonneg (S q), hcs0])⟩

/-- **Theorem T02-B11 (Sub-Threshold Path Bound `F_path s α w ≤ 1`)**:
    For every `s ≥ 1`, `α ≥ 0` with `2 α cos(π/(s+1)) ≤ 1`, and EVERY `w : Fin s → ℝ`:
    `F_path s α w ≤ 1`! -/
theorem path_le_one_of_cos_le (s : ℕ) (hs : 1 ≤ s) (α : ℝ) (hα0 : 0 ≤ α)
    (hsub : 2 * α * Real.cos (Real.pi / ((s + 1 : ℕ) : ℝ)) ≤ 1) (w : Fin s → ℝ) :
    F_path s α w ≤ 1 := by
  have hP := path_sine_quad_form s hs α w
  have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi := Real.pi_pos
  have hpi_le : Real.pi / ((s + 1 : ℕ) : ℝ) ≤ Real.pi := by
    have : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ s + 1)
    rw [div_le_iff₀ hs1_pos]; nlinarith
  have hcos_le : ∀ q : Fin s,
      Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) ≤
      Real.cos (Real.pi / ((s + 1 : ℕ) : ℝ)) := by
    intro q
    have h1 : Real.pi / ((s + 1 : ℕ) : ℝ) ≤ Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((q.val + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ q.val + 1)
      exact div_le_div_of_nonneg_right (by nlinarith) hs1_pos.le
    have h2 : Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ) ≤ Real.pi := by
      have : ((q.val + 1 : ℕ) : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by have := q.isLt; omega : q.val + 1 ≤ s + 1)
      rw [div_le_iff₀ hs1_pos]; nlinarith
    exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, hpi_le⟩ ⟨by positivity, h2⟩ h1
  have hsum_nn : 0 ≤ ∑ q : Fin s,
      (1 - 2 * α * Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ))) *
        (pathSineD s w q) ^ 2 := by
    refine Finset.sum_nonneg fun q _ => ?_
    have : 0 ≤ 1 - 2 * α * Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) := by
      nlinarith [hcos_le q]
    positivity
  rw [F_path_eq_one_sub_pathQuadQ]
  nlinarith [hP, hsum_nn]

/-- Helper: discrete sine transform of the `q = 2` antisymmetric mode `sin(2π(j+1)/(s+1))`. -/
private lemma pathSineD_mode2 (s : ℕ) (hs : 3 ≤ s) (q : Fin s) :
    pathSineD s (fun j => Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ))) q =
      if q.val = 1 then ((s + 1 : ℕ) : ℝ) / 2 else 0 := by
  unfold pathSineD
  have hsym : ∑ j : Fin s,
      Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) *
      Real.sin (Real.pi * ((q.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) =
      ∑ j : Fin s,
        Real.sin (Real.pi * ((j.val + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) *
        Real.sin (Real.pi * ((j.val + 1 : ℕ) : ℝ) * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun j _ => by
      congr 2 <;> (push_cast; ring)
  rw [hsym, sum_sin_orthog s (by omega) 2 (q.val + 1) (by omega) (by omega) (by omega) (by omega)]
  have : (2 = q.val + 1) ↔ (q.val = 1) := by omega
  simp [this]

/-- **Theorem T02-B12 (Antisymmetric Mode Instability Killing `P_s` Past `α_path s` for `s ≥ 4`)**:
    For every `s ≥ 4` and `α > α_path s`, NO strictly positive probability vector `w : Fin s → ℝ`
    can be a global maximizer of `F_path s α` on the simplex `Δ_s`!
    (Note: `s = 3` is immune because `cos(2π/4) = 0`, which is why `P_3` is immortal!) -/
theorem path_antisym_unstable (s : ℕ) (hs : 4 ≤ s) (α : ℝ) (hα : α_path s < α)
    (w : Fin s → ℝ) (hw_pos : ∀ j : Fin s, 0 < w j) (hw1 : ∑ j : Fin s, w j = 1) :
    ∃ w' : Fin s → ℝ, (∀ j, 0 ≤ w' j) ∧ (∑ j, w' j = 1) ∧ F_path s α w < F_path s α w' := by
  have hN_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi := Real.pi_pos
  let v : Fin s → ℝ := fun j => Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ))
  have hv_anti : ∀ j : Fin s, v ⟨s - 1 - j.val, by omega⟩ = -v j := by
    intro j; dsimp [v]
    have hcast : ((s - 1 - j.val + 1 : ℕ) : ℝ) = ((s + 1 : ℕ) : ℝ) - ((j.val + 1 : ℕ) : ℝ) := by
      have : s - 1 - j.val + 1 = (s + 1) - (j.val + 1) := by have := j.isLt; omega
      rw [this, Nat.cast_sub (by have := j.isLt; omega)]
    rw [hcast, show 2 * Real.pi * (((s + 1 : ℕ) : ℝ) - ((j.val + 1 : ℕ) : ℝ)) / ((s + 1 : ℕ) : ℝ) =
        -(2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) + 2 * Real.pi by
          field_simp [hN_pos.ne']; ring,
      Real.sin_add_two_pi, Real.sin_neg]
  have hv_sum0 : ∑ j : Fin s, v j = 0 := by
    have hrev : ∑ j : Fin s, v ⟨s - 1 - j.val, by omega⟩ = ∑ j : Fin s, v j := by
      refine Finset.sum_bij (fun j _ => ⟨s - 1 - j.val, by omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := a.isLt; have := b.isLt; omega))
        (fun j _ => ⟨⟨s - 1 - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; have := j.isLt; omega)⟩)
        (fun _ _ => rfl)
    simp_rw [hv_anti, Finset.sum_neg_distrib] at hrev
    linarith
  have hQ_v : pathQuadQ s α v =
      (((s + 1 : ℕ) : ℝ) / 2) * (1 - 2 * α * Real.cos (2 * Real.pi / ((s + 1 : ℕ) : ℝ))) := by
    have hP := path_sine_quad_form s (by omega) α v
    have hsum_q : ∑ q : Fin s,
        (1 - 2 * α * Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ))) * (pathSineD s v q) ^ 2 =
        (1 - 2 * α * Real.cos (2 * Real.pi / ((s + 1 : ℕ) : ℝ))) * (((s + 1 : ℕ) : ℝ) / 2) ^ 2 := by
      rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin s)]
      · rw [pathSineD_mode2 s (by omega) ⟨1, by omega⟩]
        simp only [↓reduceIte]
        have harg : Real.pi * ((1 + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ) = 2 * Real.pi / ((s + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [harg]
      · intro q _ hne
        have hq1 : q.val ≠ 1 := fun h => hne (Fin.ext h)
        rw [pathSineD_mode2 s (by omega) q]; simp only [hq1, ↓reduceIte]; ring
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hsum_q] at hP
    have hN2_ne : ((s + 1 : ℕ) : ℝ) / 2 ≠ 0 := by positivity
    exact mul_left_cancel₀ hN2_ne (by linarith [hP, show (((s + 1 : ℕ) : ℝ) / 2) *
      ((((s + 1 : ℕ) : ℝ) / 2) * (1 - 2 * α * Real.cos (2 * Real.pi / ((s + 1 : ℕ) : ℝ)))) =
      (1 - 2 * α * Real.cos (2 * Real.pi / ((s + 1 : ℕ) : ℝ))) * (((s + 1 : ℕ) : ℝ) / 2) ^ 2 by ring])
  have hcos_pos : 0 < Real.cos (2 * Real.pi / ((s + 1 : ℕ) : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [show (0 : ℝ) < 2 * Real.pi / ((s + 1 : ℕ) : ℝ) by positivity],
      by have h5 : (5 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ s + 1)
         rw [div_lt_div_iff₀ hN_pos two_pos]; nlinarith⟩
  have hlam_neg : 1 - 2 * α * Real.cos (2 * Real.pi / ((s + 1 : ℕ) : ℝ)) < 0 := by
    unfold α_path at hα
    have h1 : 1 < α * (2 * Real.cos (2 * Real.pi / ((s + 1 : ℕ) : ℝ))) := (div_lt_iff₀ (by positivity)).mp hα
    linarith
  have hQv_neg : pathQuadQ s α v < 0 := by
    rw [hQ_v]; exact mul_neg_of_pos_of_neg (by positivity) hlam_neg
  obtain ⟨jmin, _, hjmin⟩ := Finset.exists_min_image Finset.univ w (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  let t : ℝ := w jmin / 2
  have ht_pos : 0 < t := by dsimp [t]; linarith [hw_pos jmin]
  have hv_bd : ∀ j : Fin s, |v j| ≤ 1 := fun j => Real.abs_sin_le_one _
  have hplus_nn : ∀ j : Fin s, 0 ≤ w j + t * v j := by
    intro j; have := (abs_le.mp (hv_bd j)).1; have := hjmin j (Finset.mem_univ _)
    nlinarith [ht_pos, show t = w jmin / 2 from rfl]
  have hminus_nn : ∀ j : Fin s, 0 ≤ w j - t * v j := by
    intro j; have := (abs_le.mp (hv_bd j)).2; have := hjmin j (Finset.mem_univ _)
    nlinarith [ht_pos, show t = w jmin / 2 from rfl]
  have hplus_sum : ∑ j : Fin s, (w j + t * v j) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw1, hv_sum0]; ring
  have hminus_sum : ∑ j : Fin s, (w j - t * v j) = 1 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, hv_sum0]; ring
  have hpar : F_path s α (fun j => w j + t * v j) + F_path s α (fun j => w j - t * v j) =
      2 * F_path s α w - 2 * t ^ 2 * pathQuadQ s α v := by
    rw [F_path_eq_one_sub_pathQuadQ, F_path_eq_one_sub_pathQuadQ, F_path_eq_one_sub_pathQuadQ]
    unfold pathQuadQ
    have hsq : ∑ j : Fin s, (w j + t * v j) ^ 2 + ∑ j : Fin s, (w j - t * v j) ^ 2 =
        2 * ∑ j : Fin s, (w j) ^ 2 + 2 * t ^ 2 * ∑ j : Fin s, (v j) ^ 2 := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hedge : (∑ j : Fin s, if hlt : j.val + 1 < s then (w j + t * v j) * (w ⟨j.val + 1, hlt⟩ + t * v ⟨j.val + 1, hlt⟩) else 0) +
        (∑ j : Fin s, if hlt : j.val + 1 < s then (w j - t * v j) * (w ⟨j.val + 1, hlt⟩ - t * v ⟨j.val + 1, hlt⟩) else 0) =
        2 * (∑ j : Fin s, if hlt : j.val + 1 < s then w j * w ⟨j.val + 1, hlt⟩ else 0) +
        2 * t ^ 2 * (∑ j : Fin s, if hlt : j.val + 1 < s then v j * v ⟨j.val + 1, hlt⟩ else 0) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have hedge_α := congrArg (fun x => 2 * α * x) hedge
    linarith [hsq, hedge_α]
  have hgt : 2 * F_path s α w < F_path s α (fun j => w j + t * v j) + F_path s α (fun j => w j - t * v j) := by
    have : 0 < -2 * t ^ 2 * pathQuadQ s α v := by nlinarith [sq_pos_of_pos ht_pos, hQv_neg]
    linarith
  rcases le_or_gt (F_path s α (fun j => w j + t * v j)) (F_path s α w) with h1 | h1
  · exact ⟨fun j => w j - t * v j, hminus_nn, hminus_sum, by linarith⟩
  · exact ⟨fun j => w j + t * v j, hplus_nn, hplus_sum, h1⟩

/-- **Theorem T02-B13 (Full-Cycle Instability Above `α_ssb m`)**:
    For every `m ≥ 5` and `α > α_ssb m`, NO strictly positive probability vector `w : Fin m → ℝ`
    can be a global maximizer of `F_cycle m α` on the simplex `Δ_m`! -/
theorem cycle_unstable_above_ssb (m : ℕ) (hm : 5 ≤ m) (α : ℝ) (hα : α_ssb m < α)
    (w : Fin m → ℝ) (hw_pos : ∀ j : Fin m, 0 < w j) (hw1 : ∑ j : Fin m, w j = 1) :
    ∃ w' : Fin m → ℝ, (∀ j, 0 ≤ w' j) ∧ (∑ j, w' j = 1) ∧ F_cycle m α w < F_cycle m α w' := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi := Real.pi_pos
  let v : Fin m → ℝ := fun j => Real.cos (2 * Real.pi * (j.val : ℝ) / (m : ℝ))
  have hv_sum0 : ∑ j : Fin m, v j = 0 := by
    have h1 := sum_cos_two_pi_div m (by omega) 1
    have hndvd : ¬ ((m : ℤ) ∣ (1 : ℤ)) := by
      intro ⟨k, hk⟩
      have h1' : (5 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      rcases eq_or_ne k 0 with rfl | hk0
      · simp at hk
      · have hk1 : 1 ≤ |k| := Int.one_le_abs hk0
        have : (5 : ℤ) ≤ |(m : ℤ) * k| := by
          rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ m)]; nlinarith
        have : |(m : ℤ) * k| = 1 := by rw [← hk]; norm_num
        omega
    simp only [hndvd, ↓reduceIte, Int.cast_one, mul_one] at h1
    exact h1
  have hQv_eq : ∑ j : Fin m, (v j) ^ 2 -
      2 * α * ∑ j : Fin m, v j * v ⟨(j.val + 1) % m, Nat.mod_lt _ (Fin.pos j)⟩ =
      (1 - 2 * α * Real.cos (2 * Real.pi / (m : ℝ))) * ∑ j : Fin m, (v j) ^ 2 := by
    have hrec : ∀ j : Fin m,
        v ⟨(j.val + 1) % m, Nat.mod_lt _ (Fin.pos j)⟩ + v ⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ =
        2 * Real.cos (2 * Real.pi / (m : ℝ)) * v j := by
      intro j; dsimp [v]
      have hplus : Real.cos (2 * Real.pi * (((j.val + 1) % m : ℕ) : ℝ) / (m : ℝ)) =
          Real.cos (2 * Real.pi * (j.val : ℝ) / (m : ℝ) + 2 * Real.pi / (m : ℝ)) := by
        by_cases hlt : j.val + 1 < m
        · rw [Nat.mod_eq_of_lt hlt]; push_cast; congr 1; ring
        · have heq : j.val + 1 = m := by have := j.isLt; omega
          rw [heq, Nat.mod_self]; simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]
          have : 2 * Real.pi * (j.val : ℝ) / (m : ℝ) + 2 * Real.pi / (m : ℝ) = 2 * Real.pi := by
            have hj : (j.val : ℝ) + 1 = (m : ℝ) := by exact_mod_cast heq
            field_simp [hm_pos.ne']; nlinarith
          rw [this, Real.cos_two_pi]
      have hminus : Real.cos (2 * Real.pi * (((j.val + m - 1) % m : ℕ) : ℝ) / (m : ℝ)) =
          Real.cos (2 * Real.pi * (j.val : ℝ) / (m : ℝ) - 2 * Real.pi / (m : ℝ)) := by
        by_cases hj0 : j.val = 0
        · rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.cast_sub (by omega : 1 ≤ m)]
          simp only [Nat.cast_zero, mul_zero, zero_div, zero_sub, Real.cos_neg, Nat.cast_one]
          have : 2 * Real.pi * ((m : ℝ) - 1) / (m : ℝ) = -(2 * Real.pi / (m : ℝ)) + 2 * Real.pi := by
            field_simp [hm_pos.ne']; ring
          rw [this, Real.cos_add_two_pi, Real.cos_neg]
        · have heq : (j.val + m - 1) % m = j.val - 1 := by
            rw [show j.val + m - 1 = (j.val - 1) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by have := j.isLt; omega)]
          rw [heq, Nat.cast_sub (by omega : 1 ≤ j.val), Nat.cast_one]
          congr 1; ring
      rw [hplus, hminus, Real.cos_add, Real.cos_sub]; ring
    have hsym_edge : ∑ j : Fin m, v j * v ⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ =
        ∑ j : Fin m, v j * v ⟨(j.val + 1) % m, Nat.mod_lt _ (Fin.pos j)⟩ := by
      refine Finset.sum_bij (fun j _ => ⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => Fin.ext (by
          have hv := congrArg Fin.val heq; dsimp at hv
          have ha := a.isLt; have hb := b.isLt
          by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
          · omega
          · rw [ha0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
                show b.val + m - 1 = (b.val - 1) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : b.val - 1 < m)] at hv; omega
          · rw [hb0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
                show a.val + m - 1 = (a.val - 1) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : a.val - 1 < m)] at hv; omega
          · rw [show a.val + m - 1 = (a.val - 1) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : a.val - 1 < m),
                show b.val + m - 1 = (b.val - 1) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : b.val - 1 < m)] at hv; omega))
        (fun j _ => ⟨⟨(j.val + 1) % m, Nat.mod_lt _ (Fin.pos j)⟩, Finset.mem_univ _, Fin.ext (by
          dsimp; have hj := j.isLt
          by_cases hlt : j.val + 1 < m
          · rw [Nat.mod_eq_of_lt hlt, show j.val + 1 + m - 1 = j.val + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          · have heq : j.val + 1 = m := by omega
            rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]; omega)⟩)
        (fun j _ => by
          have hback : (⟨((j.val + m - 1) % m + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := Fin.ext (by
            dsimp; have hj := j.isLt
            by_cases hj0 : j.val = 0
            · rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), show m - 1 + 1 = m by omega, Nat.mod_self]
            · rw [show j.val + m - 1 = (j.val - 1) + m by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega : j.val - 1 < m), show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt hj])
          rw [hback, mul_comm])
    have hdot : ∑ j : Fin m, v j * (v ⟨(j.val + 1) % m, Nat.mod_lt _ (Fin.pos j)⟩ +
        v ⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩) =
        2 * Real.cos (2 * Real.pi / (m : ℝ)) * ∑ j : Fin m, (v j) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [hrec j]; ring
    have hexp : ∑ j : Fin m, v j * (v ⟨(j.val + 1) % m, Nat.mod_lt _ (Fin.pos j)⟩ +
        v ⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩) =
        (∑ j : Fin m, v j * v ⟨(j.val + 1) % m, Nat.mod_lt _ (Fin.pos j)⟩) +
        (∑ j : Fin m, v j * v ⟨(j.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    have h2e : ∑ j : Fin m, v j * v ⟨(j.val + 1) % m, Nat.mod_lt _ (Fin.pos j)⟩ =
        Real.cos (2 * Real.pi / (m : ℝ)) * ∑ j : Fin m, (v j) ^ 2 := by
      linarith [hdot, hexp, hsym_edge]
    rw [h2e]; ring
  have hvsq_pos : 0 < ∑ j : Fin m, (v j) ^ 2 := by
    have h0 : 0 < (v ⟨0, by omega⟩) ^ 2 := by dsimp [v]; simp
    have hle : (v ⟨0, by omega⟩) ^ 2 ≤ ∑ j : Fin m, (v j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ _)
    linarith
  have hcos_pos : 0 < Real.cos (2 * Real.pi / (m : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [show (0 : ℝ) < 2 * Real.pi / (m : ℝ) by positivity],
      by have h5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
         rw [div_lt_div_iff₀ hm_pos two_pos]; nlinarith⟩
  have hlam_neg : 1 - 2 * α * Real.cos (2 * Real.pi / (m : ℝ)) < 0 := by
    unfold α_ssb at hα
    have h1 : 1 < α * (2 * Real.cos (2 * Real.pi / (m : ℝ))) := (div_lt_iff₀ (by positivity)).mp hα
    linarith
  have hQv_neg : ∑ j : Fin m, (v j) ^ 2 -
      2 * α * ∑ j : Fin m, v j * v ⟨(j.val + 1) % m, Nat.mod_lt _ (Fin.pos j)⟩ < 0 := by
    rw [hQv_eq]; exact mul_neg_of_neg_of_pos hlam_neg hvsq_pos
  obtain ⟨jmin, _, hjmin⟩ := Finset.exists_min_image Finset.univ w (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  let t : ℝ := w jmin / 2
  have ht_pos : 0 < t := by dsimp [t]; linarith [hw_pos jmin]
  have hv_bd : ∀ j : Fin m, |v j| ≤ 1 := fun j => Real.abs_cos_le_one _
  have hplus_nn : ∀ j : Fin m, 0 ≤ w j + t * v j := by
    intro j; have := (abs_le.mp (hv_bd j)).1; have := hjmin j (Finset.mem_univ _)
    nlinarith [ht_pos, show t = w jmin / 2 from rfl]
  have hminus_nn : ∀ j : Fin m, 0 ≤ w j - t * v j := by
    intro j; have := (abs_le.mp (hv_bd j)).2; have := hjmin j (Finset.mem_univ _)
    nlinarith [ht_pos, show t = w jmin / 2 from rfl]
  have hplus_sum : ∑ j : Fin m, (w j + t * v j) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw1, hv_sum0]; ring
  have hminus_sum : ∑ j : Fin m, (w j - t * v j) = 1 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, hv_sum0]; ring
  have hpar : F_cycle m α (fun j => w j + t * v j) + F_cycle m α (fun j => w j - t * v j) =
      2 * F_cycle m α w - 2 * t ^ 2 * (∑ j : Fin m, (v j) ^ 2 -
        2 * α * ∑ j : Fin m, v j * v ⟨(j.val + 1) % m, Nat.mod_lt _ (Fin.pos j)⟩) := by
    unfold F_cycle
    have hsq : ∑ j : Fin m, (w j + t * v j) ^ 2 + ∑ j : Fin m, (w j - t * v j) ^ 2 =
        2 * ∑ j : Fin m, (w j) ^ 2 + 2 * t ^ 2 * ∑ j : Fin m, (v j) ^ 2 := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hedge : (∑ j : Fin m, (w j + t * v j) * (w ⟨(j.val + 1) % m, Nat.mod_lt _ (Fin.pos j)⟩ +
          t * v ⟨(j.val + 1) % m, Nat.mod_lt _ (Fin.pos j)⟩)) +
        (∑ j : Fin m, (w j - t * v j) * (w ⟨(j.val + 1) % m, Nat.mod_lt _ (Fin.pos j)⟩ -
          t * v ⟨(j.val + 1) % m, Nat.mod_lt _ (Fin.pos j)⟩)) =
        2 * (∑ j : Fin m, w j * w ⟨(j.val + 1) % m, Nat.mod_lt _ (Fin.pos j)⟩) +
        2 * t ^ 2 * (∑ j : Fin m, v j * v ⟨(j.val + 1) % m, Nat.mod_lt _ (Fin.pos j)⟩) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hedge_α := congrArg (fun x => 2 * α * x) hedge
    linarith [hsq, hedge_α]
  have hgt : 2 * F_cycle m α w < F_cycle m α (fun j => w j + t * v j) + F_cycle m α (fun j => w j - t * v j) := by
    have : 0 < -2 * t ^ 2 * (∑ j : Fin m, (v j) ^ 2 -
        2 * α * ∑ j : Fin m, v j * v ⟨(j.val + 1) % m, Nat.mod_lt _ (Fin.pos j)⟩) := by
      nlinarith [sq_pos_of_pos ht_pos, hQv_neg]
    linarith
  rcases le_or_gt (F_cycle m α (fun j => w j + t * v j)) (F_cycle m α w) with h1 | h1
  · exact ⟨fun j => w j - t * v j, hminus_nn, hminus_sum, by linarith⟩
  · exact ⟨fun j => w j + t * v j, hplus_nn, hplus_sum, h1⟩

/-- Helper: `(I_s - α A_{P_s})`-orthogonality of `u_path_trig` to any zero-sum perturbation `v`. -/
private lemma path_tridiag_orth (s : ℕ) (hs : 1 ≤ s) (θ : ℝ)
    (hθ0 : 0 < θ) (hθ_lt : θ < Real.pi / 2)
    (hcosB_ne : Real.cos (((s + 1 : ℕ) : ℝ) * θ / 2) ≠ 0)
    (_hS_ne : S_path_trig s θ ≠ 0) (v : Fin s → ℝ) (hv0 : ∑ j : Fin s, v j = 0) :
    let α : ℝ := 1 / (2 * Real.cos θ)
    pathQuadQ s α (fun j => w_path_trig s θ j + v j) =
      pathQuadQ s α (w_path_trig s θ) + pathQuadQ s α v ∧
    ∑ q : Fin s,
      (1 - 2 * α * Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ))) *
        (pathSineD s (u_path_trig s θ) q * pathSineD s v q) = 0 := by
  intro α
  let u := u_path_trig s θ
  have htrid := (path_tridiagonal_solve s hs θ hθ0 hθ_lt hcosB_ne).1
  have hbilin : ∑ j : Fin s, u j * v j -
      α * ∑ j : Fin s, (if hlt : j.val + 1 < s then u j * v ⟨j.val + 1, hlt⟩ + v j * u ⟨j.val + 1, hlt⟩ else 0) = 0 := by
    have hsym_uv : ∑ j : Fin s, v j * (if hL : 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0) =
        ∑ j : Fin s, if hlt : j.val + 1 < s then u j * v ⟨j.val + 1, hlt⟩ else 0 := by
      have hpull : ∀ j : Fin s, v j * (if hL : 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0) =
          if hL : 0 < j.val then v j * u ⟨j.val - 1, by omega⟩ else 0 := fun j => by split_ifs <;> ring
      simp_rw [hpull]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin s => 0 < j.val),
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin s => j.val + 1 < s)]
      have hzL : ∑ x ∈ Finset.univ.filter (fun j : Fin s => ¬ 0 < j.val),
          (if hL : 0 < x.val then v x * u ⟨x.val - 1, by omega⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
      have hzR : ∑ x ∈ Finset.univ.filter (fun j : Fin s => ¬ j.val + 1 < s),
          (if hlt : x.val + 1 < s then u x * v ⟨x.val + 1, hlt⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
      rw [hzL, hzR, add_zero, add_zero]
      refine Finset.sum_bij (fun j hj => ⟨j.val - 1, by have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hj).2; have := j.isLt; dsimp; omega⟩)
        (fun a ha b hb h => Fin.ext (by
          have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
          have hv := congrArg Fin.val h; dsimp at hv; omega))
        (fun j hj => ⟨⟨j.val + 1, (Finset.mem_filter.mp hj).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by simp)⟩)
        (fun j hj => by
          have hj' := (Finset.mem_filter.mp hj).2
          have hj_lt : j.val - 1 + 1 < s := by have := j.isLt; omega
          simp only [hj', hj_lt, ↓reduceDIte]
          have hidx : (⟨j.val - 1 + 1, hj_lt⟩ : Fin s) = j := Fin.ext (by dsimp; omega)
          rw [hidx, mul_comm])
    have hdot : ∑ j : Fin s, v j * (u j - α * ((if hL : 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0) +
        (if hR : j.val + 1 < s then u ⟨j.val + 1, hR⟩ else 0))) = 0 := by
      have : ∑ j : Fin s, v j * (u j - α * ((if hL : 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0) +
          (if hR : j.val + 1 < s then u ⟨j.val + 1, hR⟩ else 0))) = ∑ j : Fin s, v j :=
        Finset.sum_congr rfl fun j _ => by rw [htrid j, mul_one]
      rw [this, hv0]
    have hexp : ∀ j : Fin s,
        v j * (u j - α * ((if hL : 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0) +
          (if hR : j.val + 1 < s then u ⟨j.val + 1, hR⟩ else 0))) =
        u j * v j - α * (v j * (if hL : 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0)) -
        α * (if hR : j.val + 1 < s then v j * u ⟨j.val + 1, hR⟩ else 0) := fun j => by
      by_cases hR : j.val + 1 < s <;> simp only [hR, ↓reduceDIte] <;> ring
    have hsplit2 : ∑ j : Fin s, (if hlt : j.val + 1 < s then u j * v ⟨j.val + 1, hlt⟩ + v j * u ⟨j.val + 1, hlt⟩ else 0) =
        (∑ j : Fin s, if hlt : j.val + 1 < s then u j * v ⟨j.val + 1, hlt⟩ else 0) +
        (∑ j : Fin s, if hlt : j.val + 1 < s then v j * u ⟨j.val + 1, hlt⟩ else 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum] at hdot
    rw [hsym_uv] at hdot
    rw [hsplit2]; linarith [hdot]
  have hQ_add_uv : pathQuadQ s α (fun j => u j + v j) = pathQuadQ s α u + pathQuadQ s α v := by
    unfold pathQuadQ
    have hsq : ∑ j : Fin s, (u j + v j) ^ 2 = ∑ j : Fin s, (u j) ^ 2 + 2 * ∑ j : Fin s, u j * v j + ∑ j : Fin s, (v j) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hedge : ∑ j : Fin s, (if hlt : j.val + 1 < s then (u j + v j) * (u ⟨j.val + 1, hlt⟩ + v ⟨j.val + 1, hlt⟩) else 0) =
        (∑ j : Fin s, if hlt : j.val + 1 < s then u j * u ⟨j.val + 1, hlt⟩ else 0) +
        (∑ j : Fin s, if hlt : j.val + 1 < s then u j * v ⟨j.val + 1, hlt⟩ + v j * u ⟨j.val + 1, hlt⟩ else 0) +
        (∑ j : Fin s, if hlt : j.val + 1 < s then v j * v ⟨j.val + 1, hlt⟩ else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hsq, hedge]; linarith [hbilin]
  have hQ_add_wv : pathQuadQ s α (fun j => w_path_trig s θ j + v j) =
      pathQuadQ s α (w_path_trig s θ) + pathQuadQ s α v := by
    unfold pathQuadQ w_path_trig
    have hsq : ∑ j : Fin s, (u j / S_path_trig s θ + v j) ^ 2 =
        ∑ j : Fin s, (u j / S_path_trig s θ) ^ 2 + (2 / S_path_trig s θ) * ∑ j : Fin s, u j * v j + ∑ j : Fin s, (v j) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hedge : ∑ j : Fin s, (if hlt : j.val + 1 < s then (u j / S_path_trig s θ + v j) *
          (u ⟨j.val + 1, hlt⟩ / S_path_trig s θ + v ⟨j.val + 1, hlt⟩) else 0) =
        (∑ j : Fin s, if hlt : j.val + 1 < s then (u j / S_path_trig s θ) * (u ⟨j.val + 1, hlt⟩ / S_path_trig s θ) else 0) +
        (1 / S_path_trig s θ) * (∑ j : Fin s, if hlt : j.val + 1 < s then u j * v ⟨j.val + 1, hlt⟩ + v j * u ⟨j.val + 1, hlt⟩ else 0) +
        (∑ j : Fin s, if hlt : j.val + 1 < s then v j * v ⟨j.val + 1, hlt⟩ else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hsq, hedge]
    linear_combination (2 / S_path_trig s θ) * hbilin
  refine ⟨hQ_add_wv, ?_⟩
  have hD_add : ∀ q : Fin s, pathSineD s (fun j => u j + v j) q = pathSineD s u q + pathSineD s v q := fun q => by
    unfold pathSineD; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
  have h1 := path_sine_quad_form s hs α (fun j => u j + v j)
  have h2 := path_sine_quad_form s hs α u
  have h3 := path_sine_quad_form s hs α v
  simp_rw [hD_add] at h1
  have hexp : ∑ q : Fin s, (1 - 2 * α * Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ))) *
      (pathSineD s u q + pathSineD s v q) ^ 2 =
      (∑ q : Fin s, (1 - 2 * α * Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ))) * (pathSineD s u q) ^ 2) +
      2 * (∑ q : Fin s, (1 - 2 * α * Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ))) *
        (pathSineD s u q * pathSineD s v q)) +
      (∑ q : Fin s, (1 - 2 * α * Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ))) * (pathSineD s v q) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [hQ_add_uv, mul_add, hexp] at h1
  linarith [h1, h2, h3]

/-- **Theorem T02-B14 (The 3-Line Cauchy–Schwarz Miracle: Global Path Optimality, Uniqueness, & Coexistence Line)**:
    For EVERY `s ≥ 3` and `θ` satisfying `π / (s + 1) < θ ≤ 2π / (s + 1)` and `θ < π / 2`
    (covering BOTH `s = 3` for ALL `α > 1/√2` AND every `s ≥ 4` on `(1/(2 cos(π/(s+1))), α_path s]`!),
    setting `α = 1 / (2 cos θ)` and `wstar = w_path_trig s θ`:
    (1) `S_path_trig s θ < 0` and `1 < V_path_trig s θ`;
    (2) `∀ j, 0 < wstar j`, `∑ j, wstar j = 1`, and `F_path s α wstar = V_path_trig s θ`;
    (3) For EVERY `w : Fin s → ℝ` with `∑ w = 1`, `F_path s α w ≤ V_path_trig s θ`;
    (4) Strict window (`θ < 2π / (s + 1)`): equality holds iff `w = wstar` (GLOBAL UNIQUENESS!);
    (5) Critical boundary (`θ = 2π / (s + 1)`): equality holds iff `w` lies on the exact 1D chiral-sliding line
        `∃ t : ℝ, ∀ j : Fin s, w j = wstar j + t * sin(2π(j+1)/(s+1))`! -/
theorem path_max_le_and_char (s : ℕ) (hs : 3 ≤ s) (θ : ℝ)
    (hlo : Real.pi / ((s + 1 : ℕ) : ℝ) < θ)
    (hhi : θ ≤ 2 * Real.pi / ((s + 1 : ℕ) : ℝ))
    (hθ_lt : θ < Real.pi / 2) :
    let α : ℝ := 1 / (2 * Real.cos θ)
    let wstar := w_path_trig s θ
    (S_path_trig s θ < 0 ∧ 1 < V_path_trig s θ) ∧
    ((∀ j : Fin s, 0 < wstar j) ∧ (∑ j : Fin s, wstar j = 1) ∧ F_path s α wstar = V_path_trig s θ) ∧
    (∀ w : Fin s → ℝ, ∑ j : Fin s, w j = 1 → F_path s α w ≤ V_path_trig s θ) ∧
    (θ < 2 * Real.pi / ((s + 1 : ℕ) : ℝ) →
      ∀ w : Fin s → ℝ, ∑ j : Fin s, w j = 1 → (F_path s α w = V_path_trig s θ ↔ w = wstar)) ∧
    (θ = 2 * Real.pi / ((s + 1 : ℕ) : ℝ) →
      ∀ w : Fin s → ℝ, ∑ j : Fin s, w j = 1 →
        (F_path s α w = V_path_trig s θ ↔
          ∃ t : ℝ, ∀ j : Fin s, w j = wstar j +
            t * Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)))) := by
  intro α wstar
  have hN_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi := Real.pi_pos
  have hθ0 : 0 < θ := lt_trans (by positivity) hlo
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hcos_lt1 : Real.cos θ < 1 := by
    have hlt := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr hpi.le) ⟨hθ0.le, by linarith⟩ hθ0
    simpa [Real.cos_zero] using hlt
  have hden_neg : 1 - 1 / Real.cos θ < 0 := by
    have : 1 < 1 / Real.cos θ := by rw [lt_div_iff₀ hcos_pos]; linarith
    linarith
  have hB_lo : Real.pi / 2 < ((s + 1 : ℕ) : ℝ) * θ / 2 := by
    have h := (div_lt_iff₀ hN_pos).mp hlo; linarith
  have hB_le : ((s + 1 : ℕ) : ℝ) * θ / 2 ≤ Real.pi := by
    have h := (le_div_iff₀ hN_pos).mp hhi; linarith
  have hcosB_neg : Real.cos (((s + 1 : ℕ) : ℝ) * θ / 2) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hB_lo (by linarith)
  -- Step 1: Positivity of `wstar` and negative `S_path_trig`.
  have hu_neg : ∀ j : Fin s, u_path_trig s θ j < 0 := by
    intro j; unfold u_path_trig
    set A : ℝ := (((j.val + 1 : ℕ) : ℝ) - ((s + 1 : ℕ) : ℝ) / 2) * θ
    set B : ℝ := ((s + 1 : ℕ) : ℝ) * θ / 2
    have hA_abs : |A| < B := by
      dsimp [A, B]; rw [abs_mul, abs_of_pos hθ0]
      have hj1 : (1 : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j.val + 1)
      have hjs : ((j.val + 1 : ℕ) : ℝ) ≤ ((s + 1 : ℕ) : ℝ) - 1 := by
        have h1 : ((j.val + 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by have := j.isLt; omega : j.val + 1 ≤ s)
        have h2 : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
        linarith
      have hdiff : |((j.val + 1 : ℕ) : ℝ) - ((s + 1 : ℕ) : ℝ) / 2| < ((s + 1 : ℕ) : ℝ) / 2 := by
        rw [abs_lt]; constructor <;> linarith
      nlinarith
    have hcos_gt : Real.cos B < Real.cos A := by
      rw [← Real.cos_abs A]
      exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith⟩ ⟨by linarith, hB_le⟩ hA_abs
    have hdiv_lt1 : Real.cos A / Real.cos B < 1 := by
      rw [div_lt_one_of_neg hcosB_neg]; exact hcos_gt
    exact div_neg_of_pos_of_neg (by linarith) hden_neg
  have htrid_all := path_tridiagonal_solve s (by omega) θ hθ0 hθ_lt hcosB_neg.ne
  dsimp only at htrid_all
  rcases htrid_all with ⟨_, hsum_u, hF_wstar⟩
  have hS_neg : S_path_trig s θ < 0 := by
    rw [← hsum_u]
    exact Finset.sum_neg (fun j _ => hu_neg j) (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
  have hV_gt1 : 1 < V_path_trig s θ := by
    unfold V_path_trig; linarith [div_neg_of_pos_of_neg one_pos hS_neg]
  have hwstar_pos : ∀ j : Fin s, 0 < wstar j := fun j => div_pos_of_neg_of_neg (hu_neg j) hS_neg
  have hwstar_sum1 : ∑ j : Fin s, wstar j = 1 := by
    dsimp [wstar, w_path_trig]; rw [← Finset.sum_div, hsum_u, div_self hS_neg.ne]
  have hwstar_val : F_path s α wstar = V_path_trig s θ := hF_wstar hS_neg.ne
  -- Step 2: Palindromicity forces `pathSineD s (u_path_trig s θ) ⟨1, _⟩ = 0`.
  have hDu1_zero : pathSineD s (u_path_trig s θ) ⟨1, by omega⟩ = 0 := by
    unfold pathSineD
    have hu_pal : ∀ j : Fin s, u_path_trig s θ ⟨s - 1 - j.val, by omega⟩ = u_path_trig s θ j := by
      intro j; unfold u_path_trig
      have hcast : ((s - 1 - j.val + 1 : ℕ) : ℝ) = ((s + 1 : ℕ) : ℝ) - ((j.val + 1 : ℕ) : ℝ) := by
        have : s - 1 - j.val + 1 = (s + 1) - (j.val + 1) := by have := j.isLt; omega
        rw [this, Nat.cast_sub (by have := j.isLt; omega)]
      rw [hcast, show (((s + 1 : ℕ) : ℝ) - ((j.val + 1 : ℕ) : ℝ) - ((s + 1 : ℕ) : ℝ) / 2) * θ =
          -((((j.val + 1 : ℕ) : ℝ) - ((s + 1 : ℕ) : ℝ) / 2) * θ) by ring, Real.cos_neg]
    have hrev : ∑ j : Fin s, u_path_trig s θ ⟨s - 1 - j.val, by omega⟩ *
        Real.sin (Real.pi * ((1 + 1 : ℕ) : ℝ) * ((s - 1 - j.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) =
        ∑ j : Fin s, u_path_trig s θ j *
          Real.sin (Real.pi * ((1 + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_bij (fun j _ => ⟨s - 1 - j.val, by omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; have := a.isLt; have := b.isLt; omega))
        (fun j _ => ⟨⟨s - 1 - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; have := j.isLt; omega)⟩)
        (fun _ _ => rfl)
    have hanti : ∀ j : Fin s,
        u_path_trig s θ ⟨s - 1 - j.val, by omega⟩ *
          Real.sin (Real.pi * ((1 + 1 : ℕ) : ℝ) * ((s - 1 - j.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) =
        -(u_path_trig s θ j *
          Real.sin (Real.pi * ((1 + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ))) := by
      intro j; rw [hu_pal j]
      have hcast : ((s - 1 - j.val + 1 : ℕ) : ℝ) = ((s + 1 : ℕ) : ℝ) - ((j.val + 1 : ℕ) : ℝ) := by
        have : s - 1 - j.val + 1 = (s + 1) - (j.val + 1) := by have := j.isLt; omega
        rw [this, Nat.cast_sub (by have := j.isLt; omega)]
      rw [hcast, show Real.pi * ((1 + 1 : ℕ) : ℝ) * (((s + 1 : ℕ) : ℝ) - ((j.val + 1 : ℕ) : ℝ)) / ((s + 1 : ℕ) : ℝ) =
          -(Real.pi * ((1 + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) + 2 * Real.pi by
            push_cast; field_simp [hN_pos.ne']; ring,
        Real.sin_add_two_pi, Real.sin_neg]; ring
    simp_rw [hanti, Finset.sum_neg_distrib] at hrev
    linarith
  -- Step 3: Eigenvalue signs.
  let lam : Fin s → ℝ := fun q => 1 - 2 * α * Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ))
  have hpi_le_N : Real.pi / ((s + 1 : ℕ) : ℝ) ≤ Real.pi := by
    have : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ s + 1)
    rw [div_le_iff₀ hN_pos]; nlinarith
  have h2pi_le_N : 2 * Real.pi / ((s + 1 : ℕ) : ℝ) ≤ Real.pi := by
    have : (4 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ s + 1)
    rw [div_le_iff₀ hN_pos]; nlinarith
  have hlam0_neg : lam ⟨0, by omega⟩ < 0 := by
    dsimp [lam, α]
    have hcos_gt : Real.cos θ < Real.cos (Real.pi / ((s + 1 : ℕ) : ℝ)) :=
      Real.strictAntiOn_cos ⟨by positivity, hpi_le_N⟩ ⟨hθ0.le, by linarith⟩ hlo
    rw [show Real.pi * ((0 + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ) = Real.pi / ((s + 1 : ℕ) : ℝ) by simp]
    have : 2 * (1 / (2 * Real.cos θ)) * Real.cos (Real.pi / ((s + 1 : ℕ) : ℝ)) =
        Real.cos (Real.pi / ((s + 1 : ℕ) : ℝ)) / Real.cos θ := by field_simp [hcos_pos.ne']
    rw [this]; linarith [(one_lt_div hcos_pos).mpr hcos_gt]
  have hlam1_eq : lam ⟨1, by omega⟩ = 1 - Real.cos (2 * Real.pi / ((s + 1 : ℕ) : ℝ)) / Real.cos θ := by
    dsimp [lam, α]
    have harg : Real.pi * 2 / ((s + 1 : ℕ) : ℝ) = 2 * Real.pi / ((s + 1 : ℕ) : ℝ) := by ring
    rw [harg]
    field_simp [hcos_pos.ne']
  have hlam1_nn : 0 ≤ lam ⟨1, by omega⟩ := by
    rw [hlam1_eq]
    have hcos_le : Real.cos (2 * Real.pi / ((s + 1 : ℕ) : ℝ)) ≤ Real.cos θ :=
      Real.strictAntiOn_cos.antitoneOn ⟨hθ0.le, by linarith⟩ ⟨by positivity, h2pi_le_N⟩ hhi
    linarith [(div_le_one hcos_pos).mpr hcos_le]
  have hlam1_pos : θ < 2 * Real.pi / ((s + 1 : ℕ) : ℝ) → 0 < lam ⟨1, by omega⟩ := by
    intro hlt; rw [hlam1_eq]
    have hcos_lt : Real.cos (2 * Real.pi / ((s + 1 : ℕ) : ℝ)) < Real.cos θ :=
      Real.strictAntiOn_cos ⟨hθ0.le, by linarith⟩ ⟨by positivity, h2pi_le_N⟩ hlt
    linarith [(div_lt_one hcos_pos).mpr hcos_lt]
  have hlam_ge2_pos : ∀ q : Fin s, 2 ≤ q.val → 0 < lam q := by
    intro q hq2; dsimp [lam, α]
    have hgt : θ < Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ) := by
      have h3 : (2 : ℝ) < ((q.val + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 < q.val + 1)
      have h2 : 2 * Real.pi / ((s + 1 : ℕ) : ℝ) < Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ) :=
        div_lt_div_of_pos_right (by nlinarith) hN_pos
      linarith
    have hle_pi : Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ) ≤ Real.pi := by
      have : ((q.val + 1 : ℕ) : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by have := q.isLt; omega : q.val + 1 ≤ s + 1)
      rw [div_le_iff₀ hN_pos]; nlinarith
    have hcos_lt : Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) < Real.cos θ :=
      Real.strictAntiOn_cos ⟨hθ0.le, by linarith⟩ ⟨by positivity, hle_pi⟩ hgt
    have : 2 * (1 / (2 * Real.cos θ)) * Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) =
        Real.cos (Real.pi * ((q.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) / Real.cos θ := by
      field_simp [hcos_pos.ne']
    rw [this]; linarith [(div_lt_one hcos_pos).mpr hcos_lt]
  -- Step 4: `pathQuadQ s α (u_path_trig s θ) = S_path_trig s θ` & 3-line Cauchy–Schwarz!
  have hQ_u : pathQuadQ s α (u_path_trig s θ) = S_path_trig s θ := by
    have h1 : F_path s α wstar = 1 - pathQuadQ s α wstar := F_path_eq_one_sub_pathQuadQ s α wstar
    have h2 : pathQuadQ s α wstar = pathQuadQ s α (u_path_trig s θ) / (S_path_trig s θ) ^ 2 := by
      unfold pathQuadQ; dsimp [wstar, w_path_trig]
      have ha : ∑ j : Fin s, (u_path_trig s θ j / S_path_trig s θ) ^ 2 =
          (∑ j : Fin s, (u_path_trig s θ j) ^ 2) / (S_path_trig s θ) ^ 2 := by
        simp_rw [div_pow]; rw [← Finset.sum_div]
      have hb : ∑ j : Fin s, (if hlt : j.val + 1 < s then
            (u_path_trig s θ j / S_path_trig s θ) * (u_path_trig s θ ⟨j.val + 1, hlt⟩ / S_path_trig s θ) else 0) =
          (∑ j : Fin s, if hlt : j.val + 1 < s then u_path_trig s θ j * u_path_trig s θ ⟨j.val + 1, hlt⟩ else 0) /
            (S_path_trig s θ) ^ 2 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [ha, hb]; ring
    rw [hwstar_val] at h1; unfold V_path_trig at h1; rw [h2] at h1
    field_simp [hS_neg.ne] at h1; nlinarith
  let S_hi : Finset (Fin s) := Finset.univ.filter (fun q : Fin s => 2 ≤ q.val)
  have hsplit_fin : ∀ f : Fin s → ℝ,
      ∑ q : Fin s, f q = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + ∑ q ∈ S_hi, f q := by
    intro f
    have huniv : (Finset.univ : Finset (Fin s)) = insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩ S_hi) := by
      ext q; simp only [Finset.mem_univ, Finset.mem_insert, S_hi, Finset.mem_filter, true_and, true_iff]
      by_cases h0 : q.val = 0
      · left; exact Fin.ext h0
      · by_cases h1 : q.val = 1
        · right; left; exact Fin.ext h1
        · right; right; omega
    have h0_notin : (⟨0, by omega⟩ : Fin s) ∉ insert (⟨1, by omega⟩ : Fin s) S_hi := by
      simp [S_hi, Fin.ext_iff]
    have h1_notin : (⟨1, by omega⟩ : Fin s) ∉ S_hi := by simp [S_hi]
    conv_lhs => rw [huniv]
    rw [Finset.sum_insert h0_notin, Finset.sum_insert h1_notin]; ring
  have hSu_ineq : ∑ q ∈ S_hi, lam q * (pathSineD s (u_path_trig s θ) q) ^ 2 <
      (-lam ⟨0, by omega⟩) * (pathSineD s (u_path_trig s θ) ⟨0, by omega⟩) ^ 2 := by
    have h1 := path_sine_quad_form s (by omega) α (u_path_trig s θ)
    rw [hQ_u] at h1
    change (((s + 1 : ℕ) : ℝ) / 2) * S_path_trig s θ =
      ∑ q : Fin s, lam q * (pathSineD s (u_path_trig s θ) q) ^ 2 at h1
    rw [hsplit_fin] at h1
    have hz : lam ⟨1, by omega⟩ * (pathSineD s (u_path_trig s θ) ⟨1, by omega⟩) ^ 2 = 0 := by
      rw [hDu1_zero]; ring
    have hneg : (((s + 1 : ℕ) : ℝ) / 2) * S_path_trig s θ < 0 := mul_neg_of_pos_of_neg (by positivity) hS_neg
    linarith
  have hDu0_ne : pathSineD s (u_path_trig s θ) ⟨0, by omega⟩ ≠ 0 := by
    intro h0
    have hnn : 0 ≤ ∑ q ∈ S_hi, lam q * (pathSineD s (u_path_trig s θ) q) ^ 2 :=
      Finset.sum_nonneg fun q hq => mul_nonneg (hlam_ge2_pos q (Finset.mem_filter.mp hq).2).le (sq_nonneg _)
    rw [h0] at hSu_ineq; linarith [show (-lam ⟨0, by omega⟩) * (0 : ℝ) ^ 2 = 0 by ring]
  have hCS_core : ∀ v : Fin s → ℝ, ∑ j : Fin s, v j = 0 →
      0 ≤ pathQuadQ s α v ∧
      (pathQuadQ s α v = 0 ↔ lam ⟨1, by omega⟩ * (pathSineD s v ⟨1, by omega⟩) ^ 2 = 0 ∧
        pathSineD s v ⟨0, by omega⟩ = 0 ∧ ∀ q ∈ S_hi, pathSineD s v q = 0) := by
    intro v hv0
    have horth_v := (path_tridiag_orth s (by omega) θ hθ0 hθ_lt hcosB_neg.ne hS_neg.ne v hv0).2
    change ∑ q : Fin s, lam q * (pathSineD s (u_path_trig s θ) q * pathSineD s v q) = 0 at horth_v
    rw [hsplit_fin] at horth_v
    have hz : lam ⟨1, by omega⟩ * (pathSineD s (u_path_trig s θ) ⟨1, by omega⟩ * pathSineD s v ⟨1, by omega⟩) = 0 := by
      rw [hDu1_zero]; ring
    have h0_eq : (-lam ⟨0, by omega⟩) * (pathSineD s (u_path_trig s θ) ⟨0, by omega⟩ * pathSineD s v ⟨0, by omega⟩) =
        ∑ q ∈ S_hi, lam q * (pathSineD s (u_path_trig s θ) q * pathSineD s v q) := by linarith
    have hCS : (∑ q ∈ S_hi, lam q * (pathSineD s (u_path_trig s θ) q * pathSineD s v q)) ^ 2 ≤
        (∑ q ∈ S_hi, lam q * (pathSineD s (u_path_trig s θ) q) ^ 2) *
        (∑ q ∈ S_hi, lam q * (pathSineD s v q) ^ 2) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq S_hi
        (fun q => Real.sqrt (lam q) * pathSineD s (u_path_trig s θ) q)
        (fun q => Real.sqrt (lam q) * pathSineD s v q)
      have hL : ∑ q ∈ S_hi, (Real.sqrt (lam q) * pathSineD s (u_path_trig s θ) q) *
            (Real.sqrt (lam q) * pathSineD s v q) =
          ∑ q ∈ S_hi, lam q * (pathSineD s (u_path_trig s θ) q * pathSineD s v q) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hl := (hlam_ge2_pos q (Finset.mem_filter.mp hq).2).le
        calc (Real.sqrt (lam q) * pathSineD s (u_path_trig s θ) q) * (Real.sqrt (lam q) * pathSineD s v q)
            = (Real.sqrt (lam q) * Real.sqrt (lam q)) * (pathSineD s (u_path_trig s θ) q * pathSineD s v q) := by ring
          _ = lam q * (pathSineD s (u_path_trig s θ) q * pathSineD s v q) := by rw [Real.mul_self_sqrt hl]
      have hR1 : ∑ q ∈ S_hi, (Real.sqrt (lam q) * pathSineD s (u_path_trig s θ) q) ^ 2 =
          ∑ q ∈ S_hi, lam q * (pathSineD s (u_path_trig s θ) q) ^ 2 :=
        Finset.sum_congr rfl fun q hq => by rw [mul_pow, Real.sq_sqrt (hlam_ge2_pos q (Finset.mem_filter.mp hq).2).le]
      have hR2 : ∑ q ∈ S_hi, (Real.sqrt (lam q) * pathSineD s v q) ^ 2 =
          ∑ q ∈ S_hi, lam q * (pathSineD s v q) ^ 2 :=
        Finset.sum_congr rfl fun q hq => by rw [mul_pow, Real.sq_sqrt (hlam_ge2_pos q (Finset.mem_filter.mp hq).2).le]
      rwa [hL, hR1, hR2] at h1
    have hSv_nn : 0 ≤ ∑ q ∈ S_hi, lam q * (pathSineD s v q) ^ 2 :=
      Finset.sum_nonneg fun q hq => mul_nonneg (hlam_ge2_pos q (Finset.mem_filter.mp hq).2).le (sq_nonneg _)
    have hbase : 0 ≤ lam ⟨0, by omega⟩ * (pathSineD s v ⟨0, by omega⟩) ^ 2 +
          ∑ q ∈ S_hi, lam q * (pathSineD s v q) ^ 2 ∧
        (lam ⟨0, by omega⟩ * (pathSineD s v ⟨0, by omega⟩) ^ 2 +
          ∑ q ∈ S_hi, lam q * (pathSineD s v q) ^ 2 = 0 ↔
          pathSineD s v ⟨0, by omega⟩ = 0 ∧ ∀ q ∈ S_hi, pathSineD s v q = 0) := by
      rcases eq_or_lt_of_le hSv_nn with hSv0 | hSv_pos
      · have hhi0 : ∀ q ∈ S_hi, pathSineD s v q = 0 := by
          intro q hq
          have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi =>
            mul_nonneg (hlam_ge2_pos i (Finset.mem_filter.mp hi).2).le (sq_nonneg _))).mp hSv0.symm q hq
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left (hlam_ge2_pos q (Finset.mem_filter.mp hq).2).ne')
        have hDv0 : pathSineD s v ⟨0, by omega⟩ = 0 := by
          have hr0 : ∑ q ∈ S_hi, lam q * (pathSineD s (u_path_trig s θ) q * pathSineD s v q) = 0 :=
            Finset.sum_eq_zero fun q hq => by rw [hhi0 q hq, mul_zero, mul_zero]
          rw [hr0] at h0_eq
          have h1 := (mul_eq_zero.mp h0_eq).resolve_left (by linarith : -lam ⟨0, by omega⟩ ≠ 0)
          exact (mul_eq_zero.mp h1).resolve_left hDu0_ne
        have hval0 : lam ⟨0, by omega⟩ * (pathSineD s v ⟨0, by omega⟩) ^ 2 +
            ∑ q ∈ S_hi, lam q * (pathSineD s v q) ^ 2 = 0 := by
          rw [← hSv0, hDv0]; ring
        exact ⟨hval0.ge, ⟨fun _ => ⟨hDv0, hhi0⟩, fun _ => hval0⟩⟩
      · have hstrict : (-lam ⟨0, by omega⟩) * (pathSineD s v ⟨0, by omega⟩) ^ 2 <
            ∑ q ∈ S_hi, lam q * (pathSineD s v q) ^ 2 := by
          have hpos_fac : 0 < (-lam ⟨0, by omega⟩) * (pathSineD s (u_path_trig s θ) ⟨0, by omega⟩) ^ 2 :=
            mul_pos (by linarith) (sq_pos_of_ne_zero hDu0_ne)
          have hmul : ((-lam ⟨0, by omega⟩) * (pathSineD s (u_path_trig s θ) ⟨0, by omega⟩) ^ 2) *
                ((-lam ⟨0, by omega⟩) * (pathSineD s v ⟨0, by omega⟩) ^ 2) <
              ((-lam ⟨0, by omega⟩) * (pathSineD s (u_path_trig s θ) ⟨0, by omega⟩) ^ 2) *
                (∑ q ∈ S_hi, lam q * (pathSineD s v q) ^ 2) := by
            calc ((-lam ⟨0, by omega⟩) * (pathSineD s (u_path_trig s θ) ⟨0, by omega⟩) ^ 2) *
                  ((-lam ⟨0, by omega⟩) * (pathSineD s v ⟨0, by omega⟩) ^ 2)
                = ((-lam ⟨0, by omega⟩) * (pathSineD s (u_path_trig s θ) ⟨0, by omega⟩ *
                    pathSineD s v ⟨0, by omega⟩)) ^ 2 := by ring
              _ = (∑ q ∈ S_hi, lam q * (pathSineD s (u_path_trig s θ) q * pathSineD s v q)) ^ 2 := by rw [h0_eq]
              _ ≤ (∑ q ∈ S_hi, lam q * (pathSineD s (u_path_trig s θ) q) ^ 2) *
                  (∑ q ∈ S_hi, lam q * (pathSineD s v q) ^ 2) := hCS
              _ < ((-lam ⟨0, by omega⟩) * (pathSineD s (u_path_trig s θ) ⟨0, by omega⟩) ^ 2) *
                  (∑ q ∈ S_hi, lam q * (pathSineD s v q) ^ 2) :=
                  mul_lt_mul_of_pos_right hSu_ineq hSv_pos
          exact lt_of_mul_lt_mul_left hmul hpos_fac.le
        have hpos_sum : 0 < lam ⟨0, by omega⟩ * (pathSineD s v ⟨0, by omega⟩) ^ 2 +
            ∑ q ∈ S_hi, lam q * (pathSineD s v q) ^ 2 := by linarith
        refine ⟨hpos_sum.le, ⟨fun h => absurd h hpos_sum.ne', fun ⟨_, hhi0⟩ => by
          exfalso; have : ∑ q ∈ S_hi, lam q * (pathSineD s v q) ^ 2 = 0 :=
            Finset.sum_eq_zero fun q hq => by rw [hhi0 q hq]; ring
          linarith⟩⟩
    have hQv_eq := path_sine_quad_form s (by omega) α v
    change (((s + 1 : ℕ) : ℝ) / 2) * pathQuadQ s α v = ∑ q : Fin s, lam q * (pathSineD s v q) ^ 2 at hQv_eq
    rw [hsplit_fin] at hQv_eq
    have hlam1_term_nn : 0 ≤ lam ⟨1, by omega⟩ * (pathSineD s v ⟨1, by omega⟩) ^ 2 :=
      mul_nonneg hlam1_nn (sq_nonneg _)
    have hprod_nn : 0 ≤ (((s + 1 : ℕ) : ℝ) / 2) * pathQuadQ s α v := by
      linarith [hQv_eq, hbase.1, hlam1_term_nn]
    have hQv_nn : 0 ≤ pathQuadQ s α v := nonneg_of_mul_nonneg_right hprod_nn (div_pos hN_pos two_pos)
    refine ⟨hQv_nn, ?_⟩
    constructor
    · intro hQv0
      rw [hQv0, mul_zero] at hQv_eq
      have h1_0 : lam ⟨1, by omega⟩ * (pathSineD s v ⟨1, by omega⟩) ^ 2 = 0 := by
        linarith [hbase.1, hlam1_term_nn]
      have hbase0 : lam ⟨0, by omega⟩ * (pathSineD s v ⟨0, by omega⟩) ^ 2 +
          ∑ q ∈ S_hi, lam q * (pathSineD s v q) ^ 2 = 0 := by linarith
      exact ⟨h1_0, (hbase.2.mp hbase0).1, (hbase.2.mp hbase0).2⟩
    · intro ⟨h1_0, hDv0, hhi0⟩
      have hbase0 := hbase.2.mpr ⟨hDv0, hhi0⟩
      have hprod0 : (((s + 1 : ℕ) : ℝ) / 2) * pathQuadQ s α v = 0 := by linarith [hQv_eq, h1_0, hbase0]
      exact (mul_eq_zero.mp hprod0).resolve_left (div_pos hN_pos two_pos).ne'
  -- Assemble all 5 claims!
  refine ⟨⟨hS_neg, hV_gt1⟩, ⟨hwstar_pos, hwstar_sum1, hwstar_val⟩, ?_, ?_, ?_⟩
  · intro w hw1
    let v : Fin s → ℝ := fun j => w j - wstar j
    have hv0 : ∑ j : Fin s, v j = 0 := by
      dsimp [v]; rw [Finset.sum_sub_distrib, hw1, hwstar_sum1, sub_self]
    have hw_eq : (fun j => w_path_trig s θ j + v j) = w := by ext j; dsimp [v, wstar]; ring
    have hQ_add := (path_tridiag_orth s (by omega) θ hθ0 hθ_lt hcosB_neg.ne hS_neg.ne v hv0).1
    rw [hw_eq] at hQ_add
    have hQv_nn := (hCS_core v hv0).1
    rw [F_path_eq_one_sub_pathQuadQ, hQ_add]
    have hF_ws := F_path_eq_one_sub_pathQuadQ s α wstar
    linarith [hF_ws, hwstar_val, hQv_nn]
  · intro hlt w hw1
    let v : Fin s → ℝ := fun j => w j - wstar j
    have hv0 : ∑ j : Fin s, v j = 0 := by
      dsimp [v]; rw [Finset.sum_sub_distrib, hw1, hwstar_sum1, sub_self]
    have hw_eq : (fun j => w_path_trig s θ j + v j) = w := by ext j; dsimp [v, wstar]; ring
    have hQ_add := (path_tridiag_orth s (by omega) θ hθ0 hθ_lt hcosB_neg.ne hS_neg.ne v hv0).1
    rw [hw_eq] at hQ_add
    have hF_w := F_path_eq_one_sub_pathQuadQ s α w
    have hF_ws := F_path_eq_one_sub_pathQuadQ s α wstar
    constructor
    · intro heq
      have hQv0 : pathQuadQ s α v = 0 := by linarith [hF_w, hF_ws, hwstar_val, hQ_add, heq]
      have ⟨h1_0, hDv0, hhi0⟩ := (hCS_core v hv0).2.mp hQv0
      have hDv1 : pathSineD s v ⟨1, by omega⟩ = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp h1_0).resolve_left (hlam1_pos hlt).ne')
      have hall0 : ∀ q : Fin s, pathSineD s v q = 0 := by
        intro q
        by_cases h0 : q.val = 0
        · rw [show q = ⟨0, by omega⟩ from Fin.ext h0]; exact hDv0
        · by_cases h1 : q.val = 1
          · rw [show q = ⟨1, by omega⟩ from Fin.ext h1]; exact hDv1
          · exact hhi0 q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      have hv_zero := pathSineD_injective s (by omega) v hall0
      ext j; have := congrFun hv_zero j; dsimp [v] at this; linarith
    · intro h'; rw [h', hwstar_val]
  · intro heq_crit w hw1
    let v : Fin s → ℝ := fun j => w j - wstar j
    have hv0 : ∑ j : Fin s, v j = 0 := by
      dsimp [v]; rw [Finset.sum_sub_distrib, hw1, hwstar_sum1, sub_self]
    have hw_eq : (fun j => w_path_trig s θ j + v j) = w := by ext j; dsimp [v, wstar]; ring
    have hQ_add := (path_tridiag_orth s (by omega) θ hθ0 hθ_lt hcosB_neg.ne hS_neg.ne v hv0).1
    rw [hw_eq] at hQ_add
    have hF_w := F_path_eq_one_sub_pathQuadQ s α w
    have hF_ws := F_path_eq_one_sub_pathQuadQ s α wstar
    have hlam1_zero : lam ⟨1, by omega⟩ = 0 := by
      rw [hlam1_eq, ← heq_crit, div_self hcos_pos.ne', sub_self]
    constructor
    · intro heq
      have hQv0 : pathQuadQ s α v = 0 := by linarith [hF_w, hF_ws, hwstar_val, hQ_add, heq]
      have ⟨_, hDv0, hhi0⟩ := (hCS_core v hv0).2.mp hQv0
      let t : ℝ := (2 / ((s + 1 : ℕ) : ℝ)) * pathSineD s v ⟨1, by omega⟩
      let rem : Fin s → ℝ := fun j => v j - t * Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ))
      have hD_rem : ∀ q : Fin s, pathSineD s rem q = 0 := by
        intro q
        have hlin : pathSineD s rem q = pathSineD s v q -
            t * pathSineD s (fun j => Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ))) q := by
          unfold pathSineD; dsimp [rem]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hlin, pathSineD_mode2 s hs q]
        by_cases h0 : q.val = 0
        · rw [show q = ⟨0, by omega⟩ from Fin.ext h0, hDv0]; simp
        · by_cases h1 : q.val = 1
          · rw [show q = ⟨1, by omega⟩ from Fin.ext h1]; simp only [↓reduceIte]; dsimp [t]
            field_simp [hN_pos.ne']; ring
          · rw [hhi0 q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)]; simp only [h1, ↓reduceIte]; ring
      have hrem0 := pathSineD_injective s (by omega) rem hD_rem
      refine ⟨t, fun j => ?_⟩
      have := congrFun hrem0 j; dsimp [rem, v] at this; linarith
    · rintro ⟨t, ht⟩
      have hv_eq : v = fun j => t * Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) := by
        ext j; dsimp [v]; linarith [ht j]
      have hDv_eval : ∀ q : Fin s, pathSineD s v q = t * (if q.val = 1 then ((s + 1 : ℕ) : ℝ) / 2 else 0) := by
        intro q; rw [hv_eq, ← pathSineD_mode2 s hs q]; unfold pathSineD; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hQv0 : pathQuadQ s α v = 0 := (hCS_core v hv0).2.mpr ⟨by rw [hlam1_zero, zero_mul],
        by rw [hDv_eval ⟨0, by omega⟩]; simp,
        fun q hq => by rw [hDv_eval q]; have : q.val ≠ 1 := by have := (Finset.mem_filter.mp hq).2; omega
                       simp only [this, ↓reduceIte, mul_zero]⟩
      linarith [hF_w, hF_ws, hwstar_val, hQ_add, hQv0]

/-! =========================================================================
    PART 7: TRIPLE POINT (`P_{m-1}` SKIPPED!), RATIONAL `P_3/P_4` CLOSED FORMS,
            & COMPLETE GLOBAL CHEBYSHEV PATH CASCADE ON `C_m` (`m ≥ 5`, ALL `α > 0`)
    ========================================================================= -/

/-- Embed a path weight vector `u : Fin r → ℝ` into `Fin s` starting at `start` (`start + r ≤ s`). -/
def embedPath {r s : ℕ} (start : ℕ) (_h : start + r ≤ s) (u : Fin r → ℝ) : Fin s → ℝ :=
  fun j => if h1 : start ≤ j.val ∧ j.val < start + r then u ⟨j.val - start, by omega⟩ else 0

/-- Cyclic shift on `Fin m`: `(cycleShift m shift w) j = w ⟨(j.val + shift) % m, _⟩`. -/
def cycleShift (m : ℕ) (shift : ℕ) (w : Fin m → ℝ) : Fin m → ℝ :=
  fun j => w ⟨(j.val + shift) % m, Nat.mod_lt _ (Fin.pos j)⟩

/-- Exact rational weights for the immortal terminal phase `P_3`. -/
noncomputable def w_path3_rat (α : ℝ) : Fin 3 → ℝ :=
  ![(α + 1) / (4 * α + 3), (2 * α + 1) / (4 * α + 3), (α + 1) / (4 * α + 3)]

/-- Exact rational weights for `P_4`. -/
noncomputable def w_path4_rat (α : ℝ) : Fin 4 → ℝ :=
  ![1 / (2 * (α + 2)), (α + 1) / (2 * (α + 2)), (α + 1) / (2 * (α + 2)), 1 / (2 * (α + 2))]

/-- **Theorem T02-B15 (Exact Triple-Point Equality Skipping `P_{m-1}`)**:
    For ALL `m ≥ 5`, at the symmetry-breaking threshold `α = α_ssb m` (`θ_0 = 2π / m`):
      `S_path_trig (m - 1) θ_0 = S_path_trig (m - 2) θ_0 = -m / (2 α_ssb m - 1)`,
    and ALL THREE ENERGIES COINCIDE EXACTLY:
      `F_cycle m (α_ssb m) (1/m) = V_path_trig (m - 1) θ_0 = V_path_trig (m - 2) θ_0 = 1 + (2 α_ssb m - 1)/m`! -/
theorem cycle_triple_point_skip_Pm1 (m : ℕ) (hm : 5 ≤ m) :
    let θ₀ : ℝ := 2 * Real.pi / (m : ℝ)
    S_path_trig (m - 1) θ₀ = -(m : ℝ) / (2 * α_ssb m - 1) ∧
    S_path_trig (m - 2) θ₀ = -(m : ℝ) / (2 * α_ssb m - 1) ∧
    F_cycle m (α_ssb m) (fun _ => 1 / (m : ℝ)) = V_path_trig (m - 1) θ₀ ∧
    V_path_trig (m - 1) θ₀ = V_path_trig (m - 2) θ₀ := by
  intro θ₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have hθ0 : 0 < θ₀ := by dsimp [θ₀]; positivity
  have hθ1 : θ₀ < Real.pi / 2 := by dsimp [θ₀]; rw [div_lt_div_iff₀ hm_pos two_pos]; nlinarith
  have hcos_pos : 0 < Real.cos θ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hcos_lt1 : Real.cos θ₀ < 1 := by
    have hlt := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr hpi.le) ⟨hθ0.le, by linarith⟩ hθ0
    simpa [Real.cos_zero] using hlt
  have h2a_gt1 : 0 < 2 * α_ssb m - 1 := by
    have h := α_path_pos (m - 1) (by omega)
    rw [← α_ssb_eq_α_path_pred m (by omega)] at h; linarith
  have hden_eq : 1 - 1 / Real.cos θ₀ = -(2 * α_ssb m - 1) := by
    unfold α_ssb; dsimp [θ₀]; field_simp [hcos_pos.ne']; ring
  have hm1_eq : m - 1 + 1 = m := by omega
  have harg_pi : ((m - 1 + 1 : ℕ) : ℝ) * θ₀ / 2 = Real.pi := by
    rw [hm1_eq]; dsimp [θ₀]; field_simp [hm_pos.ne']
  have hSm1 : S_path_trig (m - 1) θ₀ = -(m : ℝ) / (2 * α_ssb m - 1) := by
    unfold S_path_trig
    rw [harg_pi, Real.tan_pi, mul_zero, sub_zero, hm1_eq, hden_eq]
    field_simp [h2a_gt1.ne']
  have hcos1_ne : Real.cos (((m - 1 + 1 : ℕ) : ℝ) * θ₀ / 2) ≠ 0 := by
    rw [harg_pi, Real.cos_pi]; norm_num
  have harg_prev : ((m - 1 : ℕ) : ℝ) * θ₀ / 2 = Real.pi - Real.pi / (m : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; dsimp [θ₀]; field_simp [hm_pos.ne']
  have hcos0_ne : Real.cos (((m - 1 : ℕ) : ℝ) * θ₀ / 2) ≠ 0 := by
    rw [harg_prev, Real.cos_pi_sub]
    have hpos : 0 < Real.cos (Real.pi / (m : ℝ)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [show (0 : ℝ) < Real.pi / (m : ℝ) by positivity],
        by rw [div_lt_div_iff₀ hm_pos two_pos]; nlinarith⟩
    linarith
  have hdiff := S_path_trig_diff (m - 1) (by omega) θ₀ hθ0 hθ1 hcos1_ne hcos0_ne
  dsimp only at hdiff
  rw [harg_pi, Real.tan_pi, zero_mul, zero_div, show m - 1 - 1 = m - 2 by omega] at hdiff
  have hSm2 : S_path_trig (m - 2) θ₀ = -(m : ℝ) / (2 * α_ssb m - 1) := by linarith [hSm1, hdiff]
  refine ⟨hSm1, hSm2, ?_, ?_⟩
  · rw [F_cycle_uniform m (by omega), V_path_trig, hSm1]
    field_simp [hm_pos.ne', h2a_gt1.ne']; ring
  · unfold V_path_trig; rw [hSm1, hSm2]

/-- **Theorem T02-B16 (Exact Rational Closed Forms for Immortal `P_3` and `P_4`, & Golden-Ratio Crossover)**:
    (1) For ALL `α > -3/4` (hence ALL `α > 0`), `w_path3_rat α` sums to `1`, achieves
        `F_path 3 α (w_path3_rat α) = 2 (α + 1)^2 / (4 α + 3)`, and is the UNIQUE global maximizer of
        `F_path 3 α` on the entire affine hyperplane `{∑ w = 1}` (3-line exact SOS proof!);
    (2) For ALL `α > 0`, `w_path4_rat α` is positive, sums to `1`, achieves
        `F_path 4 α (w_path4_rat α) = (α^2 + 3 α + 3) / (2 α + 4)`, and
        `F_path 4 α (w_path4_rat α) - F_path 3 α (w_path3_rat α) = (1 + α - α^2) / (2 (α + 2) (4 α + 3))`! -/
theorem V_path_rational_P3_P4 (α : ℝ) (hα : -3 / 4 < α) :
    (∑ j : Fin 3, w_path3_rat α j = 1) ∧
    (F_path 3 α (w_path3_rat α) = 2 * (α + 1) ^ 2 / (4 * α + 3)) ∧
    (∀ w : Fin 3 → ℝ, ∑ j : Fin 3, w j = 1 →
      F_path 3 α w ≤ 2 * (α + 1) ^ 2 / (4 * α + 3) ∧
      (F_path 3 α w = 2 * (α + 1) ^ 2 / (4 * α + 3) ↔ w = w_path3_rat α)) ∧
    (0 < α →
      (∀ j : Fin 3, 0 < w_path3_rat α j) ∧
      (∀ j : Fin 4, 0 < w_path4_rat α j) ∧
      (∑ j : Fin 4, w_path4_rat α j = 1) ∧
      (F_path 4 α (w_path4_rat α) = (α ^ 2 + 3 * α + 3) / (2 * α + 4)) ∧
      ((α ^ 2 + 3 * α + 3) / (2 * α + 4) - 2 * (α + 1) ^ 2 / (4 * α + 3) =
        (1 + α - α ^ 2) / (2 * (α + 2) * (4 * α + 3)))) := by
  have h43 : 0 < 4 * α + 3 := by linarith
  set D3 : ℝ := 4 * α + 3
  have hD3 : D3 ≠ 0 := h43.ne'
  have hw3_sum : ∑ j : Fin 3, w_path3_rat α j = 1 := by
    simp only [Fin.sum_univ_three, w_path3_rat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    change (α + 1) / D3 + (2 * α + 1) / D3 + (α + 1) / D3 = 1
    field_simp [hD3]; dsimp [D3]; ring
  have hw3_val : F_path 3 α (w_path3_rat α) = 2 * (α + 1) ^ 2 / (4 * α + 3) := by
    unfold F_path w_path3_rat
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd,
      Nat.one_lt_ofNat, Nat.reduceLT, lt_self_iff_false, ↓reduceDIte, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    change 1 - (((α + 1) / D3) ^ 2 + ((2 * α + 1) / D3) ^ 2 + ((α + 1) / D3) ^ 2) +
      2 * α * ((α + 1) / D3 * ((2 * α + 1) / D3) + (2 * α + 1) / D3 * ((α + 1) / D3)) =
      2 * (α + 1) ^ 2 / D3
    field_simp [hD3]; dsimp [D3]; ring
  refine ⟨hw3_sum, hw3_val, ?_, ?_⟩
  · intro w hw1
    simp only [Fin.sum_univ_three] at hw1
    have hF : F_path 3 α w = 1 - (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) + 2 * α * (w 0 * w 1 + w 1 * w 2) := by
      unfold F_path
      simp [Fin.sum_univ_three]
    let h0 : ℝ := w 0 - (α + 1) / D3
    let h2 : ℝ := w 2 - (α + 1) / D3
    have hw0 : w 0 = (α + 1) / D3 + h0 := by dsimp [h0]; ring
    have hw2 : w 2 = (α + 1) / D3 + h2 := by dsimp [h2]; ring
    have hw1_sum : (α + 1) / D3 + (2 * α + 1) / D3 + (α + 1) / D3 = 1 := by
      field_simp [hD3]; dsimp [D3]; ring
    have hw1_eq : w 1 = (2 * α + 1) / D3 - (h0 + h2) := by linarith [hw1, hw0, hw2, hw1_sum]
    have hsos : 2 * (α + 1) ^ 2 / D3 - F_path 3 α w =
        (1 / 2) * (h0 - h2) ^ 2 + (D3 / 2) * (h0 + h2) ^ 2 := by
      rw [hF, hw0, hw1_eq, hw2]
      field_simp [hD3]; dsimp [D3]; ring
    have hnn : 0 ≤ (1 / 2) * (h0 - h2) ^ 2 + (D3 / 2) * (h0 + h2) ^ 2 := by positivity
    refine ⟨by linarith, ⟨fun heq => ?_, fun h => by rw [h, hw3_val]⟩⟩
    have hzero : (1 / 2) * (h0 - h2) ^ 2 + (D3 / 2) * (h0 + h2) ^ 2 = 0 := by
      change F_path 3 α w = 2 * (α + 1) ^ 2 / D3 at heq; linarith
    have h1 : (h0 - h2) ^ 2 = 0 := by nlinarith [sq_nonneg (h0 - h2), sq_nonneg (h0 + h2), h43]
    have h2' : (h0 + h2) ^ 2 = 0 := by nlinarith [sq_nonneg (h0 - h2), sq_nonneg (h0 + h2), h43]
    have hh0 : h0 = 0 := by linarith [sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2']
    have hh2 : h2 = 0 := by linarith [sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2']
    ext j
    fin_cases j <;> simp [w_path3_rat, hw0, hw1_eq, hw2, hh0, hh2, D3]
  · intro hαpos
    have h2a4 : 0 < 2 * (α + 2) := by linarith
    set D4 : ℝ := 2 * (α + 2)
    have hD4 : D4 ≠ 0 := h2a4.ne'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp [w_path3_rat] <;> positivity
    · intro j; fin_cases j <;> simp [w_path4_rat] <;> positivity
    · simp only [Fin.sum_univ_four, w_path4_rat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change 1 / D4 + (α + 1) / D4 + (α + 1) / D4 + 1 / D4 = 1
      field_simp [hD4]; dsimp [D4]; ring
    · unfold F_path w_path4_rat
      simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd,
        Nat.one_lt_ofNat, Nat.reduceLT, ↓reduceDIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [show (2 * α + 4 : ℝ) = D4 by dsimp [D4]; ring]
      change 1 - ((1 / D4) ^ 2 + ((α + 1) / D4) ^ 2 + ((α + 1) / D4) ^ 2 + (1 / D4) ^ 2) +
        2 * α * (1 / D4 * ((α + 1) / D4) + (α + 1) / D4 * ((α + 1) / D4) + (α + 1) / D4 * (1 / D4) + 0) =
        (α ^ 2 + 3 * α + 3) / D4
      field_simp [hD4]; dsimp [D4]; ring
    · rw [show (2 * α + 4 : ℝ) = D4 by dsimp [D4]; ring]
      field_simp [hD4, hD3]; dsimp [D4, D3]; ring

/-- Helper: `V_path_trig 3 θ = 2 (α + 1)^2 / (4 α + 3)` and `w_path_trig 3 θ = w_path3_rat α`
    for all `π/4 < θ < π/2` (via uniqueness, zero trig algebra!). -/
private lemma V_path_trig_three_eq_rat (θ : ℝ) (hlo : Real.pi / 4 < θ) (hhi : θ < Real.pi / 2) :
    let α : ℝ := 1 / (2 * Real.cos θ)
    V_path_trig 3 θ = 2 * (α + 1) ^ 2 / (4 * α + 3) ∧
    w_path_trig 3 θ = w_path3_rat α := by
  intro α
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhi⟩
  have hαpos : 0 < α := by dsimp [α]; positivity
  have hM := path_max_le_and_char 3 (le_refl 3) θ (by simpa using hlo)
    (by have : 2 * Real.pi / ((3 + 1 : ℕ) : ℝ) = Real.pi / 2 := by push_cast; ring
        linarith) hhi
  dsimp only at hM
  have hR := V_path_rational_P3_P4 α (by linarith)
  have hle1 : V_path_trig 3 θ ≤ 2 * (α + 1) ^ 2 / (4 * α + 3) := by
    rw [← hM.2.1.2.2]; exact (hR.2.2.1 (w_path_trig 3 θ) hM.2.1.2.1).1
  have hle2 : 2 * (α + 1) ^ 2 / (4 * α + 3) ≤ V_path_trig 3 θ := by
    rw [← hR.2.1]; exact hM.2.2.1 (w_path3_rat α) hR.1
  have heq : V_path_trig 3 θ = 2 * (α + 1) ^ 2 / (4 * α + 3) := le_antisymm hle1 hle2
  refine ⟨heq, ?_⟩
  exact (hR.2.2.1 (w_path_trig 3 θ) hM.2.1.2.1).2.mp (by rw [hM.2.1.2.2, heq])

/-- Helper: `embedPath` preserves simplex sum, nonnegativity, and path energy! -/
private lemma embedPath_props {r s : ℕ} (start : ℕ) (h : start + r ≤ s) (α : ℝ) (u : Fin r → ℝ) :
    (∑ j : Fin s, embedPath start h u j = ∑ i : Fin r, u i) ∧
    (F_path s α (embedPath start h u) = F_path r α u) ∧
    ((∀ i, 0 ≤ u i) → ∀ j, 0 ≤ embedPath start h u j) := by
  have hsum_gen : ∀ g : ℝ → ℝ, g 0 = 0 →
      ∑ j : Fin s, g (embedPath start h u j) = ∑ i : Fin r, g (u i) := by
    intro g hg0
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin s => start ≤ j.val ∧ j.val < start + r)]
    have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin s => ¬ (start ≤ j.val ∧ j.val < start + r)),
        g (embedPath start h u j) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hnot := (Finset.mem_filter.mp hj).2
        unfold embedPath; simp only [hnot, ↓reduceDIte, hg0]
    rw [hz, add_zero]
    refine Finset.sum_bij (fun j hj => ⟨j.val - start, by have := (Finset.mem_filter.mp hj).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb heq => Fin.ext (by
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        have hv := congrArg Fin.val heq; dsimp at hv; omega))
      (fun i _ => ⟨⟨start + i.val, by have := i.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := i.isLt; dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun j hj => by
        have hj' := (Finset.mem_filter.mp hj).2
        unfold embedPath; simp only [hj', and_self, ↓reduceDIte])
  have hedge : ∑ j : Fin s, (if hlt : j.val + 1 < s then embedPath start h u j * embedPath start h u ⟨j.val + 1, hlt⟩ else 0) =
      ∑ i : Fin r, if hlt : i.val + 1 < r then u i * u ⟨i.val + 1, hlt⟩ else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin s => start ≤ j.val ∧ j.val + 1 < start + r),
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin r => i.val + 1 < r)]
    have hzL : ∑ j ∈ Finset.univ.filter (fun j : Fin s => ¬ (start ≤ j.val ∧ j.val + 1 < start + r)),
        (if hlt : j.val + 1 < s then embedPath start h u j * embedPath start h u ⟨j.val + 1, hlt⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hnot := (Finset.mem_filter.mp hj).2
        split_ifs with hlt
        · unfold embedPath
          by_cases h1 : start ≤ j.val ∧ j.val < start + r
          · have h2 : ¬ (start ≤ j.val + 1 ∧ j.val + 1 < start + r) := by omega
            simp [h1, h2]
          · simp [h1]
        · rfl
    have hzR : ∑ i ∈ Finset.univ.filter (fun i : Fin r => ¬ i.val + 1 < r),
        (if hlt : i.val + 1 < r then u i * u ⟨i.val + 1, hlt⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_filter.mp hi).2]
    rw [hzL, hzR, add_zero, add_zero]
    refine Finset.sum_bij (fun j hj => ⟨j.val - start, by have := (Finset.mem_filter.mp hj).2; omega⟩)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; dsimp; omega⟩)
      (fun a ha b hb heq => Fin.ext (by
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        have hv := congrArg Fin.val heq; dsimp at hv; omega))
      (fun i hi => ⟨⟨start + i.val, by have := (Finset.mem_filter.mp hi).2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun j hj => by
        have hj' := (Finset.mem_filter.mp hj).2
        have hlt_s : j.val + 1 < s := by omega
        have hlt_r : j.val - start + 1 < r := by omega
        have h1 : start ≤ j.val ∧ j.val < start + r := by omega
        have h2 : start ≤ j.val + 1 ∧ j.val + 1 < start + r := by omega
        simp only [hlt_s, hlt_r, ↓reduceDIte]
        unfold embedPath
        simp only [h1, h2, and_self, ↓reduceDIte]
        congr 1; congr 1; exact Fin.ext (by dsimp; omega))
  refine ⟨hsum_gen id rfl, ?_, ?_⟩
  · unfold F_path; rw [hsum_gen (fun x => x ^ 2) (by norm_num), hedge]
  · intro hu j; unfold embedPath; split_ifs; exact hu _; exact le_refl 0

/-- Helper: splitting a path `w : Fin s → ℝ` at any zero vertex `w k = 0` decomposes `F_path s α w`
    into left block `Fin k.val` and right block `Fin (s - 1 - k.val)` with exact convexity collapse! -/
private lemma F_path_split_at_zero (s : ℕ) (α : ℝ) (w : Fin s → ℝ) (k : Fin s) (hwk : w k = 0) :
    let wL : Fin k.val → ℝ := fun i => w ⟨i.val, by omega⟩
    let wR : Fin (s - 1 - k.val) → ℝ := fun i => w ⟨k.val + 1 + i.val, by omega⟩
    (∑ j : Fin s, w j = (∑ i : Fin k.val, wL i) + (∑ i : Fin (s - 1 - k.val), wR i)) ∧
    (pathQuadQ s α w = pathQuadQ k.val α wL + pathQuadQ (s - 1 - k.val) α wR) := by
  intro wL wR
  have hsum_gen : ∀ g : ℝ → ℝ, g 0 = 0 →
      ∑ j : Fin s, g (w j) = (∑ i : Fin k.val, g (wL i)) + (∑ i : Fin (s - 1 - k.val), g (wR i)) := by
    intro g hg0
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin s => j.val < k.val)]
    congr 1
    · refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => Fin.ext (by have hv := congrArg Fin.val heq; exact hv))
        (fun i _ => ⟨⟨i.val, by have := i.isLt; have := k.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    · rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun j : Fin s => ¬ j.val < k.val))
          (fun j : Fin s => k.val < j.val)]
      have hzk : ∑ j ∈ (Finset.univ.filter (fun j : Fin s => ¬ j.val < k.val)).filter (fun j : Fin s => ¬ k.val < j.val),
          g (w j) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have ⟨h1, h2⟩ := Finset.mem_filter.mp hj
          have h1' := (Finset.mem_filter.mp h1).2
          have hjk : j = k := Fin.ext (by omega)
          rw [hjk, hwk, hg0]
      rw [hzk, add_zero]
      refine Finset.sum_bij (fun j hj => ⟨j.val - (k.val + 1), by
          have h2 := (Finset.mem_filter.mp hj).2; have := j.isLt; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb heq => Fin.ext (by
          have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
          have hv := congrArg Fin.val heq; dsimp at hv; omega))
        (fun i _ => ⟨⟨k.val + 1 + i.val, by have := i.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun j hj => by
          have h2 := (Finset.mem_filter.mp hj).2
          dsimp [wR]; congr 1; congr 1; exact Fin.ext (by dsimp; omega))
  have hedge : ∑ j : Fin s, (if hlt : j.val + 1 < s then w j * w ⟨j.val + 1, hlt⟩ else 0) =
      (∑ i : Fin k.val, if hlt : i.val + 1 < k.val then wL i * wL ⟨i.val + 1, hlt⟩ else 0) +
      (∑ i : Fin (s - 1 - k.val), if hlt : i.val + 1 < s - 1 - k.val then wR i * wR ⟨i.val + 1, hlt⟩ else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin s => j.val + 1 < k.val)]
    congr 1
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k.val => i.val + 1 < k.val)]
      have hzR : ∑ i ∈ Finset.univ.filter (fun i : Fin k.val => ¬ i.val + 1 < k.val),
          (if hlt : i.val + 1 < k.val then wL i * wL ⟨i.val + 1, hlt⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      rw [hzR, add_zero]
      refine Finset.sum_bij (fun j hj => ⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun a _ b _ heq => Fin.ext (by have hv := congrArg Fin.val heq; exact hv))
        (fun i hi => ⟨⟨i.val, by have := i.isLt; have := k.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩,
          Fin.ext rfl⟩)
        (fun j hj => by
          have hj' := (Finset.mem_filter.mp hj).2
          have hlt_s : j.val + 1 < s := by have := k.isLt; omega
          simp only [hlt_s, hj', ↓reduceDIte]; rfl)
    · rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun j : Fin s => ¬ j.val + 1 < k.val))
          (fun j : Fin s => k.val < j.val ∧ j.val + 1 < s)]
      have hzmid : ∑ j ∈ (Finset.univ.filter (fun j : Fin s => ¬ j.val + 1 < k.val)).filter
          (fun j : Fin s => ¬ (k.val < j.val ∧ j.val + 1 < s)),
          (if hlt : j.val + 1 < s then w j * w ⟨j.val + 1, hlt⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have ⟨h1, h2⟩ := Finset.mem_filter.mp hj
          have h1' := (Finset.mem_filter.mp h1).2
          split_ifs with hlt
          · have hcase : j.val = k.val ∨ j.val + 1 = k.val := by omega
            rcases hcase with hjk | hjk1
            · have hwj : w j = 0 := by rw [show j = k from Fin.ext hjk, hwk]
              rw [hwj, zero_mul]
            · have hw_next : w ⟨j.val + 1, hlt⟩ = 0 := by
                rw [show (⟨j.val + 1, hlt⟩ : Fin s) = k from Fin.ext hjk1, hwk]
              rw [hw_next, mul_zero]
          · rfl
      rw [hzmid, add_zero]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (s - 1 - k.val) => i.val + 1 < s - 1 - k.val)]
      have hzR : ∑ i ∈ Finset.univ.filter (fun i : Fin (s - 1 - k.val) => ¬ i.val + 1 < s - 1 - k.val),
          (if hlt : i.val + 1 < s - 1 - k.val then wR i * wR ⟨i.val + 1, hlt⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      rw [hzR, add_zero]
      refine Finset.sum_bij (fun j hj => ⟨j.val - (k.val + 1), by
          have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hj).2; dsimp; omega⟩)
        (fun a ha b hb heq => Fin.ext (by
          have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
          have hv := congrArg Fin.val heq; dsimp at hv; omega))
        (fun i hi => ⟨⟨k.val + 1 + i.val, by have := (Finset.mem_filter.mp hi).2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            by have := (Finset.mem_filter.mp hi).2; dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun j hj => by
          have hj' := (Finset.mem_filter.mp hj).2
          have hlt_r : j.val - (k.val + 1) + 1 < s - 1 - k.val := by omega
          simp only [hj'.2, hlt_r, ↓reduceDIte]
          dsimp [wR]; congr 1
          · congr 1; exact Fin.ext (by dsimp; omega)
          · congr 1; exact Fin.ext (by dsimp; omega))
  refine ⟨hsum_gen id rfl, ?_⟩
  unfold pathQuadQ
  rw [hsum_gen (fun x => x ^ 2) (by norm_num), hedge]; ring

/-- Helper: path quadratic scaling `pathQuadQ k α (fun i => c * u i) = c^2 * pathQuadQ k α u`. -/
private lemma pathQuadQ_smul (k : ℕ) (α c : ℝ) (u : Fin k → ℝ) :
    pathQuadQ k α (fun i => c * u i) = c ^ 2 * pathQuadQ k α u := by
  unfold pathQuadQ
  have h1 : ∑ i : Fin k, (c * u i) ^ 2 = c ^ 2 * ∑ i : Fin k, (u i) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i : Fin k, (if hlt : i.val + 1 < k then (c * u i) * (c * u ⟨i.val + 1, hlt⟩) else 0) =
      c ^ 2 * ∑ i : Fin k, if hlt : i.val + 1 < k then u i * u ⟨i.val + 1, hlt⟩ else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  rw [h1, h2]; ring

/-- Helper: continuity of a finite sum of continuous real-valued functions. -/
private lemma continuous_sum_fin {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction with
  | empty => simpa using (continuous_const : Continuous (fun _ : X => (0 : ℝ)))
  | @insert a t ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a t)
    have hft : Continuous (fun x => ∑ i ∈ t, f i x) := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]; exact hfa.add hft

/-- Helper: compactness of the probability simplex `Δ_s` and existence of a global maximizer of `F_path s α`. -/
private lemma exists_max_on_path_simplex (s : ℕ) (hs : 1 ≤ s) (α : ℝ) :
    ∃ wmax : Fin s → ℝ, (∀ j, 0 ≤ wmax j) ∧ (∑ j, wmax j = 1) ∧
      ∀ w : Fin s → ℝ, (∀ j, 0 ≤ w j) → (∑ j, w j = 1) → F_path s α w ≤ F_path s α wmax := by
  let Δ : Set (Fin s → ℝ) := {w | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1}
  have hbox : IsCompact (Set.univ.pi (fun _ : Fin s => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : Δ ⊆ Set.univ.pi (fun _ : Fin s => Set.Icc (0 : ℝ) 1) := by
    intro w ⟨hnn, hsum⟩ j _
    refine ⟨hnn j, ?_⟩
    have hle : w j ≤ ∑ i : Fin s, w i := Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ j)
    linarith
  have hclosed : IsClosed Δ := by
    have h1 : IsClosed {w : Fin s → ℝ | ∀ j, 0 ≤ w j} := by
      have : {w : Fin s → ℝ | ∀ j, 0 ≤ w j} = ⋂ j : Fin s, {w : Fin s → ℝ | 0 ≤ w j} := by ext w; simp
      rw [this]; exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    have h2 : IsClosed {w : Fin s → ℝ | ∑ j : Fin s, w j = 1} :=
      isClosed_eq (continuous_sum_fin Finset.univ (fun j (w : Fin s → ℝ) => w j) fun j _ => continuous_apply j) continuous_const
    exact h1.inter h2
  have hcomp : IsCompact Δ := hbox.of_isClosed_subset hclosed hsub
  have hne : Δ.Nonempty := by
    refine ⟨fun j => if j.val = 0 then 1 else 0, fun j => by dsimp only; split_ifs <;> norm_num, ?_⟩
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin s)]
    · simp
    · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcont : Continuous (F_path s α) := by
    unfold F_path
    refine (continuous_const.sub
      (continuous_sum_fin Finset.univ (fun j (w : Fin s → ℝ) => (w j) ^ 2) fun j _ => (continuous_apply j).pow 2)).add
      (continuous_const.mul (continuous_sum_fin Finset.univ
        (fun j (w : Fin s → ℝ) => if hlt : j.val + 1 < s then w j * w ⟨j.val + 1, hlt⟩ else 0) fun j _ => ?_))
    by_cases hlt : j.val + 1 < s
    · simp only [hlt, ↓reduceDIte]; exact (continuous_apply j).mul (continuous_apply (⟨j.val + 1, hlt⟩ : Fin s))
    · simp only [hlt, ↓reduceDIte]; exact continuous_const
  obtain ⟨wmax, hwmax_mem, hwmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  exact ⟨wmax, hwmax_mem.1, hwmax_mem.2, fun w hnn hsum => hwmax ⟨hnn, hsum⟩⟩

/-- Helper: Universal Path Cascade Upper Bound on ALL `Δ_s` (`s ≥ 1`) inside the `r`-window. -/
private lemma path_global_le_window (r : ℕ) (hr : 3 ≤ r) (θ : ℝ)
    (hlo : 2 * Real.pi / ((r + 2 : ℕ) : ℝ) < θ)
    (hhi : θ ≤ 2 * Real.pi / ((r + 1 : ℕ) : ℝ))
    (hθ_lt : θ < Real.pi / 2) :
    let α : ℝ := 1 / (2 * Real.cos θ)
    ∀ s : ℕ, 1 ≤ s → ∀ w : Fin s → ℝ, (∀ j, 0 ≤ w j) → ∑ j, w j = 1 →
      F_path s α w ≤ V_path_trig r θ ∧
      ((s < r ∧ θ < 2 * Real.pi / ((r + 1 : ℕ) : ℝ)) ∨ s + 2 ≤ r → F_path s α w < V_path_trig r θ) := by
  intro α
  have hpi := Real.pi_pos
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr2_pos : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ0 : 0 < θ := lt_trans (by positivity) hlo
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hα_pos : 0 < α := by dsimp [α]; positivity
  -- Key inequality: `π / (r + 1) < 2π / (r + 2) < θ` because `r ≥ 3`!
  have hlo_r : Real.pi / ((r + 1 : ℕ) : ℝ) < θ := by
    have h1 : Real.pi / ((r + 1 : ℕ) : ℝ) < 2 * Real.pi / ((r + 2 : ℕ) : ℝ) := by
      rw [div_lt_div_iff₀ hr1_pos hr2_pos]
      have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      push_cast; nlinarith
    linarith
  have hMr := path_max_le_and_char r hr θ hlo_r hhi hθ_lt
  dsimp only at hMr
  have hVr_gt1 : 1 < V_path_trig r θ := hMr.1.2
  -- Helper A: strict/non-strict ordering `V_path_trig s θ` vs `V_path_trig r θ` for `3 ≤ s < r` with `π/(s+1) < θ`.
  have hV_step : ∀ k : ℕ, 3 ≤ k → k ≤ r → Real.pi / (k : ℝ) < θ →
      (k < r ∨ θ < 2 * Real.pi / ((r + 1 : ℕ) : ℝ) → V_path_trig (k - 1) θ < V_path_trig k θ) ∧
      V_path_trig (k - 1) θ ≤ V_path_trig k θ := by
    intro k hk3 hkr hlo_k
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt_or_eq : θ < 2 * Real.pi / ((k + 1 : ℕ) : ℝ) ∨ (k = r ∧ θ = 2 * Real.pi / ((r + 1 : ℕ) : ℝ)) := by
      by_cases hkeq : k = r
      · subst hkeq
        rcases lt_or_eq_of_le hhi with h | h
        · left; exact h
        · right; exact ⟨rfl, h⟩
      · left
        have hlt : 2 * Real.pi / ((r + 1 : ℕ) : ℝ) < 2 * Real.pi / ((k + 1 : ℕ) : ℝ) := by
          rw [div_lt_div_iff₀ hr1_pos hk1_pos]
          have : ((k + 1 : ℕ) : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 < r + 1)
          nlinarith
        linarith
    rcases hlt_or_eq with hlt | ⟨hkr_eq, heq⟩
    · have hm := (V_path_trig_strict_mono k hk3 θ hlo_k hlt).2.2
      exact ⟨fun _ => hm, hm.le⟩
    · rw [← hkr_eq] at heq
      have hS_eq : S_path_trig k θ = S_path_trig (k - 1) θ := by
        have harg_pi : ((k + 1 : ℕ) : ℝ) * θ / 2 = Real.pi := by
          rw [heq]; field_simp [hk1_pos.ne']
        have hc1 : Real.cos (((k + 1 : ℕ) : ℝ) * θ / 2) ≠ 0 := by rw [harg_pi, Real.cos_pi]; norm_num
        have hk4 : 4 ≤ k := by
          by_contra hlt4; have hk3' : k = 3 := by omega
          rw [hk3'] at heq; push_cast at heq; linarith
        have harg_prev : (k : ℝ) * θ / 2 = Real.pi - Real.pi / ((k + 1 : ℕ) : ℝ) := by
          rw [heq]; have : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          field_simp [hk1_pos.ne']; linarith
        have hc0 : Real.cos ((k : ℝ) * θ / 2) ≠ 0 := by
          rw [harg_prev, Real.cos_pi_sub]
          have hk5 : (5 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ k + 1)
          have hpos : 0 < Real.cos (Real.pi / ((k + 1 : ℕ) : ℝ)) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [show (0 : ℝ) < Real.pi / ((k + 1 : ℕ) : ℝ) by positivity],
              by rw [div_lt_div_iff₀ hk1_pos two_pos]; nlinarith⟩
          linarith
        have hd := S_path_trig_diff k (by omega) θ hθ0 hθ_lt hc1 hc0
        dsimp only at hd; rw [harg_pi, Real.tan_pi, zero_mul, zero_div] at hd; linarith
      have hV_eq : V_path_trig (k - 1) θ = V_path_trig k θ := by unfold V_path_trig; rw [hS_eq]
      exact ⟨fun h => by rcases h with hlt | hlt <;> (rw [hkr_eq] at heq; linarith [hkr_eq]), hV_eq.le⟩
  have hV_chain : ∀ s : ℕ, 3 ≤ s → s ≤ r → Real.pi / ((s + 1 : ℕ) : ℝ) < θ →
      V_path_trig s θ ≤ V_path_trig r θ ∧
      ((s < r ∧ θ < 2 * Real.pi / ((r + 1 : ℕ) : ℝ)) ∨ s + 2 ≤ r → V_path_trig s θ < V_path_trig r θ) := by
    intro s hs3 hsr hlo_s
    -- Induction on `d = r - s`!
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hsr
    induction d generalizing s with
    | zero =>
      have hse : s = r := by omega
      subst hse; exact ⟨le_refl _, fun h => by rcases h with ⟨h1, _⟩ | h2 <;> omega⟩
    | succ d ih =>
      have hlo_s1 : Real.pi / ((s + 1 + 1 : ℕ) : ℝ) < θ := by
        have h1 : Real.pi / ((s + 1 + 1 : ℕ) : ℝ) < Real.pi / ((s + 1 : ℕ) : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; push_cast; nlinarith
        linarith
      have hstep := hV_step (s + 1) (by omega) (by omega) (by simpa using hlo_s)
      have hrec := ih (s + 1) (by omega) (by omega) hlo_s1 (by omega)
      refine ⟨le_trans (by simpa using hstep.2) hrec.1, ?_⟩
      intro hcond
      by_cases hd0 : d = 0
      · have hs1r : s + 1 = r := by omega
        rcases hcond with ⟨_, hlt⟩ | h2
        · have hst := hstep.1 (Or.inr hlt)
          rw [hs1r] at hst
          rwa [show r - 1 = s by omega] at hst
        · omega
      · have hst := hstep.1 (Or.inl (by omega))
        exact lt_of_lt_of_le (by simpa using hst) hrec.1
  -- Helper B: Part (1) & (2) for ALL `s ≥ 1` by strong induction on `s`!
  have hbound_all : ∀ s : ℕ, 1 ≤ s → ∀ w : Fin s → ℝ, (∀ j, 0 ≤ w j) → ∑ j, w j = 1 →
      F_path s α w ≤ V_path_trig r θ ∧
      ((s < r ∧ θ < 2 * Real.pi / ((r + 1 : ℕ) : ℝ)) ∨ s + 2 ≤ r → F_path s α w < V_path_trig r θ) := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro hs1 w hnn hsum1
      by_cases hle_r : s ≤ r
      · -- Case `1 ≤ s ≤ r`: direct!
        by_cases hs1' : s = 1
        · subst hs1'
          have hF0 : F_path 1 α w = 0 := by
            unfold F_path; simp only [Fin.sum_univ_one, Fin.val_zero, lt_self_iff_false, ↓reduceDIte, mul_zero, add_zero]
            simp only [Fin.sum_univ_one] at hsum1; rw [hsum1]; norm_num
          exact ⟨by linarith, fun _ => by linarith⟩
        · by_cases hs2 : s = 2
          · subst hs2
            have h2 := (F_path_two_le_and_three_beats α (by linarith)).1 w (by simpa [Fin.sum_univ_two] using hsum1)
            have h3 := (F_path_two_le_and_three_beats α (by linarith)).2
            have hemb := embedPath_props (r := 3) (s := r) 0 (by omega) α ![1 / 4, 1 / 2, 1 / 4]
            have h3le : F_path 3 α ![1 / 4, 1 / 2, 1 / 4] ≤ V_path_trig r θ := by
              rw [← hemb.2.1]
              exact hMr.2.2.1 _ (by rw [hemb.1]; simp [Fin.sum_univ_three]; norm_num)
            exact ⟨by linarith, fun _ => by linarith⟩
          · -- `3 ≤ s ≤ r`!
            have hs3 : 3 ≤ s := by omega
            by_cases hsub : θ ≤ Real.pi / ((s + 1 : ℕ) : ℝ)
            · have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
              have hpi_le : Real.pi / ((s + 1 : ℕ) : ℝ) ≤ Real.pi := by
                have : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ s + 1)
                rw [div_le_iff₀ hs1_pos]; nlinarith
              have hcos_le : Real.cos (Real.pi / ((s + 1 : ℕ) : ℝ)) ≤ Real.cos θ :=
                Real.strictAntiOn_cos.antitoneOn ⟨hθ0.le, by linarith⟩ ⟨by positivity, hpi_le⟩ hsub
              have h2a_le : 2 * α * Real.cos (Real.pi / ((s + 1 : ℕ) : ℝ)) ≤ 1 := by
                dsimp [α]; rw [show 2 * (1 / (2 * Real.cos θ)) * Real.cos (Real.pi / ((s + 1 : ℕ) : ℝ)) =
                  Real.cos (Real.pi / ((s + 1 : ℕ) : ℝ)) / Real.cos θ by field_simp [hcos_pos.ne']]
                exact (div_le_one hcos_pos).mpr hcos_le
              have hle1 := path_le_one_of_cos_le s hs1 α hα_pos.le h2a_le w
              exact ⟨by linarith, fun _ => by linarith⟩
            · push Not at hsub
              have hhi_s : θ ≤ 2 * Real.pi / ((s + 1 : ℕ) : ℝ) := by
                have h1 : 2 * Real.pi / ((r + 1 : ℕ) : ℝ) ≤ 2 * Real.pi / ((s + 1 : ℕ) : ℝ) := by
                  rw [div_le_div_iff₀ hr1_pos (by positivity)]
                  have : ((s + 1 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : s + 1 ≤ r + 1)
                  nlinarith
                linarith
              have hMs := path_max_le_and_char s hs3 θ hsub hhi_s hθ_lt
              dsimp only at hMs
              have hVs := hMs.2.2.1 w hsum1
              have hch := hV_chain s hs3 hle_r hsub
              exact ⟨le_trans hVs hch.1, fun hcond => lt_of_le_of_lt hVs (hch.2 hcond)⟩
      · -- Case `s > r`: compactness + `path_antisym_unstable` + `F_path_split_at_zero`!
        have hs_gt : r < s := by omega
        refine ⟨?_, fun hcond => by rcases hcond with ⟨h1, _⟩ | h2 <;> omega⟩
        obtain ⟨wmax, hwmax_nn, hwmax_sum1, hwmax_opt⟩ := exists_max_on_path_simplex s hs1 α
        suffices hmax_le : F_path s α wmax ≤ V_path_trig r θ from le_trans (hwmax_opt w hnn hsum1) hmax_le
        -- Note `F_path s α wmax ≥ V_path_trig r θ > 1` by embedding `w_path_trig r θ`!
        have hemb_r := embedPath_props (r := r) (s := s) 0 (by omega) α (w_path_trig r θ)
        have hmax_ge : V_path_trig r θ ≤ F_path s α wmax := by
          rw [← hMr.2.1.2.2, ← hemb_r.2.1]
          exact hwmax_opt _ (hemb_r.2.2 (fun i => (hMr.2.1.1 i).le)) (by rw [hemb_r.1, hMr.2.1.2.1])
        -- Since `s ≥ r + 1 ≥ 4`, `α > α_path s`, so `wmax` CANNOT be strictly positive!
        have hα_gt_s : α_path s < α := by
          unfold α_path; dsimp [α]
          have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have h2pi_le : 2 * Real.pi / ((s + 1 : ℕ) : ℝ) ≤ 2 * Real.pi / ((r + 2 : ℕ) : ℝ) := by
            rw [div_le_div_iff₀ hs1_pos hr2_pos]
            have : ((r + 2 : ℕ) : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r + 2 ≤ s + 1)
            nlinarith
          have hcos_s_pos : 0 < Real.cos (2 * Real.pi / ((s + 1 : ℕ) : ℝ)) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [show (0 : ℝ) < 2 * Real.pi / ((s + 1 : ℕ) : ℝ) by positivity],
              by have : (5 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ s + 1)
                 rw [div_lt_div_iff₀ hs1_pos two_pos]; nlinarith⟩
          have hcos_lt : Real.cos θ < Real.cos (2 * Real.pi / ((s + 1 : ℕ) : ℝ)) :=
            Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨hθ0.le, by linarith⟩ (by linarith)
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
        have hex_zero : ∃ k : Fin s, wmax k = 0 := by
          by_contra hall
          push Not at hall
          have hpos : ∀ j : Fin s, 0 < wmax j := fun j => lt_of_le_of_ne (hwmax_nn j) (Ne.symm (hall j))
          obtain ⟨w', hw'_nn, hw'_sum1, hw'_gt⟩ := path_antisym_unstable s (by omega) α hα_gt_s wmax hpos hwmax_sum1
          linarith [hwmax_opt w' hw'_nn hw'_sum1]
        obtain ⟨k, hwk⟩ := hex_zero
        have hsp := F_path_split_at_zero s α wmax k hwk
        dsimp only at hsp
        set ML : ℝ := ∑ i : Fin k.val, wmax ⟨i.val, by omega⟩
        set MR : ℝ := ∑ i : Fin (s - 1 - k.val), wmax ⟨k.val + 1 + i.val, by omega⟩
        have hML_nn : 0 ≤ ML := Finset.sum_nonneg fun i _ => hwmax_nn _
        have hMR_nn : 0 ≤ MR := Finset.sum_nonneg fun i _ => hwmax_nn _
        have hM1 : ML + MR = 1 := by linarith [hsp.1, hwmax_sum1]
        have hQL_bound : 0 < ML → 1 - V_path_trig r θ ≤ pathQuadQ k.val α (fun i => wmax ⟨i.val, by omega⟩ / ML) := by
          intro hML_pos
          have hk1 : 1 ≤ k.val := by
            by_contra hk0; have hk0' : k.val = 0 := by omega
            have : ML = 0 := by dsimp [ML]; exact Finset.sum_eq_zero fun i _ => by have := i.isLt; omega
            linarith
          have hle := (ih k.val k.isLt hk1 (fun i => wmax ⟨i.val, by omega⟩ / ML)
            (fun i => div_nonneg (hwmax_nn _) hML_pos.le)
            (by rw [← Finset.sum_div]; exact div_self hML_pos.ne')).1
          rw [F_path_eq_one_sub_pathQuadQ] at hle; linarith
        have hQR_bound : 0 < MR → 1 - V_path_trig r θ ≤ pathQuadQ (s - 1 - k.val) α (fun i => wmax ⟨k.val + 1 + i.val, by omega⟩ / MR) := by
          intro hMR_pos
          have hr1 : 1 ≤ s - 1 - k.val := by
            by_contra hr0; have hr0' : s - 1 - k.val = 0 := by omega
            have : MR = 0 := by dsimp [MR]; exact Finset.sum_eq_zero fun i _ => by have := i.isLt; omega
            linarith
          have hle := (ih (s - 1 - k.val) (by omega) hr1 (fun i => wmax ⟨k.val + 1 + i.val, by omega⟩ / MR)
            (fun i => div_nonneg (hwmax_nn _) hMR_pos.le)
            (by rw [← Finset.sum_div]; exact div_self hMR_pos.ne')).1
          rw [F_path_eq_one_sub_pathQuadQ] at hle; linarith
        have hQL_zero : ML = 0 → pathQuadQ k.val α (fun i => wmax ⟨i.val, by omega⟩) = 0 := by
          intro h0
          have hall0 : ∀ i : Fin k.val, wmax ⟨i.val, by omega⟩ = 0 := fun i =>
            (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hwmax_nn _)).mp h0 i (Finset.mem_univ _)
          unfold pathQuadQ; simp [hall0]
        have hQR_zero : MR = 0 → pathQuadQ (s - 1 - k.val) α (fun i => wmax ⟨k.val + 1 + i.val, by omega⟩) = 0 := by
          intro h0
          have hall0 : ∀ i : Fin (s - 1 - k.val), wmax ⟨k.val + 1 + i.val, by omega⟩ = 0 := fun i =>
            (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hwmax_nn _)).mp h0 i (Finset.mem_univ _)
          unfold pathQuadQ; simp [hall0]
        have hQL_ge : ML ^ 2 * (1 - V_path_trig r θ) ≤ pathQuadQ k.val α (fun i => wmax ⟨i.val, by omega⟩) := by
          rcases eq_or_lt_of_le hML_nn with h0 | hpos
          · rw [← h0, hQL_zero h0.symm]; ring_nf; rfl
          · have hsc := pathQuadQ_smul k.val α ML (fun i => wmax ⟨i.val, by omega⟩ / ML)
            have heq : (fun i : Fin k.val => ML * (wmax ⟨i.val, by omega⟩ / ML)) = fun i => wmax ⟨i.val, by omega⟩ := by
              ext i; field_simp [hpos.ne']
            rw [heq] at hsc; rw [hsc]
            exact mul_le_mul_of_nonneg_left (hQL_bound hpos) (sq_nonneg _)
        have hQR_ge : MR ^ 2 * (1 - V_path_trig r θ) ≤ pathQuadQ (s - 1 - k.val) α (fun i => wmax ⟨k.val + 1 + i.val, by omega⟩) := by
          rcases eq_or_lt_of_le hMR_nn with h0 | hpos
          · rw [← h0, hQR_zero h0.symm]; ring_nf; rfl
          · have hsc := pathQuadQ_smul (s - 1 - k.val) α MR (fun i => wmax ⟨k.val + 1 + i.val, by omega⟩ / MR)
            have heq : (fun i : Fin (s - 1 - k.val) => MR * (wmax ⟨k.val + 1 + i.val, by omega⟩ / MR)) =
                fun i => wmax ⟨k.val + 1 + i.val, by omega⟩ := by ext i; field_simp [hpos.ne']
            rw [heq] at hsc; rw [hsc]
            exact mul_le_mul_of_nonneg_left (hQR_bound hpos) (sq_nonneg _)
        have hMsq_le : ML ^ 2 + MR ^ 2 ≤ 1 := by nlinarith
        have hQ_ge : 1 - V_path_trig r θ ≤ pathQuadQ s α wmax := by
          have h1 : (ML ^ 2 + MR ^ 2) * (1 - V_path_trig r θ) ≤ pathQuadQ s α wmax := by
            rw [hsp.2]; linarith
          have h2 : 1 - V_path_trig r θ ≤ (ML ^ 2 + MR ^ 2) * (1 - V_path_trig r θ) := by nlinarith
          linarith
        rw [F_path_eq_one_sub_pathQuadQ]; linarith
  exact hbound_all

/-- Helper: Any maximizer `w` on `Δ_s` (`s > r`) splits at a zero `w k = 0` with one side identically zero. -/
private lemma path_max_split_one_side (r : ℕ) (hr : 3 ≤ r) (θ : ℝ)
    (hlo : 2 * Real.pi / ((r + 2 : ℕ) : ℝ) < θ)
    (hhi : θ ≤ 2 * Real.pi / ((r + 1 : ℕ) : ℝ))
    (hθ_lt : θ < Real.pi / 2) :
    let α : ℝ := 1 / (2 * Real.cos θ)
    ∀ s : ℕ, r < s → ∀ w : Fin s → ℝ, (∀ j, 0 ≤ w j) → ∑ j, w j = 1 →
      F_path s α w = V_path_trig r θ →
      ∃ k : Fin s, w k = 0 ∧
        ((∀ i : Fin k.val, w ⟨i.val, by omega⟩ = 0) ∨
         (∀ i : Fin (s - 1 - k.val), w ⟨k.val + 1 + i.val, by omega⟩ = 0)) := by
  intro α
  have hpi := Real.pi_pos
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr2_pos : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ0 : 0 < θ := lt_trans (by positivity) hlo
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hlo_r : Real.pi / ((r + 1 : ℕ) : ℝ) < θ := by
    have h1 : Real.pi / ((r + 1 : ℕ) : ℝ) < 2 * Real.pi / ((r + 2 : ℕ) : ℝ) := by
      rw [div_lt_div_iff₀ hr1_pos hr2_pos]
      have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      push_cast; nlinarith
    linarith
  have hMr := path_max_le_and_char r hr θ hlo_r hhi hθ_lt
  dsimp only at hMr
  have hVr_gt1 : 1 < V_path_trig r θ := hMr.1.2
  have hbound_all := path_global_le_window r hr θ hlo hhi hθ_lt
  dsimp only at hbound_all
  intro s hs_gt w hnn hsum1 heq
  have hα_gt_s : α_path s < α := by
    unfold α_path; dsimp [α]
    have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2pi_le : 2 * Real.pi / ((s + 1 : ℕ) : ℝ) ≤ 2 * Real.pi / ((r + 2 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hs1_pos hr2_pos]
      have : ((r + 2 : ℕ) : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r + 2 ≤ s + 1)
      nlinarith
    have hcos_s_pos : 0 < Real.cos (2 * Real.pi / ((s + 1 : ℕ) : ℝ)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [show (0 : ℝ) < 2 * Real.pi / ((s + 1 : ℕ) : ℝ) by positivity],
        by have : (5 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ s + 1)
           rw [div_lt_div_iff₀ hs1_pos two_pos]; nlinarith⟩
    have hcos_lt : Real.cos θ < Real.cos (2 * Real.pi / ((s + 1 : ℕ) : ℝ)) :=
      Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨hθ0.le, by linarith⟩ (by linarith)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  obtain ⟨k, hwk⟩ : ∃ k : Fin s, w k = 0 := by
    by_contra hall; push Not at hall
    have hpos : ∀ j : Fin s, 0 < w j := fun j => lt_of_le_of_ne (hnn j) (Ne.symm (hall j))
    obtain ⟨w', hw'_nn, hw'_sum1, hw'_gt⟩ := path_antisym_unstable s (by omega) α hα_gt_s w hpos hsum1
    have hle := (hbound_all s (by omega) w' hw'_nn hw'_sum1).1
    linarith
  refine ⟨k, hwk, ?_⟩
  have hsp := F_path_split_at_zero s α w k hwk
  dsimp only at hsp
  set ML : ℝ := ∑ i : Fin k.val, w ⟨i.val, by omega⟩
  set MR : ℝ := ∑ i : Fin (s - 1 - k.val), w ⟨k.val + 1 + i.val, by omega⟩
  have hML_nn : 0 ≤ ML := Finset.sum_nonneg fun i _ => hnn _
  have hMR_nn : 0 ≤ MR := Finset.sum_nonneg fun i _ => hnn _
  have hM1 : ML + MR = 1 := by linarith [hsp.1, hsum1]
  by_cases hML0 : ML = 0
  · left; exact fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn _)).mp hML0 i (Finset.mem_univ _)
  · by_cases hMR0 : MR = 0
    · right; exact fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn _)).mp hMR0 i (Finset.mem_univ _)
    · exfalso
      have hML_pos : 0 < ML := lt_of_le_of_ne hML_nn (Ne.symm hML0)
      have hMR_pos : 0 < MR := lt_of_le_of_ne hMR_nn (Ne.symm hMR0)
      have hk1 : 1 ≤ k.val := by
        by_contra h0; have : ML = 0 := by dsimp [ML]; exact Finset.sum_eq_zero fun i _ => by have := i.isLt; omega
        exact hML0 this
      have hr1 : 1 ≤ s - 1 - k.val := by
        by_contra h0; have : MR = 0 := by dsimp [MR]; exact Finset.sum_eq_zero fun i _ => by have := i.isLt; omega
        exact hMR0 this
      have hleL := (hbound_all k.val hk1 (fun i => w ⟨i.val, by omega⟩ / ML)
        (fun i => div_nonneg (hnn _) hML_pos.le) (by rw [← Finset.sum_div]; exact div_self hML_pos.ne')).1
      have hleR := (hbound_all (s - 1 - k.val) hr1 (fun i => w ⟨k.val + 1 + i.val, by omega⟩ / MR)
        (fun i => div_nonneg (hnn _) hMR_pos.le) (by rw [← Finset.sum_div]; exact div_self hMR_pos.ne')).1
      rw [F_path_eq_one_sub_pathQuadQ] at hleL hleR heq
      have hscL := pathQuadQ_smul k.val α ML (fun i => w ⟨i.val, by omega⟩ / ML)
      have heqL : (fun i : Fin k.val => ML * (w ⟨i.val, by omega⟩ / ML)) = fun i => w ⟨i.val, by omega⟩ := by
        ext i; field_simp [hML_pos.ne']
      rw [heqL] at hscL
      have hscR := pathQuadQ_smul (s - 1 - k.val) α MR (fun i => w ⟨k.val + 1 + i.val, by omega⟩ / MR)
      have heqR : (fun i : Fin (s - 1 - k.val) => MR * (w ⟨k.val + 1 + i.val, by omega⟩ / MR)) =
          fun i => w ⟨k.val + 1 + i.val, by omega⟩ := by ext i; field_simp [hMR_pos.ne']
      rw [heqR] at hscR
      have hQL_ge : ML ^ 2 * (1 - V_path_trig r θ) ≤ pathQuadQ k.val α (fun i => w ⟨i.val, by omega⟩) := by
        rw [hscL]; exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      have hQR_ge : MR ^ 2 * (1 - V_path_trig r θ) ≤ pathQuadQ (s - 1 - k.val) α (fun i => w ⟨k.val + 1 + i.val, by omega⟩) := by
        rw [hscR]; exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      have hMsq_lt : ML ^ 2 + MR ^ 2 < 1 := by nlinarith
      have hstrict : 1 - V_path_trig r θ < (ML ^ 2 + MR ^ 2) * (1 - V_path_trig r θ) := by nlinarith
      linarith [hsp.2, hQL_ge, hQR_ge, hstrict, heq]

/-- Helper: Exact strict-window maximizer characterization (`θ < 2π / (r + 1)`). -/
private lemma path_max_eq_strict (r : ℕ) (hr : 3 ≤ r) (θ : ℝ)
    (hlo : 2 * Real.pi / ((r + 2 : ℕ) : ℝ) < θ)
    (hhi : θ ≤ 2 * Real.pi / ((r + 1 : ℕ) : ℝ))
    (hθ_lt : θ < Real.pi / 2)
    (hlt : θ < 2 * Real.pi / ((r + 1 : ℕ) : ℝ)) :
    let α : ℝ := 1 / (2 * Real.cos θ)
    ∀ s : ℕ, r ≤ s → ∀ w : Fin s → ℝ, (∀ j, 0 ≤ w j) → ∑ j, w j = 1 →
      (F_path s α w = V_path_trig r θ ↔
        ∃ start : ℕ, ∃ h : start + r ≤ s, w = embedPath start h (w_path_trig r θ)) := by
  intro α
  have hlo_r : Real.pi / ((r + 1 : ℕ) : ℝ) < θ := by
    have h1 : Real.pi / ((r + 1 : ℕ) : ℝ) < 2 * Real.pi / ((r + 2 : ℕ) : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      push_cast; nlinarith [Real.pi_pos]
    linarith
  have hMr := path_max_le_and_char r hr θ hlo_r hhi hθ_lt
  dsimp only at hMr
  have hbound_all := path_global_le_window r hr θ hlo hhi hθ_lt
  dsimp only at hbound_all
  have hsplit_one_side := path_max_split_one_side r hr θ hlo hhi hθ_lt
  dsimp only at hsplit_one_side
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
      intro hrs w hnn hsum1
      constructor
      · intro heq
        by_cases hsr : s = r
        · subst hsr
          have hw_eq := (hMr.2.2.2.1 hlt w hsum1).mp heq
          refine ⟨0, by omega, ?_⟩
          ext j; unfold embedPath; simp only [Nat.zero_le, zero_add, j.isLt, and_self, ↓reduceDIte, Nat.sub_zero]
          rw [hw_eq]
        · obtain ⟨k, hwk, hside⟩ := hsplit_one_side s (by omega) w hnn hsum1 heq
          have hsp := F_path_split_at_zero s α w k hwk; dsimp only at hsp
          rcases hside with hL0 | hR0
          · -- Supported strictly on the RIGHT block `Fin (s - 1 - k.val)`!
            have hsumR : ∑ i : Fin (s - 1 - k.val), w ⟨k.val + 1 + i.val, by omega⟩ = 1 := by
              have h0 : ∑ i : Fin k.val, w ⟨i.val, by omega⟩ = 0 := Finset.sum_eq_zero fun i _ => hL0 i
              linarith [hsp.1, hsum1]
            have hFR : F_path (s - 1 - k.val) α (fun i => w ⟨k.val + 1 + i.val, by omega⟩) = V_path_trig r θ := by
              have hQL0 : pathQuadQ k.val α (fun i => w ⟨i.val, by omega⟩) = 0 := by unfold pathQuadQ; simp [hL0]
              rw [F_path_eq_one_sub_pathQuadQ] at heq ⊢; linarith [hsp.2, hQL0]
            have hr_leR : r ≤ s - 1 - k.val := by
              by_contra hltR; push Not at hltR
              by_cases h0 : s - 1 - k.val = 0
              · have : (1 : ℝ) = 0 := by rw [← hsumR]; exact Finset.sum_eq_zero fun i _ => by have := i.isLt; omega
                norm_num at this
              · have hst := (hbound_all (s - 1 - k.val) (by omega) _ (fun i => hnn _) hsumR).2 (Or.inl ⟨hltR, hlt⟩)
                linarith
            obtain ⟨st, hst, hwr⟩ := (ih (s - 1 - k.val) (by omega) hr_leR _ (fun i => hnn _) hsumR).mp hFR
            refine ⟨k.val + 1 + st, by omega, ?_⟩
            ext j
            by_cases hlt_k : j.val < k.val
            · have hnot : ¬ (k.val + 1 + st ≤ j.val ∧ j.val < k.val + 1 + st + r) := by omega
              unfold embedPath; simp only [hnot, ↓reduceDIte]
              exact hL0 ⟨j.val, hlt_k⟩
            · by_cases heq_k : j.val = k.val
              · have hnot : ¬ (k.val + 1 + st ≤ j.val ∧ j.val < k.val + 1 + st + r) := by omega
                unfold embedPath; simp only [hnot, ↓reduceDIte]
                rw [show j = k from Fin.ext heq_k, hwk]
              · have hgt_k : k.val < j.val := by omega
                have hidx := congrFun hwr ⟨j.val - (k.val + 1), by have := j.isLt; omega⟩
                have hj_eq : (⟨k.val + 1 + (j.val - (k.val + 1)), by have := j.isLt; omega⟩ : Fin s) = j :=
                  Fin.ext (by dsimp; omega)
                rw [hj_eq] at hidx; rw [hidx]
                unfold embedPath
                by_cases h1 : st ≤ j.val - (k.val + 1) ∧ j.val - (k.val + 1) < st + r
                · have h2 : k.val + 1 + st ≤ j.val ∧ j.val < k.val + 1 + st + r := by omega
                  simp only [h1, h2, and_self, ↓reduceDIte]
                  congr 1; exact Fin.ext (by dsimp; omega)
                · have h2 : ¬ (k.val + 1 + st ≤ j.val ∧ j.val < k.val + 1 + st + r) := by omega
                  simp only [h1, h2, ↓reduceDIte]
          · -- Supported strictly on the LEFT block `Fin k.val`!
            have hsumL : ∑ i : Fin k.val, w ⟨i.val, by omega⟩ = 1 := by
              have h0 : ∑ i : Fin (s - 1 - k.val), w ⟨k.val + 1 + i.val, by omega⟩ = 0 := Finset.sum_eq_zero fun i _ => hR0 i
              linarith [hsp.1, hsum1]
            have hFL : F_path k.val α (fun i => w ⟨i.val, by omega⟩) = V_path_trig r θ := by
              have hQR0 : pathQuadQ (s - 1 - k.val) α (fun i => w ⟨k.val + 1 + i.val, by omega⟩) = 0 := by
                unfold pathQuadQ; simp [hR0]
              rw [F_path_eq_one_sub_pathQuadQ] at heq ⊢; linarith [hsp.2, hQR0]
            have hr_leL : r ≤ k.val := by
              by_contra hltL; push Not at hltL
              by_cases h0 : k.val = 0
              · have : (1 : ℝ) = 0 := by rw [← hsumL]; exact Finset.sum_eq_zero fun i _ => by have := i.isLt; omega
                norm_num at this
              · have hst := (hbound_all k.val (by omega) _ (fun i => hnn _) hsumL).2 (Or.inl ⟨hltL, hlt⟩)
                linarith
            obtain ⟨st, hst, hwl⟩ := (ih k.val k.isLt hr_leL _ (fun i => hnn _) hsumL).mp hFL
            refine ⟨st, by omega, ?_⟩
            ext j
            by_cases hlt_k : j.val < k.val
            · have hidx := congrFun hwl ⟨j.val, hlt_k⟩
              rw [hidx]; unfold embedPath
              by_cases h1 : st ≤ j.val ∧ j.val < st + r
              · simp only [h1, and_self, ↓reduceDIte]
              · simp only [h1, ↓reduceDIte]
            · by_cases heq_k : j.val = k.val
              · have hnot : ¬ (st ≤ j.val ∧ j.val < st + r) := by omega
                unfold embedPath; simp only [hnot, ↓reduceDIte]
                rw [show j = k from Fin.ext heq_k, hwk]
              · have hnot : ¬ (st ≤ j.val ∧ j.val < st + r) := by omega
                unfold embedPath; simp only [hnot, ↓reduceDIte]
                have := hR0 ⟨j.val - (k.val + 1), by have := j.isLt; omega⟩
                have hj_eq : (⟨k.val + 1 + (j.val - (k.val + 1)), by have := j.isLt; omega⟩ : Fin s) = j :=
                  Fin.ext (by dsimp; omega)
                rwa [hj_eq] at this
      · rintro ⟨st, hst, rfl⟩
        rw [(embedPath_props st hst α _).2.1, hMr.2.1.2.2]

/-- Helper: Exact critical-boundary maximizer characterization (`θ = 2π / (r + 1)`). -/
private lemma path_max_eq_crit (r : ℕ) (hr : 3 ≤ r) (θ : ℝ)
    (hlo : 2 * Real.pi / ((r + 2 : ℕ) : ℝ) < θ)
    (hhi : θ ≤ 2 * Real.pi / ((r + 1 : ℕ) : ℝ))
    (hθ_lt : θ < Real.pi / 2)
    (heq_crit : θ = 2 * Real.pi / ((r + 1 : ℕ) : ℝ)) :
    let α : ℝ := 1 / (2 * Real.cos θ)
    ∀ s : ℕ, r ≤ s → ∀ w : Fin s → ℝ, (∀ j, 0 ≤ w j) → ∑ j, w j = 1 →
      (F_path s α w = V_path_trig r θ ↔
        ∃ start : ℕ, ∃ h : start + r ≤ s, ∃ t : ℝ,
          w = embedPath start h (fun j => w_path_trig r θ j +
            t * Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)))) := by
  intro α
  have hlo_r : Real.pi / ((r + 1 : ℕ) : ℝ) < θ := by
    have h1 : Real.pi / ((r + 1 : ℕ) : ℝ) < 2 * Real.pi / ((r + 2 : ℕ) : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      push_cast; nlinarith [Real.pi_pos]
    linarith
  have hMr := path_max_le_and_char r hr θ hlo_r hhi hθ_lt
  dsimp only at hMr
  have hbound_all := path_global_le_window r hr θ hlo hhi hθ_lt
  dsimp only at hbound_all
  have hsplit_one_side := path_max_split_one_side r hr θ hlo hhi hθ_lt
  dsimp only at hsplit_one_side
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
      intro hrs w hnn hsum1
      constructor
      · intro heq
        by_cases hsr : s = r
        · subst hsr
          obtain ⟨t, ht⟩ := (hMr.2.2.2.2 heq_crit w hsum1).mp heq
          refine ⟨0, by omega, t, ?_⟩
          ext j; unfold embedPath; simp only [Nat.zero_le, zero_add, j.isLt, and_self, ↓reduceDIte, Nat.sub_zero]
          exact ht j
        · obtain ⟨k, hwk, hside⟩ := hsplit_one_side s (by omega) w hnn hsum1 heq
          have hsp := F_path_split_at_zero s α w k hwk; dsimp only at hsp
          rcases hside with hL0 | hR0
          · have hsumR : ∑ i : Fin (s - 1 - k.val), w ⟨k.val + 1 + i.val, by omega⟩ = 1 := by
              have h0 : ∑ i : Fin k.val, w ⟨i.val, by omega⟩ = 0 := Finset.sum_eq_zero fun i _ => hL0 i
              linarith [hsp.1, hsum1]
            have hFR : F_path (s - 1 - k.val) α (fun i => w ⟨k.val + 1 + i.val, by omega⟩) = V_path_trig r θ := by
              have hQL0 : pathQuadQ k.val α (fun i => w ⟨i.val, by omega⟩) = 0 := by unfold pathQuadQ; simp [hL0]
              rw [F_path_eq_one_sub_pathQuadQ] at heq ⊢; linarith [hsp.2, hQL0]
            by_cases hr_leR : r ≤ s - 1 - k.val
            · obtain ⟨st, hst, t, hwr⟩ := (ih (s - 1 - k.val) (by omega) hr_leR _ (fun i => hnn _) hsumR).mp hFR
              refine ⟨k.val + 1 + st, by omega, t, ?_⟩
              ext j
              by_cases hlt_k : j.val < k.val
              · have hnot : ¬ (k.val + 1 + st ≤ j.val ∧ j.val < k.val + 1 + st + r) := by omega
                unfold embedPath; simp only [hnot, ↓reduceDIte]; exact hL0 ⟨j.val, hlt_k⟩
              · by_cases heq_k : j.val = k.val
                · have hnot : ¬ (k.val + 1 + st ≤ j.val ∧ j.val < k.val + 1 + st + r) := by omega
                  unfold embedPath; simp only [hnot, ↓reduceDIte]; rw [show j = k from Fin.ext heq_k, hwk]
                · have hidx := congrFun hwr ⟨j.val - (k.val + 1), by have := j.isLt; omega⟩
                  have hj_eq : (⟨k.val + 1 + (j.val - (k.val + 1)), by have := j.isLt; omega⟩ : Fin s) = j :=
                    Fin.ext (by dsimp; omega)
                  rw [hj_eq] at hidx; rw [hidx]; unfold embedPath
                  by_cases h1 : st ≤ j.val - (k.val + 1) ∧ j.val - (k.val + 1) < st + r
                  · have h2 : k.val + 1 + st ≤ j.val ∧ j.val < k.val + 1 + st + r := by omega
                    simp only [h1, h2, and_self, ↓reduceDIte]
                    have hnat_eq : j.val - (k.val + 1) - st = j.val - (k.val + 1 + st) := by omega
                    have hidx_eq : (⟨j.val - (k.val + 1) - st, by omega⟩ : Fin r) =
                        ⟨j.val - (k.val + 1 + st), by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [hidx_eq, hnat_eq]
                  · have h2 : ¬ (k.val + 1 + st ≤ j.val ∧ j.val < k.val + 1 + st + r) := by omega
                    simp only [h1, h2, ↓reduceDIte]
            · -- Endpoint case: `s - 1 - k.val = r - 1`! Pad the zero `w k = 0` on the left to form a length-`r` block at `start = k.val`!
              have hlenR : s - 1 - k.val = r - 1 := by
                by_contra hne
                have h2 : s - 1 - k.val + 2 ≤ r := by omega
                by_cases h0 : s - 1 - k.val = 0
                · have : (1 : ℝ) = 0 := by rw [← hsumR]; exact Finset.sum_eq_zero fun i _ => by have := i.isLt; omega
                  norm_num at this
                · have hst := (hbound_all (s - 1 - k.val) (by omega) _ (fun i => hnn _) hsumR).2 (Or.inr h2)
                  linarith
              let u_pad : Fin r → ℝ := fun i => w ⟨k.val + i.val, by omega⟩
              have hu_eq : w = embedPath k.val (by omega) u_pad := by
                ext j; unfold embedPath
                by_cases h1 : k.val ≤ j.val ∧ j.val < k.val + r
                · simp only [h1, and_self, ↓reduceDIte]; dsimp [u_pad]; congr 1; exact Fin.ext (by dsimp; omega)
                · simp only [h1, ↓reduceDIte]; exact hL0 ⟨j.val, by omega⟩
              have hemb_p := embedPath_props (r := r) (s := s) k.val (by omega) α u_pad
              have hu_sum1 : ∑ i : Fin r, u_pad i = 1 := by rw [← hemb_p.1, ← hu_eq, hsum1]
              have hu_val : F_path r α u_pad = V_path_trig r θ := by rw [← hemb_p.2.1, ← hu_eq, heq]
              obtain ⟨t, ht⟩ := (hMr.2.2.2.2 heq_crit u_pad hu_sum1).mp hu_val
              refine ⟨k.val, by omega, t, ?_⟩
              rw [hu_eq]; congr 1; ext i; exact ht i
          · have hsumL : ∑ i : Fin k.val, w ⟨i.val, by omega⟩ = 1 := by
              have h0 : ∑ i : Fin (s - 1 - k.val), w ⟨k.val + 1 + i.val, by omega⟩ = 0 := Finset.sum_eq_zero fun i _ => hR0 i
              linarith [hsp.1, hsum1]
            have hFL : F_path k.val α (fun i => w ⟨i.val, by omega⟩) = V_path_trig r θ := by
              have hQR0 : pathQuadQ (s - 1 - k.val) α (fun i => w ⟨k.val + 1 + i.val, by omega⟩) = 0 := by
                unfold pathQuadQ; simp [hR0]
              rw [F_path_eq_one_sub_pathQuadQ] at heq ⊢; linarith [hsp.2, hQR0]
            by_cases hr_leL : r ≤ k.val
            · obtain ⟨st, hst, t, hwl⟩ := (ih k.val k.isLt hr_leL _ (fun i => hnn _) hsumL).mp hFL
              refine ⟨st, by omega, t, ?_⟩
              ext j
              by_cases hlt_k : j.val < k.val
              · have hidx := congrFun hwl ⟨j.val, hlt_k⟩
                rw [hidx]; unfold embedPath
                by_cases h1 : st ≤ j.val ∧ j.val < st + r
                · simp only [h1, and_self, ↓reduceDIte]
                · simp only [h1, ↓reduceDIte]
              · by_cases heq_k : j.val = k.val
                · have hnot : ¬ (st ≤ j.val ∧ j.val < st + r) := by omega
                  unfold embedPath; simp only [hnot, ↓reduceDIte]; rw [show j = k from Fin.ext heq_k, hwk]
                · have hnot : ¬ (st ≤ j.val ∧ j.val < st + r) := by omega
                  unfold embedPath; simp only [hnot, ↓reduceDIte]
                  have := hR0 ⟨j.val - (k.val + 1), by have := j.isLt; omega⟩
                  have hj_eq : (⟨k.val + 1 + (j.val - (k.val + 1)), by have := j.isLt; omega⟩ : Fin s) = j :=
                    Fin.ext (by dsimp; omega)
                  rwa [hj_eq] at this
            · -- Endpoint case: `k.val = r - 1`! Pad the zero `w k = 0` on the right to form a length-`r` block at `start = 0`!
              have hlenL : k.val = r - 1 := by
                by_contra hne
                have h2 : k.val + 2 ≤ r := by omega
                by_cases h0 : k.val = 0
                · have : (1 : ℝ) = 0 := by rw [← hsumL]; exact Finset.sum_eq_zero fun i _ => by have := i.isLt; omega
                  norm_num at this
                · have hst := (hbound_all k.val (by omega) _ (fun i => hnn _) hsumL).2 (Or.inr h2)
                  linarith
              let u_pad : Fin r → ℝ := fun i => w ⟨i.val, by omega⟩
              have hu_eq : w = embedPath 0 (by omega) u_pad := by
                ext j; unfold embedPath
                by_cases h1 : 0 ≤ j.val ∧ j.val < 0 + r
                · simp only [h1, and_self, ↓reduceDIte]; dsimp [u_pad]
                · simp only [h1, ↓reduceDIte]
                  have := hR0 ⟨j.val - (k.val + 1), by have := j.isLt; omega⟩
                  have hj_eq : (⟨k.val + 1 + (j.val - (k.val + 1)), by have := j.isLt; omega⟩ : Fin s) = j :=
                    Fin.ext (by dsimp; omega)
                  rwa [hj_eq] at this
              have hemb_p := embedPath_props (r := r) (s := s) 0 (by omega) α u_pad
              have hu_sum1 : ∑ i : Fin r, u_pad i = 1 := by rw [← hemb_p.1, ← hu_eq, hsum1]
              have hu_val : F_path r α u_pad = V_path_trig r θ := by rw [← hemb_p.2.1, ← hu_eq, heq]
              obtain ⟨t, ht⟩ := (hMr.2.2.2.2 heq_crit u_pad hu_sum1).mp hu_val
              refine ⟨0, by omega, t, ?_⟩
              rw [hu_eq]; congr 1; ext i; exact ht i
      · rintro ⟨st, hst, t, rfl⟩
        have hemb := embedPath_props st hst α (fun j : Fin r => w_path_trig r θ j +
          t * Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)))
        rw [hemb.2.1]
        have hsum_u : ∑ j : Fin r, (w_path_trig r θ j +
            t * Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ))) = 1 := by
          rw [← hemb.1]; exact hsum1
        exact (hMr.2.2.2.2 heq_crit _ hsum_u).mpr ⟨t, fun _ => rfl⟩

/-- **Theorem T02-B17 (Universal Path Cascade Upper Bound & Exact Maximizer Characterization on ALL `Δ_s`)**:
    Fix any `r ≥ 3` and `θ ∈ (2π / (r + 2), 2π / (r + 1)]` with `θ < π / 2`, setting `α = 1 / (2 cos θ)`.
    Then for EVERY `s ≥ 1` and EVERY `w ∈ Δ_s`:
    (1) `F_path s α w ≤ V_path_trig r θ`;
    (2) If `s < r` and `θ < 2π / (r + 1)` (or if `s + 2 ≤ r`), STRICTLY `F_path s α w < V_path_trig r θ`;
    (3) If `s ≥ r` and `θ < 2π / (r + 1)`: `F_path s α w = V_path_trig r θ` iff
        `∃ start, ∃ h : start + r ≤ s, w = embedPath start h (w_path_trig r θ)`;
    (4) If `s ≥ r` and `θ = 2π / (r + 1)`: `F_path s α w = V_path_trig r θ` iff
        `∃ start, ∃ h : start + r ≤ s, ∃ t : ℝ, w = embedPath start h (fun j => w_path_trig r θ j + t * sin(2π(j+1)/(r+1)))`! -/
theorem path_global_max_window (r : ℕ) (hr : 3 ≤ r) (θ : ℝ)
    (hlo : 2 * Real.pi / ((r + 2 : ℕ) : ℝ) < θ)
    (hhi : θ ≤ 2 * Real.pi / ((r + 1 : ℕ) : ℝ))
    (hθ_lt : θ < Real.pi / 2) :
    let α : ℝ := 1 / (2 * Real.cos θ)
    (∀ s : ℕ, 1 ≤ s → ∀ w : Fin s → ℝ, (∀ j, 0 ≤ w j) → ∑ j, w j = 1 →
      F_path s α w ≤ V_path_trig r θ ∧
      ((s < r ∧ θ < 2 * Real.pi / ((r + 1 : ℕ) : ℝ)) ∨ s + 2 ≤ r → F_path s α w < V_path_trig r θ)) ∧
    (θ < 2 * Real.pi / ((r + 1 : ℕ) : ℝ) → ∀ s : ℕ, r ≤ s → ∀ w : Fin s → ℝ,
      (∀ j, 0 ≤ w j) → ∑ j, w j = 1 →
      (F_path s α w = V_path_trig r θ ↔
        ∃ start : ℕ, ∃ h : start + r ≤ s, w = embedPath start h (w_path_trig r θ))) ∧
    (θ = 2 * Real.pi / ((r + 1 : ℕ) : ℝ) → ∀ s : ℕ, r ≤ s → ∀ w : Fin s → ℝ,
      (∀ j, 0 ≤ w j) → ∑ j, w j = 1 →
      (F_path s α w = V_path_trig r θ ↔
        ∃ start : ℕ, ∃ h : start + r ≤ s, ∃ t : ℝ,
          w = embedPath start h (fun j => w_path_trig r θ j +
            t * Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ))))) :=
  ⟨path_global_le_window r hr θ hlo hhi hθ_lt,
   fun hlt => path_max_eq_strict r hr θ hlo hhi hθ_lt hlt,
   fun heq => path_max_eq_crit r hr θ hlo hhi hθ_lt heq⟩

/-- Helper: cyclic shift invariance of `F_cycle`, simplex sum, composition, and zero-last reduction to `P_{m-1}`. -/
lemma cycleShift_props (m : ℕ) (hm : 3 ≤ m) (shift : ℕ) (α : ℝ) (w : Fin m → ℝ) :
    (∑ j : Fin m, cycleShift m shift w j = ∑ j : Fin m, w j) ∧
    (F_cycle m α (cycleShift m shift w) = F_cycle m α w) ∧
    ((∀ j, 0 ≤ w j) → ∀ j, 0 ≤ cycleShift m shift w j) ∧
    (∀ shift2 : ℕ, cycleShift m shift2 (cycleShift m shift w) = cycleShift m (shift + shift2) w) := by
  have hm0 : 0 < m := by omega
  have hmod_inv : ∀ x : ℕ, x < m → ((x + shift) % m + (m - shift % m)) % m = x := by
    intro x hx
    have hdm := Nat.div_add_mod shift m
    have hlt := Nat.mod_lt shift hm0
    have hmul : m * (shift / m + 1) = m * (shift / m) + m := by rw [Nat.mul_add, mul_one]
    rw [Nat.mod_add_mod,
        show x + shift + (m - shift % m) = x + m * (shift / m + 1) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hmod_inv2 : ∀ x : ℕ, x < m → ((x + (m - shift % m)) % m + shift) % m = x := by
    intro x hx
    have hdm := Nat.div_add_mod shift m
    have hlt := Nat.mod_lt shift hm0
    have hmul : m * (shift / m + 1) = m * (shift / m) + m := by rw [Nat.mul_add, mul_one]
    rw [Nat.mod_add_mod,
        show x + (m - shift % m) + shift = x + m * (shift / m + 1) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hbij : ∀ f : Fin m → ℝ, ∑ j : Fin m, f ⟨(j.val + shift) % m, Nat.mod_lt _ hm0⟩ = ∑ j : Fin m, f j := by
    intro f
    refine Finset.sum_bij (fun j _ => ⟨(j.val + shift) % m, Nat.mod_lt _ hm0⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ heq => Fin.ext (by
        have hv : (a.val + shift) % m = (b.val + shift) % m := congrArg Fin.val heq
        have h1 := hmod_inv a.val a.isLt
        have h2 := hmod_inv b.val b.isLt
        rw [hv] at h1; omega))
      (fun j _ => ⟨⟨(j.val + (m - shift % m)) % m, Nat.mod_lt _ hm0⟩, Finset.mem_univ _,
        Fin.ext (hmod_inv2 j.val j.isLt)⟩)
      (fun _ _ => rfl)
  refine ⟨hbij w, ?_, fun hnn j => hnn _, ?_⟩
  · unfold F_cycle cycleShift
    have hsq := hbij (fun j => (w j) ^ 2)
    have hedge_rew : ∑ j : Fin m, w ⟨(j.val + shift) % m, Nat.mod_lt _ hm0⟩ *
        w ⟨((j.val + 1) % m + shift) % m, Nat.mod_lt _ hm0⟩ =
        ∑ j : Fin m, (fun i : Fin m => w i * w ⟨(i.val + 1) % m, Nat.mod_lt _ hm0⟩)
          ⟨(j.val + shift) % m, Nat.mod_lt _ hm0⟩ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; congr 1; exact Fin.ext (by
        dsimp
        rw [Nat.mod_add_mod, Nat.mod_add_mod, show j.val + 1 + shift = j.val + shift + 1 by omega])
    rw [hsq, hedge_rew, hbij (fun i : Fin m => w i * w ⟨(i.val + 1) % m, Nat.mod_lt _ hm0⟩)]
  · intro shift2; ext j; unfold cycleShift; congr 1; exact Fin.ext (by
      dsimp; rw [Nat.mod_add_mod, show j.val + shift2 + shift = j.val + (shift + shift2) by omega])

/-- Helper: when `w ⟨m - 1, _⟩ = 0`, `F_cycle m α w = F_path (m - 1) α (fun j => w ⟨j.val, _⟩)`. -/
lemma F_cycle_eq_F_path_of_last_zero (m : ℕ) (hm : 3 ≤ m) (α : ℝ) (w : Fin m → ℝ)
    (hlast : w ⟨m - 1, by omega⟩ = 0) :
    (∑ j : Fin m, w j = ∑ j : Fin (m - 1), w ⟨j.val, by omega⟩) ∧
    (F_cycle m α w = F_path (m - 1) α (fun j : Fin (m - 1) => w ⟨j.val, by omega⟩)) := by
  have hsum_gen : ∀ g : ℝ → ℝ, g 0 = 0 →
      ∑ j : Fin m, g (w j) = ∑ j : Fin (m - 1), g (w ⟨j.val, by omega⟩) := by
    intro g hg0
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m => j.val < m - 1)]
    have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ j.val < m - 1), g (w j) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hnot := (Finset.mem_filter.mp hj).2
        have hjeq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
        rw [hjeq, hlast, hg0]
    rw [hz, add_zero]
    refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ heq => Fin.ext (by have hv := congrArg Fin.val heq; exact hv))
      (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  have hedge : ∑ j : Fin m, w j * w ⟨(j.val + 1) % m, Nat.mod_lt _ (Fin.pos j)⟩ =
      ∑ j : Fin (m - 1), if hlt : j.val + 1 < m - 1 then
        w ⟨j.val, by omega⟩ * w ⟨j.val + 1, by omega⟩ else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m => j.val + 1 < m - 1),
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (m - 1) => j.val + 1 < m - 1)]
    have hzL : ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ j.val + 1 < m - 1),
        w j * w ⟨(j.val + 1) % m, Nat.mod_lt _ (Fin.pos j)⟩ = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hnot := (Finset.mem_filter.mp hj).2
        have hcase : j.val = m - 1 ∨ j.val + 1 = m - 1 := by have := j.isLt; omega
        rcases hcase with h1 | h2
        · rw [show j = ⟨m - 1, by omega⟩ from Fin.ext h1, hlast, zero_mul]
        · have hmod : (j.val + 1) % m = m - 1 := by rw [h2, Nat.mod_eq_of_lt (by omega)]
          rw [show (⟨(j.val + 1) % m, Nat.mod_lt _ (Fin.pos j)⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext hmod,
              hlast, mul_zero]
    have hzR : ∑ j ∈ Finset.univ.filter (fun j : Fin (m - 1) => ¬ j.val + 1 < m - 1),
        (if hlt : j.val + 1 < m - 1 then w ⟨j.val, by omega⟩ * w ⟨j.val + 1, by omega⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
    rw [hzL, hzR, add_zero, add_zero]
    refine Finset.sum_bij (fun j hj => ⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun a _ b _ heq => Fin.ext (by have hv := congrArg Fin.val heq; exact hv))
      (fun i hi => ⟨⟨i.val, by have := i.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩,
        Fin.ext rfl⟩)
      (fun j hj => by
        have hj' := (Finset.mem_filter.mp hj).2
        simp only [hj', ↓reduceDIte]
        congr 1; congr 1; exact Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega)))
  refine ⟨hsum_gen id rfl, ?_⟩
  unfold F_cycle F_path
  rw [hsum_gen (fun x => x ^ 2) (by norm_num), hedge]

/-- Helper: compactness of the cycle simplex `Δ_m` and existence of a global maximizer of `F_cycle m α`. -/
private lemma exists_max_on_cycle_simplex (m : ℕ) (hm : 3 ≤ m) (α : ℝ) :
    ∃ wmax : Fin m → ℝ, (∀ j, 0 ≤ wmax j) ∧ (∑ j, wmax j = 1) ∧
      ∀ w : Fin m → ℝ, (∀ j, 0 ≤ w j) → (∑ j, w j = 1) → F_cycle m α w ≤ F_cycle m α wmax := by
  let Δ : Set (Fin m → ℝ) := {w | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1}
  have hbox : IsCompact (Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : Δ ⊆ Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) 1) := by
    intro w ⟨hnn, hsum⟩ j _
    exact ⟨hnn j, by linarith [Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ j)]⟩
  have hclosed : IsClosed Δ := by
    have h1 : IsClosed {w : Fin m → ℝ | ∀ j, 0 ≤ w j} := by
      have : {w : Fin m → ℝ | ∀ j, 0 ≤ w j} = ⋂ j : Fin m, {w : Fin m → ℝ | 0 ≤ w j} := by ext w; simp
      rw [this]; exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    have h2 : IsClosed {w : Fin m → ℝ | ∑ j : Fin m, w j = 1} :=
      isClosed_eq (continuous_sum_fin Finset.univ (fun j (w : Fin m → ℝ) => w j) fun j _ => continuous_apply j) continuous_const
    exact h1.inter h2
  have hcomp : IsCompact Δ := hbox.of_isClosed_subset hclosed hsub
  have hne : Δ.Nonempty := by
    refine ⟨fun j => if j.val = 0 then 1 else 0, fun j => by dsimp only; split_ifs <;> norm_num, ?_⟩
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin m)]
    · simp
    · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcont : Continuous (F_cycle m α) := by
    unfold F_cycle
    exact (continuous_const.sub
      (continuous_sum_fin Finset.univ (fun j (w : Fin m → ℝ) => (w j) ^ 2) fun j _ => (continuous_apply j).pow 2)).add
      (continuous_const.mul (continuous_sum_fin Finset.univ
        (fun j (w : Fin m → ℝ) => w j * w ⟨(j.val + 1) % m, Nat.mod_lt _ (Fin.pos j)⟩)
        fun j _ => (continuous_apply j).mul (continuous_apply (⟨(j.val + 1) % m, Nat.mod_lt _ (Fin.pos j)⟩ : Fin m))))
  obtain ⟨wmax, hwmax_mem, hwmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  exact ⟨wmax, hwmax_mem.1, hwmax_mem.2, fun w hnn hsum => hwmax ⟨hnn, hsum⟩⟩

/-- Helper: `arccos` bijection `α > 1/2 ↔ θ = arccos(1/(2α)) ∈ (0, π/2)`, respecting all `α_path r` thresholds! -/
private lemma theta_of_alpha_props (α : ℝ) (hα : 1 / 2 < α) :
    let θ : ℝ := Real.arccos (1 / (2 * α))
    0 < θ ∧ θ < Real.pi / 2 ∧ α = 1 / (2 * Real.cos θ) ∧
    (∀ r : ℕ, 4 ≤ r →
      (α < α_path r ↔ θ < 2 * Real.pi / ((r + 1 : ℕ) : ℝ)) ∧
      (α_path r < α ↔ 2 * Real.pi / ((r + 1 : ℕ) : ℝ) < θ)) := by
  intro θ
  have h2α_gt1 : 1 < 2 * α := by linarith
  have hinv_pos : 0 < 1 / (2 * α) := by positivity
  have hinv_lt1 : 1 / (2 * α) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hcos_eq : Real.cos θ = 1 / (2 * α) := Real.cos_arccos (by linarith) hinv_lt1.le
  have hθ_nn : 0 ≤ θ := Real.arccos_nonneg _
  have hθ0 : 0 < θ := by
    by_contra hle; push Not at hle
    have hθz : θ = 0 := le_antisymm hle hθ_nn
    rw [hθz, Real.cos_zero] at hcos_eq; linarith
  have hθ_lt : θ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hinv_pos
  have hα_eq : α = 1 / (2 * Real.cos θ) := by rw [hcos_eq]; field_simp [(by positivity : α ≠ 0)]
  refine ⟨hθ0, hθ_lt, hα_eq, fun r hr => ?_⟩
  have hpi := Real.pi_pos
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h5 : (5 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ r + 1)
  have harg_lt : 2 * Real.pi / ((r + 1 : ℕ) : ℝ) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hr1_pos two_pos]; nlinarith
  have hcos_r_pos : 0 < Real.cos (2 * Real.pi / ((r + 1 : ℕ) : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [show (0 : ℝ) < 2 * Real.pi / ((r + 1 : ℕ) : ℝ) by positivity], harg_lt⟩
  have hcos_θ_pos : 0 < Real.cos θ := by rw [hcos_eq]; exact hinv_pos
  constructor
  · constructor
    · intro hlt
      rw [hα_eq] at hlt; unfold α_path at hlt
      have hcos_gt : Real.cos (2 * Real.pi / ((r + 1 : ℕ) : ℝ)) < Real.cos θ := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt; linarith
      by_contra hge; push Not at hge
      have := Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith⟩ ⟨hθ0.le, by linarith⟩ hge
      linarith
    · intro hlt
      rw [hα_eq]; unfold α_path
      have hcos_gt := Real.strictAntiOn_cos ⟨hθ0.le, by linarith⟩ ⟨by positivity, by linarith⟩ hlt
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  · constructor
    · intro hlt
      rw [hα_eq] at hlt; unfold α_path at hlt
      have hcos_lt : Real.cos θ < Real.cos (2 * Real.pi / ((r + 1 : ℕ) : ℝ)) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt; linarith
      by_contra hle; push Not at hle
      have := Real.strictAntiOn_cos.antitoneOn ⟨hθ0.le, by linarith⟩ ⟨by positivity, by linarith⟩ hle
      linarith
    · intro hlt
      rw [hα_eq]; unfold α_path
      have hcos_lt := Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨hθ0.le, by linarith⟩ hlt
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith

/-- Helper: if `w' : Fin m → ℝ` has `w' ⟨m-1, _⟩ = 0` and its `Fin (m-1)` restriction equals `embedPath start h u`,
    then shifting `w'` by `start` equals `embedPath 0 (by omega) u` on `Fin m`! -/
private lemma cycleShift_of_embedPath_last_zero {r m : ℕ} (hm : 3 ≤ m) (start : ℕ)
    (h : start + r ≤ m - 1) (u : Fin r → ℝ) (w' : Fin m → ℝ)
    (hlast : w' ⟨m - 1, by omega⟩ = 0)
    (hres : (fun j : Fin (m - 1) => w' ⟨j.val, by omega⟩) = embedPath start h u) :
    cycleShift m start w' = embedPath 0 (by omega) u := by
  ext j; unfold cycleShift embedPath
  by_cases hjr : j.val < r
  · have h1 : 0 ≤ j.val ∧ j.val < 0 + r := by omega
    simp only [h1, and_self, ↓reduceDIte]
    have hlt_m1 : j.val + start < m - 1 := by omega
    have hmod : (j.val + start) % m = j.val + start := Nat.mod_eq_of_lt (by omega)
    have hidx := congrFun hres ⟨j.val + start, hlt_m1⟩
    dsimp only at hidx
    have heq : (⟨(j.val + start) % m, Nat.mod_lt _ (Fin.pos j)⟩ : Fin m) = ⟨j.val + start, by omega⟩ :=
      Fin.ext hmod
    rw [heq, hidx]; unfold embedPath
    have h2 : start ≤ j.val + start ∧ j.val + start < start + r := by omega
    simp only [h2, and_self, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  · have hnot : ¬ (0 ≤ j.val ∧ j.val < 0 + r) := by omega
    simp only [hnot, ↓reduceDIte]
    set k : ℕ := (j.val + start) % m
    have hk_lt : k < m := Nat.mod_lt _ (Fin.pos j)
    by_cases hklast : k = m - 1
    · rw [show (⟨(j.val + start) % m, Nat.mod_lt _ (Fin.pos j)⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext hklast, hlast]
    · have hk_m1 : k < m - 1 := by omega
      have hidx := congrFun hres ⟨k, hk_m1⟩; dsimp only at hidx
      have heq : (⟨(j.val + start) % m, Nat.mod_lt _ (Fin.pos j)⟩ : Fin m) = ⟨k, by omega⟩ := Fin.ext rfl
      rw [heq, hidx]; unfold embedPath
      have hnot2 : ¬ (start ≤ k ∧ k < start + r) := by
        have hj_lt := j.isLt
        by_cases hwrap : j.val + start < m
        · have hk_eq : k = j.val + start := Nat.mod_eq_of_lt hwrap
          omega
        · have hk_eq : k = j.val + start - m := by
            have h1 : j.val + start = (j.val + start - m) + m := by omega
            have h2 : j.val + start - m < m := by have := h; omega
            dsimp [k]; conv_lhs => rw [h1]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt h2]
          omega
      simp only [hnot2, ↓reduceDIte]

/-- **Theorem T02-B18 (MASTER FINITE-GRAPH THEOREM: Complete Global Chebyshev Path Cascade on `C_m`)**:
    For EVERY `m ≥ 5` and EVERY `α > 0`, the exact global maximum of `F_cycle m α` on the probability
    simplex `Δ_m` is determined across all 5 regimes, and the complete set of global maximizers is
    classified for all `α ∈ (0, ∞) \ {α_ssb m}` (at the triple point `α = α_ssb m`, Part (2) proves
    the exact upper bound and triple-point value coincidence `V(C_m) = V(P_{m-1}) = V(P_{m-2})`, while
    the full 2D regular `m`-gon coexistence face is classified in Module 3, `cycle_ssb_coexistence_polygon`,
    and integrated for all `α > 0` on `UnitAddCircle` in Module 4, `circle_odd_O2_chebyshev_cascade_master`):
    1. **Symmetric Phase (`0 < α < α_ssb m`)**: unique global maximizer `w = 1/m`, value `1 + (2α - 1)/m`;
    2. **Triple-Point Phase Transition (`α = α_ssb m`)**: exact maximum `1 + (2 α_ssb m - 1)/m = V(C_m) = V(P_{m-1}) = V(P_{m-2})`,
       skipping `P_{m-1}` with ZERO open-interval phase width;
    3. **Strict Chebyshev Path Cascade (`4 ≤ r ≤ m - 2`, `α_path (r + 1) < α < α_path r`)**:
       setting `θ = arccos(1/(2α))`, the exact global maximum is `V_path_trig r θ`, and `w ∈ Δ_m` attains it
       IFF `w` is a cyclic shift of `embedPath 0 _ (w_path_trig r θ)`;
    4. **Critical Chiral-Sliding Transitions (`4 ≤ r ≤ m - 2`, `α = α_path r`)**:
       setting `θ_r = 2π / (r + 1)`, the exact global maximum is `V_path_trig r θ_r`, and `w ∈ Δ_m` attains it
       IFF `w` is a cyclic shift of `embedPath 0 _ (w_path_trig r θ_r + t * sin(2π(·+1)/(r+1)))` for some `t : ℝ`;
    5. **Immortal `P_3` Terminal Phase (`α > φ_gold`)**:
       the exact global maximum is `2 (α + 1)^2 / (4 α + 3)`, and `w ∈ Δ_m` attains it
       IFF `w` is a cyclic shift of `embedPath 0 _ ![(α+1)/(4α+3), (2α+1)/(4α+3), (α+1)/(4α+3)]`! -/
theorem cycle_complete_chebyshev_cascade (m : ℕ) (hm : 5 ≤ m) :
    -- (1) Symmetric uniform phase `0 < α < α_ssb m`
    (∀ α : ℝ, 0 < α → α < α_ssb m → ∀ w : Fin m → ℝ, (∀ j, 0 ≤ w j) → ∑ j, w j = 1 →
      F_cycle m α w ≤ 1 + (2 * α - 1) / (m : ℝ) ∧
      (F_cycle m α w = 1 + (2 * α - 1) / (m : ℝ) ↔ w = fun _ => 1 / (m : ℝ))) ∧
    -- (2) Triple-point symmetry-breaking threshold `α = α_ssb m` (skipping `P_{m-1}`)
    ((∀ w : Fin m → ℝ, (∀ j, 0 ≤ w j) → ∑ j, w j = 1 →
        F_cycle m (α_ssb m) w ≤ 1 + (2 * α_ssb m - 1) / (m : ℝ)) ∧
     F_cycle m (α_ssb m) (fun _ => 1 / (m : ℝ)) = V_path_trig (m - 1) (2 * Real.pi / (m : ℝ)) ∧
     V_path_trig (m - 1) (2 * Real.pi / (m : ℝ)) = V_path_trig (m - 2) (2 * Real.pi / (m : ℝ))) ∧
    -- (3) Strict Chebyshev Path Cascade `4 ≤ r ≤ m - 2`, `α_path (r + 1) < α < α_path r`
    (∀ r : ℕ, (hr4 : 4 ≤ r) → (hrm2 : r ≤ m - 2) → ∀ α : ℝ, α_path (r + 1) < α → α < α_path r →
      let θ : ℝ := Real.arccos (1 / (2 * α))
      ∀ w : Fin m → ℝ, (∀ j, 0 ≤ w j) → ∑ j, w j = 1 →
        F_cycle m α w ≤ V_path_trig r θ ∧
        (F_cycle m α w = V_path_trig r θ ↔
          ∃ shift : ℕ, cycleShift m shift w = embedPath (s := m) 0 (by omega) (w_path_trig r θ))) ∧
    -- (4) Critical Chiral-Sliding Coexistence Transitions `4 ≤ r ≤ m - 2`, `α = α_path r`
    (∀ r : ℕ, (hr4 : 4 ≤ r) → (hrm2 : r ≤ m - 2) →
      let θ : ℝ := 2 * Real.pi / ((r + 1 : ℕ) : ℝ)
      ∀ w : Fin m → ℝ, (∀ j, 0 ≤ w j) → ∑ j, w j = 1 →
        F_cycle m (α_path r) w ≤ V_path_trig r θ ∧
        (F_cycle m (α_path r) w = V_path_trig r θ ↔
          ∃ shift : ℕ, ∃ t : ℝ,
            cycleShift m shift w = embedPath (s := m) 0 (by omega)
              (fun j : Fin r => w_path_trig r θ j +
                t * Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ))))) ∧
    -- (5) Immortal `P_3` Terminal Phase `α > φ_gold`
    (∀ α : ℝ, φ_gold < α → ∀ w : Fin m → ℝ, (∀ j, 0 ≤ w j) → ∑ j, w j = 1 →
      F_cycle m α w ≤ 2 * (α + 1) ^ 2 / (4 * α + 3) ∧
      (F_cycle m α w = 2 * (α + 1) ^ 2 / (4 * α + 3) ↔
        ∃ shift : ℕ, cycleShift m shift w = embedPath (s := m) 0 (by omega) (w_path3_rat α))) := by
  -- Helper: above `α_ssb m`, any global upper bound `B` on `Δ_{m-1}` lifts to `Δ_m`, and every maximizer has a zero!
  have hreduce : ∀ α : ℝ, α_ssb m < α → ∀ B : ℝ,
      (∀ u : Fin (m - 1) → ℝ, (∀ j, 0 ≤ u j) → ∑ j, u j = 1 → F_path (m - 1) α u ≤ B) →
      (∀ w : Fin m → ℝ, (∀ j, 0 ≤ w j) → ∑ j, w j = 1 → F_cycle m α w ≤ B) ∧
      (∀ w : Fin m → ℝ, (∀ j, 0 ≤ w j) → ∑ j, w j = 1 → F_cycle m α w = B →
        ∃ shift : ℕ, cycleShift m shift w ⟨m - 1, by omega⟩ = 0) := by
    intro α hα B hB
    have hupper : ∀ w : Fin m → ℝ, (∀ j, 0 ≤ w j) → ∑ j, w j = 1 → F_cycle m α w ≤ B := by
      obtain ⟨wmax, hwmax_nn, hwmax_sum1, hwmax_opt⟩ := exists_max_on_cycle_simplex m (by omega) α
      suffices hmax_le : F_cycle m α wmax ≤ B from fun w hnn hsum => le_trans (hwmax_opt w hnn hsum) hmax_le
      obtain ⟨i0, hi0⟩ : ∃ i0 : Fin m, wmax i0 = 0 := by
        by_contra hall; push Not at hall
        have hpos : ∀ j : Fin m, 0 < wmax j := fun j => lt_of_le_of_ne (hwmax_nn j) (Ne.symm (hall j))
        obtain ⟨w', hw'_nn, hw'_sum1, hw'_gt⟩ := cycle_unstable_above_ssb m hm α hα wmax hpos hwmax_sum1
        linarith [hwmax_opt w' hw'_nn hw'_sum1]
      let w' := cycleShift m (i0.val + 1) wmax
      have hsh := cycleShift_props m (by omega) (i0.val + 1) α wmax
      have hlast : w' ⟨m - 1, by omega⟩ = 0 := by
        dsimp [w']; unfold cycleShift
        have hmod : (m - 1 + (i0.val + 1)) % m = i0.val := by
          rw [show m - 1 + (i0.val + 1) = i0.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
        rw [show (⟨(m - 1 + (i0.val + 1)) % m, _⟩ : Fin m) = i0 from Fin.ext hmod, hi0]
      have hred := F_cycle_eq_F_path_of_last_zero m (by omega) α w' hlast
      rw [← hsh.2.1, hred.2]
      exact hB _ (fun j => hsh.2.2.1 hwmax_nn _) (by rw [← hred.1, hsh.1, hwmax_sum1])
    refine ⟨hupper, fun w hnn hsum1 heq => ?_⟩
    obtain ⟨i0, hi0⟩ : ∃ i0 : Fin m, w i0 = 0 := by
      by_contra hall; push Not at hall
      have hpos : ∀ j : Fin m, 0 < w j := fun j => lt_of_le_of_ne (hnn j) (Ne.symm (hall j))
      obtain ⟨w', hw'_nn, hw'_sum1, hw'_gt⟩ := cycle_unstable_above_ssb m hm α hα w hpos hsum1
      linarith [hupper w' hw'_nn hw'_sum1]
    refine ⟨i0.val + 1, ?_⟩
    unfold cycleShift
    have hmod : (m - 1 + (i0.val + 1)) % m = i0.val := by
      rw [show m - 1 + (i0.val + 1) = i0.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
    rw [show (⟨(m - 1 + (i0.val + 1)) % m, _⟩ : Fin m) = i0 from Fin.ext hmod, hi0]
  -- Helper: `α_path` anti-monotonicity for `a ≤ b` (`4 ≤ a`).
  have hα_anti : ∀ a b : ℕ, 4 ≤ a → a ≤ b → α_path b ≤ α_path a := by
    intro a b ha hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact le_refl _
    | succ d ih => exact le_trans (α_path_strictAnti (a + d) (by omega)).le (ih (by omega))
  -- Assemble all 5 regimes!
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Uniform phase `0 < α < α_ssb m`
    intro α hα0 hαlt w _ hsum1
    have hU := cycle_uniform_max_le_ssb m hm α hα0.le hαlt.le w hsum1
    rw [F_cycle_uniform m (by omega)] at hU
    exact ⟨hU.1, hU.2.1 hαlt⟩
  · -- (2) Triple-point `α = α_ssb m`
    have hT := cycle_triple_point_skip_Pm1 m hm
    refine ⟨fun w _ hsum1 => ?_, hT.2.2.1, hT.2.2.2⟩
    have hαpos : 0 ≤ α_ssb m := by
      rw [α_ssb_eq_α_path_pred m (by omega)]; linarith [α_path_pos (m - 1) (by omega)]
    have hU := (cycle_uniform_max_le_ssb m hm (α_ssb m) hαpos (le_refl _) w hsum1).1
    rwa [F_cycle_uniform m (by omega)] at hU
  · -- (3) Strict Chebyshev Path Cascade `4 ≤ r ≤ m - 2`, `α_path (r + 1) < α < α_path r`
    intro r hr4 hrm2 α hα_lo hα_hi θ w hnn hsum1
    have hα_half : 1 / 2 < α := lt_trans (α_path_pos (r + 1) (by omega)) hα_lo
    have hα_gt_ssb : α_ssb m < α := by
      rw [α_ssb_eq_α_path_pred m (by omega)]
      exact lt_of_le_of_lt (hα_anti (r + 1) (m - 1) (by omega) (by omega)) hα_lo
    have hth := theta_of_alpha_props α hα_half
    dsimp only at hth
    have hθ_lo : 2 * Real.pi / ((r + 2 : ℕ) : ℝ) < θ :=
      (hth.2.2.2 (r + 1) (by omega)).2.mp hα_lo
    have hθ_hi : θ < 2 * Real.pi / ((r + 1 : ℕ) : ℝ) := (hth.2.2.2 r hr4).1.mp hα_hi
    have hW := path_global_max_window r (by omega) θ hθ_lo hθ_hi.le hth.2.1
    dsimp only at hW; rw [← hth.2.2.1] at hW
    have hred := hreduce α hα_gt_ssb (V_path_trig r θ) (fun u hu_nn hu1 => (hW.1 (m - 1) (by omega) u hu_nn hu1).1)
    refine ⟨hred.1 w hnn hsum1, ⟨fun heq => ?_, ?_⟩⟩
    · obtain ⟨sh, hlast⟩ := hred.2 w hnn hsum1 heq
      have hsh := cycleShift_props m (by omega) sh α w
      have hfp := F_cycle_eq_F_path_of_last_zero m (by omega) α (cycleShift m sh w) hlast
      have hu_eq : F_path (m - 1) α (fun j : Fin (m - 1) => cycleShift m sh w ⟨j.val, by omega⟩) = V_path_trig r θ := by
        rw [← hfp.2, hsh.2.1, heq]
      obtain ⟨st, hst, hres⟩ := (hW.2.1 hθ_hi (m - 1) (by omega) _
        (fun j => hsh.2.2.1 hnn _) (by rw [← hfp.1, hsh.1, hsum1])).mp hu_eq
      refine ⟨sh + st, ?_⟩
      rw [← hsh.2.2.2 st]
      exact cycleShift_of_embedPath_last_zero (by omega) st hst (w_path_trig r θ) (cycleShift m sh w) hlast hres
    · rintro ⟨sh, hshift_eq⟩
      have hsh := cycleShift_props m (by omega) sh α w
      rw [← hsh.2.1, hshift_eq]
      have hlast : embedPath (r := r) (s := m) 0 (by omega) (w_path_trig r θ) ⟨m - 1, by omega⟩ = 0 := by
        unfold embedPath; dsimp only
        have hnot : ¬ (0 ≤ m - 1 ∧ m - 1 < 0 + r) := by omega
        simp only [hnot, ↓reduceDIte]
      have hfp := F_cycle_eq_F_path_of_last_zero m (by omega) α (embedPath 0 (by omega) (w_path_trig r θ)) hlast
      rw [hfp.2]
      have heq_res : (fun j : Fin (m - 1) => embedPath (r := r) (s := m) 0 (by omega) (w_path_trig r θ) ⟨j.val, by omega⟩) =
          embedPath 0 (by omega) (w_path_trig r θ) := by
        ext j; unfold embedPath; simp
      rw [heq_res, (embedPath_props (r := r) (s := m - 1) 0 (by omega) α (w_path_trig r θ)).2.1]
      have hlo_r : Real.pi / ((r + 1 : ℕ) : ℝ) < θ := by
        have h1 : Real.pi / ((r + 1 : ℕ) : ℝ) < 2 * Real.pi / ((r + 2 : ℕ) : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          have : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
          push_cast; nlinarith [Real.pi_pos]
        linarith
      have hM := (path_max_le_and_char r (by omega) θ hlo_r hθ_hi.le hth.2.1).2.1.2.2
      rwa [← hth.2.2.1] at hM
  · -- (4) Critical Chiral-Sliding Coexistence Transitions `4 ≤ r ≤ m - 2`, `α = α_path r`
    intro r hr4 hrm2 θ w hnn hsum1
    have hpi := Real.pi_pos
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr2_pos : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hθ_lo : 2 * Real.pi / ((r + 2 : ℕ) : ℝ) < θ := by
      change 2 * Real.pi / ((r + 2 : ℕ) : ℝ) < 2 * Real.pi / ((r + 1 : ℕ) : ℝ)
      rw [div_lt_div_iff₀ hr2_pos hr1_pos]; push_cast; nlinarith
    have hθ_lt : θ < Real.pi / 2 := by
      change 2 * Real.pi / ((r + 1 : ℕ) : ℝ) < Real.pi / 2
      have : (5 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ r + 1)
      rw [div_lt_div_iff₀ hr1_pos two_pos]; nlinarith
    have hα_gt_ssb : α_ssb m < α_path r := by
      rw [α_ssb_eq_α_path_pred m (by omega)]
      exact lt_of_le_of_lt (hα_anti (r + 1) (m - 1) (by omega) (by omega)) (α_path_strictAnti r hr4)
    have hW := path_global_max_window r (by omega) θ hθ_lo (le_refl _) hθ_lt
    dsimp only at hW
    have hα_eq : 1 / (2 * Real.cos θ) = α_path r := rfl
    rw [hα_eq] at hW
    have hred := hreduce (α_path r) hα_gt_ssb (V_path_trig r θ) (fun u hu_nn hu1 => (hW.1 (m - 1) (by omega) u hu_nn hu1).1)
    refine ⟨hred.1 w hnn hsum1, ⟨fun heq => ?_, ?_⟩⟩
    · obtain ⟨sh, hlast⟩ := hred.2 w hnn hsum1 heq
      have hsh := cycleShift_props m (by omega) sh (α_path r) w
      have hfp := F_cycle_eq_F_path_of_last_zero m (by omega) (α_path r) (cycleShift m sh w) hlast
      have hu_eq : F_path (m - 1) (α_path r) (fun j : Fin (m - 1) => cycleShift m sh w ⟨j.val, by omega⟩) = V_path_trig r θ := by
        rw [← hfp.2, hsh.2.1, heq]
      obtain ⟨st, hst, t, hres⟩ := (hW.2.2 rfl (m - 1) (by omega) _
        (fun j => hsh.2.2.1 hnn _) (by rw [← hfp.1, hsh.1, hsum1])).mp hu_eq
      refine ⟨sh + st, t, ?_⟩
      rw [← hsh.2.2.2 st]
      exact cycleShift_of_embedPath_last_zero (by omega) st hst _ (cycleShift m sh w) hlast hres
    · rintro ⟨sh, t, hshift_eq⟩
      have hsh := cycleShift_props m (by omega) sh (α_path r) w
      rw [← hsh.2.1, hshift_eq]
      have hlast : embedPath (r := r) (s := m) 0 (by omega)
          (fun j : Fin r => w_path_trig r θ j + t * Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)))
          ⟨m - 1, by omega⟩ = 0 := by
        unfold embedPath; dsimp only
        have hnot : ¬ (0 ≤ m - 1 ∧ m - 1 < 0 + r) := by omega
        simp only [hnot, ↓reduceDIte]
      have hfp := F_cycle_eq_F_path_of_last_zero m (by omega) (α_path r) _ hlast
      rw [hfp.2]
      have heq_res : (fun j : Fin (m - 1) => embedPath (r := r) (s := m) 0 (by omega)
            (fun i : Fin r => w_path_trig r θ i + t * Real.sin (2 * Real.pi * ((i.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)))
            ⟨j.val, by omega⟩) =
          embedPath 0 (by omega)
            (fun i : Fin r => w_path_trig r θ i + t * Real.sin (2 * Real.pi * ((i.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ))) := by
        ext j; unfold embedPath; simp
      rw [heq_res]
      have hsum_res : ∑ j : Fin (m - 1), embedPath (r := r) (s := m - 1) 0 (by omega)
            (fun i : Fin r => w_path_trig r θ i + t * Real.sin (2 * Real.pi * ((i.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ))) j = 1 := by
        rw [← heq_res, ← hfp.1, ← hshift_eq, hsh.1, hsum1]
      have hnn_res : ∀ j : Fin (m - 1), 0 ≤ embedPath (r := r) (s := m - 1) 0 (by omega)
            (fun i : Fin r => w_path_trig r θ i + t * Real.sin (2 * Real.pi * ((i.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ))) j := by
        intro j; rw [← heq_res]; dsimp only; rw [← hshift_eq]; exact hsh.2.2.1 hnn _
      exact (hW.2.2 rfl (m - 1) (by omega) _ hnn_res hsum_res).mpr ⟨0, by omega, t, rfl⟩
  · -- (5) Immortal `P_3` Terminal Phase `α > φ_gold`!
    intro α hα_phi w hnn hsum1
    rw [← α_path_four_eq_φ] at hα_phi
    have hα_half : 1 / 2 < α := lt_trans (α_path_pos 4 (le_refl 4)) hα_phi
    have hα_gt_ssb : α_ssb m < α := by
      rw [α_ssb_eq_α_path_pred m (by omega)]
      exact lt_of_le_of_lt (hα_anti 4 (m - 1) (le_refl 4) (by omega)) hα_phi
    have hth := theta_of_alpha_props α hα_half
    dsimp only at hth
    set θ : ℝ := Real.arccos (1 / (2 * α))
    have hθ_lo : 2 * Real.pi / ((3 + 2 : ℕ) : ℝ) < θ := (hth.2.2.2 4 (le_refl 4)).2.mp hα_phi
    have hθ_hi : θ < 2 * Real.pi / ((3 + 1 : ℕ) : ℝ) := by
      have : 2 * Real.pi / ((3 + 1 : ℕ) : ℝ) = Real.pi / 2 := by push_cast; ring
      linarith [hth.2.1]
    have hθ_pi4 : Real.pi / 4 < θ := by
      have : Real.pi / 4 < 2 * Real.pi / ((3 + 2 : ℕ) : ℝ) := by push_cast; linarith [Real.pi_pos]
      linarith
    have hrat3 := V_path_trig_three_eq_rat θ hθ_pi4 hth.2.1
    dsimp only at hrat3; rw [← hth.2.2.1] at hrat3
    have hW := path_global_max_window 3 (le_refl 3) θ hθ_lo hθ_hi.le hth.2.1
    dsimp only at hW; rw [← hth.2.2.1, hrat3.1, hrat3.2] at hW
    have hred := hreduce α hα_gt_ssb (2 * (α + 1) ^ 2 / (4 * α + 3))
      (fun u hu_nn hu1 => (hW.1 (m - 1) (by omega) u hu_nn hu1).1)
    refine ⟨hred.1 w hnn hsum1, ⟨fun heq => ?_, ?_⟩⟩
    · obtain ⟨sh, hlast⟩ := hred.2 w hnn hsum1 heq
      have hsh := cycleShift_props m (by omega) sh α w
      have hfp := F_cycle_eq_F_path_of_last_zero m (by omega) α (cycleShift m sh w) hlast
      have hu_eq : F_path (m - 1) α (fun j : Fin (m - 1) => cycleShift m sh w ⟨j.val, by omega⟩) =
          2 * (α + 1) ^ 2 / (4 * α + 3) := by rw [← hfp.2, hsh.2.1, heq]
      obtain ⟨st, hst, hres⟩ := (hW.2.1 hθ_hi (m - 1) (by omega) _
        (fun j => hsh.2.2.1 hnn _) (by rw [← hfp.1, hsh.1, hsum1])).mp hu_eq
      refine ⟨sh + st, ?_⟩
      rw [← hsh.2.2.2 st]
      exact cycleShift_of_embedPath_last_zero (by omega) st hst (w_path3_rat α) (cycleShift m sh w) hlast hres
    · rintro ⟨sh, hshift_eq⟩
      have hsh := cycleShift_props m (by omega) sh α w
      rw [← hsh.2.1, hshift_eq]
      have hlast : embedPath (r := 3) (s := m) 0 (by omega) (w_path3_rat α) ⟨m - 1, by omega⟩ = 0 := by
        unfold embedPath; dsimp only
        have hnot : ¬ (0 ≤ m - 1 ∧ m - 1 < 0 + 3) := by omega
        simp only [hnot, ↓reduceDIte]
      have hfp := F_cycle_eq_F_path_of_last_zero m (by omega) α (embedPath 0 (by omega) (w_path3_rat α)) hlast
      rw [hfp.2]
      have heq_res : (fun j : Fin (m - 1) => embedPath (r := 3) (s := m) 0 (by omega) (w_path3_rat α) ⟨j.val, by omega⟩) =
          embedPath 0 (by omega) (w_path3_rat α) := by ext j; unfold embedPath; simp
      rw [heq_res, (embedPath_props (r := 3) (s := m - 1) 0 (by omega) α (w_path3_rat α)).2.1]
      exact (V_path_rational_P3_P4 α (by linarith)).2.1

end TheoremataNoctis.T02
