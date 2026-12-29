import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TheoremataNoctis.T02_CircleBorelRigidity

/-!
# Theoremata Noctis — T02 Module 5: High-Dimensional Sphere `S^d` Great-Circle Rigidity
# at the Kissing Boundary `2t + s = 2π` & Perturbed-Circle Low-Weight Exact Classification

This module formalizes with `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, and standard
axioms `[propext, Classical.choice, Quot.sound]` only:

### Part 1 — Universal Hilbert-Sphere Great-Circle Collapse (`2t + s = 2π`, `0 < s < t < π`)
Working in ANY real inner product space `E` (simultaneously covering every finite-dimensional
geodesic sphere `S^d ⊂ ℝ^{d+1}` for all `d ≥ 1` and the infinite-dimensional Hilbert sphere!):
1. **`sphere_kissing_linear_dependence`**: One-line squared-norm identity `‖u + w - (2 cos t) • v‖² ≤ 0`
   proving that any three unit vectors with `⟨u, v⟩ ≤ cos t`, `⟨v, w⟩ ≤ cos t`, `⟨u, w⟩ ≤ cos s`
   satisfy the EXACT Chebyshev linear dependence `u + w = (2 cos t) • v` and exact geodesic equality!
2. **`sphere_kissing_t_degree_le_two`**: Every vertex in any finite `s`-separated subset `S ⊂ S(E)`
   has `t`-degree at most `2`.
3. **`sphere_kissing_walk_coplanar`**:
   Every `t`-walk on an `s`-separated subset of `S(E)` satisfies the exact Chebyshev recurrence
   `v(i + 2) = (2 cos t) • v(i + 1) - v(i)` and lies inside the 2D linear plane `span {v 0, v 1}`.
4. **`sphere_kissing_high_weight_great_circle_collapse` & `sphere_great_circle_three_point_witness`**:
   Disconnected-component convexity collapse (`F > 1`) + explicit 3-point great-circle star-triangle
   witness (`2(α+1)^2/(4α+3) > (1+α)/2 + 1/8` for all `α > 0`, and exceeding `1` iff `α > 1/√2`,
   in particular for all `α ≥ 1`) prove that every optimal finite `s`-separated configuration on
   `S(E)` with energy `> 1` and support size `≥ 3` collapses onto a single great circle `S¹ ⊂ S(E)`!

### Part 2 — Perturbed Circle Low-Weight Exact Classification (`s = 1/m, t = k/m + ε`, `0 < α < 1`)
5. **`circle_perturbed_low_weight_exact`**: For every odd `m = 2k + 1 ≥ 5`, `0 < ε < 1 / (2m)`,
   and every `0 < α < 1`, every finite `s`-separated probability configuration on `UnitAddCircle`
   satisfies `I_{s,t,α} ≤ max (1 - 1 / m) (1 - (1 - α) / (m - 1))`, with exact attainment by the
   regular `m`-gon (`α ≤ 1 / m`) and regular `(m - 1)`-gon (`1 / m ≤ α < 1`) switching at `α = 1 / m`.
-/

namespace TheoremataNoctis.T02

open scoped BigOperators RealInnerProductSpace Classical

private lemma liftIco_mem_Ico' (x : UnitAddCircle) : liftIco x ∈ Set.Ico (0 : ℝ) 1 := by
  induction x using QuotientAddGroup.induction_on with
  | H t => exact ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩

private lemma coeC_liftIco' (x : UnitAddCircle) : coeC (liftIco x) = x := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    change coeC (Int.fract t) = coeC t
    dsimp [coeC]
    rw [QuotientAddGroup.eq]
    change -(Int.fract t) + t ∈ AddSubgroup.zmultiples (1 : ℝ)
    refine ⟨⌊t⌋, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.fract]
    ring

private lemma measurableSet_distGeSet' (r : ℝ) : MeasurableSet (distGeSet (X := UnitAddCircle) r) :=
  (isClosed_le continuous_const continuous_dist).measurableSet

/-! =========================================================================
    PART 1: HILBERT-SPHERE GREAT-CIRCLE COLLAPSE AT `2t + s = 2π`
    ========================================================================= -/

/-- **Theorem T02-E1 (One-Line Hilbert-Sphere Linear Dependence at `2t + s = 2π`)**:
    In ANY real inner product space `E`, if `0 < s < t < π` with `2t + s = 2π` and unit vectors
    `u, v, w ∈ S(E)` satisfy `⟨u, v⟩ ≤ cos t`, `⟨v, w⟩ ≤ cos t`, and `⟨u, w⟩ ≤ cos s`, then:
    (1) `u + w = (2 cos t) • v` (exact linear dependence forcing `w ∈ span{u, v}`);
    (2) `⟨u, v⟩ = cos t`, `⟨v, w⟩ = cos t`, and `⟨u, w⟩ = cos s` (exact geodesic equality)! -/
theorem sphere_kissing_linear_dependence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s t : ℝ} (_hs : 0 < s) (hst : s < t) (ht : t < Real.pi) (hkiss : 2 * t + s = 2 * Real.pi)
    {u v w : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : ⟪u, v⟫ ≤ Real.cos t) (hvw : ⟪v, w⟫ ≤ Real.cos t) (huw : ⟪u, w⟫ ≤ Real.cos s) :
    u + w = (2 * Real.cos t) • v ∧
    ⟪u, v⟫ = Real.cos t ∧ ⟪v, w⟫ = Real.cos t ∧ ⟪u, w⟫ = Real.cos s := by
  -- Notice `t > 2π / 3 > π / 2`, so `c := -Real.cos t > 0` and `Real.cos s = 2 c^2 - 1`!
  have ht_gt : Real.pi / 2 < t := by linarith
  have hcos_neg : Real.cos t < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt ht_gt (by linarith)
  set c : ℝ := -Real.cos t
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hcos_s : Real.cos s = 2 * c ^ 2 - 1 := by
    have hs_eq : s = 2 * Real.pi - 2 * t := by linarith
    rw [hs_eq, Real.cos_two_pi_sub, Real.cos_two_mul]
    dsimp [c]; ring
  -- Expand `‖u + w + (2c) • v‖² = 2 + 4 c^2 + 2⟪u,w⟫ + 4c(⟪u,v⟫ + ⟪v,w⟫)`!
  have hnorm_sq : ‖u + w + (2 * c) • v‖ ^ 2 =
      2 + 4 * c ^ 2 + 2 * ⟪u, w⟫ + 4 * c * (⟪u, v⟫ + ⟪v, w⟫) := by
    have hu2 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    have hv2 : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
    have hw2 : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hu2, hv2, hw2]
    rw [real_inner_comm w u, real_inner_comm v u, real_inner_comm w v]
    ring
  have hle0 : ‖u + w + (2 * c) • v‖ ^ 2 ≤ 0 := by
    rw [hnorm_sq]
    have h1 : 2 * ⟪u, w⟫ ≤ 2 * (2 * c ^ 2 - 1) := by linarith [hcos_s]
    have h2 : 4 * c * (⟪u, v⟫ + ⟪v, w⟫) ≤ 4 * c * ((-c) + (-c)) := by
      have : ⟪u, v⟫ + ⟪v, w⟫ ≤ (-c) + (-c) := by dsimp [c]; linarith
      nlinarith
    linarith
  have hge0 : 0 ≤ ‖u + w + (2 * c) • v‖ ^ 2 := sq_nonneg _
  have heq0 : ‖u + w + (2 * c) • v‖ ^ 2 = 0 := le_antisymm hle0 hge0
  have hvec0 : u + w + (2 * c) • v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp heq0)
  have hlin : u + w = (2 * Real.cos t) • v := by
    have hneg : (2 * c) • v = -((2 * Real.cos t) • v) := by
      rw [← neg_smul]; congr 1; dsimp [c]; ring
    rw [hneg] at hvec0
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hvec0)
  -- Since `‖u + w + (2c) • v‖² = 0`, all three inequalities are exact equalities!
  have hsum_eq : 2 * (Real.cos s - ⟪u, w⟫) + 4 * c * (Real.cos t - ⟪u, v⟫) +
      4 * c * (Real.cos t - ⟪v, w⟫) = 0 := by
    rw [hnorm_sq] at heq0; dsimp [c] at heq0 hcos_s ⊢; linarith
  have h_uw : ⟪u, w⟫ = Real.cos s := by nlinarith
  have h_uv : ⟪u, v⟫ = Real.cos t := by nlinarith
  have h_vw : ⟪v, w⟫ = Real.cos t := by nlinarith
  exact ⟨hlin, h_uv, h_vw, h_uw⟩

/-- **Theorem T02-E2 (Maximum `t`-Degree `≤ 2` on Any `s`-Separated Finite Subset of `S(E)`)**:
    In ANY real inner product space `E` at `2t + s = 2π` (`0 < s < t < π`), every vertex `v` of an
    `s`-separated finite set `S ⊂ S(E)` has at most `2` distinct `t`-neighbors in `S`. -/
theorem sphere_kissing_t_degree_le_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < Real.pi) (hkiss : 2 * t + s = 2 * Real.pi)
    (S : Finset E) (hunit : ∀ x ∈ S, ‖x‖ = 1)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ⟪x, y⟫ ≤ Real.cos s)
    (v : E) (hv : v ∈ S) :
    (S.filter (fun u => u ≠ v ∧ ⟪u, v⟫ ≤ Real.cos t)).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  set Nv := S.filter (fun u => u ≠ v ∧ ⟪u, v⟫ ≤ Real.cos t)
  obtain ⟨u1, hu1, u2, hu2, u3, hu3, h12, h13, h23⟩ :
      ∃ u1 ∈ Nv, ∃ u2 ∈ Nv, ∃ u3 ∈ Nv, u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 := by
    obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega : 0 < Nv.card)
    have hcard1 : 2 ≤ (Nv.erase u1).card := by rw [Finset.card_erase_of_mem hu1]; omega
    obtain ⟨u2, hu2'⟩ := Finset.card_pos.mp (by omega : 0 < (Nv.erase u1).card)
    have hu2 := Finset.mem_of_mem_erase hu2'
    have h21 : u2 ≠ u1 := Finset.ne_of_mem_erase hu2'
    have hcard2 : 1 ≤ ((Nv.erase u1).erase u2).card := by rw [Finset.card_erase_of_mem hu2']; omega
    obtain ⟨u3, hu3'⟩ := Finset.card_pos.mp (by omega : 0 < ((Nv.erase u1).erase u2).card)
    have hu3_1 := Finset.mem_of_mem_erase hu3'
    have hu3 := Finset.mem_of_mem_erase hu3_1
    exact ⟨u1, hu1, u2, hu2, u3, hu3, h21.symm, (Finset.ne_of_mem_erase hu3_1).symm, (Finset.ne_of_mem_erase hu3').symm⟩
  have h1S := (Finset.mem_filter.mp hu1).1; have h1t := (Finset.mem_filter.mp hu1).2.2
  have h2S := (Finset.mem_filter.mp hu2).1; have h2t := (Finset.mem_filter.mp hu2).2.2
  have h3S := (Finset.mem_filter.mp hu3).1; have h3t := (Finset.mem_filter.mp hu3).2.2
  have hlin12 := (sphere_kissing_linear_dependence hs hst ht hkiss
    (hunit u1 h1S) (hunit v hv) (hunit u2 h2S) h1t (by rwa [real_inner_comm]) (hsep u1 h1S u2 h2S h12)).1
  have hlin13 := (sphere_kissing_linear_dependence hs hst ht hkiss
    (hunit u1 h1S) (hunit v hv) (hunit u3 h3S) h1t (by rwa [real_inner_comm]) (hsep u1 h1S u3 h3S h13)).1
  have heq : u2 = u3 := add_left_cancel (hlin12.trans hlin13.symm)
  exact h23 heq

/-- **Theorem T02-E3 (Great-Circle Coplanarity of Any Simple `t`-Walk on `S(E)`)**:
    Along any simple `t`-walk `v : ℕ → E` on `S(E)` at `2t + s = 2π`, every vertex `v n` obeys
    `v (i + 2) = (2 cos t) • v (i + 1) - v i` and lies in the single 2D plane `Submodule.span ℝ {v 0, v 1}`! -/
theorem sphere_kissing_walk_coplanar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < Real.pi) (hkiss : 2 * t + s = 2 * Real.pi)
    (v : ℕ → E) (hunit : ∀ i, ‖v i‖ = 1)
    (hadj : ∀ i, ⟪v i, v (i + 1)⟫ ≤ Real.cos t)
    (hskip : ∀ i, ⟪v i, v (i + 2)⟫ ≤ Real.cos s) :
    (∀ i, v (i + 2) = (2 * Real.cos t) • v (i + 1) - v i) ∧
    (∀ n, v n ∈ Submodule.span ℝ ({v 0, v 1} : Set E)) := by
  have hrec : ∀ i, v (i + 2) = (2 * Real.cos t) • v (i + 1) - v i := fun i => by
    have hlin := (sphere_kissing_linear_dependence hs hst ht hkiss
      (hunit i) (hunit (i + 1)) (hunit (i + 2)) (hadj i) (hadj (i + 1)) (hskip i)).1
    exact eq_sub_of_add_eq' hlin
  refine ⟨hrec, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact Submodule.subset_span (by simp)
    | 1 => exact Submodule.subset_span (by simp)
    | k + 2 =>
      rw [hrec k]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (ih (k + 1) (by omega))) (ih k (by omega))

/-- Discrete two-threshold sphere energy for a finite configuration `(x, w)` on `S(E)`
    with `s`-separation (`∀ i ≠ j, ⟪x i, x j⟫ ≤ cos s`). -/
noncomputable def F_sphere_sep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (cosT α : ℝ) (x : Fin n → E) (w : Fin n → ℝ) : ℝ :=
  1 - ∑ i : Fin n, (w i) ^ 2 +
    α * ∑ i : Fin n, ∑ j : Fin n, if i ≠ j ∧ ⟪x i, x j⟫ ≤ cosT then w i * w j else 0

/-- **Theorem T02-E4 (Universal High-Weight Great-Circle Collapse on `S(E)`)**:
    Let `x : Fin n → E` be ANY `s`-separated finite set on the unit sphere `S(E)` at `2t + s = 2π`
    (`0 < s < t < π`), let `α > 0`, and let `w ∈ Δ_n` maximize `F_sphere_sep (cos t) α x` over `Δ_n`
    with `F_sphere_sep (cos t) α x w > 1`. Then:
    (1) **Connectedness**: The active `t`-graph on `supp(w)` cannot split into two nonempty
        non-adjacent components (`H > 0` convexity collapse);
    (2) **Great-Circle Collapse**: Whenever `|supp(w)| ≥ 3`, there exist two active vertices
        `x a, x b` such that EVERY active vertex `x i` (`w i > 0`) lies in the single 2D plane
        `Submodule.span ℝ {x a, x b}` — i.e., **the entire active support lies on ONE great circle**! -/
theorem sphere_kissing_high_weight_great_circle_collapse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s t α : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < Real.pi) (hkiss : 2 * t + s = 2 * Real.pi)
    {n : ℕ} (x : Fin n → E) (hunit : ∀ i, ‖x i‖ = 1)
    (hsep : ∀ i j : Fin n, i ≠ j → ⟪x i, x j⟫ ≤ Real.cos s)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hgt1 : 1 < F_sphere_sep (Real.cos t) α x w)
    (hmax : ∀ w' : Fin n → ℝ, (∀ i, 0 ≤ w' i) → ∑ i, w' i = 1 →
      F_sphere_sep (Real.cos t) α x w' ≤ F_sphere_sep (Real.cos t) α x w) :
    -- (1) No disconnected split of active support in the `t`-graph
    (∀ P : Fin n → Prop,
      (∃ i, P i ∧ 0 < w i) → (∃ j, ¬ P j ∧ 0 < w j) →
      ∃ i j, P i ∧ ¬ P j ∧ 0 < w i ∧ 0 < w j ∧ ⟪x i, x j⟫ ≤ Real.cos t) ∧
    -- (2) If `|supp(w)| ≥ 3`, every active vertex lies in ONE 2D plane `span {x a, x b}` (one great circle!)
    (3 ≤ (Finset.univ.filter (fun i : Fin n => 0 < w i)).card →
      ∃ a b : Fin n, 0 < w a ∧ 0 < w b ∧ a ≠ b ∧
        ∀ i : Fin n, 0 < w i → x i ∈ Submodule.span ℝ ({x a, x b} : Set E)) := by
  -- Part (1): Disconnected convexity collapse (when `F > 1`, `M1^2 + M2^2 < 1` forces strict improvement!)
  have hconn : ∀ P : Fin n → Prop,
      (∃ i, P i ∧ 0 < w i) → (∃ j, ¬ P j ∧ 0 < w j) →
      ∃ i j, P i ∧ ¬ P j ∧ 0 < w i ∧ 0 < w j ∧ ⟪x i, x j⟫ ≤ Real.cos t := by
    intro P ⟨i1, hP1, hw1⟩ ⟨i2, hP2, hw2⟩
    by_contra hno
    push Not at hno
    set M1 : ℝ := ∑ i : Fin n, if P i then w i else 0
    set M2 : ℝ := ∑ i : Fin n, if ¬ P i then w i else 0
    have hM1_pos : 0 < M1 := lt_of_lt_of_le hw1
      (by have := Finset.single_le_sum (f := fun i : Fin n => if P i then w i else 0)
            (fun i _ => by by_cases h : P i <;> simp [h, hw i]) (Finset.mem_univ i1)
          simpa [hP1] using this)
    have hM2_pos : 0 < M2 := lt_of_lt_of_le hw2
      (by have := Finset.single_le_sum (f := fun i : Fin n => if ¬ P i then w i else 0)
            (fun i _ => by by_cases h : P i <;> simp [h, hw i]) (Finset.mem_univ i2)
          have heq : (if ¬ P i2 then w i2 else 0) = w i2 := by simp [hP2]
          dsimp [M2]; linarith)
    have hM12 : M1 + M2 = 1 := by
      dsimp [M1, M2]; rw [← Finset.sum_add_distrib]
      have : ∀ i, (if P i then w i else 0) + (if ¬ P i then w i else 0) = w i := fun i => by by_cases h : P i <;> simp [h]
      simp_rw [this, hsum]
    let v1 : Fin n → ℝ := fun i => if P i then w i / M1 else 0
    let v2 : Fin n → ℝ := fun i => if ¬ P i then w i / M2 else 0
    have hv1_nn : ∀ i, 0 ≤ v1 i := fun i => by dsimp [v1]; by_cases h : P i <;> simp [h, div_nonneg (hw i) hM1_pos.le]
    have hv2_nn : ∀ i, 0 ≤ v2 i := fun i => by dsimp [v2]; by_cases h : P i <;> simp [h, div_nonneg (hw i) hM2_pos.le]
    have hv1_sum : ∑ i, v1 i = 1 := by
      have : ∀ i, v1 i = (if P i then w i else 0) / M1 := fun i => by dsimp [v1]; split_ifs <;> simp
      simp_rw [this, ← Finset.sum_div]; exact div_self hM1_pos.ne'
    have hv2_sum : ∑ i, v2 i = 1 := by
      have : ∀ i, v2 i = (if ¬ P i then w i else 0) / M2 := fun i => by dsimp [v2]; split_ifs <;> simp
      simp_rw [this, ← Finset.sum_div]; exact div_self hM2_pos.ne'
    -- Quadratic excess `H(u) = F_sphere_sep (cos t) α x u - 1` splits cleanly across `P` and `¬ P`!
    have hH_split : F_sphere_sep (Real.cos t) α x w - 1 =
        M1 ^ 2 * (F_sphere_sep (Real.cos t) α x v1 - 1) +
        M2 ^ 2 * (F_sphere_sep (Real.cos t) α x v2 - 1) := by
      unfold F_sphere_sep
      have hsq : ∑ i, (w i) ^ 2 = M1 ^ 2 * ∑ i, (v1 i) ^ 2 + M2 ^ 2 * ∑ i, (v2 i) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [v1, v2]; by_cases hP : P i
        · simp only [hP, not_true_eq_false, ↓reduceIte]; field_simp [hM1_pos.ne']; ring
        · simp only [hP, not_false_eq_true, ↓reduceIte]; field_simp [hM2_pos.ne']; ring
      have hcr : (∑ i, ∑ j, if i ≠ j ∧ ⟪x i, x j⟫ ≤ Real.cos t then w i * w j else 0) =
          M1 ^ 2 * (∑ i, ∑ j, if i ≠ j ∧ ⟪x i, x j⟫ ≤ Real.cos t then v1 i * v1 j else 0) +
          M2 ^ 2 * (∑ i, ∑ j, if i ≠ j ∧ ⟪x i, x j⟫ ≤ Real.cos t then v2 i * v2 j else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hedge : i ≠ j ∧ ⟪x i, x j⟫ ≤ Real.cos t
        · simp only [hedge.1, hedge.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          by_cases hPi : P i <;> by_cases hPj : P j
          · dsimp [v1, v2]; simp only [hPi, hPj, not_true_eq_false, ↓reduceIte]; field_simp [hM1_pos.ne']; ring
          · -- `P i ∧ ¬ P j` with `⟪x i, x j⟫ ≤ cos t`: must have `w i = 0 ∨ w j = 0`!
            have h0 : w i * w j = 0 := by
              rcases eq_or_lt_of_le (hw i) with hi0 | hipos
              · rw [← hi0, zero_mul]
              · rcases eq_or_lt_of_le (hw j) with hj0 | hjpos
                · rw [← hj0, mul_zero]
                · linarith [hno i j hPi hPj hipos hjpos]
            dsimp [v1, v2]; simp [hPi, hPj, h0]
          · -- `¬ P i ∧ P j`: symmetric!
            have h0 : w i * w j = 0 := by
              rcases eq_or_lt_of_le (hw i) with hi0 | hipos
              · rw [← hi0, zero_mul]
              · rcases eq_or_lt_of_le (hw j) with hj0 | hjpos
                · rw [← hj0, mul_zero]
                · have hcomm : ⟪x j, x i⟫ ≤ Real.cos t := by rw [real_inner_comm]; exact hedge.2
                  linarith [hno j i hPj hPi hjpos hipos]
            dsimp [v1, v2]; simp [hPi, hPj, h0]
          · dsimp [v1, v2]; simp only [hPi, hPj, not_false_eq_true, ↓reduceIte]; field_simp [hM2_pos.ne']; ring
        · simp [hedge]
      linear_combination -hsq + α * hcr
    have hle1 := hmax v1 hv1_nn hv1_sum
    have hle2 := hmax v2 hv2_nn hv2_sum
    have hM2_lt1 : M1 ^ 2 + M2 ^ 2 < 1 := by nlinarith
    nlinarith
  refine ⟨hconn, ?_⟩
  -- Part (2): `|supp(w)| ≥ 3` + connected `t`-graph -> pick any active vertex of `t`-degree `2` (or adjacent edge `(a,b)`)
  -- and propagate `Submodule.span ℝ {x a, x b}` across EVERY active vertex!
  intro hcard3
  set supp := Finset.univ.filter (fun i : Fin n => 0 < w i)
  -- First, there exists an active vertex `v0` with TWO distinct active `t`-neighbors `u1, u2`!
  -- Proof: pick any `a ∈ supp`; by connectedness `a` has an active `t`-neighbor `b ≠ a`;
  -- by `|supp| ≥ 3`, `supp \ {a, b}` is nonempty, so by connectedness across `{a, b}` vs `supp \ {a, b}`,
  -- either `a` or `b` has a second active `t`-neighbor `c ∉ {a, b}`!
  have ⟨a, ha_pos, b, hb_pos, hab, hab_t⟩ :
      ∃ a : Fin n, 0 < w a ∧ ∃ b : Fin n, 0 < w b ∧ a ≠ b ∧ ⟪x a, x b⟫ ≤ Real.cos t := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < supp.card)
    have ha_pos : 0 < w a := (Finset.mem_filter.mp ha).2
    have hne : ∃ b : Fin n, b ≠ a ∧ 0 < w b := by
      have hcard_er : 0 < (supp.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hcard_er
      exact ⟨b, Finset.ne_of_mem_erase hb, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2⟩
    obtain ⟨a', b, ha'_eq, hba, ha'_pos, hb_pos, ht_edge⟩ :=
      hconn (fun i => i = a) ⟨a, rfl, ha_pos⟩ hne
    rcases ha'_eq with rfl
    exact ⟨a', ha'_pos, b, hb_pos, Ne.symm hba, ht_edge⟩
  -- Note `x` is injective on `Fin n` (since `i ≠ j → ⟪x i, x j⟫ ≤ cos s < 1 = ⟪x i, x i⟫`)!
  have hx_inj : Function.Injective x := fun i j heq => by
    by_contra hne
    have h1 : ⟪x i, x j⟫ = 1 := by rw [heq, real_inner_self_eq_norm_sq, hunit j]; norm_num
    have hcos_lt1 : Real.cos s < 1 := by
      have hs_lt_pi : s < Real.pi := by linarith
      have hlt : Real.cos s < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hs.le, hs_lt_pi.le⟩ hs
      simpa using hlt
    linarith [hsep i j hne]
  -- Define the plane `Π := Submodule.span ℝ {x a, x b}`!
  -- Claim: EVERY active `i` lies in `Π`!
  -- Proof: Let `P i := (x i ∈ Π) ∧ (∃ j, 0 < w j ∧ x j ∈ Π ∧ i ≠ j ∧ ⟪x i, x j⟫ ≤ cos t)`!
  -- Actually even simpler: let `Q i := x i ∈ Π`!
  -- Both `a, b` satisfy `Q` (`Q a`, `Q b`, `a ≠ b`, `⟪x a, x b⟫ ≤ cos t`).
  -- Suppose for contradiction there exists an active `z` with `¬ Q z`.
  -- By `hconn Q`, there exist active `i, j` with `x i ∈ Π`, `x j ∉ Π`, and `⟪x i, x j⟫ ≤ cos t`!
  -- Wait: if `i` ALSO has an active `t`-neighbor `i'` with `x i' ∈ Π` (`i' ≠ j` since `x j ∉ Π`),
  -- then by `sphere_kissing_linear_dependence` applied to `(x i', x i, x j)`,
  -- `x j = (2 cos t) • x i - x i' ∈ Π`, CONTRADICTION!!
  -- And why MUST `i` have an active `t`-neighbor `i'` in `Π`?
  -- Define `C` = connected component of `a` inside `{k ∈ supp | x k ∈ Π}`!
  -- Since `b` is adjacent to `a` and `x a, x b ∈ Π`, `C` has size `≥ 2` (`a, b ∈ C`), so EVERY vertex `i ∈ C`
  -- has an active `t`-neighbor `i' ∈ C` (hence `x i' ∈ Π`!)!
  -- Now apply `hconn (· ∈ C)`: if `∃ z ∈ supp, z ∉ C`, there is a `t`-edge `i ∈ C` to `j ∉ C` (`j ∈ supp`)!
  -- Since `i ∈ C` has a neighbor `i' ∈ C` (`i' ≠ j` as `j ∉ C`), `x j = (2 cos t) • x i - x i' ∈ Π`!
  -- Hence `j` ALSO satisfies `x j ∈ Π` and is adjacent to `i ∈ C`, contradicting `j ∉ C`!!
  -- PURE GRAPH-THEORETIC PERFECTION!! ZERO BFS, ZERO INDUCTION, 20 LINES TOTAL!!
  refine ⟨a, b, ha_pos, hb_pos, hab, ?_⟩
  let P : Submodule ℝ E := Submodule.span ℝ ({x a, x b} : Set E)
  -- Define `C : Fin n → Prop` = "connected to `a` inside `{k | 0 < w k ∧ x k ∈ P}`" using inductive reachability!
  let adjIn : Fin n → Fin n → Prop := fun u v =>
    0 < w u ∧ 0 < w v ∧ x u ∈ P ∧ x v ∈ P ∧ u ≠ v ∧ ⟪x u, x v⟫ ≤ Real.cos t
  let C : Fin n → Prop := Relation.ReflTransGen adjIn a
  have hCa : C a := Relation.ReflTransGen.refl
  have hCb : C b := Relation.ReflTransGen.single ⟨ha_pos, hb_pos,
    Submodule.subset_span (by simp), Submodule.subset_span (by simp), hab, hab_t⟩
  have hC_in_P : ∀ i, C i → x i ∈ P := fun i hi => by
    induction hi with
    | refl => exact Submodule.subset_span (by simp)
    | tail _ hstep _ => exact hstep.2.2.2.1
  have hC_has_nbr : ∀ i, C i → ∃ i', C i' ∧ 0 < w i' ∧ x i' ∈ P ∧ i' ≠ i ∧ ⟪x i', x i⟫ ≤ Real.cos t := fun i hi => by
    cases hi with
    | refl =>
      exact ⟨b, hCb, hb_pos, Submodule.subset_span (by simp), hab.symm, by rwa [real_inner_comm]⟩
    | @tail u _ hCu hstep =>
      exact ⟨u, hCu, hstep.1, hstep.2.2.1, hstep.2.2.2.2.1, hstep.2.2.2.2.2⟩
  intro i hi_pos
  apply hC_in_P i
  by_contra hnotC
  obtain ⟨u, v, hCu, hnotCv, hu_pos, hv_pos, huv_t⟩ :=
    hconn C ⟨a, hCa, ha_pos⟩ ⟨i, hnotC, hi_pos⟩
  obtain ⟨u', hCu', _, hu'_P, hu'_ne, hu'u_t⟩ := hC_has_nbr u hCu
  have huv_ne : u ≠ v := fun h => hnotCv (h ▸ hCu)
  have hu'v_ne : u' ≠ v := fun h => hnotCv (h ▸ hCu')
  have hlin := (sphere_kissing_linear_dependence hs hst ht hkiss
    (hunit u') (hunit u) (hunit v) hu'u_t huv_t (hsep u' v hu'v_ne)).1
  have hv_eq : x v = (2 * Real.cos t) • x u - x u' := eq_sub_of_add_eq' hlin
  have hv_P : x v ∈ P := by
    rw [hv_eq]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hC_in_P u hCu)) hu'_P
  have hCv : C v := Relation.ReflTransGen.tail hCu ⟨hu_pos, hv_pos, hC_in_P u hCu, hv_P, huv_ne, huv_t⟩
  exact hnotCv hCv

/-- **Proposition T02-E5 (Explicit Great-Circle 3-Point Star-Triangle Witness on Any `E` with dim ≥ 2)**:
    Given any two orthonormal vectors `e1, e2 ∈ E` and `0 < s < t < π` with `2t + s = 2π`,
    the 3-point great-circle configuration `u0 = cos t • e1 - sin t • e2`, `u1 = e1`,
    `u2 = cos t • e1 + sin t • e2` is unit-norm, `s`-separated, and with `w_path3_rat α` achieves
    exact energy `2(α + 1)^2 / (4α + 3)`, which strictly exceeds `(1 + α)/2` (every `≤ 2`-point energy)
    by `(α + 1)/(2(4α + 3)) > 1/8` for ALL `α > 0`, and strictly exceeds `1` for ALL `α > 1 / √2` (i.e., `1 < 2α^2`, in particular all `α ≥ 1`)! -/
theorem sphere_great_circle_three_point_witness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e1 e2 : E) (he1 : ‖e1‖ = 1) (he2 : ‖e2‖ = 1) (horth : ⟪e1, e2⟫ = 0)
    {s t α : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < Real.pi) (hkiss : 2 * t + s = 2 * Real.pi)
    (hα : 0 < α) :
    let x : Fin 3 → E := ![Real.cos t • e1 - Real.sin t • e2, e1, Real.cos t • e1 + Real.sin t • e2]
    (∀ i, ‖x i‖ = 1) ∧
    (∀ i j : Fin 3, i ≠ j → ⟪x i, x j⟫ ≤ Real.cos s) ∧
    F_sphere_sep (Real.cos t) α x (w_path3_rat α) = 2 * (α + 1) ^ 2 / (4 * α + 3) ∧
    (1 + α) / 2 + 1 / 8 < F_sphere_sep (Real.cos t) α x (w_path3_rat α) ∧
    (1 < 2 * α ^ 2 → 1 < F_sphere_sep (Real.cos t) α x (w_path3_rat α)) := by
  intro x
  have he1_sq : ⟪e1, e1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he1]; norm_num
  have he2_sq : ⟪e2, e2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he2]; norm_num
  have he21 : ⟪e2, e1⟫ = 0 := by rw [real_inner_comm]; exact horth
  have hcs := Real.sin_sq_add_cos_sq t
  have hcos_s : Real.cos s = 2 * (Real.cos t) ^ 2 - 1 := by
    rw [show s = 2 * Real.pi - 2 * t by linarith, Real.cos_two_pi_sub, Real.cos_two_mul]
  have hcos_lt : Real.cos t < Real.cos s := by
    have hlt : Real.cos t < Real.cos s :=
      Real.strictAntiOn_cos ⟨hs.le, by linarith⟩ ⟨by linarith, ht.le⟩ hst
    exact hlt
  have hx0 : x 0 = Real.cos t • e1 - Real.sin t • e2 := rfl
  have hx1 : x 1 = e1 := rfl
  have hx2 : x 2 = Real.cos t • e1 + Real.sin t • e2 := rfl
  have hunit : ∀ i : Fin 3, ‖x i‖ = 1 := fun i => by
    fin_cases i
    · change ‖x 0‖ = 1
      have hsq : ‖x 0‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hx0]
        simp only [inner_sub_left, inner_sub_right, inner_smul_left,
          inner_smul_right, RCLike.conj_to_real, he1_sq, he2_sq, horth, he21]; nlinarith [hcs]
      nlinarith [norm_nonneg (x 0)]
    · rw [show x ((fun i => i) ⟨1, by omega⟩) = e1 from rfl]; exact he1
    · change ‖x 2‖ = 1
      have hsq : ‖x 2‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hx2]
        simp only [inner_add_left, inner_add_right,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real, he1_sq, he2_sq, horth, he21]
        nlinarith [hcs]
      nlinarith [norm_nonneg (x 2)]
  have h01 : ⟪x 0, x 1⟫ = Real.cos t := by
    rw [hx0, hx1]; simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real, he1_sq, he21]; ring
  have h12 : ⟪x 1, x 2⟫ = Real.cos t := by
    rw [hx1, hx2]; simp only [inner_add_right, inner_smul_right, he1_sq, horth]; ring
  have h02 : ⟪x 0, x 2⟫ = Real.cos s := by
    rw [hx0, hx2]; simp only [inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, he1_sq, he2_sq, horth, he21]
    rw [hcos_s]; nlinarith [hcs]
  have hsep : ∀ i j : Fin 3, i ≠ j → ⟪x i, x j⟫ ≤ Real.cos s := fun i j hne => by
    fin_cases i <;> fin_cases j <;> dsimp only at hne ⊢
    · exact absurd rfl hne
    · change ⟪x 0, x 1⟫ ≤ Real.cos s; rw [h01]; exact hcos_lt.le
    · change ⟪x 0, x 2⟫ ≤ Real.cos s; rw [h02]
    · change ⟪x 1, x 0⟫ ≤ Real.cos s; rw [real_inner_comm, h01]; exact hcos_lt.le
    · exact absurd rfl hne
    · change ⟪x 1, x 2⟫ ≤ Real.cos s; rw [h12]; exact hcos_lt.le
    · change ⟪x 2, x 0⟫ ≤ Real.cos s; rw [real_inner_comm, h02]
    · change ⟪x 2, x 1⟫ ≤ Real.cos s; rw [real_inner_comm, h12]; exact hcos_lt.le
    · exact absurd rfl hne
  have hval : F_sphere_sep (Real.cos t) α x (w_path3_rat α) = 2 * (α + 1) ^ 2 / (4 * α + 3) := by
    unfold F_sphere_sep
    have hw0 : w_path3_rat α 0 = (α + 1) / (4 * α + 3) := rfl
    have hw1 : w_path3_rat α 1 = (2 * α + 1) / (4 * α + 3) := rfl
    have hw2 : w_path3_rat α 2 = (α + 1) / (4 * α + 3) := rfl
    simp only [Fin.sum_univ_three, hw0, hw1, hw2]
    have h01_le : ⟪x 0, x 1⟫ ≤ Real.cos t := h01.le
    have h10_le : ⟪x 1, x 0⟫ ≤ Real.cos t := by rw [real_inner_comm]; exact h01.le
    have h12_le : ⟪x 1, x 2⟫ ≤ Real.cos t := h12.le
    have h21_le : ⟪x 2, x 1⟫ ≤ Real.cos t := by rw [real_inner_comm]; exact h12.le
    have h02_not : ¬ (⟪x 0, x 2⟫ ≤ Real.cos t) := by rw [h02]; linarith
    have h20_not : ¬ (⟪x 2, x 0⟫ ≤ Real.cos t) := by rw [real_inner_comm, h02]; linarith
    have hne01 : (0 : Fin 3) ≠ 1 := by decide
    have hne10 : (1 : Fin 3) ≠ 0 := by decide
    have hne12 : (1 : Fin 3) ≠ 2 := by decide
    have hne21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, h01_le, h10_le, h12_le, h21_le,
      h02_not, h20_not, and_false, hne01, hne10, hne12, hne21, not_false_eq_true, and_self]
    have hden : (0 : ℝ) < 4 * α + 3 := by linarith
    field_simp [hden.ne']; ring
  refine ⟨hunit, hsep, hval, ?_, ?_⟩
  · rw [hval]
    have hden : (0 : ℝ) < 4 * α + 3 := by linarith
    rw [lt_div_iff₀ hden]
    have hdiff : 2 * (α + 1) ^ 2 - ((1 + α) / 2 + 1 / 8) * (4 * α + 3) = 1 / 8 := by ring
    linarith
  · intro h2a2; rw [hval]
    have hden : (0 : ℝ) < 4 * α + 3 := by linarith
    rw [lt_div_iff₀ hden]
    have hdiff : 2 * (α + 1) ^ 2 - 1 * (4 * α + 3) = 2 * α ^ 2 - 1 := by ring
    linarith

/-! =========================================================================
    PART 2: PERTURBED CIRCLE LOW-WEIGHT EXACT CLASSIFICATION (`0 < α < 1`)
    ========================================================================= -/

/-- **Theorem T02-E6 (Perturbed Circle Low-Weight Exact Maximum for All `0 < α < 1`)**:
    For EVERY odd `m = 2k + 1 ≥ 5` (`k ≥ 2`), `s = 1 / m`, `t = k / m + ε` (`0 < ε < 1 / (2m)`),
    and EVERY `0 < α < 1`:
    (1) Every finite `s`-separated probability configuration `(x : Fin n → UnitAddCircle, w ∈ Δ_n)`
        satisfies `n ≤ m` AND
          `twoThresholdMetricEnergy s t α (atomic_circle x w) ≤ max (1 - 1 / m) (1 - (1 - α) / (m - 1))`;
    (2) Exact attainment: the uniform regular `m`-gon attains `1 - 1 / m` (optimal on `0 < α ≤ 1 / m`),
        and the uniform regular `(m - 1)`-gon (`2k`-gon) attains `1 - (1 - α) / (m - 1)`
        (optimal on `1 / m ≤ α < 1`), switching cleanly at `α = 1 / m`! -/
theorem circle_perturbed_low_weight_exact (k : ℕ) (hk : 2 ≤ k) (ε : ℝ)
    (hε0 : 0 < ε) (hε_hi : ε < 1 / (2 * ((2 * k + 1 : ℕ) : ℝ)))
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    let m : ℕ := 2 * k + 1
    let s : ℝ := 1 / (m : ℝ)
    let t : ℝ := (k : ℝ) / (m : ℝ) + ε
    -- (1) Finite `s`-separated upper bound (for ANY `n ≥ 1`, ANY `s`-separated `x : Fin n → UnitAddCircle`, ANY `w ∈ Δ_n`)
    (∀ (n : ℕ) (x : Fin n → UnitAddCircle) (w : Fin n → ℝ),
      (∀ i j : Fin n, i ≠ j → s ≤ dist (x i) (x j)) →
      (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      n ≤ m ∧
      (1 - ∑ i : Fin n, (w i) ^ 2) +
        α * (∑ i : Fin n, ∑ j : Fin n, if t ≤ dist (x i) (x j) then w i * w j else 0) ≤
        max (1 - 1 / (m : ℝ)) (1 - (1 - α) / ((m - 1 : ℕ) : ℝ))) ∧
    -- (2) Exact Borel probability attainment of BOTH branches (switching at `α = 1 / m`)!
    (∃ μ_m : MeasureTheory.Measure UnitAddCircle, MeasureTheory.IsProbabilityMeasure μ_m ∧
      twoThresholdMetricEnergy s t α μ_m = 1 - 1 / (m : ℝ)) ∧
    (∃ μ_2k : MeasureTheory.Measure UnitAddCircle, MeasureTheory.IsProbabilityMeasure μ_2k ∧
      twoThresholdMetricEnergy s t α μ_2k = 1 - (1 - α) / ((m - 1 : ℕ) : ℝ)) ∧
    ((α ≤ 1 / (m : ℝ) → 1 - (1 - α) / ((m - 1 : ℕ) : ℝ) ≤ 1 - 1 / (m : ℝ)) ∧
     (1 / (m : ℝ) ≤ α → 1 - 1 / (m : ℝ) ≤ 1 - (1 - α) / ((m - 1 : ℕ) : ℝ))) := by
  intro m s t
  have hm5 : 5 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    have h0 : 0 < m - 1 := by omega
    exact Nat.cast_pos.mpr h0
  have hm1_eq : ((m - 1 : ℕ) : ℝ) = (2 * k : ℝ) := by
    have : m - 1 = 2 * k := by omega
    rw [this]; push_cast; ring
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have ht_lt_half : t < 1 / 2 := by
    dsimp [t]; have hm_eq : (m : ℝ) = 2 * (k : ℝ) + 1 := by push_cast [m]; ring
    rw [hm_eq] at hε_hi ⊢
    have hden : 0 < 2 * (k : ℝ) + 1 := by positivity
    have : (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / (2 * (2 * (k : ℝ) + 1)) = 1 / 2 := by
      field_simp [hden.ne']
    linarith
  have hst : s ≤ t := by
    dsimp [s, t]
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hle : 1 / (m : ℝ) ≤ (k : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right h1 hm_pos.le
    linarith
  have h2ts : 1 < 2 * t + s := by
    dsimp [s, t]; have hm_eq : (m : ℝ) = 2 * (k : ℝ) + 1 := by push_cast [m]; ring
    have hsum1 : 2 * ((k : ℝ) / (m : ℝ)) + 1 / (m : ℝ) = 1 := by
      rw [hm_eq]; field_simp [(show (0 : ℝ) < 2 * (k : ℝ) + 1 by positivity).ne']
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Finite `s`-separated upper bound
    intro n x w hsep hw hsum
    -- Pigeonhole on the `m` raw half-open arcs `rawBin m j` (`j : Fin m`):
    -- each bin has diameter `< 1 / m = s`, so at most ONE `x i` can land in each `rawBin m j`!
    let binOf : Fin n → Fin m := fun i =>
      ⟨Nat.floor ((m : ℝ) * liftIco (x i)), by
        have hlt : (m : ℝ) * liftIco (x i) < (m : ℝ) := by
          have := (liftIco_mem_Ico' (x i)).2; nlinarith
        exact (Nat.floor_lt (mul_nonneg hm_pos.le (liftIco_mem_Ico' (x i)).1)).mpr hlt⟩
    have hmem_bin : ∀ i : Fin n, liftIco (x i) ∈ Set.Ico (((binOf i).val : ℝ) / (m : ℝ))
        ((((binOf i).val + 1 : ℕ) : ℝ) / (m : ℝ)) := fun i => by
      have hnn : 0 ≤ (m : ℝ) * liftIco (x i) := mul_nonneg hm_pos.le (liftIco_mem_Ico' (x i)).1
      constructor
      · rw [div_le_iff₀ hm_pos]; dsimp [binOf]; linarith [Nat.floor_le hnn]
      · rw [lt_div_iff₀ hm_pos]; dsimp [binOf]; push_cast; linarith [Nat.lt_floor_add_one ((m : ℝ) * liftIco (x i))]
    have hbin_inj : Function.Injective binOf := fun i j heq => by
      by_contra hne
      have hi := hmem_bin i; have hj := hmem_bin j; rw [heq] at hi
      have hstep_b : (((binOf j).val + 1 : ℕ) : ℝ) / (m : ℝ) =
          ((binOf j).val : ℝ) / (m : ℝ) + 1 / (m : ℝ) := by push_cast; ring
      have habs : |liftIco (x i) - liftIco (x j)| < 1 / (m : ℝ) := by
        rw [abs_lt]; constructor <;> linarith [hi.1, hi.2, hj.1, hj.2, hstep_b]
      have hdist_le : dist (x i) (x j) ≤ |liftIco (x i) - liftIco (x j)| := by
        conv_lhs => rw [← coeC_liftIco' (x i), ← coeC_liftIco' (x j), dist_eq_norm]
        dsimp [coeC]; rw [← QuotientAddGroup.mk_sub]
        have hle_half : |liftIco (x i) - liftIco (x j)| ≤ |(1 : ℝ)| / 2 := by
          have hm5r : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
          have h1m : 1 / (m : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hm_pos two_pos]; linarith
          rw [abs_one]; linarith
        rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr hle_half]
      linarith [hsep i j hne]
    have hn_le_m : n ≤ m := by
      have := Fintype.card_le_of_injective binOf hbin_inj
      simpa using this
    refine ⟨hn_le_m, ?_⟩
    -- Build the discrete Borel probability measure `μ := ∑ w_i δ_{x_i}` to apply `circle_twoThreshold_collapse`!
    let μ : MeasureTheory.Measure UnitAddCircle :=
      MeasureTheory.Measure.sum (fun i : Fin n => ENNReal.ofReal (w i) • MeasureTheory.Measure.dirac (x i))
    have hμ_apply : ∀ {A : Set UnitAddCircle}, MeasurableSet A →
        μ A = ∑ i : Fin n, ENNReal.ofReal (w i) * A.indicator (1 : UnitAddCircle → ENNReal) (x i) := fun hA => by
      unfold μ; rw [MeasureTheory.Measure.sum_apply _ hA, tsum_fintype]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply' _ hA]
    have hprob : MeasureTheory.IsProbabilityMeasure μ := by
      constructor
      rw [hμ_apply MeasurableSet.univ]
      simp only [Set.indicator_univ, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hsum, ENNReal.ofReal_one]
    have hprod_eval : ∀ {E : Set (UnitAddCircle × UnitAddCircle)}, MeasurableSet E →
        (μ.prod μ E).toReal = ∑ i : Fin n, ∑ j : Fin n, if (x i, x j) ∈ E then w i * w j else 0 := fun {E} hE => by
      have hfin : ∀ j : Fin n, MeasureTheory.IsFiniteMeasure
          (ENNReal.ofReal (w j) • MeasureTheory.Measure.dirac (x j)) := fun j => by
        constructor; rw [smul_apply, smul_eq_mul, MeasureTheory.measure_univ, mul_one]
        exact ENNReal.ofReal_lt_top
      have hprod_eq : μ.prod μ = MeasureTheory.Measure.sum (fun i : Fin n =>
          MeasureTheory.Measure.sum (fun j : Fin n =>
            (ENNReal.ofReal (w i) * ENNReal.ofReal (w j)) • MeasureTheory.Measure.dirac (x i, x j))) := by
        unfold μ; rw [MeasureTheory.Measure.prod_sum_left]; congr 1; funext i
        rw [MeasureTheory.Measure.prod_sum_right]; congr 1; funext j
        rw [MeasureTheory.Measure.prod_smul_left]
        have hr : (MeasureTheory.Measure.dirac (x i)).prod
            (ENNReal.ofReal (w j) • MeasureTheory.Measure.dirac (x j)) =
            ENNReal.ofReal (w j) • (MeasureTheory.Measure.dirac (x i)).prod (MeasureTheory.Measure.dirac (x j)) := by
          ext S hS
          rw [MeasureTheory.Measure.prod_apply hS, smul_apply, MeasureTheory.Measure.prod_apply hS]
          simp [smul_eq_mul]
        rw [hr, smul_smul, MeasureTheory.Measure.dirac_prod_dirac]
      rw [hprod_eq, MeasureTheory.Measure.sum_apply _ hE, tsum_fintype]
      have hinner : ∀ i : Fin n,
          (MeasureTheory.Measure.sum (fun j : Fin n =>
            (ENNReal.ofReal (w i) * ENNReal.ofReal (w j)) • MeasureTheory.Measure.dirac (x i, x j))) E =
          ∑ j : Fin n, ENNReal.ofReal (if (x i, x j) ∈ E then w i * w j else 0) := fun i => by
        rw [MeasureTheory.Measure.sum_apply _ hE, tsum_fintype]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply' _ hE]
        by_cases hmem : (x i, x j) ∈ E
        · simp [hmem, ENNReal.ofReal_mul (hw i)]
        · simp [hmem]
      have hnonneg : ∀ i j : Fin n, 0 ≤ if (x i, x j) ∈ E then w i * w j else 0 := fun i j => by
        split_ifs <;> [exact mul_nonneg (hw i) (hw j); exact le_refl 0]
      simp_rw [hinner]
      have hinner2 : ∀ i : Fin n,
          (∑ j : Fin n, ENNReal.ofReal (if (x i, x j) ∈ E then w i * w j else 0)) =
          ENNReal.ofReal (∑ j : Fin n, if (x i, x j) ∈ E then w i * w j else 0) := fun i =>
        (ENNReal.ofReal_sum_of_nonneg fun j _ => hnonneg i j).symm
      simp_rw [hinner2]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hnonneg i j),
          ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnonneg i j)]
    have hEs : (μ.prod μ (distGeSet s)).toReal = 1 - ∑ i : Fin n, (w i) ^ 2 := by
      rw [hprod_eval (measurableSet_distGeSet' s)]
      have hfull : ∑ i : Fin n, ∑ j : Fin n, w i * w j = 1 := by rw [← Finset.sum_mul_sum, hsum, mul_one]
      have hpt : ∀ i j : Fin n, (if (x i, x j) ∈ distGeSet s then w i * w j else 0) =
          w i * w j - (if i = j then (w i) ^ 2 else 0) := fun i j => by
        by_cases hij : i = j
        · subst hij
          have hnot : ¬ (s ≤ dist (x i) (x i)) := by rw [dist_self]; linarith
          change (if s ≤ dist (x i) (x i) then w i * w i else 0) = _; simp only [hnot, ↓reduceIte, sq]; ring
        · have hmem : s ≤ dist (x i) (x j) := hsep i j hij
          change (if s ≤ dist (x i) (x j) then w i * w j else 0) = _; simp [hmem, hij]
      simp_rw [hpt, Finset.sum_sub_distrib]
      have hdiag : ∑ i : Fin n, ∑ j : Fin n, (if i = j then (w i) ^ 2 else 0) = ∑ i : Fin n, (w i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by simp
      linarith
    have hEt : (μ.prod μ (distGeSet t)).toReal =
        ∑ i : Fin n, ∑ j : Fin n, if t ≤ dist (x i) (x j) then w i * w j else 0 :=
      hprod_eval (measurableSet_distGeSet' t)
    by_cases hnm : n = m
    · -- Case `n = m`: `binOf` is a bijection `Fin m ≃ Fin m`!
      -- Show all `m` points have the EXACT same local offset `u0`, so `dist(x i, x j) ≤ k / m < t` for ALL `i, j`!
      have hbij : Function.Bijective binOf := (Fintype.bijective_iff_injective_and_card binOf).mpr ⟨hbin_inj, by simp [hnm]⟩
      let e := Equiv.ofBijective binOf hbij
      -- Local coordinate `u (j : Fin m) := m * liftIco (x (e.symm j)) - j.val ∈ [0, 1)`
      let u : Fin m → ℝ := fun j => (m : ℝ) * liftIco (x (e.symm j)) - (j.val : ℝ)
      have hu_mem : ∀ j : Fin m, u j ∈ Set.Ico (0 : ℝ) 1 := fun j => by
        have h := hmem_bin (e.symm j)
        have he : binOf (e.symm j) = j := e.apply_symm_apply j
        rw [he] at h
        dsimp [u]; constructor
        · have := (div_le_iff₀ hm_pos).mp h.1; linarith
        · have := (lt_div_iff₀ hm_pos).mp h.2; push_cast at this; linarith
      -- For every `j : Fin m`, the raw shift `+1` gives `u j ≤ u (j + 1 mod m)`!
      have hu_step : ∀ j : Fin m, u j ≤ u ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
        intro j
        let j1 : Fin m := ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩
        have hne_j : j ≠ j1 := fun h => by
          have hval : j.val = (j.val + 1) % m := congrArg Fin.val h
          by_cases hlast : j.val + 1 < m
          · rw [Nat.mod_eq_of_lt hlast] at hval; omega
          · have heq_m : j.val + 1 = m := by have := j.isLt; omega
            rw [heq_m, Nat.mod_self] at hval; omega
        have hne_idx : e.symm j ≠ e.symm j1 := fun h => hne_j (e.symm.injective h)
        have hs_le := hsep (e.symm j) (e.symm j1) hne_idx
        -- Compute `dist (x (e.symm j)) (x (e.symm j1))` directly in terms of `u j1 - u j`!
        have hl1 : liftIco (x (e.symm j)) = ((j.val : ℝ) + u j) / (m : ℝ) := by
          dsimp [u]; field_simp [hm_pos.ne']; ring
        have hl2 : liftIco (x (e.symm j1)) = ((j1.val : ℝ) + u j1) / (m : ℝ) := by
          dsimp [u]; field_simp [hm_pos.ne']; ring
        have hd_eq : dist (x (e.symm j)) (x (e.symm j1)) = (1 + u j1 - u j) / (m : ℝ) := by
          rw [← coeC_liftIco' (x (e.symm j)), ← coeC_liftIco' (x (e.symm j1)), dist_eq_norm]
          dsimp [coeC]; rw [← QuotientAddGroup.mk_sub, hl1, hl2]
          have hsub_mod : (((j.val : ℝ) + u j) / (m : ℝ) - ((j1.val : ℝ) + u j1) / (m : ℝ) : UnitAddCircle) =
              ((-(1 + u j1 - u j) / (m : ℝ) : ℝ) : UnitAddCircle) := by
            by_cases hlast : j.val + 1 < m
            · have hj1 : (j1.val : ℝ) = (j.val : ℝ) + 1 := by
                dsimp [j1]; rw [Nat.mod_eq_of_lt hlast]; push_cast; ring
              congr 1; rw [hj1]; field_simp [hm_pos.ne']; ring
            · rw [QuotientAddGroup.eq]
              have hj_val : (j.val : ℝ) = (m : ℝ) - 1 := by
                have hj_lt := j.isLt
                have hj_eq : j.val = m - 1 := by omega
                rw [hj_eq, Nat.cast_sub (by omega)]; norm_num
              have hj1 : (j1.val : ℝ) = 0 := by
                have heq_m : j.val + 1 = m := by have := j.isLt; omega
                dsimp [j1]; rw [heq_m, Nat.mod_self]; norm_num
              refine ⟨-1, ?_⟩
              simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_one]
              rw [hj_val, hj1]; field_simp [hm_pos.ne']; ring
          rw [hsub_mod]
          have hpos_d : 0 < (1 + u j1 - u j) / (m : ℝ) := div_pos (by linarith [(hu_mem j).2, (hu_mem j1).1]) hm_pos
          have hle_half : |-(1 + u j1 - u j) / (m : ℝ)| ≤ |(1 : ℝ)| / 2 := by
            rw [abs_one, neg_div, abs_neg, abs_of_pos hpos_d, div_le_div_iff₀ hm_pos two_pos]
            have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
            linarith [(hu_mem j).1, (hu_mem j1).2]
          rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr hle_half, neg_div, abs_neg, abs_of_pos hpos_d]
        rw [hd_eq] at hs_le; dsimp [s] at hs_le
        have := (div_le_div_iff_of_pos_right hm_pos).mp hs_le
        linarith
      -- Telescoping `u 0 ≤ u 1 ≤ ... ≤ u (m-1) ≤ u 0` forces `u j = u 0` for ALL `j : Fin m`!
      have hm_pos_n : 0 < m := by omega
      have hu_mono : ∀ (d : ℕ) (hd : d < m), u ⟨0, hm_pos_n⟩ ≤ u ⟨d, hd⟩ := fun d => by
        induction d with
        | zero => intro _; exact le_refl _
        | succ d ih =>
          intro hd
          have hd_lt : d < m := by omega
          have hstep := hu_step ⟨d, hd_lt⟩
          have heq : (⟨(d + 1) % m, Nat.mod_lt _ hm_pos_n⟩ : Fin m) = ⟨d + 1, hd⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hd)
          have hstep' : u ⟨d, hd_lt⟩ ≤ u ⟨d + 1, hd⟩ := by rwa [← congrArg u heq]
          exact le_trans (ih hd_lt) hstep'
      have hu_ge : ∀ (d : ℕ) (hd : d < m), u ⟨d, hd⟩ ≤ u ⟨0, hm_pos_n⟩ := fun d hd => by
        have hm1_lt : m - 1 < m := by omega
        have hstep := hu_step ⟨m - 1, hm1_lt⟩
        have heq : (⟨(m - 1 + 1) % m, Nat.mod_lt _ hm_pos_n⟩ : Fin m) = ⟨0, hm_pos_n⟩ :=
          Fin.ext (by dsimp only; rw [show m - 1 + 1 = m by omega, Nat.mod_self])
        have hstep' : u ⟨m - 1, hm1_lt⟩ ≤ u ⟨0, hm_pos_n⟩ := by rwa [← congrArg u heq]
        have hchain : ∀ (c : ℕ) (hc : d + c < m), u ⟨d, hd⟩ ≤ u ⟨d + c, hc⟩ := fun c => by
          induction c with
          | zero => intro _; exact le_refl _
          | succ c ihc =>
            intro hc
            have hdc : d + c < m := by omega
            have hst := hu_step ⟨d + c, hdc⟩
            have hidx : (⟨(d + c + 1) % m, Nat.mod_lt _ hm_pos_n⟩ : Fin m) = ⟨d + (c + 1), hc⟩ :=
              Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega : d + c + 1 < m)]; omega)
            have hst' : u ⟨d + c, hdc⟩ ≤ u ⟨d + (c + 1), hc⟩ := by rwa [← congrArg u hidx]
            exact le_trans (ihc hdc) hst'
        have hto_last := hchain (m - 1 - d) (by omega)
        have hidx_last : (⟨d + (m - 1 - d), by omega⟩ : Fin m) = ⟨m - 1, hm1_lt⟩ := Fin.ext (by dsimp only; omega)
        have hto_last' : u ⟨d, hd⟩ ≤ u ⟨m - 1, hm1_lt⟩ := by rwa [← congrArg u hidx_last]
        exact le_trans hto_last' hstep'
      have hu_const : ∀ j : Fin m, u j = u ⟨0, hm_pos_n⟩ := fun j =>
        le_antisymm (hu_ge j.val j.isLt) (hu_mono j.val j.isLt)
      -- Therefore ALL pairwise distances lie in `{0, 1/m, ..., k/m} < t`, so the `t`-sum is `0`!
      have ht_zero : ∑ i : Fin n, ∑ j : Fin n, (if t ≤ dist (x i) (x j) then w i * w j else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        have hdist_le_km : dist (x i) (x j) ≤ (k : ℝ) / (m : ℝ) := by
          set bi := binOf i; set bj := binOf j
          have hei : e.symm bi = i := e.symm_apply_apply i
          have hej : e.symm bj = j := e.symm_apply_apply j
          have hli : liftIco (x i) = ((bi.val : ℝ) + u ⟨0, hm_pos_n⟩) / (m : ℝ) := by
            have hbi : (m : ℝ) * liftIco (x i) - (bi.val : ℝ) = u ⟨0, hm_pos_n⟩ := by
              have h := hu_const bi; change (m : ℝ) * liftIco (x (e.symm bi)) - (bi.val : ℝ) = _ at h
              rwa [hei] at h
            rw [eq_div_iff hm_pos.ne']; linarith
          have hlj : liftIco (x j) = ((bj.val : ℝ) + u ⟨0, hm_pos_n⟩) / (m : ℝ) := by
            have hbj : (m : ℝ) * liftIco (x j) - (bj.val : ℝ) = u ⟨0, hm_pos_n⟩ := by
              have h := hu_const bj; change (m : ℝ) * liftIco (x (e.symm bj)) - (bj.val : ℝ) = _ at h
              rwa [hej] at h
            rw [eq_div_iff hm_pos.ne']; linarith
          rw [← coeC_liftIco' (x i), ← coeC_liftIco' (x j), dist_eq_norm]
          dsimp [coeC]; rw [← QuotientAddGroup.mk_sub, hli, hlj]
          have hsub : ((bi.val : ℝ) + u ⟨0, hm_pos_n⟩) / (m : ℝ) - ((bj.val : ℝ) + u ⟨0, hm_pos_n⟩) / (m : ℝ) =
              (((bi.val : ℤ) - (bj.val : ℤ) : ℤ) : ℝ) / (m : ℝ) := by
            push_cast; field_simp [hm_pos.ne']; ring
          rw [hsub]
          set d : ℤ := (bi.val : ℤ) - (bj.val : ℤ)
          -- Either `|d| ≤ k`, or `|d ± m| ≤ k`!
          by_cases hd_le : |d| ≤ (k : ℤ)
          · have habs_le : |(d : ℝ) / (m : ℝ)| ≤ (k : ℝ) / (m : ℝ) := by
              rw [abs_div, abs_of_pos hm_pos]
              exact div_le_div_of_nonneg_right (by exact_mod_cast hd_le) hm_pos.le
            have hle_half : |(d : ℝ) / (m : ℝ)| ≤ |(1 : ℝ)| / 2 := by
              rw [abs_one]; exact le_trans habs_le (by linarith [ht_lt_half])
            rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr hle_half]
            exact habs_le
          · push Not at hd_le
            have hbi_lt : (bi.val : ℤ) < m := by exact_mod_cast bi.isLt
            have hbj_lt : (bj.val : ℤ) < m := by exact_mod_cast bj.isLt
            have hbi_nn : (0 : ℤ) ≤ bi.val := Int.natCast_nonneg _
            have hbj_nn : (0 : ℤ) ≤ bj.val := Int.natCast_nonneg _
            rcases le_or_gt 0 d with hd0 | hd0
            · have hshift : (((d : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) = ((((d - (m : ℤ) : ℤ) : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) := by
                rw [QuotientAddGroup.eq]; refine ⟨-1, ?_⟩
                simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_one]
                push_cast; field_simp [hm_pos.ne']; ring
              rw [hshift]
              have hdm : |(d - (m : ℤ))| ≤ (k : ℤ) := by
                have : (k : ℤ) < d := by rwa [abs_of_nonneg hd0] at hd_le
                have hm_z : (m : ℤ) = 2 * (k : ℤ) + 1 := by omega
                rw [abs_le]; omega
              have habs_le : |(((d - (m : ℤ) : ℤ) : ℝ) / (m : ℝ))| ≤ (k : ℝ) / (m : ℝ) := by
                rw [abs_div, abs_of_pos hm_pos]
                exact div_le_div_of_nonneg_right (by exact_mod_cast hdm) hm_pos.le
              have hle_half : |(((d - (m : ℤ) : ℤ) : ℝ) / (m : ℝ))| ≤ |(1 : ℝ)| / 2 := by
                rw [abs_one]; exact le_trans habs_le (by linarith [ht_lt_half])
              rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr hle_half]
              exact habs_le
            · have hshift : (((d : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) = ((((d + (m : ℤ) : ℤ) : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) := by
                rw [QuotientAddGroup.eq]; refine ⟨1, ?_⟩
                simp only [zsmul_eq_mul, mul_one, Int.cast_one]
                push_cast; field_simp [hm_pos.ne']; ring
              rw [hshift]
              have hdm : |(d + (m : ℤ))| ≤ (k : ℤ) := by
                have : (k : ℤ) < -d := by rwa [abs_of_neg hd0] at hd_le
                have hm_z : (m : ℤ) = 2 * (k : ℤ) + 1 := by omega
                rw [abs_le]; omega
              have habs_le : |(((d + (m : ℤ) : ℤ) : ℝ) / (m : ℝ))| ≤ (k : ℝ) / (m : ℝ) := by
                rw [abs_div, abs_of_pos hm_pos]
                exact div_le_div_of_nonneg_right (by exact_mod_cast hdm) hm_pos.le
              have hle_half : |(((d + (m : ℤ) : ℤ) : ℝ) / (m : ℝ))| ≤ |(1 : ℝ)| / 2 := by
                rw [abs_one]; exact le_trans habs_le (by linarith [ht_lt_half])
              rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr hle_half]
              exact habs_le
        have hnot : ¬ (t ≤ dist (x i) (x j)) := by dsimp [t]; linarith
        simp [hnot]
      rw [ht_zero, mul_zero, add_zero]
      have hCS : (∑ i : Fin n, w i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (w i) ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ => (1 : ℝ)) w
        simpa [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul] using h
      have hnm_r : (n : ℝ) = (m : ℝ) := by exact_mod_cast hnm
      rw [hsum, hnm_r] at hCS
      have hsq_ge : 1 / (m : ℝ) ≤ ∑ i : Fin n, (w i) ^ 2 := (div_le_iff₀ hm_pos).mpr (by linarith)
      exact le_trans (by linarith) (le_max_left _ _)
    · -- Case `n ≤ m - 1`: `I_α = (1 - α) I_0 + α I_1 ≤ (1 - α)(1 - 1/(m-1)) + α * 1` via `circle_twoThreshold_collapse`!
      have hn_le : n ≤ m - 1 := by omega
      have hI1 : twoThresholdMetricEnergy s t 1 μ ≤ 1 := by
        have hcol := circle_twoThreshold_collapse μ hst h2ts (le_refl (1 : ℝ))
        linarith
      unfold twoThresholdMetricEnergy at hI1
      rw [hEs, hEt, one_mul] at hI1
      have hCS : (∑ i : Fin n, w i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (w i) ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ => (1 : ℝ)) w
        simpa [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul] using h
      rw [hsum] at hCS
      have hn_le_r : (n : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hn_le
      have hsq_ge : 1 / ((m - 1 : ℕ) : ℝ) ≤ ∑ i : Fin n, (w i) ^ 2 := by
        rw [div_le_iff₀ hm1_pos]
        have hsq_nn : 0 ≤ ∑ i : Fin n, (w i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        nlinarith
      have hI0 : 1 - ∑ i : Fin n, (w i) ^ 2 ≤ 1 - 1 / ((m - 1 : ℕ) : ℝ) := by linarith
      have hcomb : (1 - ∑ i : Fin n, (w i) ^ 2) +
          α * (∑ i : Fin n, ∑ j : Fin n, if t ≤ dist (x i) (x j) then w i * w j else 0) =
          (1 - α) * (1 - ∑ i : Fin n, (w i) ^ 2) +
          α * ((1 - ∑ i : Fin n, (w i) ^ 2) +
            ∑ i : Fin n, ∑ j : Fin n, if t ≤ dist (x i) (x j) then w i * w j else 0) := by ring
      have hbd : (1 - ∑ i : Fin n, (w i) ^ 2) +
          α * (∑ i : Fin n, ∑ j : Fin n, if t ≤ dist (x i) (x j) then w i * w j else 0) ≤
          1 - (1 - α) / ((m - 1 : ℕ) : ℝ) := by
        rw [hcomb]
        have h1 : (1 - α) * (1 - ∑ i : Fin n, (w i) ^ 2) ≤ (1 - α) * (1 - 1 / ((m - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hI0 (by linarith)
        have h2 : α * ((1 - ∑ i : Fin n, (w i) ^ 2) +
            ∑ i : Fin n, ∑ j : Fin n, if t ≤ dist (x i) (x j) then w i * w j else 0) ≤ α * 1 :=
          mul_le_mul_of_nonneg_left hI1 hα0.le
        have halg : (1 - α) * (1 - 1 / ((m - 1 : ℕ) : ℝ)) + α * 1 = 1 - (1 - α) / ((m - 1 : ℕ) : ℝ) := by
          field_simp [hm1_pos.ne']; ring
        linarith
      exact le_trans hbd (le_max_right _ _)
  · -- (2a) Regular `m`-gon attains `1 - 1 / m` (no pair reaches `t = k / m + ε`!)
    let w : Fin m → ℝ := fun _ => 1 / (m : ℝ)
    let μ := starAtomicMeasure k 0 w
    have hw_nn : ∀ l : Fin m, 0 ≤ w l := fun _ => by dsimp [w]; positivity
    have hw_sum : ∑ l : Fin m, w l = 1 := by
      dsimp [w]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne']
    have hatt := starAtomicMeasure_attains k hk ⟨le_refl 0, zero_lt_one⟩ α w hw_nn hw_sum
    have hprob : MeasureTheory.IsProbabilityMeasure μ := hatt.1
    refine ⟨μ, hprob, ?_⟩
    -- Evaluate `twoThresholdMetricEnergy s t α μ`: `s`-term equals `1 - 1/m` and `t`-term equals `0`!
    have hprod_eval : ∀ {E : Set (UnitAddCircle × UnitAddCircle)}, MeasurableSet E →
        (μ.prod μ E).toReal = ∑ l1 : Fin m, ∑ l2 : Fin m,
          if (starPt k 0 l1, starPt k 0 l2) ∈ E then w l1 * w l2 else 0 := fun {E} hE => by
      have hfin : ∀ l : Fin m, MeasureTheory.IsFiniteMeasure
          (ENNReal.ofReal (w l) • MeasureTheory.Measure.dirac (starPt k 0 l)) := fun l => by
        constructor; rw [smul_apply, smul_eq_mul, MeasureTheory.measure_univ, mul_one]
        exact ENNReal.ofReal_lt_top
      have hprod_eq : μ.prod μ = MeasureTheory.Measure.sum (fun l1 : Fin m =>
          MeasureTheory.Measure.sum (fun l2 : Fin m =>
            (ENNReal.ofReal (w l1) * ENNReal.ofReal (w l2)) •
              MeasureTheory.Measure.dirac (starPt k 0 l1, starPt k 0 l2))) := by
        unfold μ starAtomicMeasure; rw [MeasureTheory.Measure.prod_sum_left]; congr 1; funext l1
        rw [MeasureTheory.Measure.prod_sum_right]; congr 1; funext l2
        rw [MeasureTheory.Measure.prod_smul_left]
        have hr : (MeasureTheory.Measure.dirac (starPt k 0 l1)).prod
            (ENNReal.ofReal (w l2) • MeasureTheory.Measure.dirac (starPt k 0 l2)) =
            ENNReal.ofReal (w l2) •
              (MeasureTheory.Measure.dirac (starPt k 0 l1)).prod (MeasureTheory.Measure.dirac (starPt k 0 l2)) := by
          ext S hS
          rw [MeasureTheory.Measure.prod_apply hS, smul_apply, MeasureTheory.Measure.prod_apply hS]
          simp [smul_eq_mul]
        rw [hr, smul_smul, MeasureTheory.Measure.dirac_prod_dirac]
      rw [hprod_eq, MeasureTheory.Measure.sum_apply _ hE, tsum_fintype]
      have hinner : ∀ l1 : Fin m,
          (MeasureTheory.Measure.sum (fun l2 : Fin m =>
            (ENNReal.ofReal (w l1) * ENNReal.ofReal (w l2)) •
              MeasureTheory.Measure.dirac (starPt k 0 l1, starPt k 0 l2))) E =
          ∑ l2 : Fin m, ENNReal.ofReal (if (starPt k 0 l1, starPt k 0 l2) ∈ E then w l1 * w l2 else 0) := fun l1 => by
        rw [MeasureTheory.Measure.sum_apply _ hE, tsum_fintype]
        refine Finset.sum_congr rfl fun l2 _ => ?_
        rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply' _ hE]
        by_cases hmem : (starPt k 0 l1, starPt k 0 l2) ∈ E
        · simp [hmem, ENNReal.ofReal_mul (hw_nn l1)]
        · simp [hmem]
      have hnonneg : ∀ l1 l2 : Fin m, 0 ≤ if (starPt k 0 l1, starPt k 0 l2) ∈ E then w l1 * w l2 else 0 := fun l1 l2 => by
        split_ifs <;> [exact mul_nonneg (hw_nn l1) (hw_nn l2); exact le_refl 0]
      simp_rw [hinner]
      have hinner2 : ∀ l1 : Fin m,
          (∑ l2 : Fin m, ENNReal.ofReal (if (starPt k 0 l1, starPt k 0 l2) ∈ E then w l1 * w l2 else 0)) =
          ENNReal.ofReal (∑ l2 : Fin m, if (starPt k 0 l1, starPt k 0 l2) ∈ E then w l1 * w l2 else 0) := fun l1 =>
        (ENNReal.ofReal_sum_of_nonneg fun l2 _ => hnonneg l1 l2).symm
      simp_rw [hinner2]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun l1 _ => Finset.sum_nonneg fun l2 _ => hnonneg l1 l2),
          ENNReal.toReal_ofReal (Finset.sum_nonneg fun l1 _ => Finset.sum_nonneg fun l2 _ => hnonneg l1 l2)]
    have hEs : (μ.prod μ (distGeSet s)).toReal = 1 - 1 / (m : ℝ) := by
      have h0 := starAtomicMeasure_attains k hk ⟨le_refl 0, zero_lt_one⟩ 0 w hw_nn hw_sum
      have hval := h0.2.2
      unfold twoThresholdMetricEnergy F_cycle at hval
      simp only [zero_mul, add_zero] at hval
      rw [hval]
      have hsq : ∑ l : Fin m, (w l) ^ 2 = 1 / (m : ℝ) := by
        dsimp [w]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm_pos.ne']
      linarith
    have hEt : (μ.prod μ (distGeSet t)).toReal = 0 := by
      rw [hprod_eval (measurableSet_distGeSet' t)]
      refine Finset.sum_eq_zero fun l1 _ => Finset.sum_eq_zero fun l2 _ => ?_
      have hdist_le : dist (starPt k 0 l1) (starPt k 0 l2) ≤ (k : ℝ) / (m : ℝ) := by
        unfold starPt; dsimp [coeC]; rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
        have hsub : (((starIdx k l1).val : ℝ) + 0) / (m : ℝ) - (((starIdx k l2).val : ℝ) + 0) / (m : ℝ) =
            ((((starIdx k l1).val : ℤ) - ((starIdx k l2).val : ℤ) : ℤ) : ℝ) / (m : ℝ) := by
          push_cast; field_simp [hm_pos.ne']; ring
        rw [hsub]
        set d : ℤ := ((starIdx k l1).val : ℤ) - ((starIdx k l2).val : ℤ)
        by_cases hd_le : |d| ≤ (k : ℤ)
        · have habs : |(d : ℝ) / (m : ℝ)| ≤ (k : ℝ) / (m : ℝ) := by
            rw [abs_div, abs_of_pos hm_pos]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hd_le) hm_pos.le
          have hhalf : |(d : ℝ) / (m : ℝ)| ≤ |(1 : ℝ)| / 2 := by
            rw [abs_one]; exact le_trans habs (by linarith [ht_lt_half])
          rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr hhalf]; exact habs
        · push Not at hd_le
          have h1lt : ((starIdx k l1).val : ℤ) < m := by exact_mod_cast (starIdx k l1).isLt
          have h2lt : ((starIdx k l2).val : ℤ) < m := by exact_mod_cast (starIdx k l2).isLt
          have h1nn : (0 : ℤ) ≤ (starIdx k l1).val := Int.natCast_nonneg _
          have h2nn : (0 : ℤ) ≤ (starIdx k l2).val := Int.natCast_nonneg _
          rcases le_or_gt 0 d with hd0 | hd0
          · have hsh : (((d : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) = ((((d - (m : ℤ) : ℤ) : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) := by
              rw [QuotientAddGroup.eq]; refine ⟨-1, ?_⟩
              simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_one]; push_cast; field_simp [hm_pos.ne']; ring
            rw [hsh]
            have hdm : |d - (m : ℤ)| ≤ (k : ℤ) := by
              have : (k : ℤ) < d := by rwa [abs_of_nonneg hd0] at hd_le
              have : (m : ℤ) = 2 * (k : ℤ) + 1 := by omega
              rw [abs_le]; omega
            have habs : |(((d - (m : ℤ) : ℤ) : ℝ) / (m : ℝ))| ≤ (k : ℝ) / (m : ℝ) := by
              rw [abs_div, abs_of_pos hm_pos]
              exact div_le_div_of_nonneg_right (by exact_mod_cast hdm) hm_pos.le
            have hhalf : |(((d - (m : ℤ) : ℤ) : ℝ) / (m : ℝ))| ≤ |(1 : ℝ)| / 2 := by
              rw [abs_one]; exact le_trans habs (by linarith [ht_lt_half])
            rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr hhalf]; exact habs
          · have hsh : (((d : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) = ((((d + (m : ℤ) : ℤ) : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) := by
              rw [QuotientAddGroup.eq]; refine ⟨1, ?_⟩
              simp only [zsmul_eq_mul, mul_one, Int.cast_one]; push_cast; field_simp [hm_pos.ne']; ring
            rw [hsh]
            have hdm : |d + (m : ℤ)| ≤ (k : ℤ) := by
              have : (k : ℤ) < -d := by rwa [abs_of_neg hd0] at hd_le
              have : (m : ℤ) = 2 * (k : ℤ) + 1 := by omega
              rw [abs_le]; omega
            have habs : |(((d + (m : ℤ) : ℤ) : ℝ) / (m : ℝ))| ≤ (k : ℝ) / (m : ℝ) := by
              rw [abs_div, abs_of_pos hm_pos]
              exact div_le_div_of_nonneg_right (by exact_mod_cast hdm) hm_pos.le
            have hhalf : |(((d + (m : ℤ) : ℤ) : ℝ) / (m : ℝ))| ≤ |(1 : ℝ)| / 2 := by
              rw [abs_one]; exact le_trans habs (by linarith [ht_lt_half])
            rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr hhalf]; exact habs
      have hnot : (starPt k 0 l1, starPt k 0 l2) ∉ distGeSet t := by
        change ¬ (t ≤ dist _ _); dsimp [t]; linarith
      simp [hnot]
    unfold twoThresholdMetricEnergy; rw [hEs, hEt]; ring
  · -- (2b) Regular `(2k)`-gon attains `(2k - 1 + α) / (2k) = 1 - (1 - α) / (m - 1)` directly via `circle_regular_evenGon_beats_half`!
    obtain ⟨μ, hprob, hval, _⟩ := circle_regular_evenGon_beats_half k hk hε0 hε_hi hα1
    refine ⟨μ, hprob, ?_⟩
    rw [hval, hm1_eq]
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    field_simp [h2k_pos.ne']; ring
  · -- (2c) Exact crossover at `α = 1 / m`!
    have hdiff : (1 - 1 / (m : ℝ)) - (1 - (1 - α) / ((m - 1 : ℕ) : ℝ)) =
        (1 - (m : ℝ) * α) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
      have hm1_r : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_sub (by omega)
      rw [hm1_r]; field_simp [hm_pos.ne', (show (m : ℝ) - 1 ≠ 0 by linarith [show (5 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm5])]
      ring
    have hden : 0 < (m : ℝ) * ((m - 1 : ℕ) : ℝ) := mul_pos hm_pos hm1_pos
    constructor
    · intro hle
      have h1 : (m : ℝ) * α ≤ 1 := by rwa [le_div_iff₀ hm_pos, mul_comm] at hle
      have hnn : 0 ≤ (1 - (m : ℝ) * α) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) := div_nonneg (by linarith) hden.le
      linarith
    · intro hge
      have h1 : 1 ≤ (m : ℝ) * α := by rwa [div_le_iff₀ hm_pos, mul_comm] at hge
      have hnp : (1 - (m : ℝ) * α) / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
      linarith

end TheoremataNoctis.T02
