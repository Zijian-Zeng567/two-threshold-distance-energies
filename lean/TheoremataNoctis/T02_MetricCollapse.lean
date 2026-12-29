import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Theoremata Noctis — T02 Module 1: Universal Metric-Space Two-Threshold Collapse
## Abstract Measure-Space Two-Relation Mantel–Friendship Inequality (`A ∘ A ⊆ B ⇒ ∬ A ≤ ∬ B`),
## General `PseudoMetricSpace` & Antipodal-Space Collapse (Abstractly Covers Geodesic `S^d`, `S^1`, `[0, 1]`),
## Exact Sharpness Threshold `α_0(m, ε) ≡ 1` for Odd-Commensurate Perturbations on `UnitAddCircle`,
## Energy Drop `> 1/8`, and Atomless Two-Arc Maximizer Shattering Atomic Rigidity Past `2t + s = 1`

Attribution: At `s = t` (`B = Aᶜ`), `two_relation_triangle_free_half` recovers the continuous
Mantel / Sidorenko (1982/1983) bound `≤ 1/2`, and the 4-line AM–GM–Tonelli mechanism is the
measure-theoretic analogue of Feld's Friendship Paradox (1991) combined with `N_A(y) ⊆ N_B(x)`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, standard axioms only.
-/

namespace TheoremataNoctis.T02

open MeasureTheory Set
open scoped BigOperators ENNReal Classical

/-! =========================================================================
    PART 1: ABSTRACT MEASURE-SPACE TWO-RELATION MANTEL–FRIENDSHIP INEQUALITY
    ========================================================================= -/

private lemma ennreal_two_le_div_add_div {a b : ℝ≥0∞} (ha0 : a ≠ 0) (haT : a ≠ ⊤)
    (hb0 : b ≠ 0) (hbT : b ≠ ⊤) : (2 : ℝ≥0∞) ≤ b / a + a / b := by
  have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0 haT
  have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb0 hbT
  have hreal : (2 : ℝ) ≤ b.toReal / a.toReal + a.toReal / b.toReal := by
    have hsq : 0 ≤ (a.toReal - b.toReal) ^ 2 := sq_nonneg _
    have hmul : 2 * (a.toReal * b.toReal) ≤ b.toReal ^ 2 + a.toReal ^ 2 := by nlinarith
    have hab : 0 < a.toReal * b.toReal := mul_pos ha_pos hb_pos
    rw [div_add_div _ _ ha_pos.ne' hb_pos.ne', le_div_iff₀ hab]
    linarith
  have h1 : ENNReal.ofReal (b.toReal / a.toReal) = b / a := by
    rw [ENNReal.ofReal_div_of_pos ha_pos, ENNReal.ofReal_toReal hbT, ENNReal.ofReal_toReal haT]
  have h2 : ENNReal.ofReal (a.toReal / b.toReal) = a / b := by
    rw [ENNReal.ofReal_div_of_pos hb_pos, ENNReal.ofReal_toReal haT, ENNReal.ofReal_toReal hbT]
  calc
    (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    _ ≤ ENNReal.ofReal (b.toReal / a.toReal + a.toReal / b.toReal) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (b.toReal / a.toReal) + ENNReal.ofReal (a.toReal / b.toReal) :=
        ENNReal.ofReal_add (div_nonneg hb_pos.le ha_pos.le) (div_nonneg ha_pos.le hb_pos.le)
    _ = b / a + a / b := by rw [h1, h2]

/-- **Theorem T02-A1 (Abstract Measure-Space Two-Relation Mantel–Friendship Inequality)**:
    On ANY finite measure space `(X, μ)`, if `A, B ⊆ X × X` are measurable, `A` is symmetric,
    and every 2-path in `A` lands in `B` (`(x, y) ∈ A → (y, z) ∈ A → (x, z) ∈ B`), then
      `μ.prod μ A ≤ μ.prod μ B`. -/
theorem two_relation_mantel_friendship {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    {A B : Set (X × X)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAsym : ∀ x y, (x, y) ∈ A → (y, x) ∈ A)
    (hAB : ∀ x y z, (x, y) ∈ A → (y, z) ∈ A → (x, z) ∈ B) :
    μ.prod μ A ≤ μ.prod μ B := by
  let indA : X × X → ℝ≥0∞ := A.indicator 1
  let indB : X × X → ℝ≥0∞ := B.indicator 1
  have hindA_meas : Measurable indA := measurable_const.indicator hA
  have hindB_meas : Measurable indB := measurable_const.indicator hB
  let f : X → ℝ≥0∞ := fun x => ∫⁻ y, indA (x, y) ∂μ
  let g : X → ℝ≥0∞ := fun x => ∫⁻ z, indB (x, z) ∂μ
  have hf_meas : Measurable f := hindA_meas.lintegral_prod_right'
  have hf_lt_top : ∀ x, f x ≠ ⊤ := fun x => by
    have hle : f x ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂μ :=
      lintegral_mono fun y => by
        dsimp [indA]; by_cases h : (x, y) ∈ A <;> simp [h]
    rw [lintegral_const, one_mul] at hle
    exact ne_top_of_le_ne_top (measure_ne_top μ Set.univ) hle
  have hA_eq : μ.prod μ A = ∫⁻ x, ∫⁻ y, indA (x, y) ∂μ ∂μ := by
    rw [← lintegral_indicator_one hA]
    exact lintegral_prod indA hindA_meas.aemeasurable
  have hB_eq : μ.prod μ B = ∫⁻ x, g x ∂μ := by
    rw [← lintegral_indicator_one hB]
    exact lintegral_prod indB hindB_meas.aemeasurable
  have hAsym_ind : ∀ x y, indA (x, y) = indA (y, x) := fun x y => by
    dsimp [indA]
    by_cases h : (x, y) ∈ A
    · simp [h, hAsym x y h]
    · have h' : (y, x) ∉ A := fun hyx => h (hAsym y x hyx)
      simp [h, h']
  -- Key inclusion: `(x, y) ∈ A → f y ≤ g x`.
  have hfg : ∀ x y, (x, y) ∈ A → f y ≤ g x := fun x y hxy =>
    lintegral_mono fun z => by
      dsimp [indA, indB]
      by_cases hyz : (y, z) ∈ A
      · simp [hyz, hAB x y z hxy hyz]
      · simp [hyz]
  -- Define masked kernel on `E × E` where `E = {x | f x ≠ 0}`.
  let E : Set X := {x | f x ≠ 0}
  have hE_meas : MeasurableSet E := (hf_meas (measurableSet_singleton 0)).compl
  let K : X × X → ℝ≥0∞ := fun p => if p.1 ∈ E ∧ p.2 ∈ E then indA p else 0
  have hK_meas : Measurable K :=
    Measurable.ite ((measurable_fst hE_meas).inter (measurable_snd hE_meas))
      hindA_meas measurable_const
  -- Exact equality `μ.prod μ A = ∫⁻ x, ∫⁻ y, K (x, y) ∂μ ∂μ` via 2-step masking + swap!
  have hA_eq_K : μ.prod μ A = ∫⁻ x, ∫⁻ y, K (x, y) ∂μ ∂μ := by
    let K1 : X × X → ℝ≥0∞ := fun p => if p.1 ∈ E then indA p else 0
    have hK1_meas : Measurable K1 :=
      Measurable.ite (measurable_fst hE_meas) hindA_meas measurable_const
    have hstep1 : ∫⁻ x, ∫⁻ y, indA (x, y) ∂μ ∂μ = ∫⁻ x, ∫⁻ y, K1 (x, y) ∂μ ∂μ := by
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ E
      · simp [K1, hx]
      · have hfx0 : f x = 0 := by dsimp [E] at hx; push Not at hx; exact hx
        simp [K1, hx, show ∫⁻ y, indA (x, y) ∂μ = 0 from hfx0]
    have hstep2 : ∫⁻ y, ∫⁻ x, K1 (x, y) ∂μ ∂μ = ∫⁻ y, ∫⁻ x, K (x, y) ∂μ ∂μ := by
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ E
      · refine lintegral_congr fun x => ?_; dsimp [K1, K]; simp [hy]
      · have hfy0 : f y = 0 := by dsimp [E] at hy; push Not at hy; exact hy
        have hlhs0 : ∫⁻ x, K1 (x, y) ∂μ = 0 := by
          refine le_antisymm ?_ bot_le
          calc
            ∫⁻ x, K1 (x, y) ∂μ ≤ ∫⁻ x, indA (x, y) ∂μ :=
              lintegral_mono fun x => by dsimp [K1]; split_ifs <;> simp
            _ = ∫⁻ x, indA (y, x) ∂μ := lintegral_congr fun x => hAsym_ind x y
            _ = f y := rfl
            _ = 0 := hfy0
        have hrhs0 : ∫⁻ x, K (x, y) ∂μ = 0 := by simp [K, hy]
        rw [hlhs0, hrhs0]
    rw [hA_eq, hstep1, lintegral_lintegral_swap hK1_meas.aemeasurable, hstep2,
        ← lintegral_lintegral_swap hK_meas.aemeasurable]
  -- Pointwise AM–GM: `2 * K (x, y) ≤ W (x, y) + W (y, x)` where `W (x, y) = K (x, y) * (f y / f x)`.
  let W : X × X → ℝ≥0∞ := fun p => K p * (f p.2 / f p.1)
  have hW_meas : Measurable W :=
    hK_meas.mul ((hf_meas.comp measurable_snd).div (hf_meas.comp measurable_fst))
  have hW_swap : ∫⁻ x, ∫⁻ y, W (y, x) ∂μ ∂μ = ∫⁻ x, ∫⁻ y, W (x, y) ∂μ ∂μ := by
    have hmeas_sw : Measurable (fun p : X × X => W (p.2, p.1)) :=
      hW_meas.comp measurable_swap
    rw [lintegral_lintegral_swap hmeas_sw.aemeasurable]
  have h2K_le : 2 * ∫⁻ x, ∫⁻ y, K (x, y) ∂μ ∂μ ≤ 2 * ∫⁻ x, ∫⁻ y, W (x, y) ∂μ ∂μ := by
    rw [← lintegral_const_mul 2 (hK_meas.lintegral_prod_right')]
    have h2in : ∀ x, 2 * ∫⁻ y, K (x, y) ∂μ = ∫⁻ y, 2 * K (x, y) ∂μ := fun x =>
      (lintegral_const_mul 2 (hK_meas.comp measurable_prodMk_left)).symm
    simp_rw [h2in]
    have hamgm : ∀ x y, 2 * K (x, y) ≤ W (x, y) + W (y, x) := fun x y => by
      dsimp [W, K]
      by_cases hxy : x ∈ E ∧ y ∈ E
      · simp only [hxy, and_self, ↓reduceIte]
        rw [hAsym_ind y x, ← mul_add, mul_comm (2 : ℝ≥0∞)]
        exact mul_le_mul_right (ennreal_two_le_div_add_div hxy.1 (hf_lt_top x) hxy.2 (hf_lt_top y)) _
      · have hyx : ¬ (y ∈ E ∧ x ∈ E) := fun h => hxy ⟨h.2, h.1⟩
        simp [hxy, hyx]
    calc
      ∫⁻ x, ∫⁻ y, 2 * K (x, y) ∂μ ∂μ
          ≤ ∫⁻ x, ∫⁻ y, (W (x, y) + W (y, x)) ∂μ ∂μ :=
            lintegral_mono fun x => lintegral_mono fun y => hamgm x y
      _ = (∫⁻ x, ∫⁻ y, W (x, y) ∂μ ∂μ) + (∫⁻ x, ∫⁻ y, W (y, x) ∂μ ∂μ) := by
            have h1 : ∀ x, ∫⁻ y, (W (x, y) + W (y, x)) ∂μ =
                (∫⁻ y, W (x, y) ∂μ) + (∫⁻ y, W (y, x) ∂μ) := fun x =>
              lintegral_add_left (hW_meas.comp measurable_prodMk_left) _
            simp_rw [h1]
            exact lintegral_add_left (hW_meas.lintegral_prod_right') _
      _ = 2 * ∫⁻ x, ∫⁻ y, W (x, y) ∂μ ∂μ := by rw [hW_swap, two_mul]
  -- Bound `∫⁻ y, W (x, y) ∂μ ≤ g x` pointwise using `(x, y) ∈ A → f y ≤ g x`!
  have hW_le_B : ∫⁻ x, ∫⁻ y, W (x, y) ∂μ ∂μ ≤ μ.prod μ B := by
    rw [hB_eq]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ E
    · have hpw : ∀ y, W (x, y) ≤ indA (x, y) * (g x / f x) := fun y => by
        dsimp [W, K]
        by_cases hxy : x ∈ E ∧ y ∈ E
        · simp only [hxy]
          by_cases hAxy : (x, y) ∈ A
          · dsimp [indA]; simp only [hAxy, indicator_of_mem, Pi.one_apply, one_mul]
            exact ENNReal.div_le_div_right (hfg x y hAxy) (f x)
          · dsimp [indA]; simp [hAxy]
        · simp [hxy]
      calc
        ∫⁻ y, W (x, y) ∂μ ≤ ∫⁻ y, indA (x, y) * (g x / f x) ∂μ := lintegral_mono hpw
        _ = (∫⁻ y, indA (x, y) ∂μ) * (g x / f x) :=
            lintegral_mul_const _ (hindA_meas.comp measurable_prodMk_left)
        _ = f x * (g x / f x) := rfl
        _ = g x := ENNReal.mul_div_cancel hx (hf_lt_top x)
    · have hzero : ∀ y, W (x, y) = 0 := fun y => by
        dsimp [W, K]; simp [hx]
      simp [hzero]
  have h2le : 2 * μ.prod μ A ≤ 2 * μ.prod μ B :=
    calc
      2 * μ.prod μ A = 2 * ∫⁻ x, ∫⁻ y, K (x, y) ∂μ ∂μ := by rw [hA_eq_K]
      _ ≤ 2 * ∫⁻ x, ∫⁻ y, W (x, y) ∂μ ∂μ := h2K_le
      _ ≤ 2 * μ.prod μ B := mul_le_mul_right hW_le_B 2
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp h2le

/-- **Corollary T02-A2 (Continuous Mantel / Sidorenko Bound)**:
    On ANY probability space `(X, μ)`, if `A ⊆ X × X` is measurable, symmetric, and triangle-free
    (`(x, y) ∈ A → (y, z) ∈ A → (x, z) ∉ A`), then `μ.prod μ A ≤ 1 / 2`. -/
theorem two_relation_triangle_free_half {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {A : Set (X × X)} (hA : MeasurableSet A)
    (hAsym : ∀ x y, (x, y) ∈ A → (y, x) ∈ A)
    (hTF : ∀ x y z, (x, y) ∈ A → (y, z) ∈ A → (x, z) ∉ A) :
    μ.prod μ A ≤ (1 : ℝ≥0∞) / 2 := by
  have hle : μ.prod μ A ≤ μ.prod μ Aᶜ :=
    two_relation_mantel_friendship μ hA hA.compl hAsym hTF
  have hsum : μ.prod μ A + μ.prod μ Aᶜ = 1 := by
    rw [measure_add_measure_compl hA, measure_univ]
  have h2 : 2 * μ.prod μ A ≤ 1 := by
    calc
      2 * μ.prod μ A = μ.prod μ A + μ.prod μ A := two_mul _
      _ ≤ μ.prod μ A + μ.prod μ Aᶜ := add_le_add_right hle _
      _ = 1 := hsum
  exact (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
    (by rw [mul_comm]; exact h2)

/-! =========================================================================
    PART 2: UNIVERSAL `PseudoMetricSpace` & ANTIPODAL TWO-THRESHOLD COLLAPSE
    ========================================================================= -/

/-- Set of pairs in `X × X` at distance at least `r`. -/
def distGeSet {X : Type*} [PseudoMetricSpace X] (r : ℝ) : Set (X × X) :=
  {p : X × X | r ≤ dist p.1 p.2}

/-- General two-threshold distance energy on any metric measure space `(X, d, μ)`:
    `I_{s, t, α}(μ) = (μ ⊗ μ){d(x, y) ≥ s} + α · (μ ⊗ μ){d(x, y) ≥ t}`. -/
noncomputable def twoThresholdMetricEnergy {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (s t α : ℝ) (μ : Measure X) : ℝ :=
  (μ.prod μ (distGeSet s)).toReal + α * (μ.prod μ (distGeSet t)).toReal

/-- **Theorem T02-A3 (Universal `PseudoMetricSpace` Two-Threshold Collapse)**:
    On ANY `PseudoMetricSpace X` (with measurable `dist`) and ANY Borel probability measure `μ`,
    whenever `s ≤ t` and no `(t, t, s)`-triple exists (`t ≤ dist x y → t ≤ dist y z → dist x z < s`),
    for EVERY `α ≥ 1`:
      `twoThresholdMetricEnergy s t α μ ≤ (1 + α) / 2`. -/
theorem metric_twoThreshold_collapse {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (hdist : Measurable (fun p : X × X => dist p.1 p.2))
    (μ : Measure X) [IsProbabilityMeasure μ]
    {s t α : ℝ} (hst : s ≤ t) (hα : 1 ≤ α)
    (hno_triple : ∀ x y z : X, t ≤ dist x y → t ≤ dist y z → dist x z < s) :
    twoThresholdMetricEnergy s t α μ ≤ (1 + α) / 2 := by
  have hAs : MeasurableSet (distGeSet s) := hdist measurableSet_Ici
  have hAt : MeasurableSet (distGeSet t) := hdist measurableSet_Ici
  have hsym_t : ∀ x y : X, (x, y) ∈ distGeSet t → (y, x) ∈ distGeSet t := fun x y h => by
    change t ≤ dist y x; rw [dist_comm]; exact h
  -- Step 1: `μ.prod μ (distGeSet t) ≤ μ.prod μ (distGeSet s)ᶜ` ⇒ `I_{s,t,1}(μ) ≤ 1`.
  have h_ts : μ.prod μ (distGeSet t) ≤ μ.prod μ (distGeSet s)ᶜ :=
    two_relation_mantel_friendship μ hAt hAs.compl hsym_t fun x y z hxy hyz => by
      change ¬ (s ≤ dist x z); exact not_le_of_gt (hno_triple x y z hxy hyz)
  -- Step 2: `distGeSet t` is triangle-free (since `s ≤ t`) ⇒ `μ.prod μ (distGeSet t) ≤ 1 / 2`.
  have h_half : μ.prod μ (distGeSet t) ≤ (1 : ℝ≥0∞) / 2 :=
    two_relation_triangle_free_half μ hAt hsym_t fun x y z hxy hyz => by
      change ¬ (t ≤ dist x z)
      exact not_le_of_gt (lt_of_lt_of_le (hno_triple x y z hxy hyz) hst)
  have hfin_s : μ.prod μ (distGeSet s) ≠ ⊤ := measure_ne_top _ _
  have hfin_sc : μ.prod μ (distGeSet s)ᶜ ≠ ⊤ := measure_ne_top _ _
  have hfin_t : μ.prod μ (distGeSet t) ≠ ⊤ := measure_ne_top _ _
  have hsum_s : (μ.prod μ (distGeSet s)).toReal + (μ.prod μ (distGeSet s)ᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add hfin_s hfin_sc, measure_add_measure_compl hAs, measure_univ, ENNReal.toReal_one]
  have hts_real : (μ.prod μ (distGeSet t)).toReal ≤ (μ.prod μ (distGeSet s)ᶜ).toReal :=
    ENNReal.toReal_mono hfin_sc h_ts
  have hhalf_real : (μ.prod μ (distGeSet t)).toReal ≤ 1 / 2 := by
    have h := ENNReal.toReal_mono (by norm_num : ((1 : ℝ≥0∞) / 2) ≠ ⊤) h_half
    simpa using h
  unfold twoThresholdMetricEnergy
  nlinarith

/-- **Corollary T02-A4 (Universal Antipodal Metric-Space Collapse — Abstractly Covers Geodesic `S^d` & `S^1`)**:
    In ANY metric space `(X, d)` possessing an antipodal involution/map `ant : X → X` satisfying
    `∀ x y, dist x y + dist x (ant y) = D` (abstractly covering unit spheres `S^d` for all `d ≥ 1`
    with geodesic distance `D = π`, and `UnitAddCircle` with `D = 1/2`), whenever `s ≤ t` and
    `2 * t + s > 2 * D`, we have
      `twoThresholdMetricEnergy s t α μ ≤ (1 + α) / 2` for ALL `α ≥ 1`! -/
theorem antipodal_metric_twoThreshold_collapse {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (hdist : Measurable (fun p : X × X => dist p.1 p.2))
    (μ : Measure X) [IsProbabilityMeasure μ]
    (D : ℝ) (ant : X → X) (hant : ∀ x y : X, dist x y + dist x (ant y) = D)
    {s t α : ℝ} (hst : s ≤ t) (h2t : 2 * D < 2 * t + s) (hα : 1 ≤ α) :
    twoThresholdMetricEnergy s t α μ ≤ (1 + α) / 2 := by
  refine metric_twoThreshold_collapse hdist μ hst hα fun x y z hxy hyz => ?_
  have hx : dist x (ant y) ≤ D - t := by linarith [hant x y]
  have hz : dist (ant y) z ≤ D - t := by rw [dist_comm]; linarith [hant z y, dist_comm y z]
  have htri := dist_triangle x (ant y) z
  linarith

/-- **Corollary T02-A5 (Unit Interval `[0, 1]` Collapse for `t + s > 1` — Links `T01` at `N = 0`)**:
    For any probability measure `μ` supported on `[0, 1]` (`μ (Icc 0 1)ᶜ = 0`), whenever
    `1 / 2 < t`, `s ≤ t`, and `1 < t + s`, for ALL `α ≥ 1`:
      `twoThresholdMetricEnergy s t α μ ≤ (1 + α) / 2`. -/
theorem unitInterval_twoThreshold_collapse (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {s t α : ℝ} (hst : s ≤ t) (ht_half : 1 / 2 < t) (hts : 1 < t + s) (hα : 1 ≤ α) :
    twoThresholdMetricEnergy s t α μ ≤ (1 + α) / 2 := by
  -- Restrict to the subtype `Icc 0 1` where `t ≤ |x - y| ∧ t ≤ |y - z| → |x - z| < s`!
  let I : Set ℝ := Set.Icc 0 1
  have hI_meas : MeasurableSet I := measurableSet_Icc
  have hI_one : μ I = 1 := by
    have h := measure_add_measure_compl (μ := μ) hI_meas
    rw [hsupp, add_zero, measure_univ] at h
    exact h
  have hA_eq : ∀ r : ℝ, μ.prod μ (distGeSet r) = μ.prod μ (distGeSet r ∩ (I ×ˢ I)) := fun r => by
    have hcompl : μ.prod μ (I ×ˢ I)ᶜ = 0 := by
      have hsub : (I ×ˢ I)ᶜ ⊆ Iᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ Iᶜ := by
        rintro ⟨x, y⟩ hxy
        simp only [mem_compl_iff, mem_prod, not_and_or] at hxy
        rcases hxy with hx | hy
        · exact Or.inl ⟨hx, trivial⟩
        · exact Or.inr ⟨trivial, hy⟩
      refine le_antisymm ?_ bot_le
      calc
        μ.prod μ (I ×ˢ I)ᶜ ≤ μ.prod μ (Iᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ Iᶜ) := measure_mono hsub
        _ ≤ μ.prod μ (Iᶜ ×ˢ Set.univ) + μ.prod μ (Set.univ ×ˢ Iᶜ) := measure_union_le _ _
        _ = μ Iᶜ * μ Set.univ + μ Set.univ * μ Iᶜ := by rw [Measure.prod_prod, Measure.prod_prod]
        _ = 0 := by simp [I, hsupp]
    have hsub1 : distGeSet r ⊆ (distGeSet r ∩ (I ×ˢ I)) ∪ (I ×ˢ I)ᶜ := by
      intro p hp
      by_cases h : p ∈ I ×ˢ I
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr h
    refine le_antisymm ?_ (measure_mono inter_subset_left)
    calc
      μ.prod μ (distGeSet r) ≤ μ.prod μ ((distGeSet r ∩ (I ×ˢ I)) ∪ (I ×ˢ I)ᶜ) := measure_mono hsub1
      _ ≤ μ.prod μ (distGeSet r ∩ (I ×ˢ I)) + μ.prod μ (I ×ˢ I)ᶜ := measure_union_le _ _
      _ = μ.prod μ (distGeSet r ∩ (I ×ˢ I)) := by rw [hcompl, add_zero]
  let At : Set (ℝ × ℝ) := distGeSet t ∩ (I ×ˢ I)
  let Bs : Set (ℝ × ℝ) := (distGeSet s)ᶜ
  have hAt_meas : MeasurableSet At :=
    ((continuous_dist (α := ℝ)).measurable measurableSet_Ici).inter (hI_meas.prod hI_meas)
  have hAs_meas : MeasurableSet (distGeSet s) :=
    (continuous_dist (α := ℝ)).measurable measurableSet_Ici
  have hsym_At : ∀ x y, (x, y) ∈ At → (y, x) ∈ At := fun x y ⟨h1, h2, h3⟩ =>
    ⟨by change t ≤ dist y x; rw [dist_comm]; exact h1, h3, h2⟩
  have hno_tri : ∀ x y z : ℝ, (x, y) ∈ At → (y, z) ∈ At → dist x z < s := by
    rintro x y z ⟨hxy, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ ⟨hyz, _, ⟨hz0, hz1⟩⟩
    change t ≤ dist x y at hxy
    change t ≤ dist y z at hyz
    rw [Real.dist_eq] at hxy hyz ⊢
    -- Since `t > 1/2` and `x, y, z ∈ [0, 1]`, `x` and `z` must lie on the SAME side of `y`!
    rcases le_or_gt x y with hxy_le | hxy_gt <;> rcases le_or_gt z y with hzy_le | hzy_gt
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy_le)] at hxy
      rw [abs_of_nonneg (sub_nonneg.mpr hzy_le)] at hyz
      rw [abs_lt]; constructor <;> linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy_le)] at hxy
      rw [abs_of_neg (sub_neg.mpr hzy_gt)] at hyz
      linarith
    · rw [abs_of_pos (sub_pos.mpr hxy_gt)] at hxy
      rw [abs_of_nonneg (sub_nonneg.mpr hzy_le)] at hyz
      linarith
    · rw [abs_of_pos (sub_pos.mpr hxy_gt)] at hxy
      rw [abs_of_neg (sub_neg.mpr hzy_gt)] at hyz
      rw [abs_lt]; constructor <;> linarith
  have h_ts : μ.prod μ At ≤ μ.prod μ Bs :=
    two_relation_mantel_friendship μ hAt_meas hAs_meas.compl hsym_At fun x y z hxy hyz => by
      change ¬ (s ≤ dist x z); exact not_le_of_gt (hno_tri x y z hxy hyz)
  have h_half : μ.prod μ At ≤ (1 : ℝ≥0∞) / 2 :=
    two_relation_triangle_free_half μ hAt_meas hsym_At fun x y z hxy hyz ⟨hxz, _⟩ =>
      not_le_of_gt (lt_of_lt_of_le (hno_tri x y z hxy hyz) hst) hxz
  rw [← hA_eq t] at h_ts h_half
  have hfin_s : μ.prod μ (distGeSet s) ≠ ⊤ := measure_ne_top _ _
  have hfin_sc : μ.prod μ Bs ≠ ⊤ := measure_ne_top _ _
  have hsum_s : (μ.prod μ (distGeSet s)).toReal + (μ.prod μ Bs).toReal = 1 := by
    rw [← ENNReal.toReal_add hfin_s hfin_sc, measure_add_measure_compl hAs_meas, measure_univ, ENNReal.toReal_one]
  have hts_real : (μ.prod μ (distGeSet t)).toReal ≤ (μ.prod μ Bs).toReal :=
    ENNReal.toReal_mono hfin_sc h_ts
  have hhalf_real : (μ.prod μ (distGeSet t)).toReal ≤ 1 / 2 := by
    have h := ENNReal.toReal_mono (by norm_num : ((1 : ℝ≥0∞) / 2) ≠ ⊤) h_half
    simpa using h
  unfold twoThresholdMetricEnergy
  nlinarith

/-! =========================================================================
    PART 3: `UnitAddCircle` (`S^1 = ℝ/ℤ`) ANTIPODAL COLLAPSE, SHARPNESS `α_0 ≡ 1`,
            ENERGY DROP `> 1/8`, & ATOMLESS TWO-ARC RIGIDITY SHATTERING
    ========================================================================= -/

/-- Exact antipodal norm identity on `UnitAddCircle = AddCircle (1 : ℝ)`:
    `‖u‖ + ‖u - (1/2 : ℝ)‖ = 1/2` for EVERY `u : UnitAddCircle`! -/
theorem unitAddCircle_norm_add_half (u : UnitAddCircle) :
    ‖u‖ + ‖u - ((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
  induction u using QuotientAddGroup.induction_on with
  | H x =>
    let r : ℝ := x - (round x : ℝ)
    have hr_abs : |r| ≤ 1 / 2 := abs_sub_round x
    have hu_eq : (x : UnitAddCircle) = (r : UnitAddCircle) := by
      rw [QuotientAddGroup.eq]
      change -(x : ℝ) + (x - (round x : ℝ)) ∈ AddSubgroup.zmultiples (1 : ℝ)
      refine ⟨-round x, ?_⟩
      simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
      ring
    have h1 : ‖(x : UnitAddCircle)‖ = |r| := by
      rw [UnitAddCircle.norm_eq]
    have h2 : ‖(x : UnitAddCircle) - ((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 - |r| := by
      rw [hu_eq, ← QuotientAddGroup.mk_sub]
      by_cases hr0 : 0 ≤ r
      · have habs : |r - 1 / 2| ≤ |(1 : ℝ)| / 2 := by
          rw [abs_one, abs_le]; constructor <;> linarith [(abs_le.mp hr_abs).1, (abs_le.mp hr_abs).2]
        rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (x := r - 1 / 2) one_ne_zero).mpr habs,
            abs_of_nonpos (by linarith [(abs_le.mp hr_abs).2]), abs_of_nonneg hr0]
        ring
      · push Not at hr0
        have heq_shift : ((r - 1 / 2 : ℝ) : UnitAddCircle) = ((r + 1 / 2 : ℝ) : UnitAddCircle) := by
          rw [QuotientAddGroup.eq]
          change -(r - 1 / 2) + (r + 1 / 2) ∈ AddSubgroup.zmultiples (1 : ℝ)
          refine ⟨1, ?_⟩; simp only [zsmul_eq_mul, mul_one, Int.cast_one]; ring
        have habs : |r + 1 / 2| ≤ |(1 : ℝ)| / 2 := by
          rw [abs_one, abs_le]; constructor <;> linarith [(abs_le.mp hr_abs).1, (abs_le.mp hr_abs).2]
        rw [heq_shift,
            (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (x := r + 1 / 2) one_ne_zero).mpr habs,
            abs_of_nonneg (by linarith [(abs_le.mp hr_abs).1]), abs_of_neg hr0]
        ring
    linarith [h1, h2]

/-- **Theorem T02-A6 (Sharp Universal Collapse on `UnitAddCircle = S^1` for `2t + s > 1`)**:
    For ANY `s ≤ t` with `2 * t + s > 1`, ANY Borel probability measure `μ` on `UnitAddCircle`,
    and ANY `α ≥ 1`, `twoThresholdMetricEnergy s t α μ ≤ (1 + α) / 2`. -/
theorem circle_twoThreshold_collapse (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    {s t α : ℝ} (hst : s ≤ t) (h2t : 1 < 2 * t + s) (hα : 1 ≤ α) :
    twoThresholdMetricEnergy s t α μ ≤ (1 + α) / 2 := by
  refine antipodal_metric_twoThreshold_collapse continuous_dist.measurable μ (1 / 2)
    (fun y => y + ((1 / 2 : ℝ) : UnitAddCircle)) ?_ hst (by linarith) hα
  intro x y
  rw [dist_eq_norm, dist_eq_norm, sub_add_eq_sub_sub]
  exact unitAddCircle_norm_add_half (x - y)

/-- **Theorem T02-A7 (Exact Attainment by Antipodal Dipole on `UnitAddCircle`)**:
    For ANY `0 < s ≤ t ≤ 1/2` and ANY `α : ℝ`, the antipodal dipole `μ = 1/2 (δ_0 + δ_{1/2})`
    is a Borel probability measure on `UnitAddCircle` achieving `twoThresholdMetricEnergy s t α μ = (1 + α) / 2`. -/
theorem circle_antipodal_dipole_attains {s t α : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1 / 2) :
    ∃ μ : Measure UnitAddCircle, IsProbabilityMeasure μ ∧
      twoThresholdMetricEnergy s t α μ = (1 + α) / 2 := by
  let x0 : UnitAddCircle := (0 : ℝ)
  let x1 : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
  let μ : Measure UnitAddCircle := ((1 / 2 : ℝ≥0∞) • Measure.dirac x0) + ((1 / 2 : ℝ≥0∞) • Measure.dirac x1)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_of_mem (mem_univ _), Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1
  have hdist01 : dist x0 x1 = 1 / 2 := by
    dsimp [x0]
    rw [dist_eq_norm, zero_sub, norm_neg]
    simpa [x1] using (AddCircle.norm_half_period_eq (p := (1 : ℝ)))
  have hdist10 : dist x1 x0 = 1 / 2 := by rw [dist_comm]; exact hdist01
  have hprod_eval : ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → μ.prod μ (distGeSet r) = (1 : ℝ≥0∞) / 2 := by
    intro r hr0 hr1
    have hmeas : MeasurableSet (distGeSet r) :=
      (continuous_dist (α := UnitAddCircle)).measurable measurableSet_Ici
    rw [Measure.prod_apply hmeas]
    have hinner : ∀ x : UnitAddCircle,
        μ (Prod.mk x ⁻¹' distGeSet r) =
          (1 / 2 : ℝ≥0∞) * (distGeSet r).indicator 1 (x, x0) +
          (1 / 2 : ℝ≥0∞) * (distGeSet r).indicator 1 (x, x1) := fun x => by
      have hm : MeasurableSet (Prod.mk x ⁻¹' distGeSet r) := measurable_prodMk_left hmeas
      simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hm, Set.mem_preimage, Set.indicator_apply, Pi.one_apply]
    simp_rw [hinner]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac' _ (by fun_prop), lintegral_dirac' _ (by fun_prop)]
    have h00 : (x0, x0) ∉ distGeSet r := by change ¬ (r ≤ dist x0 x0); simp [hr0]
    have h11 : (x1, x1) ∉ distGeSet r := by change ¬ (r ≤ dist x1 x1); simp [hr0]
    have h01 : (x0, x1) ∈ distGeSet r := by change r ≤ dist x0 x1; rw [hdist01]; exact hr1
    have h10 : (x1, x0) ∈ distGeSet r := by change r ≤ dist x1 x0; rw [hdist10]; exact hr1
    simp only [h00, h11, h01, h10, not_false_eq_true, indicator_of_notMem, indicator_of_mem,
      Pi.one_apply, mul_zero, mul_one, zero_add, add_zero, smul_eq_mul]
    rw [← mul_add, ENNReal.add_halves 1, mul_one]
  refine ⟨μ, hprob, ?_⟩
  unfold twoThresholdMetricEnergy
  rw [hprod_eval s hs (le_trans hst ht), hprod_eval t (lt_of_lt_of_le hs hst) ht]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  ring

/-- **Theorem T02-A8 (Exact Sharpness Below `α = 1` via Uniform Regular `2k`-gon on `UnitAddCircle`)**:
    For EVERY `k ≥ 2`, `m = 2k + 1`, `s = 1/m`, `t = k/m + ε` with `0 < ε < 1/(2m)` (so `2t + s > 1`),
    and EVERY `0 < α < 1`, the uniform regular `2k`-gon on `UnitAddCircle` achieves
      `twoThresholdMetricEnergy s t α μ = (2k - 1 + α) / (2k) > (1 + α) / 2`!
    Thus `α_0(m, ε) ≡ 1` is the EXACT sharp collapse threshold independent of `m` and `ε`! -/
theorem circle_regular_evenGon_beats_half (k : ℕ) (hk : 2 ≤ k) {ε α : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / (2 * ((2 * k + 1 : ℕ) : ℝ))) (hα1 : α < 1) :
    let m : ℝ := ((2 * k + 1 : ℕ) : ℝ)
    let s : ℝ := 1 / m
    let t : ℝ := (k : ℝ) / m + ε
    ∃ μ : Measure UnitAddCircle, IsProbabilityMeasure μ ∧
      twoThresholdMetricEnergy s t α μ = (2 * (k : ℝ) - 1 + α) / (2 * (k : ℝ)) ∧
      (1 + α) / 2 < twoThresholdMetricEnergy s t α μ := by
  intro m s t
  have hk_pos : 0 < 2 * k := by omega
  have h2k_pos : (0 : ℝ) < (2 * k : ℕ) := Nat.cast_pos.mpr hk_pos
  have h2k_ne : ((2 * k : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk_pos.ne'
  have h2k_top : ((2 * k : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  let pts : Fin (2 * k) → UnitAddCircle := fun j => (((j.val : ℝ) / (2 * k : ℝ)) : UnitAddCircle)
  let c : ℝ≥0∞ := ((2 * k : ℕ) : ℝ≥0∞)⁻¹
  let μ : Measure UnitAddCircle := ∑ j : Fin (2 * k), c • Measure.dirac (pts j)
  have hsum_apply : ∀ (S : Set UnitAddCircle),
      μ S = ∑ j : Fin (2 * k), c * Measure.dirac (pts j) S := by
    intro S
    have hgen : ∀ (s : Finset (Fin (2 * k))),
        (∑ j ∈ s, c • Measure.dirac (pts j)) S = ∑ j ∈ s, c * Measure.dirac (pts j) S := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, FunLike.coe_add, Pi.add_apply, ih,
            FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact hgen Finset.univ
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [hsum_apply]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_of_mem (mem_univ _),
      Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel h2k_ne h2k_top
  -- Exact pairwise distances on the regular `2k`-gon:
  have hdist_ne : ∀ i j : Fin (2 * k), i ≠ j → s ≤ dist (pts i) (pts j) := by
    intro i j hne
    have hdiff_ne : (i.val : ℤ) ≠ (j.val : ℤ) := by omega
    rw [dist_eq_norm]
    dsimp [pts]
    rw [← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
    -- `|(i - j)/(2k) - n| ≥ 1/(2k) > 1/(2k+1) = s` for every integer `n`!
    set n : ℤ := round ((i.val : ℝ) / (2 * k : ℝ) - (j.val : ℝ) / (2 * k : ℝ))
    have hnum_ne : (i.val : ℤ) - (j.val : ℤ) - n * (2 * (k : ℤ)) ≠ 0 := by
      intro h0
      have hdvd : (2 * (k : ℤ)) ∣ ((i.val : ℤ) - (j.val : ℤ)) := ⟨n, by linarith⟩
      have hlt1 : -(2 * (k : ℤ)) < (i.val : ℤ) - (j.val : ℤ) := by omega
      have hlt2 : (i.val : ℤ) - (j.val : ℤ) < 2 * (k : ℤ) := by omega
      rcases hdvd with ⟨q, hq⟩
      have hq0 : q = 0 := by nlinarith
      subst hq0; omega
    have hnum_abs : (1 : ℝ) ≤ |((i.val : ℤ) - (j.val : ℤ) - n * (2 * (k : ℤ)) : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |(i.val : ℤ) - (j.val : ℤ) - n * (2 * (k : ℤ))| :=
        Int.one_le_abs hnum_ne
      exact_mod_cast h1
    have h2k_r : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have heq_diff : (i.val : ℝ) / (2 * (k : ℝ)) - (j.val : ℝ) / (2 * (k : ℝ)) - (n : ℝ) =
        ((i.val : ℤ) - (j.val : ℤ) - n * (2 * (k : ℤ)) : ℝ) / (2 * (k : ℝ)) := by
      push_cast; field_simp [h2k_r.ne']
    rw [heq_diff, abs_div, abs_of_pos h2k_r]
    have h1 : 1 / (2 * (k : ℝ)) ≤ |((i.val : ℤ) - (j.val : ℤ) - n * (2 * (k : ℤ)) : ℝ)| / (2 * (k : ℝ)) :=
      div_le_div_of_nonneg_right hnum_abs h2k_r.le
    have h2 : s ≤ 1 / (2 * (k : ℝ)) := by
      dsimp [s, m]; push_cast
      exact one_div_le_one_div_of_le h2k_r (by linarith)
    linarith
  have hdist_t_iff : ∀ i j : Fin (2 * k), t ≤ dist (pts i) (pts j) ↔ (i.val + k) % (2 * k) = j.val := by
    intro i j
    have h2k_r : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have ht_lo : ((k - 1 : ℕ) : ℝ) / (2 * (k : ℝ)) < t := by
      dsimp [t, m]
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub (by omega)
      rw [hk1]
      have hm_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
      have hfrac : ((k : ℝ) - 1) / (2 * (k : ℝ)) < (k : ℝ) / (2 * (k : ℝ) + 1) := by
        rw [div_lt_div_iff₀ h2k_r hm_pos]; nlinarith
      push_cast; linarith
    have ht_hi : t < 1 / 2 := by
      dsimp [t, m] at hε1 ⊢
      have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
      have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      have hhalf_eq : (k : ℝ) / ((2 * k + 1 : ℕ) : ℝ) + 1 / (2 * ((2 * k + 1 : ℕ) : ℝ)) = 1 / 2 := by
        rw [hcast]; field_simp [hne]
      linarith
    have hi_lt : i.val < 2 * k := i.isLt
    have hj_lt : j.val < 2 * k := j.isLt
    constructor
    · intro hge
      by_contra hne_ant
      -- If not antipodal, cyclic step distance `d ≤ k - 1`, so `dist ≤ (k-1)/(2k) < t`!
      let d : ℕ := min ((i.val + 2 * k - j.val) % (2 * k)) ((j.val + 2 * k - i.val) % (2 * k))
      have hd_le : d ≤ k - 1 := by
        dsimp [d]
        by_cases hij_eq : i.val = j.val
        · have h0 : (i.val + 2 * k - j.val) % (2 * k) = 0 := by
            rw [hij_eq, Nat.add_sub_cancel_left, Nat.mod_self]
          rw [h0]; omega
        · by_cases hij_lt : i.val < j.val
          · have h1 : (j.val + 2 * k - i.val) % (2 * k) = j.val - i.val := by
              rw [show j.val + 2 * k - i.val = (j.val - i.val) + 2 * k by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have h2 : (i.val + 2 * k - j.val) % (2 * k) = 2 * k - (j.val - i.val) := by
              rw [show i.val + 2 * k - j.val = 2 * k - (j.val - i.val) by omega]
              exact Nat.mod_eq_of_lt (by omega)
            have hnotk : j.val - i.val ≠ k := by
              intro heq
              apply hne_ant
              rw [show i.val + k = j.val by omega, Nat.mod_eq_of_lt hj_lt]
            rw [h1, h2]; omega
          · have h1 : (i.val + 2 * k - j.val) % (2 * k) = i.val - j.val := by
              rw [show i.val + 2 * k - j.val = (i.val - j.val) + 2 * k by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have h2 : (j.val + 2 * k - i.val) % (2 * k) = 2 * k - (i.val - j.val) := by
              rw [show j.val + 2 * k - i.val = 2 * k - (i.val - j.val) by omega]
              exact Nat.mod_eq_of_lt (by omega)
            have hnotk : i.val - j.val ≠ k := by
              intro heq
              apply hne_ant
              rw [show i.val + k = j.val + 2 * k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
            rw [h1, h2]; omega
      have hdist_le_d : dist (pts i) (pts j) ≤ (d : ℝ) / (2 * (k : ℝ)) := by
        have hstep : ∀ a b : Fin (2 * k),
            dist (pts a) (pts b) ≤ (((a.val + 2 * k - b.val) % (2 * k) : ℕ) : ℝ) / (2 * (k : ℝ)) := by
          intro a b
          have ha_lt := a.isLt
          have hb_lt := b.isLt
          set rnat := (a.val + 2 * k - b.val) % (2 * k)
          have hmk : pts a - pts b = (((rnat : ℝ) / (2 * (k : ℝ))) : UnitAddCircle) := by
            dsimp [pts]
            rw [← QuotientAddGroup.mk_sub, QuotientAddGroup.eq]
            change -((a.val : ℝ) / (2 * (k : ℝ)) - (b.val : ℝ) / (2 * (k : ℝ))) +
              (rnat : ℝ) / (2 * (k : ℝ)) ∈ AddSubgroup.zmultiples (1 : ℝ)
            by_cases hba : b.val ≤ a.val
            · have hr_eq : rnat = a.val - b.val := by
                dsimp [rnat]
                rw [show a.val + 2 * k - b.val = (a.val - b.val) + 2 * k by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              refine ⟨0, ?_⟩
              simp only [zsmul_eq_mul, mul_one, Int.cast_zero]
              rw [hr_eq, Nat.cast_sub hba]; field_simp [h2k_r.ne']; ring
            · have hr_eq : rnat = a.val + 2 * k - b.val := Nat.mod_eq_of_lt (by omega)
              refine ⟨1, ?_⟩
              simp only [zsmul_eq_mul, mul_one, Int.cast_one]
              have hr_real : (rnat : ℝ) = (a.val : ℝ) + 2 * (k : ℝ) - (b.val : ℝ) := by
                rw [hr_eq, Nat.cast_sub (by omega : b.val ≤ a.val + 2 * k)]; push_cast; ring
              rw [hr_real]; field_simp [h2k_r.ne']; ring
          rw [dist_eq_norm, hmk, UnitAddCircle.norm_eq]
          have hmin : |(rnat : ℝ) / (2 * (k : ℝ)) - (round ((rnat : ℝ) / (2 * (k : ℝ))) : ℝ)| ≤
              |(rnat : ℝ) / (2 * (k : ℝ)) - ((0 : ℤ) : ℝ)| :=
            round_le ((rnat : ℝ) / (2 * (k : ℝ))) 0
          simpa [abs_of_nonneg (by positivity : 0 ≤ (rnat : ℝ) / (2 * (k : ℝ)))] using hmin
        have h1 := hstep i j
        have h2 : dist (pts i) (pts j) ≤ (((j.val + 2 * k - i.val) % (2 * k) : ℕ) : ℝ) / (2 * (k : ℝ)) := by
          rw [dist_comm]; exact hstep j i
        dsimp [d]
        rcases le_total ((i.val + 2 * k - j.val) % (2 * k)) ((j.val + 2 * k - i.val) % (2 * k)) with hle | hle
        · rw [min_eq_left hle]; exact h1
        · rw [min_eq_right hle]; exact h2
      have hdk : (d : ℝ) / (2 * (k : ℝ)) ≤ ((k - 1 : ℕ) : ℝ) / (2 * (k : ℝ)) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hd_le) h2k_r.le
      linarith
    · intro hant
      have hmk : pts i - pts j = ((1 / 2 : ℝ) : UnitAddCircle) := by
        dsimp [pts]
        rw [← QuotientAddGroup.mk_sub, QuotientAddGroup.eq]
        change -((i.val : ℝ) / (2 * (k : ℝ)) - (j.val : ℝ) / (2 * (k : ℝ))) + 1 / 2 ∈
          AddSubgroup.zmultiples (1 : ℝ)
        by_cases hik : i.val + k < 2 * k
        · have h1 : i.val + k = j.val := by rwa [Nat.mod_eq_of_lt hik] at hant
          refine ⟨1, ?_⟩
          simp only [zsmul_eq_mul, mul_one, Int.cast_one]
          have h1r : (j.val : ℝ) = (i.val : ℝ) + (k : ℝ) := by exact_mod_cast h1.symm
          rw [h1r]; field_simp [h2k_r.ne']; ring
        · have h2 : j.val + k = i.val := by
            have hmod : (i.val + k) % (2 * k) = i.val + k - 2 * k := by
              conv_lhs => rw [show i.val + k = (i.val + k - 2 * k) + 2 * k by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          refine ⟨0, ?_⟩
          simp only [zsmul_eq_mul, mul_one, Int.cast_zero]
          have h2r : (j.val : ℝ) + (k : ℝ) = (i.val : ℝ) := by exact_mod_cast h2
          field_simp [h2k_r.ne']; linarith
      rw [dist_eq_norm, hmk]
      have hhalf : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
        simpa using (AddCircle.norm_half_period_eq (p := (1 : ℝ)))
      linarith
  -- Compute `(μ ⊗ μ)(distGeSet r)` via finite double sum!
  have hprod_fin : ∀ r : ℝ, μ.prod μ (distGeSet r) =
      ∑ i : Fin (2 * k), ∑ j : Fin (2 * k),
        if r ≤ dist (pts i) (pts j) then c * c else 0 := by
    intro r
    have hmeas : MeasurableSet (distGeSet r) :=
      (continuous_dist (α := UnitAddCircle)).measurable measurableSet_Ici
    rw [Measure.prod_apply hmeas]
    have hinner : ∀ x : UnitAddCircle,
        μ (Prod.mk x ⁻¹' distGeSet r) =
          ∑ j : Fin (2 * k), if r ≤ dist x (pts j) then c else 0 := fun x => by
      have hm : MeasurableSet (Prod.mk x ⁻¹' distGeSet r) := measurable_prodMk_left hmeas
      rw [hsum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Measure.dirac_apply' _ hm, Set.mem_preimage, Set.indicator_apply, Pi.one_apply,
        mul_ite, mul_one, mul_zero]
      rfl
    simp_rw [hinner]
    have hlin_sum : ∀ (s_fin : Finset (Fin (2 * k))) (F : UnitAddCircle → ℝ≥0∞),
        ∫⁻ x, F x ∂(∑ i ∈ s_fin, c • Measure.dirac (pts i)) =
          ∑ i ∈ s_fin, ∫⁻ x, F x ∂(c • Measure.dirac (pts i)) := by
      intro s_fin F
      induction s_fin using Finset.cons_induction with
      | empty => simp
      | cons a s_fin ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, lintegral_add_measure, ih]
    rw [hlin_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_smul_measure, lintegral_dirac' _ (by
      refine Finset.measurable_sum _ fun j _ => ?_
      have hmj : MeasurableSet {x : UnitAddCircle | r ≤ dist x (pts j)} :=
        (continuous_id.dist continuous_const).measurable measurableSet_Ici
      exact Measurable.ite hmj measurable_const measurable_const)]
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hs_pos : 0 < s := by dsimp [s, m]; positivity
  have hprod_s : μ.prod μ (distGeSet s) = (((2 * k : ℕ) : ℝ≥0∞) - 1) / ((2 * k : ℕ) : ℝ≥0∞) := by
    rw [hprod_fin s]
    have hterm : ∀ i j : Fin (2 * k),
        (if s ≤ dist (pts i) (pts j) then c * c else 0) = if i ≠ j then c * c else 0 := fun i j => by
      by_cases hij : i = j
      · subst hij; rw [dist_self]; simp [not_le.mpr hs_pos]
      · simp [hij, hdist_ne i j hij]
    simp_rw [hterm]
    have hrow : ∀ i : Fin (2 * k), (∑ j : Fin (2 * k), if i ≠ j then c * c else 0) =
        ((2 * k - 1 : ℕ) : ℝ≥0∞) * (c * c) := fun i => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun j : Fin (2 * k) => i ≠ j)).card = 2 * k - 1 := by
        have hcompl : Finset.univ.filter (fun j : Fin (2 * k) => i ≠ j) = Finset.univ.erase i := by
          ext j; simp [ne_comm]
        rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [hcard]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsub_cast : ((2 * k - 1 : ℕ) : ℝ≥0∞) = ((2 * k : ℕ) : ℝ≥0∞) - 1 := by
      rw [ENNReal.natCast_sub, Nat.cast_one]
    rw [hsub_cast, div_eq_mul_inv]
    dsimp [c]
    calc
      ((2 * k : ℕ) : ℝ≥0∞) * ((((2 * k : ℕ) : ℝ≥0∞) - 1) * (((2 * k : ℕ) : ℝ≥0∞)⁻¹ * ((2 * k : ℕ) : ℝ≥0∞)⁻¹))
          = ((((2 * k : ℕ) : ℝ≥0∞) * ((2 * k : ℕ) : ℝ≥0∞)⁻¹) * (((2 * k : ℕ) : ℝ≥0∞) - 1)) * ((2 * k : ℕ) : ℝ≥0∞)⁻¹ := by ring
      _ = (((2 * k : ℕ) : ℝ≥0∞) - 1) * ((2 * k : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel h2k_ne h2k_top, one_mul]
  have hprod_t : μ.prod μ (distGeSet t) = ((2 * k : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [hprod_fin t]
    simp_rw [hdist_t_iff]
    have hrow : ∀ i : Fin (2 * k),
        (∑ j : Fin (2 * k), if (i.val + k) % (2 * k) = j.val then c * c else 0) = c * c := fun i => by
      let j0 : Fin (2 * k) := ⟨(i.val + k) % (2 * k), Nat.mod_lt _ hk_pos⟩
      rw [Finset.sum_eq_single j0]
      · simp [j0]
      · intro j _ hne
        have : (i.val + k) % (2 * k) ≠ j.val := fun h => hne (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [c]
    rw [← mul_assoc, ENNReal.mul_inv_cancel h2k_ne h2k_top, one_mul]
  refine ⟨μ, hprob, ?_, ?_⟩
  · unfold twoThresholdMetricEnergy
    rw [hprod_s, hprod_t]
    have h1 : ((((2 * k : ℕ) : ℝ≥0∞) - 1) / ((2 * k : ℕ) : ℝ≥0∞)).toReal =
        (2 * (k : ℝ) - 1) / (2 * (k : ℝ)) := by
      rw [ENNReal.toReal_div, ENNReal.toReal_sub_of_le (by exact_mod_cast (by omega : 1 ≤ 2 * k)) h2k_top,
          ENNReal.toReal_natCast, ENNReal.toReal_one]
      push_cast; rfl
    have h2 : (((2 * k : ℕ) : ℝ≥0∞)⁻¹).toReal = 1 / (2 * (k : ℝ)) := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]; push_cast; rfl
    rw [h1, h2]; ring
  · unfold twoThresholdMetricEnergy
    rw [hprod_s, hprod_t]
    have h1 : ((((2 * k : ℕ) : ℝ≥0∞) - 1) / ((2 * k : ℕ) : ℝ≥0∞)).toReal =
        (2 * (k : ℝ) - 1) / (2 * (k : ℝ)) := by
      rw [ENNReal.toReal_div, ENNReal.toReal_sub_of_le (by exact_mod_cast (by omega : 1 ≤ 2 * k)) h2k_top,
          ENNReal.toReal_natCast, ENNReal.toReal_one]
      push_cast; rfl
    have h2 : (((2 * k : ℕ) : ℝ≥0∞)⁻¹).toReal = 1 / (2 * (k : ℝ)) := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]; push_cast; rfl
    rw [h1, h2]
    have h2kr : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hdiff : (2 * (k : ℝ) - 1) / (2 * (k : ℝ)) + α * (1 / (2 * (k : ℝ))) - (1 + α) / 2 =
        ((k : ℝ) - 1) * (1 - α) / (2 * (k : ℝ)) := by field_simp [h2kr.ne']; ring
    have hpos : 0 < ((k : ℝ) - 1) * (1 - α) / (2 * (k : ℝ)) := by
      have : 0 < (k : ℝ) - 1 := by linarith
      have : 0 < 1 - α := by linarith
      positivity
    linarith

/-- **Theorem T02-A9 (Exact Algebraic Energy Drop Past `2t + s = 1`)**:
    Exact rational gap between the pre-collapse terminal `P_3` maximum `2(α+1)^2/(4α+3)`
    (established as the global `UnitAddCircle` optimum for `α > φ` in T02 Modules 2 & 4) and the
    post-collapse bound `(1+α)/2` (established in T02-A6/A7):
    `2(α+1)^2/(4α+3) - (1+α)/2 = (α + 1) / (2(4α + 3)) > 1 / 8` for ALL `α > 0`! -/
theorem circle_energy_drop_across_commensurate (α : ℝ) (hα : 0 < α) :
    2 * (α + 1) ^ 2 / (4 * α + 3) - (1 + α) / 2 = (α + 1) / (2 * (4 * α + 3)) ∧
      (1 : ℝ) / 8 < (α + 1) / (2 * (4 * α + 3)) := by
  have hd : 0 < 4 * α + 3 := by linarith
  constructor
  · field_simp [hd.ne']; ring
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 8) (by positivity)]
    linarith

/-- **Theorem T02-A10 (Complete Shattering of Atomic Rigidity Past `2t + s = 1`)**:
    For ANY `0 < s ≤ t < 1/2` with `2 * t + s > 1` and ANY `α : ℝ`, there exists a **strictly atomless**
    Borel probability measure `μ` on `UnitAddCircle` (`∀ x, μ {x} = 0`, zero atoms!) that achieves
    `twoThresholdMetricEnergy s t α μ = (1 + α) / 2` (the exact global maximum for all `α ≥ 1` by
    T02-A6, whereas regular `2k`-gons strictly beat it for `α < 1` in the odd-commensurate regime by T02-A8)! -/
theorem circle_continuous_twoArc_shatters_rigidity {s t α : ℝ}
    (hst : s ≤ t) (ht : t < 1 / 2) (h2t : 1 < 2 * t + s) :
    ∃ μ : Measure UnitAddCircle, IsProbabilityMeasure μ ∧
      (∀ x : UnitAddCircle, μ {x} = 0) ∧
      twoThresholdMetricEnergy s t α μ = (1 + α) / 2 := by
  let a : ℝ := 1 / 2 - t
  have ha : 0 < a := by dsimp [a]; linarith
  have ha_half : a < 1 / 2 := by dsimp [a]; linarith
  have h2a_lt_s : 2 * a < s := by dsimp [a]; linarith
  let coeC : ℝ → UnitAddCircle := fun x => (x : UnitAddCircle)
  have hcoe_cont : Continuous coeC := continuous_quotient_mk'
  have hcoe_meas : Measurable coeC := hcoe_cont.measurable
  let I1 : Set ℝ := Set.Ioo 0 a
  let I2 : Set ℝ := Set.Ioo (1 / 2) (1 / 2 + a)
  let c : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * a))
  let μ1 : Measure UnitAddCircle := (volume.restrict I1).map coeC
  let μ2 : Measure UnitAddCircle := (volume.restrict I2).map coeC
  let μ : Measure UnitAddCircle := c • (μ1 + μ2)
  have hμ1_univ : μ1 Set.univ = ENNReal.ofReal a := by
    rw [Measure.map_apply hcoe_meas MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
  have hμ2_univ : μ2 Set.univ = ENNReal.ofReal a := by
    rw [Measure.map_apply hcoe_meas MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ, Real.volume_Ioo]
    have : 1 / 2 + a - 1 / 2 = a := by ring
    rw [this]
  have hc_mul_2a : c * (ENNReal.ofReal a + ENNReal.ofReal a) = 1 := by
    rw [← ENNReal.ofReal_add ha.le ha.le, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (2 * a))]
    have : 1 / (2 * a) * (a + a) = 1 := by field_simp [ha.ne']; ring
    rw [this, ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hμ1_univ, hμ2_univ]
    exact hc_mul_2a
  -- Strictly atomless: `coeC` is injective on `I1` and on `I2`, so `coeC ⁻¹' {x} ∩ I_k` is a subsingleton!
  have hatomless : ∀ x : UnitAddCircle, μ {x} = 0 := by
    intro x
    have hsing_meas : MeasurableSet ({x} : Set UnitAddCircle) := measurableSet_singleton x
    have hinj_on : ∀ b : ℝ, Set.InjOn coeC (Set.Ioo b (b + a)) := by
      intro b u hu v hv huv
      rw [QuotientAddGroup.eq] at huv
      obtain ⟨n, hn⟩ := huv
      simp only [zsmul_eq_mul, mul_one] at hn
      change (n : ℝ) = -u + v at hn
      have hlt : |-u + v| < 1 := by
        rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2, ha_half]
      rw [← hn] at hlt
      have hn0 : n = 0 := by
        have h1 : -(1 : ℤ) < n := by exact_mod_cast (abs_lt.mp hlt).1
        have h2 : n < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hlt).2
        omega
      rw [hn0, Int.cast_zero] at hn
      linarith
    have hsub1 : (coeC ⁻¹' {x} ∩ I1).Subsingleton := fun u hu v hv =>
      hinj_on 0 (by simpa [I1] using hu.2) (by simpa [I1] using hv.2) (hu.1.trans hv.1.symm)
    have hsub2 : (coeC ⁻¹' {x} ∩ I2).Subsingleton := fun u hu v hv =>
      hinj_on (1 / 2) hu.2 hv.2 (hu.1.trans hv.1.symm)
    have h01 : μ1 {x} = 0 := by
      rw [Measure.map_apply hcoe_meas hsing_meas, Measure.restrict_apply (hcoe_meas hsing_meas)]
      exact hsub1.measure_zero volume
    have h02 : μ2 {x} = 0 := by
      rw [Measure.map_apply hcoe_meas hsing_meas, Measure.restrict_apply (hcoe_meas hsing_meas)]
      exact hsub2.measure_zero volume
    simp [μ, h01, h02]
  -- Exact pairwise distances on `I1 × I1`, `I2 × I2` (< s) and `I1 × I2`, `I2 × I1` (> t ≥ s)!
  have hintra : ∀ b u v : ℝ, u ∈ Set.Ioo b (b + a) → v ∈ Set.Ioo b (b + a) →
      dist (coeC u) (coeC v) < s := by
    intro b u v hu hv
    rw [dist_eq_norm]
    dsimp [coeC]
    rw [← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
    have hle : |u - v - (round (u - v) : ℝ)| ≤ |u - v - ((0 : ℤ) : ℝ)| :=
      round_le (u - v) 0
    have habs : |u - v| < a := by
      rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
    simp only [Int.cast_zero, sub_zero] at hle
    linarith
  have hinter : ∀ u v : ℝ, u ∈ I1 → v ∈ I2 → t ≤ dist (coeC u) (coeC v) := by
    intro u v hu hv
    rw [dist_eq_norm]
    dsimp [coeC]
    rw [← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
    -- `u - v ∈ (-1/2 - a, -1/2 + a)`, so `round (u - v) ∈ {-1, 0}` and `|u - v - n| ≥ 1/2 - a = t`!
    set n : ℤ := round (u - v)
    have hlo : -1 / 2 - a < u - v := by linarith [hu.1, hv.2]
    have hhi : u - v < -1 / 2 + a := by linarith [hu.2, hv.1]
    have hcases : n ≤ -1 ∨ 0 ≤ n := by omega
    rcases hcases with hneg | hpos
    · have hn_r : (n : ℝ) ≤ -1 := by exact_mod_cast hneg
      have hpos_diff : 1 / 2 - a < u - v - (n : ℝ) := by linarith
      have : t ≤ u - v - (n : ℝ) := by dsimp [a] at hpos_diff; linarith
      exact le_trans this (le_abs_self _)
    · have hn_r : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
      have hneg_diff : u - v - (n : ℝ) < -(1 / 2 - a) := by linarith
      have : t ≤ -(u - v - (n : ℝ)) := by dsimp [a] at hneg_diff; linarith
      exact le_trans this (neg_le_abs _)
  -- Evaluate `μ.prod μ (distGeSet r) = 1 / 2` for every `r ∈ [s, t]`!
  have hca : c * ENNReal.ofReal a = (1 : ℝ≥0∞) / 2 := by
    dsimp [c]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (2 * a))]
    have : 1 / (2 * a) * a = 1 / 2 := by field_simp [ha.ne']
    rw [this, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hprod_eval : ∀ r : ℝ, s ≤ r → r ≤ t → μ.prod μ (distGeSet r) = (1 : ℝ≥0∞) / 2 := by
    intro r hrs hrt
    have hmeas : MeasurableSet (distGeSet r) :=
      (continuous_dist (α := UnitAddCircle)).measurable measurableSet_Ici
    have hμ_meas : Measurable (fun x : UnitAddCircle => μ (Prod.mk x ⁻¹' distGeSet r)) :=
      measurable_measure_prodMk_left hmeas
    have hval1 : ∀ u ∈ I1, μ (Prod.mk (coeC u) ⁻¹' distGeSet r) = (1 : ℝ≥0∞) / 2 := by
      intro u hu
      have hm : MeasurableSet (Prod.mk (coeC u) ⁻¹' distGeSet r) := measurable_prodMk_left hmeas
      have h1_zero : μ1 (Prod.mk (coeC u) ⁻¹' distGeSet r) = 0 := by
        rw [Measure.map_apply hcoe_meas hm, Measure.restrict_apply (hcoe_meas hm)]
        have hemp : coeC ⁻¹' (Prod.mk (coeC u) ⁻¹' distGeSet r) ∩ I1 = ∅ := by
          ext v; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
          intro hge hv
          have hlt := hintra 0 u v (by simpa [I1] using hu) (by simpa [I1] using hv)
          change r ≤ dist (coeC u) (coeC v) at hge
          linarith
        rw [hemp, measure_empty]
      have h2_full : μ2 (Prod.mk (coeC u) ⁻¹' distGeSet r) = ENNReal.ofReal a := by
        rw [Measure.map_apply hcoe_meas hm, Measure.restrict_apply (hcoe_meas hm)]
        have hfull : coeC ⁻¹' (Prod.mk (coeC u) ⁻¹' distGeSet r) ∩ I2 = I2 := by
          ext v; simp only [mem_inter_iff, mem_preimage, and_iff_right_iff_imp]
          intro hv; change r ≤ dist (coeC u) (coeC v); exact le_trans hrt (hinter u v hu hv)
        rw [hfull, Real.volume_Ioo]
        have : 1 / 2 + a - 1 / 2 = a := by ring
        rw [this]
      simp only [μ, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, h1_zero, h2_full, zero_add]
      exact hca
    have hval2 : ∀ u ∈ I2, μ (Prod.mk (coeC u) ⁻¹' distGeSet r) = (1 : ℝ≥0∞) / 2 := by
      intro u hu
      have hm : MeasurableSet (Prod.mk (coeC u) ⁻¹' distGeSet r) := measurable_prodMk_left hmeas
      have h2_zero : μ2 (Prod.mk (coeC u) ⁻¹' distGeSet r) = 0 := by
        rw [Measure.map_apply hcoe_meas hm, Measure.restrict_apply (hcoe_meas hm)]
        have hemp : coeC ⁻¹' (Prod.mk (coeC u) ⁻¹' distGeSet r) ∩ I2 = ∅ := by
          ext v; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
          intro hge hv
          have hlt := hintra (1 / 2) u v hu hv
          change r ≤ dist (coeC u) (coeC v) at hge
          linarith
        rw [hemp, measure_empty]
      have h1_full : μ1 (Prod.mk (coeC u) ⁻¹' distGeSet r) = ENNReal.ofReal a := by
        rw [Measure.map_apply hcoe_meas hm, Measure.restrict_apply (hcoe_meas hm)]
        have hfull : coeC ⁻¹' (Prod.mk (coeC u) ⁻¹' distGeSet r) ∩ I1 = I1 := by
          ext v; simp only [mem_inter_iff, mem_preimage, and_iff_right_iff_imp]
          intro hv; change r ≤ dist (coeC u) (coeC v); rw [dist_comm]; exact le_trans hrt (hinter v u hv hu)
        rw [hfull, Real.volume_Ioo, sub_zero]
      simp only [μ, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, h1_full, h2_zero, add_zero]
      exact hca
    rw [Measure.prod_apply hmeas]
    simp only [μ, lintegral_smul_measure, lintegral_add_measure, smul_eq_mul]
    have hint1 : ∫⁻ x, μ (Prod.mk x ⁻¹' distGeSet r) ∂μ1 = ((1 : ℝ≥0∞) / 2) * ENNReal.ofReal a := by
      rw [lintegral_map hμ_meas hcoe_meas]
      have hae : ∀ᵐ u ∂(volume.restrict I1), μ (Prod.mk (coeC u) ⁻¹' distGeSet r) = (1 : ℝ≥0∞) / 2 :=
        (ae_restrict_mem measurableSet_Ioo).mono fun u hu => hval1 u hu
      rw [lintegral_congr_ae hae, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    have hint2 : ∫⁻ x, μ (Prod.mk x ⁻¹' distGeSet r) ∂μ2 = ((1 : ℝ≥0∞) / 2) * ENNReal.ofReal a := by
      rw [lintegral_map hμ_meas hcoe_meas]
      have hae : ∀ᵐ u ∂(volume.restrict I2), μ (Prod.mk (coeC u) ⁻¹' distGeSet r) = (1 : ℝ≥0∞) / 2 :=
        (ae_restrict_mem measurableSet_Ioo).mono fun u hu => hval2 u hu
      rw [lintegral_congr_ae hae, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      have : 1 / 2 + a - 1 / 2 = a := by ring
      rw [this]
    rw [hint1, hint2]
    calc
      c * (((1 : ℝ≥0∞) / 2) * ENNReal.ofReal a + ((1 : ℝ≥0∞) / 2) * ENNReal.ofReal a)
          = c * (ENNReal.ofReal a + ENNReal.ofReal a) * ((1 : ℝ≥0∞) / 2) := by ring
      _ = 1 * ((1 : ℝ≥0∞) / 2) := by rw [hc_mul_2a]
      _ = (1 : ℝ≥0∞) / 2 := one_mul _
  refine ⟨μ, hprob, hatomless, ?_⟩
  unfold twoThresholdMetricEnergy
  rw [hprod_eval s le_rfl hst, hprod_eval t hst le_rfl]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  ring

end TheoremataNoctis.T02
