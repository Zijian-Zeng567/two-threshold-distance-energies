import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TheoremataNoctis.T01_AlgebraCore

/-!
# Theoremata Noctis — T01 (Master Borel Measure Theorem)
## Parity-Driven Spontaneous Symmetry Breaking & Re-Entrant Bubble Theorem
## for Two-Threshold Distance Energies on `[0, 1]`

For any Borel probability measure `μ` supported on `[0, 1]` (`IsUnitIntervalProb μ`), define:
  `I_{s,t,α}(μ) := (μ ⊗ μ){(x, y) : |x - y| ≥ s} + α · (μ ⊗ μ){(x, y) : |x - y| ≥ t}`.

Under the minimal bipartite separation condition `0 < s`, `t ≤ 1`, `2t - 1 ≥ s` (with `N = ⌊(1-t)/s⌋`),
this file proves with `0 sorry` and standard axioms only:
1. **`continuous_collapse_to_Q_tri`**: Exact infinite-to-finite measure reduction from arbitrary
   Borel probability measures on `[0, 1]` to `Q_tri N α p q` (+ reflection symmetry `p = q`).
2. **`continuous_even_symmetry_locking`**: For EVERY even `N = 2r` (`m = r + 1 ≥ 1`) and EVERY
   `α ≥ 1`, `sup_{μ ∈ P([0,1])} I_{s,t,α}(μ) = 1 - 1/(2m) + α/2`, attained by an explicit
   reflection-symmetric `2m`-atom Borel probability measure.
3. **`continuous_golden_ratio_ssb`**: For `N = 1` (`s ≤ 1 - t < 2s`) and EVERY `α ≥ 1`:
   - `1 ≤ α ≤ φ`: exact global supremum is `V_sym 1 α`, attained by a reflection-symmetric 4-atom measure;
   - `α ≥ φ`: exact global supremum is `V_asym 1 α`, attained by an asymmetric 3-atom measure;
   - **True Spontaneous Symmetry Breaking (`α > φ`)**: EVERY reflection-symmetric Borel probability
     measure on `[0, 1]` satisfies `I_{s,t,α}(μ) ≤ V_sym 1 α < V_asym 1 α`!
4. **`continuous_even_reentrant_bubble`**: For EVERY even `N = 2r ≥ 6` (`r ≥ 3`, `m = r + 1 ≥ 4`),
   on the explicit open window `(1 - 1/(6m), 1) ⊂ (0, 1)`, `V_even_sym_ext m α` is attained by a
   reflection-symmetric `(m+1, m+1)` Borel measure (and bounds all symmetric `(m+1, m+1)` states
   on `G_{2r}(α)` via `Q_tri_even_sym_ext_le`), while an explicit non-symmetric Borel probability
   measure on `[0, 1]` strictly beats both `V_even m α` and `V_even_sym_ext m α`
   (before re-symmetrizing cleanly at `α = 1` by Theorem 2).
5. **`continuous_sharpness_counterexample_below_half`**: Dropping `t ≥ 1/2` (`2t - 1 < 0`)
   immediately breaks the bipartite parity law (`s = 1/9, t = 4/9`, 3-atom uniform measure achieves
   `(2/3)(1 + α) > 1 + α/2 > V_even m α` for all `α > 2` and all `m ≥ 1`).
-/

namespace TheoremataNoctis.T01

open MeasureTheory
open scoped BigOperators ENNReal Classical

/-! ### 0. Borel Measure Definitions -/

/-- Distance threshold event `{(x, y) ∈ ℝ × ℝ : r ≤ |x - y|}`. -/
def distSet (r : ℝ) : Set (ℝ × ℝ) := {z : ℝ × ℝ | r ≤ |z.1 - z.2|}

lemma measurableSet_distSet (r : ℝ) : MeasurableSet (distSet r) :=
  (isClosed_le continuous_const ((continuous_fst.sub continuous_snd).abs)).measurableSet

/-- Two-threshold distance energy `I_{s,t,α}(μ) = P_μ(|X - Y| ≥ s) + α · P_μ(|X - Y| ≥ t)`. -/
noncomputable def twoThresholdEnergy (s t α : ℝ) (μ : Measure ℝ) : ℝ :=
  (μ.prod μ (distSet s)).toReal + α * (μ.prod μ (distSet t)).toReal

/-- Borel probability measure supported on `[0, 1]`. -/
def IsUnitIntervalProb (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1)ᶜ = 0

/-- Reflection symmetry `x ↦ 1 - x` on Borel measures on `ℝ`. -/
def IsReflectionSymmetric (μ : Measure ℝ) : Prop :=
  Measure.map (fun x : ℝ => 1 - x) μ = μ

lemma measurable_reflect : Measurable (fun x : ℝ => (1 : ℝ) - x) :=
  measurable_const.sub measurable_id

/-! ### 1. Finite Atomic Borel Probability Measure Construction -/

/-- Finite atomic measure `∑ i, w_i · δ_{x_i}` on `ℝ`. -/
noncomputable def atomicMeasure {ι : Type*} [Fintype ι] (w : ι → ℝ) (x : ι → ℝ) : Measure ℝ :=
  Measure.sum (fun i : ι => ENNReal.ofReal (w i) • Measure.dirac (x i))

lemma atomicMeasure_apply {ι : Type*} [Fintype ι] (w : ι → ℝ) (x : ι → ℝ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    atomicMeasure w x A = ∑ i : ι, ENNReal.ofReal (w i) * A.indicator 1 (x i) := by
  unfold atomicMeasure
  rw [Measure.sum_apply _ hA, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]

lemma atomicMeasure_isUnitIntervalProb {ι : Type*} [Fintype ι] (w : ι → ℝ) (x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : ι, w i = 1) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    IsUnitIntervalProb (atomicMeasure w x) := by
  have hprob : IsProbabilityMeasure (atomicMeasure w x) := by
    constructor
    rw [atomicMeasure_apply w x MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hsum, ENNReal.ofReal_one]
  refine ⟨hprob, ?_⟩
  rw [atomicMeasure_apply w x measurableSet_Icc.compl]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hnot : x i ∉ (Set.Icc (0 : ℝ) 1)ᶜ := by simpa using hx i
  simp [Set.indicator_of_notMem hnot]

/-- Exact product measure formula for `atomicMeasure w x` on any measurable set `E ⊆ ℝ × ℝ`. -/
lemma atomicMeasure_prod_apply {ι : Type*} [Fintype ι] (w : ι → ℝ) (x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : ι, w i = 1) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    ((atomicMeasure w x).prod (atomicMeasure w x) E).toReal =
      ∑ i : ι, ∑ j : ι, if (x i, x j) ∈ E then w i * w j else 0 := by
  have hprob : IsProbabilityMeasure (atomicMeasure w x) := by
    constructor
    rw [atomicMeasure_apply w x MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hsum, ENNReal.ofReal_one]
  have : IsProbabilityMeasure (atomicMeasure w x) := hprob
  have : ∀ j : ι, IsFiniteMeasure (ENNReal.ofReal (w j) • Measure.dirac (x j)) := fun j => by
    constructor
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have hprod_eq :
      (atomicMeasure w x).prod (atomicMeasure w x) =
        Measure.sum (fun i : ι => Measure.sum (fun j : ι =>
          (ENNReal.ofReal (w i) * ENNReal.ofReal (w j)) • Measure.dirac (x i, x j))) := by
    unfold atomicMeasure
    rw [Measure.prod_sum_left]
    congr 1; funext i
    rw [Measure.prod_sum_right]
    congr 1; funext j
    rw [Measure.prod_smul_left]
    have hr : (Measure.dirac (x i)).prod (ENNReal.ofReal (w j) • Measure.dirac (x j)) =
        ENNReal.ofReal (w j) • (Measure.dirac (x i)).prod (Measure.dirac (x j)) := by
      ext s hs
      rw [Measure.prod_apply hs, smul_apply, Measure.prod_apply hs]
      simp [lintegral_dirac]
    rw [hr, Measure.dirac_prod_dirac, smul_smul]
  rw [hprod_eq, Measure.sum_apply _ hE, tsum_fintype]
  have hterm_nonneg : ∀ i j : ι, 0 ≤ if (x i, x j) ∈ E then w i * w j else 0 := fun i j => by
    split_ifs
    · exact mul_nonneg (hw i) (hw j)
    · exact le_rfl
  have hinner : ∀ i : ι,
      (Measure.sum (fun j : ι =>
        (ENNReal.ofReal (w i) * ENNReal.ofReal (w j)) • Measure.dirac (x i, x j))) E =
      ENNReal.ofReal (∑ j : ι, if (x i, x j) ∈ E then w i * w j else 0) := by
    intro i
    rw [Measure.sum_apply _ hE, tsum_fintype,
        ENNReal.ofReal_sum_of_nonneg (fun j _ => hterm_nonneg i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE]
    by_cases hmem : (x i, x j) ∈ E
    · simp only [hmem, ↓reduceIte, Set.indicator_of_mem, Pi.one_apply, mul_one, ENNReal.ofReal_mul (hw i)]
    · simp only [hmem, ↓reduceIte, Set.indicator_of_notMem, not_false_eq_true, mul_zero, ENNReal.ofReal_zero]
  simp_rw [hinner]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hterm_nonneg i j)]
  exact ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm_nonneg i j)

/-- Two-sided atomic measure `∑_i p_i δ_{i s} + ∑_j q_j δ_{1 - j s}` on `[0, 1]`. -/
noncomputable def twoSidedAtomic (N : ℕ) (s : ℝ) (p q : Fin (N + 1) → ℝ) : Measure ℝ :=
  atomicMeasure (Sum.elim p q) (Sum.elim (fun i : Fin (N + 1) => (i.val : ℝ) * s)
                                        (fun j : Fin (N + 1) => 1 - (j.val : ℝ) * s))

/-- When `p = q`, `twoSidedAtomic N s p p` is strictly reflection-symmetric under `x ↦ 1 - x`. -/
lemma twoSidedAtomic_reflectionSymmetric (N : ℕ) (s : ℝ) (p : Fin (N + 1) → ℝ) :
    IsReflectionSymmetric (twoSidedAtomic N s p p) := by
  unfold IsReflectionSymmetric twoSidedAtomic
  ext A hA
  rw [Measure.map_apply measurable_reflect hA,
      atomicMeasure_apply _ _ (measurable_reflect hA),
      atomicMeasure_apply _ _ hA]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have h1 : ∀ i : Fin (N + 1),
      ((fun x : ℝ => 1 - x) ⁻¹' A).indicator (1 : ℝ → ℝ≥0∞) ((i.val : ℝ) * s) =
        A.indicator (1 : ℝ → ℝ≥0∞) (1 - (i.val : ℝ) * s) := fun i => rfl
  have h2 : ∀ j : Fin (N + 1),
      ((fun x : ℝ => 1 - x) ⁻¹' A).indicator (1 : ℝ → ℝ≥0∞) (1 - (j.val : ℝ) * s) =
        A.indicator (1 : ℝ → ℝ≥0∞) ((j.val : ℝ) * s) := by
    intro j
    have heq : 1 - (1 - (j.val : ℝ) * s) = (j.val : ℝ) * s := by ring
    change Set.indicator ((fun x : ℝ => 1 - x) ⁻¹' A) 1 (1 - (j.val : ℝ) * s) = _
    by_cases hmem : (j.val : ℝ) * s ∈ A
    · have hpre : 1 - (j.val : ℝ) * s ∈ (fun x : ℝ => 1 - x) ⁻¹' A := by
        simpa [Set.mem_preimage, heq] using hmem
      simp [Set.indicator_of_mem hpre, Set.indicator_of_mem hmem]
    · have hpre : 1 - (j.val : ℝ) * s ∉ (fun x : ℝ => 1 - x) ⁻¹' A := by
        simpa [Set.mem_preimage, heq] using hmem
      simp [Set.indicator_of_notMem hpre, Set.indicator_of_notMem hmem]
  simp_rw [h1, h2]
  rw [add_comm]

/-- Exact realization: whenever `0 < s`, `t ≤ 1`, `2t - 1 ≥ s`, and `N * s ≤ 1 - t < (N + 1) * s`,
    `twoSidedAtomic N s p q` is a unit-interval probability measure whose exact
    `twoThresholdEnergy` equals `Q_tri N α p q`! -/
theorem twoSidedAtomic_realization (N : ℕ) (s t α : ℝ)
    (hs : 0 < s) (_ht1 : t ≤ 1) (h2t : s ≤ 2 * t - 1)
    (hNs : (N : ℝ) * s ≤ 1 - t) (hNs_lt : 1 - t < ((N + 1 : ℕ) : ℝ) * s)
    (p q : Fin (N + 1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hsum : ∑ i : Fin (N + 1), p i + ∑ j : Fin (N + 1), q j = 1) :
    IsUnitIntervalProb (twoSidedAtomic N s p q) ∧
    twoThresholdEnergy s t α (twoSidedAtomic N s p q) = Q_tri N α p q := by
  let w : Fin (N + 1) ⊕ Fin (N + 1) → ℝ := Sum.elim p q
  let x : Fin (N + 1) ⊕ Fin (N + 1) → ℝ :=
    Sum.elim (fun i : Fin (N + 1) => (i.val : ℝ) * s)
             (fun j : Fin (N + 1) => 1 - (j.val : ℝ) * s)
  have hw : ∀ a, 0 ≤ w a := fun a => by rcases a with i | j <;> [exact hp i; exact hq j]
  have hsum_w : ∑ a, w a = 1 := by simp [w, Fintype.sum_sum_type, hsum]
  have hx : ∀ a, x a ∈ Set.Icc (0 : ℝ) 1 := by
    intro a; rcases a with i | j
    · dsimp [x]
      have hiN : (i.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      have h1 : (i.val : ℝ) * s ≤ 1 - t := by nlinarith
      constructor <;> [positivity; linarith]
    · dsimp [x]
      have hjN : (j.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      have h1 : (j.val : ℝ) * s ≤ 1 - t := by nlinarith
      constructor <;> [linarith; nlinarith]
  have hprob := atomicMeasure_isUnitIntervalProb w x hw hsum_w hx
  refine ⟨hprob, ?_⟩
  have hs_val := atomicMeasure_prod_apply w x hw hsum_w (measurableSet_distSet s)
  have ht_val := atomicMeasure_prod_apply w x hw hsum_w (measurableSet_distSet t)
  have hLL_s : ∀ i i' : Fin (N + 1), s ≤ |(i.val : ℝ) * s - (i'.val : ℝ) * s| ↔ i ≠ i' := by
    intro i i'
    constructor
    · intro h heq; subst heq; simp at h; linarith
    · intro hne
      have hne_v : i.val ≠ i'.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_v with hlt | hgt
      · have h1 : (i.val : ℝ) + 1 ≤ (i'.val : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by nlinarith)]; nlinarith
      · have h1 : (i'.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by nlinarith)]; nlinarith
  have hRR_s : ∀ j j' : Fin (N + 1), s ≤ |(1 - (j.val : ℝ) * s) - (1 - (j'.val : ℝ) * s)| ↔ j ≠ j' := by
    intro j j'
    have heq : |(1 - (j.val : ℝ) * s) - (1 - (j'.val : ℝ) * s)| = |(j'.val : ℝ) * s - (j.val : ℝ) * s| := by
      congr 1; ring
    rw [heq, hLL_s j' j]; exact ne_comm
  have hLR_s : ∀ i j : Fin (N + 1), s ≤ |(i.val : ℝ) * s - (1 - (j.val : ℝ) * s)| := by
    intro i j
    have hiN : (i.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hjN : (j.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have h1 : (i.val : ℝ) * s ≤ 1 - t := by nlinarith
    have h2 : (j.val : ℝ) * s ≤ 1 - t := by nlinarith
    rw [abs_of_neg (by linarith)]; linarith
  have hRL_s : ∀ j i : Fin (N + 1), s ≤ |(1 - (j.val : ℝ) * s) - (i.val : ℝ) * s| := by
    intro j i; rw [abs_sub_comm]; exact hLR_s i j
  have hLL_t : ∀ i i' : Fin (N + 1), ¬ (t ≤ |(i.val : ℝ) * s - (i'.val : ℝ) * s|) := by
    intro i i'
    have hiN : (i.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hi'N : (i'.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i'.isLt
    have h1 : (i.val : ℝ) * s ≤ 1 - t := by nlinarith
    have h2 : (i'.val : ℝ) * s ≤ 1 - t := by nlinarith
    have h3 : 0 ≤ (i.val : ℝ) * s := by positivity
    have h4 : 0 ≤ (i'.val : ℝ) * s := by positivity
    have habs : |(i.val : ℝ) * s - (i'.val : ℝ) * s| ≤ 1 - t := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    linarith
  have hRR_t : ∀ j j' : Fin (N + 1), ¬ (t ≤ |(1 - (j.val : ℝ) * s) - (1 - (j'.val : ℝ) * s)|) := by
    intro j j'
    have heq : |(1 - (j.val : ℝ) * s) - (1 - (j'.val : ℝ) * s)| = |(j'.val : ℝ) * s - (j.val : ℝ) * s| := by
      congr 1; ring
    rw [heq]; exact hLL_t j' j
  have hLR_t : ∀ i j : Fin (N + 1),
      (t ≤ |(i.val : ℝ) * s - (1 - (j.val : ℝ) * s)|) ↔ i.val + j.val ≤ N := by
    intro i j
    have hiN : (i.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hjN : (j.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have h1 : (i.val : ℝ) * s ≤ 1 - t := by nlinarith
    have h2 : (j.val : ℝ) * s ≤ 1 - t := by nlinarith
    rw [abs_of_neg (by linarith)]
    constructor
    · intro hge
      by_contra hlt
      have hgeN1 : ((N + 1 : ℕ) : ℝ) ≤ (i.val : ℝ) + (j.val : ℝ) := by
        have : N + 1 ≤ i.val + j.val := by omega
        exact_mod_cast this
      nlinarith
    · intro hle
      have hle' : (i.val : ℝ) + (j.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
      nlinarith
  have hRL_t : ∀ j i : Fin (N + 1),
      (t ≤ |(1 - (j.val : ℝ) * s) - (i.val : ℝ) * s|) ↔ i.val + j.val ≤ N := by
    intro j i; rw [abs_sub_comm]; exact hLR_t i j
  -- Evaluate `s`-term: all distinct pairs have `|x a - x b| ≥ s`!
  have hs_eval :
      ((twoSidedAtomic N s p q).prod (twoSidedAtomic N s p q) (distSet s)).toReal =
        (∑ i : Fin (N + 1), p i + ∑ j : Fin (N + 1), q j) ^ 2
          - ∑ i : Fin (N + 1), (p i) ^ 2 - ∑ j : Fin (N + 1), (q j) ^ 2 := by
    change ((atomicMeasure w x).prod (atomicMeasure w x) (distSet s)).toReal = _
    rw [hs_val]
    have hcond : ∀ a b : Fin (N + 1) ⊕ Fin (N + 1),
        ((x a, x b) ∈ distSet s) ↔ a ≠ b := by
      intro a b
      rcases a with i | j <;> rcases b with i' | j'
      · simpa [distSet, x] using hLL_s i i'
      · simp [distSet, x, hLR_s]
      · simp [distSet, x, hRL_s]
      · dsimp [distSet, x]
        exact (hRR_s j j').trans (by simp)
    have hsplit :
        (∑ a, ∑ b, if (x a, x b) ∈ distSet s then w a * w b else 0) +
        (∑ a, w a * w a) = (∑ a, w a) * (∑ b, w b) := by
      have hdiag : ∑ a : Fin (N + 1) ⊕ Fin (N + 1), w a * w a =
          ∑ a, ∑ b, if a = b then w a * w b else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_ite_eq Finset.univ a]; simp
      rw [hdiag, ← Finset.sum_add_distrib]
      calc
        ∑ a, ((∑ b, if (x a, x b) ∈ distSet s then w a * w b else 0) +
              (∑ b, if a = b then w a * w b else 0))
            = ∑ a, ∑ b, w a * w b := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [hcond a b]
              by_cases hab : a = b <;> simp [hab]
        _ = (∑ a, w a) * (∑ b, w b) := by rw [Finset.sum_mul_sum]
    have hsq : ∑ a : Fin (N + 1) ⊕ Fin (N + 1), w a * w a =
        ∑ i : Fin (N + 1), (p i) ^ 2 + ∑ j : Fin (N + 1), (q j) ^ 2 := by
      simp [w, Fintype.sum_sum_type, sq]
    have htot : (∑ a, w a) * (∑ b, w b) = (∑ i : Fin (N + 1), p i + ∑ j : Fin (N + 1), q j) ^ 2 := by
      simp [w, Fintype.sum_sum_type, sq]
    linarith
  -- Evaluate `t`-term: `2 * ∑_{i+j ≤ N} p_i q_j`!
  have ht_eval :
      ((twoSidedAtomic N s p q).prod (twoSidedAtomic N s p q) (distSet t)).toReal =
        2 * ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if i.val + j.val ≤ N then p i * q j else 0 := by
    change ((atomicMeasure w x).prod (atomicMeasure w x) (distSet t)).toReal = _
    rw [ht_val, Fintype.sum_sum_type]
    simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
    have hLL0 : ∑ i : Fin (N + 1), ∑ i' : Fin (N + 1),
        (if (x (Sum.inl i), x (Sum.inl i')) ∈ distSet t then w (Sum.inl i) * w (Sum.inl i') else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun i' _ =>
        ite_eq_right_iff.mpr fun h => absurd h (hLL_t i i')
    have hRR0 : ∑ j : Fin (N + 1), ∑ j' : Fin (N + 1),
        (if (x (Sum.inr j), x (Sum.inr j')) ∈ distSet t then w (Sum.inr j) * w (Sum.inr j') else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ =>
        ite_eq_right_iff.mpr fun h => absurd h (hRR_t j j')
    have hLR_eq : ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (if (x (Sum.inl i), x (Sum.inr j)) ∈ distSet t then w (Sum.inl i) * w (Sum.inr j) else 0) =
        ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if i.val + j.val ≤ N then p i * q j else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        if_congr (hLR_t i j) rfl rfl
    have hRL_eq : ∑ j : Fin (N + 1), ∑ i : Fin (N + 1),
        (if (x (Sum.inr j), x (Sum.inl i)) ∈ distSet t then w (Sum.inr j) * w (Sum.inl i) else 0) =
        ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if i.val + j.val ≤ N then p i * q j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact if_congr (hRL_t j i) (mul_comm (q j) (p i)) rfl
    rw [hLL0, hRR0, hLR_eq, hRL_eq]
    ring
  unfold twoThresholdEnergy Q_tri
  rw [hs_eval, ht_eval]
  ring

/-! ### 2. Part I — Universal Continuous-to-Finite Borel Measure Collapse on `[0, 1]` -/

/-- Left `s`-bins covering `[0, 1 - t]`. -/
def leftBin (s t : ℝ) (i : ℕ) : Set ℝ :=
  Set.Ico ((i : ℝ) * s) (((i + 1 : ℕ) : ℝ) * s) ∩ Set.Icc (0 : ℝ) (1 - t)

/-- Right `s`-bins covering `[t, 1]` (exact mirror image of `leftBin` under `x ↦ 1 - x`). -/
def rightBin (s t : ℝ) (j : ℕ) : Set ℝ :=
  Set.Ioc (1 - ((j + 1 : ℕ) : ℝ) * s) (1 - (j : ℝ) * s) ∩ Set.Icc t (1 : ℝ)

lemma measurableSet_leftBin (s t : ℝ) (i : ℕ) : MeasurableSet (leftBin s t i) :=
  measurableSet_Ico.inter measurableSet_Icc

lemma measurableSet_rightBin (s t : ℝ) (j : ℕ) : MeasurableSet (rightBin s t j) :=
  measurableSet_Ioc.inter measurableSet_Icc

/-- Exact mirror duality: `(fun x => 1 - x) ⁻¹' (leftBin s t i) = rightBin s t i`. -/
lemma preimage_reflect_leftBin (s t : ℝ) (i : ℕ) :
    (fun x : ℝ => 1 - x) ⁻¹' leftBin s t i = rightBin s t i := by
  ext x
  simp only [Set.mem_preimage, leftBin, rightBin, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioc, Set.mem_Icc]
  constructor <;> intro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Master Continuous-to-Finite Borel Measure Collapse Theorem**:
    For ANY `0 < s`, `t ≤ 1`, `2t - 1 ≥ s`, `α ≥ 0`, `N` with `1 - t < (N + 1) * s`, and ANY
    Borel probability measure `μ` supported on `[0, 1]`, the bin weights
    `p_i = μ(L_i).toReal`, `q_j = μ(R_j).toReal` satisfy:
    - `0 ≤ p_i`, `0 ≤ q_j`, `S = ∑ p_i + ∑ q_j ≤ 1`,
    - `twoThresholdEnergy s t α μ ≤ (1 - S^2) + Q_tri N α p q`,
    - if `IsReflectionSymmetric μ`, then `p = q`! -/
theorem continuous_collapse_to_Q_tri (N : ℕ) (s t α : ℝ)
    (hs : 0 < s) (_ht1 : t ≤ 1) (h2t : s ≤ 2 * t - 1) (hα : 0 ≤ α)
    (hNs_lt : 1 - t < ((N + 1 : ℕ) : ℝ) * s)
    (μ : Measure ℝ) (hμ : IsUnitIntervalProb μ) :
    let p : Fin (N + 1) → ℝ := fun i => (μ (leftBin s t i.val)).toReal
    let q : Fin (N + 1) → ℝ := fun j => (μ (rightBin s t j.val)).toReal
    let S : ℝ := ∑ i : Fin (N + 1), p i + ∑ j : Fin (N + 1), q j
    (∀ i, 0 ≤ p i) ∧ (∀ j, 0 ≤ q j) ∧ (0 ≤ S) ∧ (S ≤ 1) ∧
    (twoThresholdEnergy s t α μ ≤ (1 - S ^ 2) + Q_tri N α p q) ∧
    (IsReflectionSymmetric μ → p = q) := by
  rcases hμ with ⟨hprob, hsupp⟩
  have : IsProbabilityMeasure μ := hprob
  have : IsProbabilityMeasure (μ.prod μ) := Measure.prod.instIsProbabilityMeasure μ μ
  intro p q S
  have hp_nonneg : ∀ i, 0 ≤ p i := fun _ => ENNReal.toReal_nonneg
  have hq_nonneg : ∀ j, 0 ≤ q j := fun _ => ENNReal.toReal_nonneg
  have hS_nonneg : 0 ≤ S := add_nonneg (Finset.sum_nonneg fun i _ => hp_nonneg i)
                                       (Finset.sum_nonneg fun j _ => hq_nonneg j)
  -- Disjointness of all `2(N+1)` bins (`L_0..L_N` and `R_0..R_N`):
  let bin : Fin (N + 1) ⊕ Fin (N + 1) → Set ℝ :=
    Sum.elim (fun i => leftBin s t i.val) (fun j => rightBin s t j.val)
  have hbin_meas : ∀ a, MeasurableSet (bin a) := fun a => by
    rcases a with i | j <;> [exact measurableSet_leftBin s t i.val; exact measurableSet_rightBin s t j.val]
  have hbin_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (N + 1) ⊕ Fin (N + 1)))) bin := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro x hxa hxb
    rcases a with i | j <;> rcases b with i' | j'
    · have hne : i.val ≠ i'.val := fun h => hab (congrArg Sum.inl (Fin.ext h))
      dsimp [bin, leftBin] at hxa hxb
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : ((i.val + 1 : ℕ) : ℝ) ≤ (i'.val : ℝ) := by exact_mod_cast hlt
        nlinarith [hxa.1.2, hxb.1.1]
      · have h1 : ((i'.val + 1 : ℕ) : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hgt
        nlinarith [hxb.1.2, hxa.1.1]
    · dsimp [bin, leftBin, rightBin] at hxa hxb
      linarith [hxa.2.2, hxb.2.1]
    · dsimp [bin, leftBin, rightBin] at hxa hxb
      linarith [hxb.2.2, hxa.2.1]
    · have hne : j.val ≠ j'.val := fun h => hab (congrArg Sum.inr (Fin.ext h))
      dsimp [bin, rightBin] at hxa hxb
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : ((j.val + 1 : ℕ) : ℝ) ≤ (j'.val : ℝ) := by exact_mod_cast hlt
        nlinarith [hxa.1.1, hxb.1.2]
      · have h1 : ((j'.val + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hgt
        nlinarith [hxb.1.1, hxa.1.2]
  -- Bound `S ≤ 1`:
  have hS_le1 : S ≤ 1 := by
    have hunion : μ (⋃ a ∈ (Finset.univ : Finset (Fin (N + 1) ⊕ Fin (N + 1))), bin a) =
        ∑ a : Fin (N + 1) ⊕ Fin (N + 1), μ (bin a) :=
      measure_biUnion_finset hbin_disj (fun a _ => hbin_meas a)
    have hle : ∑ a : Fin (N + 1) ⊕ Fin (N + 1), μ (bin a) ≤ 1 := by
      rw [← hunion, ← measure_univ (μ := μ)]
      exact measure_mono (Set.subset_univ _)
    have htoReal : (∑ a : Fin (N + 1) ⊕ Fin (N + 1), μ (bin a)).toReal ≤ 1 := by
      calc (∑ a, μ (bin a)).toReal ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hle
        _ = 1 := ENNReal.toReal_one
    rw [ENNReal.toReal_sum (fun a _ => measure_ne_top μ (bin a))] at htoReal
    simpa [S, p, q, bin, Fintype.sum_sum_type] using htoReal
  -- Step 1: Bound `s`-term `(μ.prod μ (distSet s)).toReal ≤ 1 - ∑ p_i^2 - ∑ q_j^2`!
  have hs_bound :
      (μ.prod μ (distSet s)).toReal ≤
        1 - ∑ i : Fin (N + 1), (p i) ^ 2 - ∑ j : Fin (N + 1), (q j) ^ 2 := by
    let sqBin : Fin (N + 1) ⊕ Fin (N + 1) → Set (ℝ × ℝ) := fun a => bin a ×ˢ bin a
    have hsq_meas : ∀ a, MeasurableSet (sqBin a) := fun a => (hbin_meas a).prod (hbin_meas a)
    have hsq_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (N + 1) ⊕ Fin (N + 1)))) sqBin := by
      intro a ha b hb hab
      rw [Function.onFun, Set.disjoint_left]
      intro z hza hzb
      exact Set.disjoint_left.mp (hbin_disj ha hb hab) hza.1 hzb.1
    set D_union : Set (ℝ × ℝ) := ⋃ a ∈ (Finset.univ : Finset (Fin (N + 1) ⊕ Fin (N + 1))), sqBin a
    have hD_meas : MeasurableSet D_union := Finset.measurableSet_biUnion _ fun a _ => hsq_meas a
    have hD_disj_s : Disjoint (distSet s) D_union := by
      rw [Set.disjoint_left]
      intro z hzs hzD
      simp only [D_union, Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hzD
      rcases hzD with ⟨a, hza⟩
      rcases a with i | j
      · dsimp [sqBin, bin, leftBin] at hza
        have hlt : |z.1 - z.2| < s := abs_sub_lt_iff.mpr ⟨by push_cast at hza; linarith [hza.1.1.1, hza.1.1.2, hza.2.1.1, hza.2.1.2],
                                                           by push_cast at hza; linarith [hza.1.1.1, hza.1.1.2, hza.2.1.1, hza.2.1.2]⟩
        exact not_le_of_gt hlt hzs
      · dsimp [sqBin, bin, rightBin] at hza
        have hlt : |z.1 - z.2| < s := abs_sub_lt_iff.mpr ⟨by push_cast at hza; linarith [hza.1.1.1, hza.1.1.2, hza.2.1.1, hza.2.1.2],
                                                           by push_cast at hza; linarith [hza.1.1.1, hza.1.1.2, hza.2.1.1, hza.2.1.2]⟩
        exact not_le_of_gt hlt hzs
    have hadd_le : (μ.prod μ) (distSet s) + (μ.prod μ) D_union ≤ 1 := by
      rw [← measure_union hD_disj_s hD_meas, ← measure_univ (μ := μ.prod μ)]
      exact measure_mono (Set.subset_univ _)
    have hD_val : (μ.prod μ) D_union = ∑ a : Fin (N + 1) ⊕ Fin (N + 1), μ (bin a) * μ (bin a) := by
      rw [measure_biUnion_finset hsq_disj (fun a _ => hsq_meas a)]
      refine Finset.sum_congr rfl fun a _ => Measure.prod_prod (bin a) (bin a)
    have htoReal : (μ.prod μ (distSet s)).toReal + ((μ.prod μ) D_union).toReal ≤ 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      calc ((μ.prod μ) (distSet s) + (μ.prod μ) D_union).toReal
            ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hadd_le
          _ = 1 := ENNReal.toReal_one
    have hD_real : ((μ.prod μ) D_union).toReal =
        ∑ i : Fin (N + 1), (p i) ^ 2 + ∑ j : Fin (N + 1), (q j) ^ 2 := by
      rw [hD_val, ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
      simp only [ENNReal.toReal_mul, Fintype.sum_sum_type, bin, Sum.elim_inl, Sum.elim_inr, p, q, sq]
    linarith
  -- Step 2: Bound `t`-term `(μ.prod μ (distSet t)).toReal ≤ 2 * ∑_{i+j ≤ N} p_i q_j`!
  have ht_bound :
      (μ.prod μ (distSet t)).toReal ≤
        2 * ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if i.val + j.val ≤ N then p i * q j else 0 := by
    set Icc2 : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hcompl0 : (μ.prod μ) Icc2ᶜ = 0 := by
      have hsub : Icc2ᶜ ⊆ ((Set.Icc (0 : ℝ) 1)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Set.Icc (0 : ℝ) 1)ᶜ) := by
        intro z hz
        simp only [Icc2, Set.mem_compl_iff, Set.mem_prod, not_and_or] at hz
        rcases hz with h1 | h2
        · left; exact ⟨h1, trivial⟩
        · right; exact ⟨trivial, h2⟩
      have hle := measure_mono (μ := μ.prod μ) hsub
      have hun := measure_union_le (μ := μ.prod μ) ((Set.Icc (0 : ℝ) 1)ᶜ ×ˢ Set.univ) (Set.univ ×ˢ (Set.Icc (0 : ℝ) 1)ᶜ)
      rw [Measure.prod_prod, Measure.prod_prod, hsupp, zero_mul, mul_zero, add_zero] at hun
      exact nonpos_iff_eq_zero.mp (hle.trans hun)
    have hEq_inter : (μ.prod μ) (distSet t) = (μ.prod μ) (distSet t ∩ Icc2) := by
      have hsub1 : distSet t ⊆ (distSet t ∩ Icc2) ∪ Icc2ᶜ := by
        intro z hz; by_cases h : z ∈ Icc2 <;> [exact Or.inl ⟨hz, h⟩; exact Or.inr h]
      refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
      calc (μ.prod μ) (distSet t)
          ≤ (μ.prod μ) ((distSet t ∩ Icc2) ∪ Icc2ᶜ) := measure_mono hsub1
        _ ≤ (μ.prod μ) (distSet t ∩ Icc2) + (μ.prod μ) Icc2ᶜ := measure_union_le _ _
        _ = (μ.prod μ) (distSet t ∩ Icc2) := by rw [hcompl0, add_zero]
    -- Cover `distSet t ∩ Icc2` by `⋃_{i+j ≤ N} ((L_i × R_j) ∪ (R_j × L_i))`:
    let validPairs : Finset (Fin (N + 1) × Fin (N + 1)) :=
      Finset.univ.filter (fun ij => ij.1.val + ij.2.val ≤ N)
    have hcover : distSet t ∩ Icc2 ⊆
        ⋃ ij ∈ validPairs, (leftBin s t ij.1.val ×ˢ rightBin s t ij.2.val) ∪
                           (rightBin s t ij.2.val ×ˢ leftBin s t ij.1.val) := by
      intro z ⟨hzt, hz1, hz2⟩
      -- Helper: any `(a, b) ∈ [0,1]^2` with `t ≤ b - a` lands in `L_i × R_j` with `i + j ≤ N`!
      have hpair : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → t ≤ b - a →
          ∃ ij ∈ validPairs, a ∈ leftBin s t ij.1.val ∧ b ∈ rightBin s t ij.2.val := by
        intro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ hba
        have ha_le : a ≤ 1 - t := by linarith
        have hb_ge : t ≤ b := by linarith
        have ha_div : 0 ≤ a / s := div_nonneg ha0 hs.le
        have hb_div : 0 ≤ (1 - b) / s := div_nonneg (by linarith) hs.le
        set i := Nat.floor (a / s)
        set j := Nat.floor ((1 - b) / s)
        have hi_le : (i : ℝ) * s ≤ a := by
          have := Nat.floor_le ha_div; exact (le_div_iff₀ hs).mp this
        have hi_lt : a < ((i + 1 : ℕ) : ℝ) * s := by
          have := Nat.lt_floor_add_one (a / s)
          have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
          rw [hcast]; exact (div_lt_iff₀ hs).mp this
        have hj_le : (j : ℝ) * s ≤ 1 - b := by
          have := Nat.floor_le hb_div; exact (le_div_iff₀ hs).mp this
        have hj_lt : 1 - b < ((j + 1 : ℕ) : ℝ) * s := by
          have := Nat.lt_floor_add_one ((1 - b) / s)
          have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
          rw [hcast]; exact (div_lt_iff₀ hs).mp this
        have hij_sum : ((i + j : ℕ) : ℝ) * s < ((N + 1 : ℕ) : ℝ) * s := by
          have : ((i + j : ℕ) : ℝ) * s = (i : ℝ) * s + (j : ℝ) * s := by push_cast; ring
          linarith
        have hij_le : i + j ≤ N := by
          have hlt_real : ((i + j : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) := lt_of_mul_lt_mul_right hij_sum hs.le
          have hlt_nat : i + j < N + 1 := by exact_mod_cast hlt_real
          omega
        refine ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), ?_, ?_, ?_⟩
        · simp [validPairs, hij_le]
        · exact ⟨⟨hi_le, hi_lt⟩, ⟨ha0, ha_le⟩⟩
        · exact ⟨⟨by linarith, by linarith⟩, ⟨hb_ge, hb1⟩⟩
      have hzt' : t ≤ |z.1 - z.2| := hzt
      simp only [Set.mem_iUnion, exists_prop]
      by_cases hle : z.1 ≤ z.2
      · have hba : t ≤ z.2 - z.1 := by
          have h1 : |z.1 - z.2| = z.2 - z.1 := by rw [abs_of_nonpos (by linarith)]; ring
          linarith [hzt', h1]
        rcases hpair z.1 z.2 hz1 hz2 hba with ⟨ij, hij, hL, hR⟩
        exact ⟨ij, hij, Or.inl ⟨hL, hR⟩⟩
      · have hba : t ≤ z.1 - z.2 := by
          have h1 : |z.1 - z.2| = z.1 - z.2 := abs_of_pos (by linarith)
          linarith [hzt', h1]
        rcases hpair z.2 z.1 hz2 hz1 hba with ⟨ij, hij, hL, hR⟩
        exact ⟨ij, hij, Or.inr ⟨hR, hL⟩⟩
    have hle_enn :
        (μ.prod μ) (distSet t) ≤
          ∑ ij ∈ validPairs, (μ (leftBin s t ij.1.val) * μ (rightBin s t ij.2.val) +
                              μ (rightBin s t ij.2.val) * μ (leftBin s t ij.1.val)) := by
      rw [hEq_inter]
      calc (μ.prod μ) (distSet t ∩ Icc2)
          ≤ (μ.prod μ) (⋃ ij ∈ validPairs,
              (leftBin s t ij.1.val ×ˢ rightBin s t ij.2.val) ∪
              (rightBin s t ij.2.val ×ˢ leftBin s t ij.1.val)) := measure_mono hcover
        _ ≤ ∑ ij ∈ validPairs, (μ.prod μ)
              ((leftBin s t ij.1.val ×ˢ rightBin s t ij.2.val) ∪
               (rightBin s t ij.2.val ×ˢ leftBin s t ij.1.val)) := measure_biUnion_finset_le _ _
        _ ≤ ∑ ij ∈ validPairs,
              ((μ.prod μ) (leftBin s t ij.1.val ×ˢ rightBin s t ij.2.val) +
               (μ.prod μ) (rightBin s t ij.2.val ×ˢ leftBin s t ij.1.val)) :=
            Finset.sum_le_sum fun ij _ => measure_union_le _ _
        _ = ∑ ij ∈ validPairs, (μ (leftBin s t ij.1.val) * μ (rightBin s t ij.2.val) +
                                μ (rightBin s t ij.2.val) * μ (leftBin s t ij.1.val)) := by
            refine Finset.sum_congr rfl fun ij _ => ?_
            rw [Measure.prod_prod, Measure.prod_prod]
    have hfin_rhs :
        (∑ ij ∈ validPairs, (μ (leftBin s t ij.1.val) * μ (rightBin s t ij.2.val) +
                             μ (rightBin s t ij.2.val) * μ (leftBin s t ij.1.val))) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun ij _ =>
        ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _),
                                ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)⟩
    have htoReal := ENNReal.toReal_mono hfin_rhs hle_enn
    rw [ENNReal.toReal_sum (fun ij _ =>
          ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _),
                                  ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)⟩)] at htoReal
    have hsum_eq :
        ∑ ij ∈ validPairs,
          (μ (leftBin s t ij.1.val) * μ (rightBin s t ij.2.val) +
           μ (rightBin s t ij.2.val) * μ (leftBin s t ij.1.val)).toReal =
        2 * ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if i.val + j.val ≤ N then p i * q j else 0 := by
      have hterm : ∀ ij ∈ validPairs,
          (μ (leftBin s t ij.1.val) * μ (rightBin s t ij.2.val) +
           μ (rightBin s t ij.2.val) * μ (leftBin s t ij.1.val)).toReal =
          2 * (p ij.1 * q ij.2) := by
        intro ij _
        rw [ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
                               (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
            ENNReal.toReal_mul, ENNReal.toReal_mul]
        dsimp [p, q]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      dsimp [validPairs]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
    linarith
  -- Step 3: Assemble `twoThresholdEnergy s t α μ ≤ (1 - S^2) + Q_tri N α p q`!
  have hmain : twoThresholdEnergy s t α μ ≤ (1 - S ^ 2) + Q_tri N α p q := by
    unfold twoThresholdEnergy Q_tri
    have hαt : α * (μ.prod μ (distSet t)).toReal ≤
        α * (2 * ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if i.val + j.val ≤ N then p i * q j else 0) :=
      mul_le_mul_of_nonneg_left ht_bound hα
    change (μ.prod μ (distSet s)).toReal + α * (μ.prod μ (distSet t)).toReal ≤
        (1 - S ^ 2) + (S ^ 2 - ∑ i, (p i) ^ 2 - ∑ j, (q j) ^ 2 +
          2 * α * ∑ i, ∑ j, if i.val + j.val ≤ N then p i * q j else 0)
    linarith
  -- Step 4: Reflection symmetry implies `p = q`!
  have hsym : IsReflectionSymmetric μ → p = q := by
    intro hrefl
    funext i
    dsimp [p, q]
    rw [← preimage_reflect_leftBin s t i.val, ← Measure.map_apply measurable_reflect (measurableSet_leftBin s t i.val), hrefl]
  exact ⟨hp_nonneg, hq_nonneg, hS_nonneg, hS_le1, hmain, hsym⟩

/-! ### 3. The Four Crown Continuous Borel Probability Measure Theorems -/

/-- **Theorem T01-A (Universal Even-`N` Permanent Symmetry Locking on `P([0, 1])`)**:
    For EVERY `0 < s`, `t ≤ 1`, `2t - 1 ≥ s`, EVEN `N = 2r` (`m = r + 1 ≥ 1`) with
    `2r * s ≤ 1 - t < (2r + 1) * s`, and EVERY `α ≥ 1`:
    1. Every Borel probability measure `μ` supported on `[0, 1]` satisfies
       `twoThresholdEnergy s t α μ ≤ 1 - 1 / (2(r + 1)) + α / 2`;
    2. Equality is attained by an explicit reflection-symmetric `2(r + 1)`-atom Borel probability measure. -/
theorem continuous_even_symmetry_locking (r : ℕ) (s t α : ℝ)
    (hs : 0 < s) (ht1 : t ≤ 1) (h2t : s ≤ 2 * t - 1) (hα : 1 ≤ α)
    (hNs : ((2 * r : ℕ) : ℝ) * s ≤ 1 - t) (hNs_lt : 1 - t < ((2 * r + 1 : ℕ) : ℝ) * s) :
    (∀ μ : Measure ℝ, IsUnitIntervalProb μ → twoThresholdEnergy s t α μ ≤ V_even (r + 1) α) ∧
    (∃ μ : Measure ℝ, IsUnitIntervalProb μ ∧ IsReflectionSymmetric μ ∧
      twoThresholdEnergy s t α μ = V_even (r + 1) α) := by
  constructor
  · intro μ hμ
    obtain ⟨hp, hq, hS0, hS1, hcol, _⟩ :=
      continuous_collapse_to_Q_tri (2 * r) s t α hs ht1 h2t (by linarith) hNs_lt μ hμ
    set p : Fin (2 * r + 1) → ℝ := fun i => (μ (leftBin s t i.val)).toReal
    set q : Fin (2 * r + 1) → ℝ := fun j => (μ (rightBin s t j.val)).toReal
    set S : ℝ := ∑ i : Fin (2 * r + 1), p i + ∑ j : Fin (2 * r + 1), q j
    have hQ := Q_tri_even_le r α hα p q hp hq
    have hVge1 : 1 ≤ V_even (r + 1) α := by
      unfold V_even
      have h1 : 1 / (2 * ((r + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
        linarith
      linarith
    have hS2_le1 : S ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · obtain ⟨hw, hsum, hQ⟩ := Q_tri_even_attained r α
    let w : Fin (2 * r + 1) → ℝ := fun i => if i.val < r + 1 then 1 / (2 * ((r + 1 : ℕ) : ℝ)) else 0
    obtain ⟨hprob, hE⟩ :=
      twoSidedAtomic_realization (2 * r) s t α hs ht1 h2t hNs hNs_lt w w hw hw hsum
    exact ⟨twoSidedAtomic (2 * r) s w w, hprob, twoSidedAtomic_reflectionSymmetric (2 * r) s w, by rw [hE, hQ]⟩

/-- **Theorem T01-B (Exact Golden-Ratio Spontaneous Symmetry Breaking on `P([0, 1])` for `N = 1`)**:
    For EVERY `0 < s`, `t ≤ 1`, `2t - 1 ≥ s`, `s ≤ 1 - t < 2s` (`N = 1`), and EVERY `α ≥ 1`:
    1. **Symmetric Phase (`1 ≤ α ≤ φ`)**: Every `μ ∈ P([0, 1])` satisfies `I_{s,t,α}(μ) ≤ V_sym 1 α`,
       attained by an explicit reflection-symmetric 4-atom Borel probability measure;
    2. **Symmetry-Broken Phase (`α ≥ φ`)**: Every `μ ∈ P([0, 1])` satisfies `I_{s,t,α}(μ) ≤ V_asym 1 α`,
       attained by an explicit asymmetric 3-atom Borel probability measure;
    3. **Strict Spontaneous Symmetry Breaking (`α > φ`)**: Every reflection-symmetric Borel
       probability measure on `[0, 1]` satisfies `I_{s,t,α}(μ) ≤ V_sym 1 α < V_asym 1 α`! -/
theorem continuous_golden_ratio_ssb (s t α : ℝ)
    (hs : 0 < s) (ht1 : t ≤ 1) (h2t : s ≤ 2 * t - 1) (hα : 1 ≤ α)
    (h1s : s ≤ 1 - t) (h2s : 1 - t < 2 * s) :
    (α ≤ φ_golden →
      (∀ μ : Measure ℝ, IsUnitIntervalProb μ → twoThresholdEnergy s t α μ ≤ V_sym 1 α) ∧
      (∃ μ : Measure ℝ, IsUnitIntervalProb μ ∧ IsReflectionSymmetric μ ∧
        twoThresholdEnergy s t α μ = V_sym 1 α)) ∧
    (φ_golden ≤ α →
      (∀ μ : Measure ℝ, IsUnitIntervalProb μ → twoThresholdEnergy s t α μ ≤ V_asym 1 α) ∧
      (∃ μ : Measure ℝ, IsUnitIntervalProb μ ∧
        twoThresholdEnergy s t α μ = V_asym 1 α)) ∧
    (φ_golden < α →
      ∀ μ : Measure ℝ, IsUnitIntervalProb μ → IsReflectionSymmetric μ →
        twoThresholdEnergy s t α μ ≤ V_sym 1 α ∧ V_sym 1 α < V_asym 1 α) := by
  have hNs : ((1 : ℕ) : ℝ) * s ≤ 1 - t := by simpa using h1s
  have hNs_lt : 1 - t < ((1 + 1 : ℕ) : ℝ) * s := by push_cast; linarith
  have hVsym_ge1 : 1 ≤ V_sym 1 α := by
    unfold V_sym
    simp only [Nat.cast_one, one_mul]
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hVasym_ge1 : 1 ≤ V_asym 1 α := by
    unfold V_asym
    simp only [Nat.cast_one, one_mul]
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `1 ≤ α ≤ φ`
    intro hleφ
    constructor
    · intro μ hμ
      obtain ⟨_, _, hS0, hS1, hcol, _⟩ :=
        continuous_collapse_to_Q_tri 1 s t α hs ht1 h2t (by linarith) hNs_lt μ hμ
      set p : Fin 2 → ℝ := fun i => (μ (leftBin s t i.val)).toReal
      set q : Fin 2 → ℝ := fun j => (μ (rightBin s t j.val)).toReal
      set S : ℝ := ∑ i : Fin 2, p i + ∑ j : Fin 2, q j
      have hQ := Q_tri_one_sym_le α (by linarith) hleφ p q
      have hSeq : p 0 + p 1 + q 0 + q 1 = S := by dsimp [S]; simp [Fin.sum_univ_two]; ring
      rw [hSeq] at hQ
      have hS2 : S ^ 2 ≤ 1 := by nlinarith
      nlinarith
    · let w : Fin 2 → ℝ := ![ (α + 1) / (2 * (α + 2)), 1 / (2 * (α + 2)) ]
      have hw : ∀ i : Fin 2, 0 ≤ w i := by
        intro i; fin_cases i <;> dsimp [w] <;> positivity
      have hsum : ∑ i : Fin 2, w i + ∑ j : Fin 2, w j = 1 := by
        simp only [Fin.sum_univ_two, w, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [show α + 2 ≠ 0 by linarith]; ring
      obtain ⟨hprob, hE⟩ := twoSidedAtomic_realization 1 s t α hs ht1 h2t hNs hNs_lt w w hw hw hsum
      have hQ : Q_tri 1 α w w = V_sym 1 α := by
        rw [Q_tri_one_eq_Q_core]
        unfold Q_core V_sym
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, one_mul, div_one]
        field_simp [show α + 2 ≠ 0 by linarith, show α + 1 + 1 ≠ 0 by linarith]
        ring
      exact ⟨twoSidedAtomic 1 s w w, hprob, twoSidedAtomic_reflectionSymmetric 1 s w, by rw [hE, hQ]⟩
  · -- Part 2: `φ ≤ α`
    intro hgeφ
    constructor
    · intro μ hμ
      obtain ⟨hp, hq, hS0, hS1, hcol, _⟩ :=
        continuous_collapse_to_Q_tri 1 s t α hs ht1 h2t (by linarith) hNs_lt μ hμ
      set p : Fin 2 → ℝ := fun i => (μ (leftBin s t i.val)).toReal
      set q : Fin 2 → ℝ := fun j => (μ (rightBin s t j.val)).toReal
      set S : ℝ := ∑ i : Fin 2, p i + ∑ j : Fin 2, q j
      have hQ := Q_tri_one_asym_le α hgeφ p q (hp 1) (hq 1)
      have hSeq : p 0 + p 1 + q 0 + q 1 = S := by dsimp [S]; simp [Fin.sum_univ_two]; ring
      rw [hSeq] at hQ
      have hS2 : S ^ 2 ≤ 1 := by nlinarith
      nlinarith
    · let p : Fin 2 → ℝ := ![ (α + 1) / (4 * α + 3), (α + 1) / (4 * α + 3) ]
      let q : Fin 2 → ℝ := ![ (2 * α + 1) / (4 * α + 3), 0 ]
      have hp : ∀ i : Fin 2, 0 ≤ p i := by intro i; fin_cases i <;> dsimp [p] <;> positivity
      have hq : ∀ j : Fin 2, 0 ≤ q j := by intro j; fin_cases j <;> dsimp [q] <;> positivity
      have hsum : ∑ i : Fin 2, p i + ∑ j : Fin 2, q j = 1 := by
        simp only [Fin.sum_univ_two, p, q, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [show 4 * α + 3 ≠ 0 by linarith]; ring
      obtain ⟨hprob, hE⟩ := twoSidedAtomic_realization 1 s t α hs ht1 h2t hNs hNs_lt p q hp hq hsum
      have hQ : Q_tri 1 α p q = V_asym 1 α := by
        rw [Q_tri_one_eq_Q_core]
        unfold Q_core V_asym
        simp only [p, q, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, one_mul, div_one]
        field_simp [show 4 * α + 3 ≠ 0 by linarith, show 2 * (1 + 1) * α + 2 + 1 ≠ 0 by linarith]
        ring
      exact ⟨twoSidedAtomic 1 s p q, hprob, by rw [hE, hQ]⟩
  · -- Part 3: Strict SSB against ALL reflection-symmetric Borel probability measures for `α > φ`!
    intro hgtφ μ hμ hrefl
    refine ⟨?_, V_sym_lt_V_asym_one α hgtφ⟩
    obtain ⟨_, _, hS0, hS1, hcol, hsym⟩ :=
      continuous_collapse_to_Q_tri 1 s t α hs ht1 h2t (by linarith) hNs_lt μ hμ
    set p : Fin 2 → ℝ := fun i => (μ (leftBin s t i.val)).toReal
    set q : Fin 2 → ℝ := fun j => (μ (rightBin s t j.val)).toReal
    set S : ℝ := ∑ i : Fin 2, p i + ∑ j : Fin 2, q j
    have hpq : p = q := hsym hrefl
    have hQ := Q_tri_one_symmetric_le α (by linarith) p
    have hSeq : 2 * (p 0 + p 1) = S := by
      dsimp [S]; rw [← hpq]; simp [Fin.sum_univ_two]; ring
    rw [hSeq] at hQ
    rw [← hpq] at hcol
    have hS2 : S ^ 2 ≤ 1 := by nlinarith
    nlinarith

/-- **Theorem T01-C (Even `N = 2r ≥ 6` Re-Entrant Asymmetry Bubble on `P([0, 1])`)**:
    For EVERY `r ≥ 3` (`m = r + 1 ≥ 4`, `N = 2r ≥ 6`) and `0 < s, t ≤ 1, 2t - 1 ≥ s` with
    `2r * s ≤ 1 - t < (2r + 1) * s`, on the EXPLICIT open window `(1 - 1 / (6m), 1) ⊂ (0, 1)`:
    1. `V_even_sym_ext m α` (which bounds all symmetric `(m + 1, m + 1)` states on `G_{2r}(α)` by
       `Q_tri_even_sym_ext_le`) is attained by an explicit reflection-symmetric Borel probability measure;
    2. An explicit **non-reflection-symmetric** Borel probability measure `μ ∈ P([0, 1])` strictly
       beats BOTH `V_even m α` (all symmetric `(m, m)` states by `Q_tri_even_sym_mm_le`) AND
       `V_even_sym_ext m α`! -/
theorem continuous_even_reentrant_bubble (r : ℕ) (hr : 3 ≤ r) (s t : ℝ)
    (hs : 0 < s) (ht1 : t ≤ 1) (h2t : s ≤ 2 * t - 1)
    (hNs : ((2 * r : ℕ) : ℝ) * s ≤ 1 - t) (hNs_lt : 1 - t < ((2 * r + 1 : ℕ) : ℝ) * s) :
    let m := r + 1
    let α_re : ℝ := 1 - 1 / (6 * (m : ℝ))
    α_re ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ α ∈ Set.Ioo α_re 1,
      (∃ μ_sym : Measure ℝ, IsUnitIntervalProb μ_sym ∧ IsReflectionSymmetric μ_sym ∧
        twoThresholdEnergy s t α μ_sym = V_even_sym_ext m α) ∧
      (∃ μ : Measure ℝ, IsUnitIntervalProb μ ∧ ¬ IsReflectionSymmetric μ ∧
        V_even m α < twoThresholdEnergy s t α μ ∧
        V_even_sym_ext m α < twoThresholdEnergy s t α μ) := by
  intro m α_re
  obtain ⟨hα_re, hbub⟩ := reentrant_bubble_exists_for_m_ge_4 r hr
  refine ⟨hα_re, ?_⟩
  intro α hα
  have hα_pos : 0 < α := lt_trans hα_re.1 hα.1
  constructor
  · obtain ⟨ps, hps, _, hsum_s, hQs⟩ := Q_tri_even_sym_ext_attained r (by omega) α hα_pos hα.2
    obtain ⟨hprob_s, hEs⟩ := twoSidedAtomic_realization (2 * r) s t α hs ht1 h2t hNs hNs_lt ps ps hps hps hsum_s
    exact ⟨twoSidedAtomic (2 * r) s ps ps, hprob_s, twoSidedAtomic_reflectionSymmetric (2 * r) s ps, by rw [hEs, hQs]⟩
  · obtain ⟨_, hgt_even, hgt_sym_ext, p, q, hp, hq, hsum, hLR_ne, hQ⟩ := hbub α hα
    obtain ⟨hprob, hE⟩ := twoSidedAtomic_realization (2 * r) s t α hs ht1 h2t hNs hNs_lt p q hp hq hsum
    refine ⟨twoSidedAtomic (2 * r) s p q, hprob, ?_, by rw [hE, hQ]; exact hgt_even, by rw [hE, hQ]; exact hgt_sym_ext⟩
    -- Prove `¬ IsReflectionSymmetric (twoSidedAtomic (2 * r) s p q)` via mass on `[0, 1 - t]` vs `[t, 1]`!
    intro hrefl
    have hIccL : twoSidedAtomic (2 * r) s p q (Set.Icc (0 : ℝ) (1 - t)) =
        ENNReal.ofReal (∑ i : Fin (2 * r + 1), p i) := by
      unfold twoSidedAtomic
      rw [atomicMeasure_apply _ _ measurableSet_Icc, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have hL : ∀ i : Fin (2 * r + 1),
          (Set.Icc (0 : ℝ) (1 - t)).indicator (1 : ℝ → ℝ≥0∞) ((i.val : ℝ) * s) = 1 := by
        intro i
        have hiN : (i.val : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
        have hmem : (i.val : ℝ) * s ∈ Set.Icc (0 : ℝ) (1 - t) := ⟨by positivity, by nlinarith⟩
        rw [Set.indicator_of_mem hmem]; rfl
      have hR : ∀ j : Fin (2 * r + 1),
          (Set.Icc (0 : ℝ) (1 - t)).indicator (1 : ℝ → ℝ≥0∞) (1 - (j.val : ℝ) * s) = 0 := by
        intro j
        have hjN : (j.val : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
        have hgt : 1 - t < 1 - (j.val : ℝ) * s := by nlinarith
        have hnot : (1 - (j.val : ℝ) * s) ∉ Set.Icc (0 : ℝ) (1 - t) :=
          fun hmem => not_le_of_gt hgt hmem.2
        rw [Set.indicator_of_notMem hnot]
      simp_rw [hL, hR, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i)]
    have hIccR : twoSidedAtomic (2 * r) s p q (Set.Icc t (1 : ℝ)) =
        ENNReal.ofReal (∑ j : Fin (2 * r + 1), q j) := by
      unfold twoSidedAtomic
      rw [atomicMeasure_apply _ _ measurableSet_Icc, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have hL : ∀ i : Fin (2 * r + 1),
          (Set.Icc t (1 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) ((i.val : ℝ) * s) = 0 := by
        intro i
        have hiN : (i.val : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
        have hlt : (i.val : ℝ) * s < t := by nlinarith
        have hnot : (i.val : ℝ) * s ∉ Set.Icc t (1 : ℝ) :=
          fun hmem => not_le_of_gt hlt hmem.1
        rw [Set.indicator_of_notMem hnot]
      have hR : ∀ j : Fin (2 * r + 1),
          (Set.Icc t (1 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) (1 - (j.val : ℝ) * s) = 1 := by
        intro j
        have hjN : (j.val : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
        have hmem : (1 - (j.val : ℝ) * s) ∈ Set.Icc t (1 : ℝ) := ⟨by nlinarith, by nlinarith⟩
        rw [Set.indicator_of_mem hmem]; rfl
      simp_rw [hL, hR, mul_one, mul_zero, Finset.sum_const_zero, zero_add]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hq j)]
    have hpre : (fun x : ℝ => 1 - x) ⁻¹' Set.Icc (0 : ℝ) (1 - t) = Set.Icc t (1 : ℝ) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Icc]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have heq_m : twoSidedAtomic (2 * r) s p q (Set.Icc (0 : ℝ) (1 - t)) =
        twoSidedAtomic (2 * r) s p q (Set.Icc t (1 : ℝ)) := by
      rw [← hpre, ← Measure.map_apply measurable_reflect measurableSet_Icc, hrefl]
    rw [hIccL, hIccR] at heq_m
    have hLR_eq : ∑ i : Fin (2 * r + 1), p i = ∑ j : Fin (2 * r + 1), q j := by
      have h1 := congrArg ENNReal.toReal heq_m
      rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hp i),
          ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ => hq j)] at h1
      exact h1
    exact hLR_ne hLR_eq

/-- **Theorem T01-D (Sharpness Counterexample: Dropping `t ≥ 1/2` / `2t - 1 < 0` Breaks the Bipartite Law)**:
    At `s = 1/9, t = 4/9` (`t < 1/2`, so `2t - 1 = -1/9 < 0`), the 3-atom uniform Borel probability
    measure `(1/3)(δ_0 + δ_{4/9} + δ_{8/9})` on `[0, 1]` achieves exact energy `(2/3)(1 + α)`, which
    strictly exceeds `1 + α / 2` and EVERY bipartite `V_even m α` (`m ≥ 1`) for all `α > 2`! -/
theorem continuous_sharpness_counterexample_below_half (α : ℝ) (hα : 2 < α) :
    ∃ μ : Measure ℝ, IsUnitIntervalProb μ ∧
      twoThresholdEnergy (1 / 9) (4 / 9) α μ = (2 / 3) * (1 + α) ∧
      1 + α / 2 < twoThresholdEnergy (1 / 9) (4 / 9) α μ ∧
      (∀ m : ℕ, 1 ≤ m → V_even m α < twoThresholdEnergy (1 / 9) (4 / 9) α μ) := by
  let w : Fin 3 → ℝ := fun _ => 1 / 3
  let x : Fin 3 → ℝ := ![0, 4 / 9, 8 / 9]
  have hw : ∀ i : Fin 3, 0 ≤ w i := fun _ => by dsimp [w]; norm_num
  have hsum : ∑ i : Fin 3, w i = 1 := by simp [w]
  have hx : ∀ i : Fin 3, x i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i; fin_cases i <;> dsimp [x] <;> norm_num
  have hE : twoThresholdEnergy (1 / 9) (4 / 9) α (atomicMeasure w x) = (2 / 3) * (1 + α) := by
    unfold twoThresholdEnergy
    rw [atomicMeasure_prod_apply w x hw hsum (measurableSet_distSet (1 / 9)),
        atomicMeasure_prod_apply w x hw hsum (measurableSet_distSet (4 / 9))]
    simp only [Fin.sum_univ_three, w, x, distSet, Set.mem_ofPred_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
    ring
  refine ⟨atomicMeasure w x, atomicMeasure_isUnitIntervalProb w x hw hsum hx, hE, by rw [hE]; linarith, ?_⟩
  intro m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hinv_pos : (0 : ℝ) < 1 / (2 * (m : ℝ)) := by positivity
  unfold V_even
  rw [hE]
  linarith

end TheoremataNoctis.T01
