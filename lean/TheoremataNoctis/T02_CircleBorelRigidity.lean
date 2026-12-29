import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TheoremataNoctis.T02_MetricCollapse
import TheoremataNoctis.T02_ChebyshevCascade
import TheoremataNoctis.T02_CoexistenceAndEven

/-!
# Theoremata Noctis — T02 Module 4: Infinite-Dimensional Borel Folding,
# Universal 3-Cycle Atomic Rigidity, and Complete Continuous `O(2)` Symmetry-Breaking
# Chebyshev Path-Cascade Master Theorem on `UnitAddCircle = ℝ / ℤ`

For EVERY odd `m = 2k + 1 ≥ 5` (`k ≥ 2`) with commensurate thresholds `s = 1 / m`, `t = k / m`
(`2t + s = 1`) and EVERY coupling `α > 0`, this module proves with `0 sorry`, `0 admit`, `0 axiom`,
`0 native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only:

1. **`star_bin_geometry`**: Canonical Borel coordinate `liftIco : UnitAddCircle → [0, 1)`, measurable
   disjoint bin partition `starBin k l` induced by the internal star-polygon bijection
   `l ↦ (k * l) % (2k + 1)` (inverse `(2k - 1) * j % (2k + 1)`), and exact pairwise distance equivalences:
   - same bin ⇒ `dist < 1 / m`;
   - non-adjacent star-polygon bins ⇒ `dist < k / m`;
   - `t`-edge `l → l + 1` (raw shift `+k`) ⇒ `k / m ≤ dist ↔ u(x) ≤ u(y)`;
   - `s`-edge `l + 2 → l` (raw shift `+1`) ⇒ `1 / m ≤ dist ↔ u(z) ≤ u(x)`.
2. **`circle_odd_borel_folding`**: Zero-loss infinite-dimensional Borel folding
   `twoThresholdMetricEnergy (1 / m) (k / m) α μ ≤ F_cycle m α (starWeight k μ)` for ALL
   `μ ∈ P(UnitAddCircle)` and `α ≥ 0`, with exact a.e. zero-loss equality characterization for `α > 0`.
3. **`starAtomicMeasure_attains`**: Exact zero-loss realization by the rotated regular `m`-gon
   lattice atomic measure `starAtomicMeasure k u0 w` for ANY `u0 ∈ [0, 1)` and ANY `w ∈ Δ_m`.
4. **`circle_odd_three_cycle_atomic_rigidity` & `circle_odd_three_cycle_atomic_rigidity_unique`**:
   Universal 3-Cycle Atomic Rigidity Lock — for ALL odd `m = 2k + 1 ≥ 5` and ALL `α > 0`, EVERY
   global maximizer `μ ∈ P(UnitAddCircle)` is PURELY ATOMIC on a UNIQUE rigidly rotated regular
   `m`-gon lattice (`∃! u0 ∈ [0, 1), μ = starAtomicMeasure k u0 w`).
   No atomless, singular-continuous, or non-lattice measure can attain the global maximum at any `α > 0`.
5. **`circle_odd_O2_chebyshev_cascade_master`**: Complete Continuous `O(2)` Symmetry-Breaking
   Chebyshev Path-Cascade Master Theorem on `UnitAddCircle`, classifying ALL global Borel maximizers
   across all five regimes (`0 < α < α_ssb m`, `α = α_ssb m` 2D regular `m`-gon coexistence skipping
   `P_{m-1}`, strict `P_r` cascade `4 ≤ r ≤ m - 2`, critical `α_path r` 1D chiral-sliding necklace
   with exact `|t| ≤ tan(π/(r+1))/(r+1)`, and immortal `P_3` terminal phase `α > φ_gold`).
-/

namespace TheoremataNoctis.T02

open MeasureTheory Set
open scoped BigOperators ENNReal Classical

/-! =========================================================================
    PART 1: CANONICAL BOREL COORDINATE `liftIco : UnitAddCircle → [0, 1)`
            & STAR-POLYGON PARTITION GEOMETRY
    ========================================================================= -/

/-- Canonical projection `ℝ → UnitAddCircle = AddCircle (1 : ℝ)`. -/
def coeC (t : ℝ) : UnitAddCircle := (t : UnitAddCircle)

/-- Canonical representative `liftIco : UnitAddCircle → [0, 1)` via `Quotient.lift Int.fract`. -/
noncomputable def liftIco : UnitAddCircle → ℝ :=
  Quotient.lift Int.fract fun a b (hab : QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ)) a b) => by
    rw [QuotientAddGroup.leftRel_apply] at hab
    obtain ⟨n, hn⟩ := hab
    simp only [zsmul_eq_mul, mul_one] at hn
    have hb : b = a + (n : ℝ) := by linarith
    rw [hb]; unfold Int.fract; rw [Int.floor_add_intCast]; push_cast; ring

private lemma liftIco_coe (t : ℝ) : liftIco (coeC t) = Int.fract t := rfl

private lemma liftIco_mem_Ico (x : UnitAddCircle) : liftIco x ∈ Set.Ico (0 : ℝ) 1 := by
  induction x using QuotientAddGroup.induction_on with
  | H t => exact ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩

private lemma coeC_liftIco (x : UnitAddCircle) : coeC (liftIco x) = x := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    change coeC (Int.fract t) = coeC t
    dsimp [coeC]
    rw [QuotientAddGroup.eq]
    change -(Int.fract t) + t ∈ AddSubgroup.zmultiples (1 : ℝ)
    refine ⟨⌊t⌋, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.fract]
    ring

private lemma liftIco_coe_of_mem {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) : liftIco (coeC t) = t := by
  rw [liftIco_coe, Int.fract_eq_self.mpr ht]

/-- `liftIco : UnitAddCircle → ℝ` is Borel measurable (proved via metric open balls!). -/
private lemma measurable_liftIco : Measurable liftIco := by
  refine measurable_of_Iio fun a => ?_
  by_cases ha0 : a ≤ 0
  · have hemp : liftIco ⁻¹' Set.Iio a = ∅ := by
      ext x; simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      exact le_trans ha0 (liftIco_mem_Ico x).1
    rw [hemp]; exact MeasurableSet.empty
  · push Not at ha0
    by_cases ha1 : 1 ≤ a
    · have huniv : liftIco ⁻¹' Set.Iio a = Set.univ := by
        ext x; simp only [mem_preimage, mem_Iio, mem_univ, iff_true]
        exact lt_of_lt_of_le (liftIco_mem_Ico x).2 ha1
      rw [huniv]; exact MeasurableSet.univ
    · push Not at ha1
      -- For `a ∈ (0, 1)`: `liftIco ⁻¹' (-∞, a) = {coeC 0} ∪ Metric.ball (coeC (a / 2)) (a / 2)`!
      have heq : liftIco ⁻¹' Set.Iio a = {coeC 0} ∪ Metric.ball (coeC (a / 2)) (a / 2) := by
        ext x
        simp only [mem_preimage, mem_Iio, mem_union, mem_singleton_iff, Metric.mem_ball]
        have hx := liftIco_mem_Ico x
        constructor
        · intro hlt
          rcases eq_or_lt_of_le hx.1 with h0 | hpos
          · left; rw [← coeC_liftIco x, ← h0]
          · right
            rw [← coeC_liftIco x, dist_eq_norm]
            dsimp [coeC]
            rw [← QuotientAddGroup.mk_sub]
            have habs : |liftIco x - a / 2| ≤ |(1 : ℝ)| / 2 := by
              rw [abs_one, abs_le]; constructor <;> linarith
            rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr habs, abs_lt]
            constructor <;> linarith
        · rintro (rfl | hball)
          · rw [liftIco_coe_of_mem ⟨le_refl _, by norm_num⟩]; exact ha0
          · rw [← coeC_liftIco x, dist_eq_norm] at hball
            dsimp [coeC] at hball
            rw [← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq] at hball
            set n : ℤ := round (liftIco x - a / 2)
            have hn0 : n = 0 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hneg | hpos
              · have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
                have hgt : a / 2 < liftIco x - a / 2 - (n : ℝ) := by linarith [hx.1]
                linarith [le_abs_self (liftIco x - a / 2 - (n : ℝ))]
              · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
                have hgt : a / 2 < -(liftIco x - a / 2 - (n : ℝ)) := by linarith [hx.2]
                linarith [neg_le_abs (liftIco x - a / 2 - (n : ℝ))]
            rw [hn0, Int.cast_zero, sub_zero, abs_lt] at hball
            linarith
      rw [heq]
      exact (measurableSet_singleton _).union Metric.isOpen_ball.measurableSet

/-- Raw half-open arc bin `B_j = liftIco ⁻¹' [j/m, (j+1)/m)` on `UnitAddCircle`. -/
noncomputable def rawBin (m : ℕ) (j : ℕ) : Set UnitAddCircle :=
  liftIco ⁻¹' Set.Ico ((j : ℝ) / (m : ℝ)) (((j + 1 : ℕ) : ℝ) / (m : ℝ))

/-- Star-polygon permutation `l ↦ (k * l) % (2k + 1)` on `Fin (2k + 1)`. -/
def starIdx (k : ℕ) (l : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
  ⟨(k * l.val) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩

/-- Explicit two-sided inverse `j ↦ ((2k - 1) * j) % (2k + 1)` of `starIdx k`. -/
def starInv (k : ℕ) (j : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
  ⟨((2 * k - 1) * j.val) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩

/-- Star-polygon arc bin `B̃_l = B_{(k * l) % (2k + 1)}`. -/
noncomputable def starBin (k : ℕ) (l : Fin (2 * k + 1)) : Set UnitAddCircle :=
  rawBin (2 * k + 1) (starIdx k l).val

/-- Bin weight vector `w_l(μ) = μ(B̃_l).toReal` induced by any Borel measure `μ` on `UnitAddCircle`. -/
noncomputable def starWeight (k : ℕ) (μ : Measure UnitAddCircle) (l : Fin (2 * k + 1)) : ℝ :=
  (μ (starBin k l)).toReal

/-- Local fractional coordinate `u_l(x) = (2k + 1) * liftIco x - (k * l % (2k + 1))` (lies in `[0, 1)` on `starBin k l`). -/
noncomputable def uCoord (k : ℕ) (l : Fin (2 * k + 1)) (x : UnitAddCircle) : ℝ :=
  ((2 * k + 1 : ℕ) : ℝ) * liftIco x - ((starIdx k l).val : ℝ)

/-- Rotated regular `(2k + 1)`-gon lattice point `x_l(u0) = coeC (((k * l) % (2k+1) + u0) / (2k+1))`. -/
noncomputable def starPt (k : ℕ) (u0 : ℝ) (l : Fin (2 * k + 1)) : UnitAddCircle :=
  coeC ((((starIdx k l).val : ℝ) + u0) / ((2 * k + 1 : ℕ) : ℝ))

/-- Purely atomic Borel measure supported on the rotated regular `(2k + 1)`-gon lattice with offset `u0`. -/
noncomputable def starAtomicMeasure (k : ℕ) (u0 : ℝ) (w : Fin (2 * k + 1) → ℝ) : Measure UnitAddCircle :=
  Measure.sum (fun l : Fin (2 * k + 1) => ENNReal.ofReal (w l) • Measure.dirac (starPt k u0 l))

private lemma starIdx_leftInv (k : ℕ) (hk : 2 ≤ k) (l : Fin (2 * k + 1)) :
    starInv k (starIdx k l) = l := by
  apply Fin.ext; dsimp [starInv, starIdx]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hid : (2 * k - 1) * (k * l.val) = l.val + ((k - 1) * l.val) * (2 * k + 1) := by
    zify [show 1 ≤ 2 * k by omega, show 1 ≤ k by omega]; ring
  rw [hid, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l.isLt]

private lemma starIdx_rightInv (k : ℕ) (hk : 2 ≤ k) (j : Fin (2 * k + 1)) :
    starIdx k (starInv k j) = j := by
  apply Fin.ext; dsimp [starInv, starIdx]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hid : k * ((2 * k - 1) * j.val) = j.val + ((k - 1) * j.val) * (2 * k + 1) := by
    zify [show 1 ≤ 2 * k by omega, show 1 ≤ k by omega]; ring
  rw [hid, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

private lemma starIdx_injective (k : ℕ) (hk : 2 ≤ k) : Function.Injective (starIdx k) :=
  fun a b h => by have := congrArg (starInv k) h; rwa [starIdx_leftInv k hk, starIdx_leftInv k hk] at this

private lemma starIdx_gap_k_iff (k : ℕ) (hk : 2 ≤ k) (l1 l2 : Fin (2 * k + 1)) :
    ((starIdx k l2).val + (2 * k + 1) - (starIdx k l1).val) % (2 * k + 1) = k ↔
      l2.val = (l1.val + 1) % (2 * k + 1) := by
  have hm_pos : 0 < 2 * k + 1 := by omega
  have hj1 : (starIdx k l1).val < 2 * k + 1 := (starIdx k l1).isLt
  have hj2 : (starIdx k l2).val < 2 * k + 1 := (starIdx k l2).isLt
  constructor
  · intro hgap
    have hmod_eq : (k * l2.val) % (2 * k + 1) = (k * ((l1.val + 1) % (2 * k + 1))) % (2 * k + 1) := by
      have h1 : (starIdx k l2).val = ((starIdx k l1).val + k) % (2 * k + 1) := by
        by_cases hlt : (starIdx k l1).val ≤ (starIdx k l2).val
        · have hsub : (starIdx k l2).val + (2 * k + 1) - (starIdx k l1).val =
              ((starIdx k l2).val - (starIdx k l1).val) + (2 * k + 1) := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hgap
          rw [show (starIdx k l1).val + k = (starIdx k l2).val by omega, Nat.mod_eq_of_lt hj2]
        · have hsub : (starIdx k l2).val + (2 * k + 1) - (starIdx k l1).val < 2 * k + 1 := by omega
          rw [Nat.mod_eq_of_lt hsub] at hgap
          rw [show (starIdx k l1).val + k = (starIdx k l2).val + (2 * k + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hj2]
      have h2 : ((starIdx k l1).val + k) % (2 * k + 1) = (k * ((l1.val + 1) % (2 * k + 1))) % (2 * k + 1) := by
        dsimp [starIdx]
        rw [Nat.mod_add_mod, show k * l1.val + k = k * (l1.val + 1) by ring, Nat.mul_mod_mod]
      exact h1.trans h2
    have hfin : starIdx k l2 = starIdx k ⟨(l1.val + 1) % (2 * k + 1), Nat.mod_lt _ hm_pos⟩ := Fin.ext hmod_eq
    have := congrArg Fin.val (starIdx_injective k hk hfin)
    exact this
  · intro hl2
    have hj2_eq : (starIdx k l2).val = ((starIdx k l1).val + k) % (2 * k + 1) := by
      dsimp [starIdx]
      rw [hl2, Nat.mul_mod_mod, show k * (l1.val + 1) = k * l1.val + k by ring, Nat.mod_add_mod]
    rw [hj2_eq]
    by_cases hlt : (starIdx k l1).val + k < 2 * k + 1
    · rw [Nat.mod_eq_of_lt hlt,
          show (starIdx k l1).val + k + (2 * k + 1) - (starIdx k l1).val = k + (2 * k + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hmod : ((starIdx k l1).val + k) % (2 * k + 1) = (starIdx k l1).val + k - (2 * k + 1) := by
        conv_lhs => rw [show (starIdx k l1).val + k = ((starIdx k l1).val + k - (2 * k + 1)) + (2 * k + 1) by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show (starIdx k l1).val + k - (2 * k + 1) + (2 * k + 1) - (starIdx k l1).val = k by omega,
          Nat.mod_eq_of_lt (by omega)]

private lemma starIdx_gap_one_of_step2 (k : ℕ) (hk : 2 ≤ k) (l1 l2 : Fin (2 * k + 1))
    (hstep : l1.val = (l2.val + 2) % (2 * k + 1)) :
    ((starIdx k l2).val + (2 * k + 1) - (starIdx k l1).val) % (2 * k + 1) = 1 := by
  have hj2 : (starIdx k l2).val < 2 * k + 1 := (starIdx k l2).isLt
  have hj1_eq : (starIdx k l1).val = ((starIdx k l2).val + 2 * k) % (2 * k + 1) := by
    dsimp [starIdx]
    rw [hstep, Nat.mul_mod_mod, show k * (l2.val + 2) = k * l2.val + 2 * k by ring, Nat.mod_add_mod]
  rw [hj1_eq]
  by_cases h0 : (starIdx k l2).val = 0
  · rw [h0]; simp only [zero_add, Nat.mod_eq_of_lt (by omega : 2 * k < 2 * k + 1)]
    rw [show 2 * k + 1 - 2 * k = 1 by omega, Nat.mod_eq_of_lt (by omega)]
  · have hmod : ((starIdx k l2).val + 2 * k) % (2 * k + 1) = (starIdx k l2).val - 1 := by
      conv_lhs => rw [show (starIdx k l2).val + 2 * k = ((starIdx k l2).val - 1) + (2 * k + 1) by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show (starIdx k l2).val + (2 * k + 1) - ((starIdx k l2).val - 1) = 1 + (2 * k + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Exact shift formula for distance between two points in raw bins `j1, j2 < m`. -/
private lemma unitAddCircle_dist_of_bins (m : ℕ) (hm : 5 ≤ m)
    {j1 j2 : ℕ} (hj1 : j1 < m) (hj2 : j2 < m) (u v : ℝ) :
    let Δ : ℕ := (j2 + m - j1) % m
    dist (coeC (((j1 : ℝ) + u) / (m : ℝ))) (coeC (((j2 : ℝ) + v) / (m : ℝ))) =
      ‖coeC (((Δ : ℝ) + (v - u)) / (m : ℝ))‖ := by
  intro Δ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [dist_comm, dist_eq_norm]
  dsimp [coeC]
  rw [← QuotientAddGroup.mk_sub]
  congr 1
  rw [QuotientAddGroup.eq]
  change -((((j2 : ℝ) + v) / (m : ℝ)) - (((j1 : ℝ) + u) / (m : ℝ))) +
    (((Δ : ℝ) + (v - u)) / (m : ℝ)) ∈ AddSubgroup.zmultiples (1 : ℝ)
  by_cases hle : j1 ≤ j2
  · have hΔ : Δ = j2 - j1 := by
      dsimp [Δ]; rw [show j2 + m - j1 = (j2 - j1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    refine ⟨0, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_zero]
    rw [hΔ, Nat.cast_sub hle]; field_simp [hm_pos.ne']; ring
  · have hΔ : Δ = j2 + m - j1 := Nat.mod_eq_of_lt (by omega)
    refine ⟨1, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_one]
    have hΔr : (Δ : ℝ) = (j2 : ℝ) + (m : ℝ) - (j1 : ℝ) := by
      rw [hΔ, Nat.cast_sub (by omega : j1 ≤ j2 + m)]; push_cast; ring
    rw [hΔr]; field_simp [hm_pos.ne']; ring

/-- **Theorem T02-D1 (Star-Polygon Bin Partition & Exact Pairwise Distance Geometry)**:
    For every `k ≥ 2` (`m = 2k + 1 ≥ 5`):
    (1) `starBin k l` are Borel measurable, pairwise disjoint, and cover `Set.univ`;
    (2) For any probability measure `μ`, `0 ≤ starWeight k μ l` and `∑ l, starWeight k μ l = 1`;
    (3) Same bin (`l1 = l2`) ⇒ `dist x y < 1 / m`;
    (4) Non-adjacent star-polygon bins ⇒ `dist x y < k / m`;
    (5) `t`-edge (`l2 = l1 + 1 mod m`) ⇒ `k / m ≤ dist x y ↔ uCoord k l1 x ≤ uCoord k l2 y`;
    (6) `s`-edge (`l1 = l2 + 2 mod m`) ⇒ `1 / m ≤ dist x y ↔ uCoord k l1 x ≤ uCoord k l2 y`! -/
theorem star_bin_geometry (k : ℕ) (hk : 2 ≤ k) :
    let m : ℕ := 2 * k + 1
    (∀ l : Fin m, MeasurableSet (starBin k l)) ∧
    (Pairwise fun l1 l2 : Fin m => Disjoint (starBin k l1) (starBin k l2)) ∧
    (⋃ l : Fin m, starBin k l = Set.univ) ∧
    (∀ (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ],
      (∀ l : Fin m, 0 ≤ starWeight k μ l) ∧ ∑ l : Fin m, starWeight k μ l = 1) ∧
    (∀ (l : Fin m) (x y : UnitAddCircle), x ∈ starBin k l → y ∈ starBin k l →
      dist x y < 1 / (m : ℝ)) ∧
    (∀ (l1 l2 : Fin m), (l1.val + 1) % m ≠ l2.val → (l2.val + 1) % m ≠ l1.val →
      ∀ x y : UnitAddCircle, x ∈ starBin k l1 → y ∈ starBin k l2 →
        dist x y < (k : ℝ) / (m : ℝ)) ∧
    (∀ (l1 l2 : Fin m), l2.val = (l1.val + 1) % m →
      ∀ x y : UnitAddCircle, x ∈ starBin k l1 → y ∈ starBin k l2 →
        ((k : ℝ) / (m : ℝ) ≤ dist x y ↔ uCoord k l1 x ≤ uCoord k l2 y)) ∧
    (∀ (l1 l2 : Fin m), l1.val = (l2.val + 2) % m →
      ∀ x y : UnitAddCircle, x ∈ starBin k l1 → y ∈ starBin k l2 →
        (1 / (m : ℝ) ≤ dist x y ↔ uCoord k l1 x ≤ uCoord k l2 y)) := by
  intro m
  have hm5 : 5 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmeas : ∀ l : Fin m, MeasurableSet (starBin k l) := fun l =>
    measurable_liftIco measurableSet_Ico
  have hdisj : Pairwise fun l1 l2 : Fin m => Disjoint (starBin k l1) (starBin k l2) := by
    intro l1 l2 hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hidx_ne : (starIdx k l1).val ≠ (starIdx k l2).val :=
      fun h => hne (starIdx_injective k hk (Fin.ext h))
    change liftIco x ∈ Set.Ico _ _ at hx1 hx2
    rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
    · have hle : ((starIdx k l1).val + 1 : ℕ) ≤ (starIdx k l2).val := by omega
      have hle_r : (((starIdx k l1).val + 1 : ℕ) : ℝ) / (m : ℝ) ≤ ((starIdx k l2).val : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hle) hm_pos.le
      linarith [hx1.2, hx2.1]
    · have hle : ((starIdx k l2).val + 1 : ℕ) ≤ (starIdx k l1).val := by omega
      have hle_r : (((starIdx k l2).val + 1 : ℕ) : ℝ) / (m : ℝ) ≤ ((starIdx k l1).val : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hle) hm_pos.le
      linarith [hx2.2, hx1.1]
  have hcover : ⋃ l : Fin m, starBin k l = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    have hx := liftIco_mem_Ico x
    let jnat : ℕ := ⌊(m : ℝ) * liftIco x⌋₊
    have hj_lt : jnat < m := by
      have h1 : (m : ℝ) * liftIco x < (m : ℝ) := by nlinarith [hx.2]
      exact (Nat.floor_lt (mul_nonneg hm_pos.le hx.1)).mpr h1
    let jfin : Fin m := ⟨jnat, hj_lt⟩
    refine ⟨starInv k jfin, ?_⟩
    change liftIco x ∈ Set.Ico _ _
    have hval : (starIdx k (starInv k jfin)).val = jnat := congrArg Fin.val (starIdx_rightInv k hk jfin)
    rw [hval]
    constructor
    · rw [div_le_iff₀ hm_pos, mul_comm]
      exact Nat.floor_le (mul_nonneg hm_pos.le hx.1)
    · rw [lt_div_iff₀ hm_pos, mul_comm]
      have hcast : ((jnat + 1 : ℕ) : ℝ) = (jnat : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      exact Nat.lt_floor_add_one ((m : ℝ) * liftIco x)
  have hu_mem : ∀ (l : Fin m) (x : UnitAddCircle), x ∈ starBin k l →
      uCoord k l x ∈ Set.Ico (0 : ℝ) 1 ∧
      x = coeC ((((starIdx k l).val : ℝ) + uCoord k l x) / (m : ℝ)) := by
    intro l x hx
    change liftIco x ∈ Set.Ico _ _ at hx
    have hlo : 0 ≤ uCoord k l x := by
      unfold uCoord; have := (div_le_iff₀ hm_pos).mp hx.1; linarith
    have hhi : uCoord k l x < 1 := by
      unfold uCoord; have := (lt_div_iff₀ hm_pos).mp hx.2; push_cast at this; linarith
    have hpt : (((starIdx k l).val : ℝ) + uCoord k l x) / (m : ℝ) = liftIco x := by
      unfold uCoord; field_simp [hm_pos.ne']; ring
    exact ⟨⟨hlo, hhi⟩, by rw [hpt, coeC_liftIco]⟩
  -- Helper: small cyclic gap `1 ≤ Δ ≤ k - 1` ⇒ `dist < k / m`!
  have hsmall_gap : ∀ {j1 j2 : ℕ}, j1 < m → j2 < m →
      let Δ := (j2 + m - j1) % m
      1 ≤ Δ → Δ ≤ k - 1 →
      ∀ {u v : ℝ}, u ∈ Set.Ico (0 : ℝ) 1 → v ∈ Set.Ico (0 : ℝ) 1 →
      dist (coeC (((j1 : ℝ) + u) / (m : ℝ))) (coeC (((j2 : ℝ) + v) / (m : ℝ))) < (k : ℝ) / (m : ℝ) := by
    intro j1 j2 hj1 hj2 Δ hΔ1 hΔk u v hu hv
    rw [unitAddCircle_dist_of_bins m hm5 hj1 hj2 u v]
    have hΔr1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
    have hΔrk : (Δ : ℝ) ≤ (k : ℝ) - 1 := by
      have : (Δ : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hΔk
      rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
    have hz_pos : 0 < (Δ : ℝ) + (v - u) := by linarith [hu.2, hv.1]
    have hz_lt_k : (Δ : ℝ) + (v - u) < (k : ℝ) := by linarith [hu.1, hv.2]
    have habs : |((Δ : ℝ) + (v - u)) / (m : ℝ)| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_one, abs_of_pos (div_pos hz_pos hm_pos), div_le_div_iff₀ hm_pos two_pos]
      have : (m : ℝ) = 2 * (k : ℝ) + 1 := by dsimp [m]; push_cast; ring
      linarith
    dsimp [coeC]
    rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr habs,
        abs_of_pos (div_pos hz_pos hm_pos)]
    exact div_lt_div_of_pos_right hz_lt_k hm_pos
  refine ⟨hmeas, hdisj, hcover, ?_, ?_, ?_, ?_, ?_⟩
  · -- (2) `starWeight` simplex properties
    intro μ hprob
    refine ⟨fun l => ENNReal.toReal_nonneg, ?_⟩
    have hsum_enn : ∑ l : Fin m, μ (starBin k l) = 1 := by
      rw [← measure_biUnion_finset (fun a _ b _ h => hdisj h) (fun l _ => hmeas l)]
      have : (⋃ l ∈ (Finset.univ : Finset (Fin m)), starBin k l) = Set.univ := by
        simpa using hcover
      rw [this, measure_univ]
    have hfin : ∀ l ∈ (Finset.univ : Finset (Fin m)), μ (starBin k l) ≠ ⊤ := fun l _ => measure_ne_top μ _
    unfold starWeight
    rw [← ENNReal.toReal_sum hfin, hsum_enn, ENNReal.toReal_one]
  · -- (3) Same bin ⇒ `dist < 1 / m`
    intro l x y hx hy
    obtain ⟨hu, hx_eq⟩ := hu_mem l x hx
    obtain ⟨hv, hy_eq⟩ := hu_mem l y hy
    set u := uCoord k l x; set v := uCoord k l y
    rw [hx_eq, hy_eq, unitAddCircle_dist_of_bins m hm5 (starIdx k l).isLt (starIdx k l).isLt]
    have hΔ0 : ((starIdx k l).val + m - (starIdx k l).val) % m = 0 := by
      rw [Nat.add_sub_cancel_left, Nat.mod_self]
    rw [hΔ0, Nat.cast_zero, zero_add]
    have habs_lt1 : |v - u| < 1 := by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
    have habs : |(v - u) / (m : ℝ)| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_one, abs_div, abs_of_pos hm_pos, div_le_div_iff₀ hm_pos two_pos]
      have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
      linarith
    dsimp [coeC]
    rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr habs, abs_div, abs_of_pos hm_pos]
    exact div_lt_div_of_pos_right habs_lt1 hm_pos
  · -- (4) Non-adjacent star-polygon bins ⇒ `dist < k / m`
    intro l1 l2 hne1 hne2 x y hx hy
    by_cases heq : l1 = l2
    · subst heq
      obtain ⟨hu, hx_eq⟩ := hu_mem l1 x hx
      obtain ⟨hv, hy_eq⟩ := hu_mem l1 y hy
      set u := uCoord k l1 x; set v := uCoord k l1 y
      rw [hx_eq, hy_eq, unitAddCircle_dist_of_bins m hm5 (starIdx k l1).isLt (starIdx k l1).isLt]
      have hΔ0 : ((starIdx k l1).val + m - (starIdx k l1).val) % m = 0 := by
        rw [Nat.add_sub_cancel_left, Nat.mod_self]
      rw [hΔ0, Nat.cast_zero, zero_add]
      have habs_lt1 : |v - u| < 1 := by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
      have habs : |(v - u) / (m : ℝ)| ≤ |(1 : ℝ)| / 2 := by
        rw [abs_one, abs_div, abs_of_pos hm_pos, div_le_div_iff₀ hm_pos two_pos]
        have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
        linarith
      dsimp [coeC]
      rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr habs, abs_div, abs_of_pos hm_pos]
      have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      exact div_lt_div_of_pos_right (by linarith) hm_pos
    · obtain ⟨hu, hx_eq⟩ := hu_mem l1 x hx
      obtain ⟨hv, hy_eq⟩ := hu_mem l2 y hy
      set j1 := (starIdx k l1).val
      set j2 := (starIdx k l2).val
      have hj1 : j1 < m := (starIdx k l1).isLt
      have hj2 : j2 < m := (starIdx k l2).isLt
      have hj_ne : j1 ≠ j2 := fun h => heq (starIdx_injective k hk (Fin.ext h))
      set Δ := (j2 + m - j1) % m
      have hΔ_lt : Δ < m := Nat.mod_lt _ (by omega)
      have hΔ_ne0 : Δ ≠ 0 := by
        intro h0
        by_cases hle : j1 ≤ j2
        · have : Δ = j2 - j1 := by dsimp [Δ]; rw [show j2 + m - j1 = (j2 - j1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have : Δ = j2 + m - j1 := Nat.mod_eq_of_lt (by omega)
          omega
      have hΔ_nek : Δ ≠ k := fun h => hne1 ((starIdx_gap_k_iff k hk l1 l2).mp h).symm
      have hΔ_swap : (j1 + m - j2) % m = m - Δ := by
        by_cases hle : j1 < j2
        · have h1 : Δ = j2 - j1 := by dsimp [Δ]; rw [show j2 + m - j1 = (j2 - j1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2 : (j1 + m - j2) % m = j1 + m - j2 := Nat.mod_eq_of_lt (by omega)
          omega
        · have h1 : Δ = j2 + m - j1 := Nat.mod_eq_of_lt (by omega)
          have h2 : (j1 + m - j2) % m = j1 - j2 := by
            rw [show j1 + m - j2 = (j1 - j2) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      have hΔ_nek1 : Δ ≠ k + 1 := by
        intro h
        have hsw : (j1 + m - j2) % m = k := by omega
        exact hne2 ((starIdx_gap_k_iff k hk l2 l1).mp hsw).symm
      rcases le_or_gt Δ (k - 1) with hlow | hhi
      · rw [hx_eq, hy_eq]; exact hsmall_gap hj1 hj2 (by omega) hlow hu hv
      · rw [dist_comm, hx_eq, hy_eq]
        exact hsmall_gap hj2 hj1 (by omega) (by omega) hv hu
  · -- (5) `t`-edge (`Δ = k`): `k / m ≤ dist x y ↔ uCoord k l1 x ≤ uCoord k l2 y`
    intro l1 l2 hstep x y hx hy
    obtain ⟨hu, hx_eq⟩ := hu_mem l1 x hx
    obtain ⟨hv, hy_eq⟩ := hu_mem l2 y hy
    have hΔk : ((starIdx k l2).val + m - (starIdx k l1).val) % m = k :=
      (starIdx_gap_k_iff k hk l1 l2).mpr hstep
    set u := uCoord k l1 x; set v := uCoord k l2 y
    conv_lhs => rw [hx_eq, hy_eq, unitAddCircle_dist_of_bins m hm5 (starIdx k l1).isLt (starIdx k l2).isLt]
    rw [hΔk]
    have hm_eq : (m : ℝ) = 2 * (k : ℝ) + 1 := by dsimp [m]; push_cast; ring
    by_cases huv : u ≤ v
    · refine ⟨fun _ => huv, fun _ => ?_⟩
      by_cases hhalf : v - u ≤ 1 / 2
      · have habs : |((k : ℝ) + (v - u)) / (m : ℝ)| ≤ |(1 : ℝ)| / 2 := by
          rw [abs_one, abs_of_pos (by positivity), div_le_div_iff₀ hm_pos two_pos]; linarith
        dsimp [coeC]
        rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr habs,
            abs_of_pos (by positivity)]
        exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
      · push Not at hhalf
        have hshift : coeC (((k : ℝ) + (v - u)) / (m : ℝ)) =
            coeC ((((k : ℝ) + (v - u)) - (m : ℝ)) / (m : ℝ)) := by
          dsimp [coeC]; rw [QuotientAddGroup.eq]
          change -(((k : ℝ) + (v - u)) / (m : ℝ)) + (((k : ℝ) + (v - u) - (m : ℝ)) / (m : ℝ)) ∈
            AddSubgroup.zmultiples (1 : ℝ)
          refine ⟨-1, ?_⟩; simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_one]
          field_simp [hm_pos.ne']; ring
        have hneg : ((k : ℝ) + (v - u) - (m : ℝ)) / (m : ℝ) < 0 :=
          div_neg_of_neg_of_pos (by linarith [hu.1, hv.2]) hm_pos
        have habs : |((k : ℝ) + (v - u) - (m : ℝ)) / (m : ℝ)| ≤ |(1 : ℝ)| / 2 := by
          rw [abs_one, abs_of_neg hneg, ← neg_div, div_le_div_iff₀ hm_pos two_pos]; linarith
        rw [hshift]; dsimp [coeC]
        rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr habs,
            abs_of_neg hneg, ← neg_div]
        exact div_le_div_of_nonneg_right (by linarith [hu.1, hv.2]) hm_pos.le
    · refine ⟨fun hge => ?_, fun hle => absurd hle huv⟩
      exfalso
      push Not at huv
      have hz_pos : 0 < (k : ℝ) + (v - u) := by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith [hu.2, hv.1]
      have habs : |((k : ℝ) + (v - u)) / (m : ℝ)| ≤ |(1 : ℝ)| / 2 := by
        rw [abs_one, abs_of_pos (div_pos hz_pos hm_pos), div_le_div_iff₀ hm_pos two_pos]; linarith
      dsimp [coeC] at hge
      rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr habs,
          abs_of_pos (div_pos hz_pos hm_pos)] at hge
      have hlt : ((k : ℝ) + (v - u)) / (m : ℝ) < (k : ℝ) / (m : ℝ) :=
        div_lt_div_of_pos_right (by linarith) hm_pos
      linarith
  · -- (6) `s`-edge (`Δ = 1`): `1 / m ≤ dist x y ↔ uCoord k l1 x ≤ uCoord k l2 y`
    intro l1 l2 hstep x y hx hy
    obtain ⟨hu, hx_eq⟩ := hu_mem l1 x hx
    obtain ⟨hv, hy_eq⟩ := hu_mem l2 y hy
    have hΔ1 : ((starIdx k l2).val + m - (starIdx k l1).val) % m = 1 :=
      starIdx_gap_one_of_step2 k hk l1 l2 hstep
    set u := uCoord k l1 x; set v := uCoord k l2 y
    conv_lhs => rw [hx_eq, hy_eq, unitAddCircle_dist_of_bins m hm5 (starIdx k l1).isLt (starIdx k l2).isLt]
    rw [hΔ1, Nat.cast_one]
    have hz_pos : 0 < 1 + (v - u) := by linarith [hu.2, hv.1]
    have habs : |(1 + (v - u)) / (m : ℝ)| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_one, abs_of_pos (div_pos hz_pos hm_pos), div_le_div_iff₀ hm_pos two_pos]
      have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
      linarith [hu.1, hv.2]
    dsimp [coeC]
    rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr habs,
        abs_of_pos (div_pos hz_pos hm_pos)]
    constructor
    · intro hge; have := (div_le_div_iff_of_pos_right hm_pos).mp hge; linarith
    · intro hle; exact div_le_div_of_nonneg_right (by linarith) hm_pos.le

/-! =========================================================================
    PART 2: ZERO-LOSS INFINITE-DIMENSIONAL BOREL FOLDING & ATOMIC ATTAINMENT
    ========================================================================= -/

/-- Exact partition decomposition of `(μ ⊗ μ)(E)` over all `m × m` star-polygon bin blocks. -/
private lemma prod_measure_star_partition (k : ℕ) (hk : 2 ≤ k)
    (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    {E : Set (UnitAddCircle × UnitAddCircle)} (hE : MeasurableSet E) :
    μ.prod μ E = ∑ l1 : Fin (2 * k + 1), ∑ l2 : Fin (2 * k + 1),
      μ.prod μ (E ∩ (starBin k l1 ×ˢ starBin k l2)) := by
  have hG := star_bin_geometry k hk
  dsimp only at hG
  have hmeas_b : ∀ p : Fin (2 * k + 1) × Fin (2 * k + 1),
      MeasurableSet (E ∩ (starBin k p.1 ×ˢ starBin k p.2)) := fun p =>
    hE.inter ((hG.1 p.1).prod (hG.1 p.2))
  have hdisj_b : Pairwise fun p q : Fin (2 * k + 1) × Fin (2 * k + 1) =>
      Disjoint (E ∩ (starBin k p.1 ×ˢ starBin k p.2)) (E ∩ (starBin k q.1 ×ˢ starBin k q.2)) := by
    intro p q hne
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨_, hx1, hy1⟩ ⟨_, hx2, hy2⟩
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hne (Prod.ext h1 h2)
      exact Set.disjoint_left.mp (hG.2.1 h2) hy1 hy2
    · exact Set.disjoint_left.mp (hG.2.1 h1) hx1 hx2
  have hunion : (⋃ p ∈ (Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))),
      (E ∩ (starBin k p.1 ×ˢ starBin k p.2))) = E := by
    ext ⟨x, y⟩
    simp only [mem_iUnion, Finset.mem_univ, exists_true_left, mem_inter_iff, mem_prod]
    constructor
    · rintro ⟨_, h, _⟩; exact h
    · intro h
      have hx : x ∈ ⋃ l, starBin k l := by rw [hG.2.2.1]; trivial
      have hy : y ∈ ⋃ l, starBin k l := by rw [hG.2.2.1]; trivial
      obtain ⟨l1, hl1⟩ := mem_iUnion.mp hx
      obtain ⟨l2, hl2⟩ := mem_iUnion.mp hy
      exact ⟨(l1, l2), h, hl1, hl2⟩
  conv_lhs => rw [← hunion]
  rw [measure_biUnion_finset (fun a _ b _ h => hdisj_b h) (fun p _ => hmeas_b p),
      Fintype.sum_prod_type]

/-- **Theorem T02-D2 (Zero-Loss Infinite-Dimensional Borel Folding Theorem on `UnitAddCircle`)**:
    For EVERY `k ≥ 2` (`m = 2k + 1 ≥ 5`), EVERY `α ≥ 0`, and EVERY Borel probability measure
    `μ` on `UnitAddCircle`:
    (1) `twoThresholdMetricEnergy (1 / m) (k / m) α μ ≤ F_cycle m α (starWeight k μ)`;
    (2) If `0 < α`, equality holds **if and only if** ZERO mass is lost on ANY off-diagonal `s`-block
        and ANY star-polygon `t`-edge block:
        - `∀ l1 l2 : Fin m, l1 ≠ l2 → μ.prod μ ((distGeSet (1/m))ᶜ ∩ (starBin k l1 ×ˢ starBin k l2)) = 0`;
        - `∀ l : Fin m, μ.prod μ ((distGeSet (k/m))ᶜ ∩ (starBin k l ×ˢ starBin k ⟨(l.val + 1) % m, _⟩)) = 0`! -/
theorem circle_odd_borel_folding (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (hα : 0 ≤ α)
    (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ] :
    let m : ℕ := 2 * k + 1
    twoThresholdMetricEnergy (1 / (m : ℝ)) ((k : ℝ) / (m : ℝ)) α μ ≤ F_cycle m α (starWeight k μ) ∧
    (0 < α → (twoThresholdMetricEnergy (1 / (m : ℝ)) ((k : ℝ) / (m : ℝ)) α μ = F_cycle m α (starWeight k μ) ↔
      (∀ l1 l2 : Fin m, l1 ≠ l2 →
        μ.prod μ ((distGeSet (1 / (m : ℝ)))ᶜ ∩ (starBin k l1 ×ˢ starBin k l2)) = 0) ∧
      (∀ l : Fin m,
        μ.prod μ ((distGeSet ((k : ℝ) / (m : ℝ)))ᶜ ∩
          (starBin k l ×ˢ starBin k ⟨(l.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) = 0))) := by
  intro m
  have hG := star_bin_geometry k hk
  dsimp only at hG
  have hw := hG.2.2.2.1 μ
  have hEs_meas : MeasurableSet (distGeSet (1 / (m : ℝ)) : Set (UnitAddCircle × UnitAddCircle)) :=
    (continuous_dist (α := UnitAddCircle)).measurable measurableSet_Ici
  have hEt_meas : MeasurableSet (distGeSet ((k : ℝ) / (m : ℝ)) : Set (UnitAddCircle × UnitAddCircle)) :=
    (continuous_dist (α := UnitAddCircle)).measurable measurableSet_Ici
  -- Helper: real block bound and exact deficit formula!
  have hblock_split : ∀ (E : Set (UnitAddCircle × UnitAddCircle)) (hE : MeasurableSet E)
      (l1 l2 : Fin m),
      (μ.prod μ (E ∩ (starBin k l1 ×ˢ starBin k l2))).toReal +
        (μ.prod μ (Eᶜ ∩ (starBin k l1 ×ˢ starBin k l2))).toReal =
      starWeight k μ l1 * starWeight k μ l2 := by
    intro E hE l1 l2
    have hB : MeasurableSet (starBin k l1 ×ˢ starBin k l2) := (hG.1 l1).prod (hG.1 l2)
    have h1 := measure_inter_add_sdiff (μ := μ.prod μ) (starBin k l1 ×ˢ starBin k l2) hE
    rw [Set.inter_comm] at h1
    have hdiff_eq : (starBin k l1 ×ˢ starBin k l2) \ E = Eᶜ ∩ (starBin k l1 ×ˢ starBin k l2) := by
      ext p; simp [and_comm]
    rw [hdiff_eq, Measure.prod_prod] at h1
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), h1, ENNReal.toReal_mul]
    rfl
  -- (A) Lower-threshold `s = 1 / m` upper bound:
  have hs_diag_zero : ∀ l : Fin m,
      μ.prod μ (distGeSet (1 / (m : ℝ)) ∩ (starBin k l ×ˢ starBin k l)) = 0 := by
    intro l
    have hemp : distGeSet (1 / (m : ℝ)) ∩ (starBin k l ×ˢ starBin k l) = ∅ := by
      ext ⟨x, y⟩; simp only [mem_inter_iff, mem_prod, mem_empty_iff_false, iff_false, not_and]
      intro hge hx hy
      change 1 / (m : ℝ) ≤ dist x y at hge
      linarith [hG.2.2.2.2.1 l x y hx hy]
    rw [hemp, measure_empty]
  have hs_real : (μ.prod μ (distGeSet (1 / (m : ℝ)))).toReal =
      (1 - ∑ l : Fin m, (starWeight k μ l) ^ 2) -
      ∑ l1 : Fin m, ∑ l2 : Fin m,
        if l1 ≠ l2 then (μ.prod μ ((distGeSet (1 / (m : ℝ)))ᶜ ∩ (starBin k l1 ×ˢ starBin k l2))).toReal else 0 := by
    rw [prod_measure_star_partition k hk μ hEs_meas,
        ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _))]
    have hinner : ∀ l1 : Fin m,
        (∑ l2 : Fin m, μ.prod μ (distGeSet (1 / (m : ℝ)) ∩ (starBin k l1 ×ˢ starBin k l2))).toReal =
        ∑ l2 : Fin m, if l1 ≠ l2 then
          starWeight k μ l1 * starWeight k μ l2 -
            (μ.prod μ ((distGeSet (1 / (m : ℝ)))ᶜ ∩ (starBin k l1 ×ˢ starBin k l2))).toReal
        else 0 := fun l1 => by
      rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
      refine Finset.sum_congr rfl fun l2 _ => ?_
      split_ifs with hne
      · linarith [hblock_split _ hEs_meas l1 l2]
      · push Not at hne; subst hne; rw [hs_diag_zero l1, ENNReal.toReal_zero]
    rw [show (∑ l1 : Fin (2 * k + 1), (∑ l2 : Fin (2 * k + 1),
          μ.prod μ (distGeSet (1 / (m : ℝ)) ∩ (starBin k l1 ×ˢ starBin k l2))).toReal) =
        ∑ l1 : Fin m, ∑ l2 : Fin m, if l1 ≠ l2 then
          starWeight k μ l1 * starWeight k μ l2 -
            (μ.prod μ ((distGeSet (1 / (m : ℝ)))ᶜ ∩ (starBin k l1 ×ˢ starBin k l2))).toReal
        else 0 from Finset.sum_congr rfl fun l1 _ => hinner l1]
    have hsplit : ∑ l1 : Fin m, ∑ l2 : Fin m, (if l1 ≠ l2 then
          starWeight k μ l1 * starWeight k μ l2 -
            (μ.prod μ ((distGeSet (1 / (m : ℝ)))ᶜ ∩ (starBin k l1 ×ˢ starBin k l2))).toReal
          else 0) =
        (∑ l1 : Fin m, ∑ l2 : Fin m, if l1 ≠ l2 then starWeight k μ l1 * starWeight k μ l2 else 0) -
        (∑ l1 : Fin m, ∑ l2 : Fin m,
          if l1 ≠ l2 then (μ.prod μ ((distGeSet (1 / (m : ℝ)))ᶜ ∩ (starBin k l1 ×ˢ starBin k l2))).toReal else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l1 _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l2 _ => by split_ifs <;> ring
    rw [hsplit]
    have hoff : ∑ l1 : Fin m, ∑ l2 : Fin m, (if l1 ≠ l2 then starWeight k μ l1 * starWeight k μ l2 else 0) =
        1 - ∑ l : Fin m, (starWeight k μ l) ^ 2 := by
      have hall : (∑ l1 : Fin m, ∑ l2 : Fin m, starWeight k μ l1 * starWeight k μ l2) = 1 := by
        have h1 : ∀ l1 : Fin m, ∑ l2 : Fin m, starWeight k μ l1 * starWeight k μ l2 = starWeight k μ l1 :=
          fun l1 => by rw [← Finset.mul_sum, hw.2, mul_one]
        simp_rw [h1]; exact hw.2
      have hdecomp : ∑ l1 : Fin m, ∑ l2 : Fin m, starWeight k μ l1 * starWeight k μ l2 =
          (∑ l1 : Fin m, ∑ l2 : Fin m, if l1 ≠ l2 then starWeight k μ l1 * starWeight k μ l2 else 0) +
          ∑ l : Fin m, (starWeight k μ l) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l1 _ => ?_
        have hdiag : (starWeight k μ l1) ^ 2 =
            ∑ l2 : Fin m, if l1 = l2 then starWeight k μ l1 * starWeight k μ l2 else 0 := by
          rw [Finset.sum_eq_single l1]
          · simp [sq]
          · intro l2 _ hne; split_ifs with h; exact absurd h.symm hne; rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hdiag, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l2 _ => by split_ifs <;> first | contradiction | ring
      linarith
    rw [hoff]
  -- (B) Upper-threshold `t = k / m` upper bound:
  have ht_nonadj_zero : ∀ l1 l2 : Fin m, (l1.val + 1) % m ≠ l2.val → (l2.val + 1) % m ≠ l1.val →
      μ.prod μ (distGeSet ((k : ℝ) / (m : ℝ)) ∩ (starBin k l1 ×ˢ starBin k l2)) = 0 := by
    intro l1 l2 h1 h2
    have hemp : distGeSet ((k : ℝ) / (m : ℝ)) ∩ (starBin k l1 ×ˢ starBin k l2) = ∅ := by
      ext ⟨x, y⟩; simp only [mem_inter_iff, mem_prod, mem_empty_iff_false, iff_false, not_and]
      intro hge hx hy
      change (k : ℝ) / (m : ℝ) ≤ dist x y at hge
      linarith [hG.2.2.2.2.2.1 l1 l2 h1 h2 x y hx hy]
    rw [hemp, measure_empty]
  -- Symmetry of `(μ ⊗ μ)((distGeSet t)ᶜ ∩ (B_{l1} × B_{l2}))` under swapping `l1 ↔ l2`!
  have ht_sym_block : ∀ l1 l2 : Fin m,
      μ.prod μ ((distGeSet ((k : ℝ) / (m : ℝ)))ᶜ ∩ (starBin k l2 ×ˢ starBin k l1)) =
      μ.prod μ ((distGeSet ((k : ℝ) / (m : ℝ)))ᶜ ∩ (starBin k l1 ×ˢ starBin k l2)) := by
    intro l1 l2
    have hswap : Measure.map Prod.swap (μ.prod μ) = μ.prod μ := Measure.prod_swap
    have hm1 : MeasurableSet ((distGeSet ((k : ℝ) / (m : ℝ)))ᶜ ∩ (starBin k l1 ×ˢ starBin k l2)) :=
      hEt_meas.compl.inter ((hG.1 l1).prod (hG.1 l2))
    rw [← hswap, Measure.map_apply measurable_swap hm1]
    congr 1; ext ⟨x, y⟩
    simp only [mem_preimage, Prod.swap_prod_mk, mem_inter_iff, mem_compl_iff, mem_prod, distGeSet, mem_ofPred_eq]
    rw [dist_comm]; tauto
  have ht_real : (μ.prod μ (distGeSet ((k : ℝ) / (m : ℝ)))).toReal =
      2 * ∑ l : Fin m, starWeight k μ l * starWeight k μ ⟨(l.val + 1) % m, Nat.mod_lt _ (by omega)⟩ -
      2 * ∑ l : Fin m, (μ.prod μ ((distGeSet ((k : ℝ) / (m : ℝ)))ᶜ ∩
        (starBin k l ×ˢ starBin k ⟨(l.val + 1) % m, Nat.mod_lt _ (by omega)⟩))).toReal := by
    rw [prod_measure_star_partition k hk μ hEt_meas,
        ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _))]
    -- For each `l1`, ONLY `l2 = l1 + 1 mod m` and `l2 = l1 - 1 mod m` (distinct since `m ≥ 5`!) contribute!
    have hrow : ∀ l1 : Fin m,
        (∑ l2 : Fin m, μ.prod μ (distGeSet ((k : ℝ) / (m : ℝ)) ∩ (starBin k l1 ×ˢ starBin k l2))).toReal =
        (starWeight k μ l1 * starWeight k μ ⟨(l1.val + 1) % m, Nat.mod_lt _ (by omega)⟩ -
          (μ.prod μ ((distGeSet ((k : ℝ) / (m : ℝ)))ᶜ ∩
            (starBin k l1 ×ˢ starBin k ⟨(l1.val + 1) % m, Nat.mod_lt _ (by omega)⟩))).toReal) +
        (starWeight k μ l1 * starWeight k μ ⟨(l1.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ -
          (μ.prod μ ((distGeSet ((k : ℝ) / (m : ℝ)))ᶜ ∩
            (starBin k l1 ×ˢ starBin k ⟨(l1.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩))).toReal) := by
      intro l1
      let p1 : Fin m := ⟨(l1.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      let p2 : Fin m := ⟨(l1.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      have hp_ne : p1 ≠ p2 := by
        intro heq; have hv := congrArg Fin.val heq; dsimp [p1, p2] at hv
        have hl1 := l1.isLt
        by_cases h0 : l1.val = 0
        · rw [h0] at hv; simp [Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hv; omega
        · by_cases hm1 : l1.val = m - 1
          · rw [hm1, show m - 1 + 1 = m by omega, Nat.mod_self,
                show m - 1 + m - 1 = (m - 2) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : m - 2 < m)] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega : l1.val + 1 < m),
                show l1.val + m - 1 = (l1.val - 1) + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : l1.val - 1 < m)] at hv; omega
      have hzero : ∀ l2 : Fin m, l2 ≠ p1 → l2 ≠ p2 →
          μ.prod μ (distGeSet ((k : ℝ) / (m : ℝ)) ∩ (starBin k l1 ×ˢ starBin k l2)) = 0 := by
        intro l2 hne1 hne2
        refine ht_nonadj_zero l1 l2 (fun h => hne1 (Fin.ext h.symm)) (fun h => hne2 (Fin.ext ?_))
        dsimp [p2]
        have hl1 := l1.isLt; have hl2 := l2.isLt
        by_cases hlt : l2.val + 1 < m
        · rw [Nat.mod_eq_of_lt hlt] at h
          rw [show l1.val + m - 1 = l2.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hl2]
        · have hl2m : l2.val = m - 1 := by omega
          rw [hl2m, show m - 1 + 1 = m by omega, Nat.mod_self] at h
          rw [← h, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), hl2m]
      rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
      have h2sum : ∑ l2 : Fin m, (μ.prod μ (distGeSet ((k : ℝ) / (m : ℝ)) ∩ (starBin k l1 ×ˢ starBin k l2))).toReal =
          (μ.prod μ (distGeSet ((k : ℝ) / (m : ℝ)) ∩ (starBin k l1 ×ˢ starBin k p1))).toReal +
          (μ.prod μ (distGeSet ((k : ℝ) / (m : ℝ)) ∩ (starBin k l1 ×ˢ starBin k p2))).toReal := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p1),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hp_ne.symm, Finset.mem_univ p2⟩)]
        have hrest : ∑ l2 ∈ (Finset.univ.erase p1).erase p2,
            (μ.prod μ (distGeSet ((k : ℝ) / (m : ℝ)) ∩ (starBin k l1 ×ˢ starBin k l2))).toReal = 0 :=
          Finset.sum_eq_zero fun l2 hl2 => by
            rw [hzero l2 (Finset.mem_erase.mp (Finset.mem_erase.mp hl2).2).1 (Finset.mem_erase.mp hl2).1, ENNReal.toReal_zero]
        rw [hrest, add_zero]
      rw [h2sum]
      linarith [hblock_split _ hEt_meas l1 p1, hblock_split _ hEt_meas l1 p2]
    rw [show (∑ l1 : Fin (2 * k + 1), (∑ l2 : Fin (2 * k + 1),
          μ.prod μ (distGeSet ((k : ℝ) / (m : ℝ)) ∩ (starBin k l1 ×ˢ starBin k l2))).toReal) =
        ∑ l1 : Fin m, ((starWeight k μ l1 * starWeight k μ ⟨(l1.val + 1) % m, Nat.mod_lt _ (by omega)⟩ -
          (μ.prod μ ((distGeSet ((k : ℝ) / (m : ℝ)))ᶜ ∩
            (starBin k l1 ×ˢ starBin k ⟨(l1.val + 1) % m, Nat.mod_lt _ (by omega)⟩))).toReal) +
        (starWeight k μ l1 * starWeight k μ ⟨(l1.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ -
          (μ.prod μ ((distGeSet ((k : ℝ) / (m : ℝ)))ᶜ ∩
            (starBin k l1 ×ˢ starBin k ⟨(l1.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩))).toReal)) from
        Finset.sum_congr rfl fun l1 _ => hrow l1, Finset.sum_add_distrib]
    -- Reindex the `l1 - 1` sum to match the `l1 + 1` sum!
    have hbij : ∑ l1 : Fin m, (starWeight k μ l1 * starWeight k μ ⟨(l1.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ -
          (μ.prod μ ((distGeSet ((k : ℝ) / (m : ℝ)))ᶜ ∩
            (starBin k l1 ×ˢ starBin k ⟨(l1.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩))).toReal) =
        ∑ l : Fin m, (starWeight k μ l * starWeight k μ ⟨(l.val + 1) % m, Nat.mod_lt _ (by omega)⟩ -
          (μ.prod μ ((distGeSet ((k : ℝ) / (m : ℝ)))ᶜ ∩
            (starBin k l ×ˢ starBin k ⟨(l.val + 1) % m, Nat.mod_lt _ (by omega)⟩))).toReal) := by
      refine Finset.sum_bij (fun l1 _ => ⟨(l1.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩)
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
          · rw [show a.val + m - 1 = (a.val - 1) + m by omega,
                show b.val + m - 1 = (b.val - 1) + m by omega,
                Nat.add_mod_right, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : a.val - 1 < m),
                Nat.mod_eq_of_lt (by omega : b.val - 1 < m)] at hv; omega))
        (fun l _ => ⟨⟨(l.val + 1) % m, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, Fin.ext (by
          dsimp; have hl := l.isLt
          by_cases hlt : l.val + 1 < m
          · rw [Nat.mod_eq_of_lt hlt, show l.val + 1 + m - 1 = l.val + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hl]
          · have hlm : l.val = m - 1 := by omega
            rw [hlm, show m - 1 + 1 = m by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)])⟩)
        (fun l1 _ => by
          have hl1_eq : (⟨(((l1.val + m - 1) % m) + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = l1 := by
            apply Fin.ext; dsimp; have hl := l1.isLt
            by_cases h0 : l1.val = 0
            · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), show m - 1 + 1 = m by omega, Nat.mod_self]
            · rw [show l1.val + m - 1 = (l1.val - 1) + m by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega : l1.val - 1 < m), show l1.val - 1 + 1 = l1.val by omega,
                  Nat.mod_eq_of_lt hl]
          rw [hl1_eq, mul_comm (starWeight k μ l1), ht_sym_block _ l1])
    rw [hbij, ← two_mul, Finset.sum_sub_distrib, mul_sub]
  -- Combine `hs_real` and `ht_real`!
  set Ds : ℝ := ∑ l1 : Fin m, ∑ l2 : Fin m,
    if l1 ≠ l2 then (μ.prod μ ((distGeSet (1 / (m : ℝ)))ᶜ ∩ (starBin k l1 ×ˢ starBin k l2))).toReal else 0
  set Dt : ℝ := 2 * ∑ l : Fin m, (μ.prod μ ((distGeSet ((k : ℝ) / (m : ℝ)))ᶜ ∩
    (starBin k l ×ˢ starBin k ⟨(l.val + 1) % m, Nat.mod_lt _ (by omega)⟩))).toReal
  have hDs_nn : 0 ≤ Ds := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_refl 0]
  have hDt_nn : 0 ≤ Dt := mul_nonneg two_pos.le (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have hgap : F_cycle m α (starWeight k μ) -
      twoThresholdMetricEnergy (1 / (m : ℝ)) ((k : ℝ) / (m : ℝ)) α μ = Ds + α * Dt := by
    unfold twoThresholdMetricEnergy F_cycle
    rw [hs_real, ht_real]; dsimp [Ds, Dt]; ring
  refine ⟨by nlinarith [hgap, hDs_nn, hDt_nn, hα], fun hα_pos => ⟨fun heq => ?_, fun ⟨hzs, hzt⟩ => ?_⟩⟩
  · have hsum0 : Ds + α * Dt = 0 := by linarith
    have hDs0 : Ds = 0 := by nlinarith
    have hDt0 : Dt = 0 := by nlinarith
    constructor
    · intro l1 l2 hne
      have hrow0 : (∑ l2' : Fin m, if l1 ≠ l2' then
          (μ.prod μ ((distGeSet (1 / (m : ℝ)))ᶜ ∩ (starBin k l1 ×ˢ starBin k l2'))).toReal else 0) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg fun b _ => by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_refl 0])).mp hDs0 l1 (Finset.mem_univ _)
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_refl 0])).mp hrow0 l2 (Finset.mem_univ _)
      split_ifs at hterm0
      exact (ENNReal.toReal_eq_zero_iff _).mp hterm0 |>.resolve_right (measure_ne_top _ _)
    · intro l
      have hsum_t0 : ∑ l' : Fin m, (μ.prod μ ((distGeSet ((k : ℝ) / (m : ℝ)))ᶜ ∩
          (starBin k l' ×ˢ starBin k ⟨(l'.val + 1) % m, Nat.mod_lt _ (by omega)⟩))).toReal = 0 := by
        dsimp [Dt] at hDt0; linarith
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)).mp hsum_t0 l (Finset.mem_univ _)
      exact (ENNReal.toReal_eq_zero_iff _).mp hterm0 |>.resolve_right (measure_ne_top _ _)
  · have hDs0 : Ds = 0 := by
      dsimp [Ds]
      refine Finset.sum_eq_zero fun l1 _ => Finset.sum_eq_zero fun l2 _ => ?_
      split_ifs with heq
      · rfl
      · rw [hzs l1 l2 heq, ENNReal.toReal_zero]
    have hDt0 : Dt = 0 := by
      dsimp [Dt]
      have : ∑ l : Fin m, (μ.prod μ ((distGeSet ((k : ℝ) / (m : ℝ)))ᶜ ∩
          (starBin k l ×ˢ starBin k ⟨(l.val + 1) % m, Nat.mod_lt _ (by omega)⟩))).toReal = 0 :=
        Finset.sum_eq_zero fun l _ => by rw [hzt l]; simp
      rw [this, mul_zero]
    rw [hDs0, hDt0, mul_zero, add_zero] at hgap
    linarith

/-- **Theorem T02-D3 (Zero-Loss Atomic Realization on Rotated Regular `m`-gon Lattice)**:
    For EVERY `k ≥ 2` (`m = 2k + 1 ≥ 5`), `u0 ∈ [0, 1)`, `α : ℝ`, and `w ∈ Δ_m`:
    (1) `IsProbabilityMeasure (starAtomicMeasure k u0 w)`;
    (2) `starWeight k (starAtomicMeasure k u0 w) = w`;
    (3) `twoThresholdMetricEnergy (1 / m) (k / m) α (starAtomicMeasure k u0 w) = F_cycle m α w`! -/
theorem starAtomicMeasure_attains (k : ℕ) (hk : 2 ≤ k) {u0 : ℝ} (hu0 : u0 ∈ Set.Ico (0 : ℝ) 1)
    (α : ℝ) (w : Fin (2 * k + 1) → ℝ) (hw_nn : ∀ l, 0 ≤ w l) (hw_sum : ∑ l, w l = 1) :
    let m : ℕ := 2 * k + 1
    IsProbabilityMeasure (starAtomicMeasure k u0 w) ∧
    starWeight k (starAtomicMeasure k u0 w) = w ∧
    twoThresholdMetricEnergy (1 / (m : ℝ)) ((k : ℝ) / (m : ℝ)) α (starAtomicMeasure k u0 w) = F_cycle m α w := by
  intro m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hG := star_bin_geometry k hk
  dsimp only at hG
  have happly : ∀ {A : Set UnitAddCircle}, MeasurableSet A →
      starAtomicMeasure k u0 w A = ∑ l : Fin m, ENNReal.ofReal (w l) * A.indicator 1 (starPt k u0 l) := by
    intro A hA
    unfold starAtomicMeasure
    rw [Measure.sum_apply _ hA, tsum_fintype]
    refine Finset.sum_congr rfl fun l _ => by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
  have hprob : IsProbabilityMeasure (starAtomicMeasure k u0 w) := by
    refine ⟨?_⟩
    rw [happly MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => hw_nn l), hw_sum, ENNReal.ofReal_one]
  -- Each lattice point `starPt k u0 l` belongs to `starBin k l` with `uCoord k l = u0`!
  have hpt_lift : ∀ l : Fin m, liftIco (starPt k u0 l) = (((starIdx k l).val : ℝ) + u0) / (m : ℝ) := by
    intro l
    unfold starPt
    refine liftIco_coe_of_mem ⟨div_nonneg (by linarith [hu0.1, (Nat.cast_nonneg (starIdx k l).val : (0 : ℝ) ≤ _)]) hm_pos.le, ?_⟩
    rw [div_lt_one hm_pos]
    have hlt : ((starIdx k l).val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (starIdx k l).isLt
    linarith [hu0.2]
  have hpt_in_bin : ∀ l : Fin m, starPt k u0 l ∈ starBin k l := by
    intro l; change liftIco (starPt k u0 l) ∈ Set.Ico _ _; rw [hpt_lift l]
    exact ⟨div_le_div_of_nonneg_right (by linarith [hu0.1]) hm_pos.le,
           div_lt_div_of_pos_right (by push_cast; linarith [hu0.2]) hm_pos⟩
  have hpt_u : ∀ l : Fin m, uCoord k l (starPt k u0 l) = u0 := by
    intro l; unfold uCoord; rw [hpt_lift l]; field_simp [hm_pos.ne']; ring
  have hweight : starWeight k (starAtomicMeasure k u0 w) = w := by
    ext l; unfold starWeight
    rw [happly (hG.1 l), Finset.sum_eq_single l]
    · simp only [hpt_in_bin l, Set.indicator_of_mem, Pi.one_apply, mul_one, ENNReal.toReal_ofReal (hw_nn l)]
    · intro l' _ hne
      have hnot : starPt k u0 l' ∉ starBin k l :=
        Set.disjoint_left.mp (hG.2.1 hne) (hpt_in_bin l')
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Product measure of `starAtomicMeasure k u0 w` on any measurable set `E`!
  have hprod_eval : ∀ {E : Set (UnitAddCircle × UnitAddCircle)}, MeasurableSet E →
      ((starAtomicMeasure k u0 w).prod (starAtomicMeasure k u0 w) E).toReal =
        ∑ l1 : Fin m, ∑ l2 : Fin m, if (starPt k u0 l1, starPt k u0 l2) ∈ E then w l1 * w l2 else 0 := by
    intro E hE
    rw [Measure.prod_apply hE]
    have hinner : ∀ x : UnitAddCircle,
        starAtomicMeasure k u0 w (Prod.mk x ⁻¹' E) =
          ∑ l2 : Fin m, ENNReal.ofReal (w l2) * (Prod.mk x ⁻¹' E).indicator 1 (starPt k u0 l2) := fun x =>
      happly (measurable_prodMk_left hE)
    simp_rw [hinner]
    unfold starAtomicMeasure
    rw [lintegral_sum_measure, tsum_fintype]
    have hterm : ∀ l1 : Fin m,
        ∫⁻ x, (∑ l2 : Fin m, ENNReal.ofReal (w l2) * (Prod.mk x ⁻¹' E).indicator 1 (starPt k u0 l2))
          ∂(ENNReal.ofReal (w l1) • Measure.dirac (starPt k u0 l1)) =
        ∑ l2 : Fin m, if (starPt k u0 l1, starPt k u0 l2) ∈ E then
          ENNReal.ofReal (w l1 * w l2) else 0 := by
      intro l1
      have hmeas_sum : Measurable (fun x : UnitAddCircle =>
          ∑ l2 : Fin m, ENNReal.ofReal (w l2) * (Prod.mk x ⁻¹' E).indicator 1 (starPt k u0 l2)) := by
        refine Finset.measurable_sum _ fun l2 _ => ?_
        have hS : MeasurableSet {x : UnitAddCircle | (x, starPt k u0 l2) ∈ E} :=
          measurable_prodMk_right hE
        have heq_fn : (fun x : UnitAddCircle => ENNReal.ofReal (w l2) * (Prod.mk x ⁻¹' E).indicator 1 (starPt k u0 l2)) =
            fun x => if (x, starPt k u0 l2) ∈ E then ENNReal.ofReal (w l2) else 0 := by
          ext x; by_cases h : (x, starPt k u0 l2) ∈ E <;> simp [h]
        rw [heq_fn]; exact Measurable.ite hS measurable_const measurable_const
      rw [lintegral_smul_measure, lintegral_dirac' _ hmeas_sum, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l2 _ => ?_
      by_cases h : (starPt k u0 l1, starPt k u0 l2) ∈ E
      · simp only [h, mem_preimage, indicator_of_mem, Pi.one_apply, mul_one, ↓reduceIte,
          ENNReal.ofReal_mul (hw_nn l1)]
      · simp [h]
    simp_rw [hterm]
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => by split_ifs <;> simp))]
    refine Finset.sum_congr rfl fun l1 _ => ?_
    rw [ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp)]
    refine Finset.sum_congr rfl fun l2 _ => ?_
    split_ifs <;> simp [ENNReal.toReal_ofReal (mul_nonneg (hw_nn l1) (hw_nn l2))]
  -- Exact lattice pairwise distances at equal offset `u0`:
  have hdist_s_iff : ∀ l1 l2 : Fin m, 1 / (m : ℝ) ≤ dist (starPt k u0 l1) (starPt k u0 l2) ↔ l1 ≠ l2 := by
    intro l1 l2
    constructor
    · intro hge heq; subst heq; linarith [hG.2.2.2.2.1 l1 _ _ (hpt_in_bin l1) (hpt_in_bin l1)]
    · intro hne
      have hj_ne : (starIdx k l1).val ≠ (starIdx k l2).val :=
        fun h => hne (starIdx_injective k hk (Fin.ext h))
      rw [show starPt k u0 l1 = coeC ((((starIdx k l1).val : ℝ) + u0) / (m : ℝ)) from rfl,
          show starPt k u0 l2 = coeC ((((starIdx k l2).val : ℝ) + u0) / (m : ℝ)) from rfl,
          unitAddCircle_dist_of_bins m (by omega) (starIdx k l1).isLt (starIdx k l2).isLt]
      rw [sub_self, add_zero]
      set Δ := ((starIdx k l2).val + m - (starIdx k l1).val) % m
      have hΔ_lt : Δ < m := Nat.mod_lt _ (by omega)
      have hΔ_pos : 1 ≤ Δ := by
        by_cases hle : (starIdx k l1).val ≤ (starIdx k l2).val
        · have : Δ = (starIdx k l2).val - (starIdx k l1).val := by
            dsimp [Δ]; rw [show (starIdx k l2).val + m - (starIdx k l1).val =
              ((starIdx k l2).val - (starIdx k l1).val) + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have : Δ = (starIdx k l2).val + m - (starIdx k l1).val := Nat.mod_eq_of_lt (by omega)
          omega
      rcases le_or_gt Δ k with hle | hgt
      · have habs : |(Δ : ℝ) / (m : ℝ)| ≤ |(1 : ℝ)| / 2 := by
          rw [abs_one, abs_of_nonneg (by positivity), div_le_div_iff₀ hm_pos two_pos]
          have : (2 * Δ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * Δ ≤ m)
          linarith
        dsimp [coeC]
        rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr habs,
            abs_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hΔ_pos) hm_pos.le
      · have hshift : coeC ((Δ : ℝ) / (m : ℝ)) = -coeC (((m - Δ : ℕ) : ℝ) / (m : ℝ)) := by
          change (((Δ : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) = -((((m - Δ : ℕ) : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle)
          rw [← QuotientAddGroup.mk_neg, QuotientAddGroup.eq]
          change -((Δ : ℝ) / (m : ℝ)) + -(((m - Δ : ℕ) : ℝ) / (m : ℝ)) ∈ AddSubgroup.zmultiples (1 : ℝ)
          refine ⟨-1, ?_⟩; simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_one]
          rw [Nat.cast_sub (by omega : Δ ≤ m)]; field_simp [hm_pos.ne']; ring
        have habs : |((m - Δ : ℕ) : ℝ) / (m : ℝ)| ≤ |(1 : ℝ)| / 2 := by
          rw [abs_one, abs_of_nonneg (by positivity), div_le_div_iff₀ hm_pos two_pos]
          have h2 : 2 * ((m - Δ : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * (m - Δ) ≤ m)
          linarith
        rw [hshift, norm_neg]; dsimp [coeC]
        rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr habs,
            abs_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ m - Δ)) hm_pos.le
  have hdist_t_iff : ∀ l1 l2 : Fin m,
      (k : ℝ) / (m : ℝ) ≤ dist (starPt k u0 l1) (starPt k u0 l2) ↔
        (l1.val + 1) % m = l2.val ∨ (l2.val + 1) % m = l1.val := by
    intro l1 l2
    constructor
    · intro hge; by_contra hnot; push Not at hnot
      linarith [hG.2.2.2.2.2.1 l1 l2 hnot.1 hnot.2 _ _ (hpt_in_bin l1) (hpt_in_bin l2)]
    · rintro (h1 | h2)
      · exact (hG.2.2.2.2.2.2.1 l1 l2 h1.symm _ _ (hpt_in_bin l1) (hpt_in_bin l2)).mpr
          (by rw [hpt_u, hpt_u])
      · rw [dist_comm]
        exact (hG.2.2.2.2.2.2.1 l2 l1 h2.symm _ _ (hpt_in_bin l2) (hpt_in_bin l1)).mpr
          (by rw [hpt_u, hpt_u])
  refine ⟨hprob, hweight, ?_⟩
  have hEs_meas : MeasurableSet (distGeSet (1 / (m : ℝ)) : Set (UnitAddCircle × UnitAddCircle)) :=
    (continuous_dist (α := UnitAddCircle)).measurable measurableSet_Ici
  have hEt_meas : MeasurableSet (distGeSet ((k : ℝ) / (m : ℝ)) : Set (UnitAddCircle × UnitAddCircle)) :=
    (continuous_dist (α := UnitAddCircle)).measurable measurableSet_Ici
  unfold twoThresholdMetricEnergy F_cycle
  rw [hprod_eval hEs_meas, hprod_eval hEt_meas]
  have hs_val : ∑ l1 : Fin m, ∑ l2 : Fin m,
      (if (starPt k u0 l1, starPt k u0 l2) ∈ distGeSet (1 / (m : ℝ)) then w l1 * w l2 else 0) =
      1 - ∑ l : Fin m, (w l) ^ 2 := by
    have heq_if : ∀ l1 l2 : Fin m,
        (if (starPt k u0 l1, starPt k u0 l2) ∈ distGeSet (1 / (m : ℝ)) then w l1 * w l2 else 0) =
        if l1 ≠ l2 then w l1 * w l2 else 0 := fun l1 l2 => by
      change (if 1 / (m : ℝ) ≤ dist (starPt k u0 l1) (starPt k u0 l2) then _ else _) = _
      by_cases h1 : 1 / (m : ℝ) ≤ dist (starPt k u0 l1) (starPt k u0 l2)
      · have h2 : l1 ≠ l2 := (hdist_s_iff l1 l2).mp h1
        simp only [h1, ↓reduceIte]; split_ifs; rfl
      · have h2 : ¬ (l1 ≠ l2) := fun h => h1 ((hdist_s_iff l1 l2).mpr h)
        simp only [h1, h2, ↓reduceIte]
    simp_rw [heq_if]
    have hall : ∑ l1 : Fin m, ∑ l2 : Fin m, w l1 * w l2 = 1 := by
      have h1 : ∀ l1 : Fin m, ∑ l2 : Fin m, w l1 * w l2 = w l1 :=
        fun l1 => by rw [← Finset.mul_sum, hw_sum, mul_one]
      simp_rw [h1]; exact hw_sum
    have hdecomp : ∑ l1 : Fin m, ∑ l2 : Fin m, w l1 * w l2 =
        (∑ l1 : Fin m, ∑ l2 : Fin m, if l1 ≠ l2 then w l1 * w l2 else 0) + ∑ l : Fin m, (w l) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l1 _ => ?_
      have hdiag : (w l1) ^ 2 = ∑ l2 : Fin m, if l1 = l2 then w l1 * w l2 else 0 := by
        rw [Finset.sum_eq_single l1]
        · simp [sq]
        · intro l2 _ hne; split_ifs with h; exact absurd h.symm hne; rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdiag, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l2 _ => by split_ifs <;> first | contradiction | ring
    linarith
  have ht_val : ∑ l1 : Fin m, ∑ l2 : Fin m,
      (if (starPt k u0 l1, starPt k u0 l2) ∈ distGeSet ((k : ℝ) / (m : ℝ)) then w l1 * w l2 else 0) =
      2 * ∑ l : Fin m, w l * w ⟨(l.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
    have hm5 : 5 ≤ m := by omega
    have heq_if : ∀ l1 l2 : Fin m,
        (if (starPt k u0 l1, starPt k u0 l2) ∈ distGeSet ((k : ℝ) / (m : ℝ)) then w l1 * w l2 else 0) =
        (if (l1.val + 1) % m = l2.val then w l1 * w l2 else 0) +
        (if (l2.val + 1) % m = l1.val then w l1 * w l2 else 0) := fun l1 l2 => by
      change (if (k : ℝ) / (m : ℝ) ≤ dist (starPt k u0 l1) (starPt k u0 l2) then _ else _) = _
      have hnot_both : ¬ ((l1.val + 1) % m = l2.val ∧ (l2.val + 1) % m = l1.val) := by
        rintro ⟨h1, h2⟩
        have hl1 := l1.isLt; have hl2 := l2.isLt
        by_cases hlt1 : l1.val + 1 < m <;> by_cases hlt2 : l2.val + 1 < m
        · rw [Nat.mod_eq_of_lt hlt1] at h1; rw [Nat.mod_eq_of_lt hlt2] at h2; omega
        · rw [Nat.mod_eq_of_lt hlt1] at h1; have : l2.val = m - 1 := by omega
          rw [this, show m - 1 + 1 = m by omega, Nat.mod_self] at h2; omega
        · have : l1.val = m - 1 := by omega
          rw [this, show m - 1 + 1 = m by omega, Nat.mod_self] at h1
          rw [Nat.mod_eq_of_lt hlt2] at h2; omega
        · have h1m : l1.val = m - 1 := by omega
          have h2m : l2.val = m - 1 := by omega
          rw [h1m, show m - 1 + 1 = m by omega, Nat.mod_self] at h1; omega
      by_cases h1 : (l1.val + 1) % m = l2.val
      · have h2 : (l2.val + 1) % m ≠ l1.val := fun h => hnot_both ⟨h1, h⟩
        have ht : (k : ℝ) / (m : ℝ) ≤ dist (starPt k u0 l1) (starPt k u0 l2) :=
          (hdist_t_iff l1 l2).mpr (Or.inl h1)
        simp only [ht, h1, h2, ↓reduceIte, add_zero]
      · by_cases h2 : (l2.val + 1) % m = l1.val
        · have ht : (k : ℝ) / (m : ℝ) ≤ dist (starPt k u0 l1) (starPt k u0 l2) :=
            (hdist_t_iff l1 l2).mpr (Or.inr h2)
          simp only [ht, h1, h2, ↓reduceIte, zero_add]
        · have ht : ¬ ((k : ℝ) / (m : ℝ) ≤ dist (starPt k u0 l1) (starPt k u0 l2)) :=
            fun h => by rcases (hdist_t_iff l1 l2).mp h with ha | hb <;> contradiction
          simp only [ht, h1, h2, ↓reduceIte, add_zero]
    simp_rw [heq_if, Finset.sum_add_distrib]
    have hs1 : ∑ l1 : Fin m, ∑ l2 : Fin m, (if (l1.val + 1) % m = l2.val then w l1 * w l2 else 0) =
        ∑ l : Fin m, w l * w ⟨(l.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
      refine Finset.sum_congr rfl fun l1 _ => ?_
      let p : Fin m := ⟨(l1.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      rw [Finset.sum_eq_single p]
      · simp [p]
      · intro l2 _ hne; have : (l1.val + 1) % m ≠ l2.val := fun h => hne (Fin.ext h.symm); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs2 : ∑ l1 : Fin m, ∑ l2 : Fin m, (if (l2.val + 1) % m = l1.val then w l1 * w l2 else 0) =
        ∑ l : Fin m, w l * w ⟨(l.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l2 _ => ?_
      let p : Fin m := ⟨(l2.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      rw [Finset.sum_eq_single p]
      · simp [p]; ring
      · intro l1 _ hne; have : (l2.val + 1) % m ≠ l1.val := fun h => hne (Fin.ext h.symm); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hs1, hs2, ← two_mul]
  rw [hs_val, ht_val]; ring

/-! =========================================================================
    PART 3: UNIVERSAL 3-CYCLE ATOMIC RIGIDITY LOCK FOR ALL ODD `m ≥ 5` & `α > 0`
    ========================================================================= -/

/-- Local helper: `embedPath 0` preserves sum and `F_path`. -/
private lemma embedPath0_sum_and_F {r s : ℕ} (hrs : r ≤ s) (α : ℝ) (u : Fin r → ℝ) :
    (∑ j : Fin s, embedPath (s := s) 0 (by omega) u j = ∑ i : Fin r, u i) ∧
    (F_path s α (embedPath (s := s) 0 (by omega) u) = F_path r α u) := by
  have hsum_gen : ∀ g : ℝ → ℝ, g 0 = 0 →
      ∑ j : Fin s, g (embedPath (s := s) 0 (by omega) u j) = ∑ i : Fin r, g (u i) := by
    intro g hg0
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin s => j.val < r)]
    have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin s => ¬ j.val < r),
        g (embedPath (s := s) 0 (by omega) u j) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hnot := (Finset.mem_filter.mp hj).2
        unfold embedPath
        have hc : ¬ (0 ≤ j.val ∧ j.val < 0 + r) := by omega
        simp only [hc, ↓reduceDIte, hg0]
    rw [hz, add_zero]
    refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ heq => Fin.ext (by have := congrArg Fin.val heq; exact this))
      (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
      (fun j hj => by
        have hj' := (Finset.mem_filter.mp hj).2
        unfold embedPath
        have hc : 0 ≤ j.val ∧ j.val < 0 + r := ⟨Nat.zero_le _, by omega⟩
        simp only [hc, and_self, ↓reduceDIte]; rfl)
  refine ⟨hsum_gen id rfl, ?_⟩
  unfold F_path
  rw [hsum_gen (fun x => x ^ 2) (by norm_num)]
  congr 1; congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin s => j.val + 1 < r),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin r => i.val + 1 < r)]
  have hz1 : ∑ j ∈ Finset.univ.filter (fun j : Fin s => ¬ j.val + 1 < r),
      (if h : j.val + 1 < s then embedPath (s := s) 0 (by omega) u j *
        embedPath (s := s) 0 (by omega) u ⟨j.val + 1, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have hnot := (Finset.mem_filter.mp hj).2
      split_ifs with h
      · unfold embedPath; dsimp only
        have hc : ¬ (0 ≤ j.val + 1 ∧ j.val + 1 < 0 + r) := by omega
        simp only [hc, ↓reduceDIte, mul_zero]
      · rfl
  have hz2 : ∑ i ∈ Finset.univ.filter (fun i : Fin r => ¬ i.val + 1 < r),
      (if h : i.val + 1 < r then u i * u ⟨i.val + 1, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_filter.mp hi).2]
  rw [hz1, hz2, add_zero, add_zero]
  refine Finset.sum_bij (fun j hj => ⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩)
    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    (fun a _ b _ heq => Fin.ext (by have := congrArg Fin.val heq; exact this))
    (fun i hi => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, Fin.ext rfl⟩)
    (fun j hj => by
      have hj' := (Finset.mem_filter.mp hj).2
      have hjs : j.val + 1 < s := by omega
      simp only [hj', hjs, ↓reduceDIte]
      unfold embedPath; dsimp only
      have hc1 : 0 ≤ j.val ∧ j.val < 0 + r := ⟨Nat.zero_le _, by omega⟩
      have hc2 : 0 ≤ j.val + 1 ∧ j.val + 1 < 0 + r := ⟨Nat.zero_le _, by omega⟩
      simp only [hc1, hc2, and_self, ↓reduceDIte]; rfl)

/-- Support connectivity + size `≥ 3` for EVERY global maximizer of `F_cycle m α` (`m ≥ 5`, `α > 0`). -/
lemma cycle_maximizer_connected_support_ge3 (m : ℕ) (hm : 5 ≤ m) (α : ℝ) (hα : 0 < α)
    (w : Fin m → ℝ) (hw_nn : ∀ l, 0 ≤ w l) (hw_sum : ∑ l, w l = 1)
    (hmax : ∀ w' : Fin m → ℝ, (∀ l, 0 ≤ w' l) → ∑ l, w' l = 1 → F_cycle m α w' ≤ F_cycle m α w) :
    (∀ l : Fin m, 0 < w l) ∨
    (∃ sh : ℕ, ∃ a b : ℕ, a + 2 ≤ b ∧ b < m - 1 ∧
      ∀ l : Fin m, 0 < cycleShift m sh w l ↔ a ≤ l.val ∧ l.val ≤ b) := by
  by_cases hlt_ssb : α < α_ssb m
  · left
    have hU := cycle_uniform_max_le_ssb m hm α hα.le hlt_ssb.le w hw_sum
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hge := hmax (fun _ => 1 / (m : ℝ)) (fun _ => by positivity) (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hm_pos.ne'])
    have hw_unif : w = fun _ => 1 / (m : ℝ) := (hU.2.1 hlt_ssb).mp (le_antisymm hU.1 hge)
    intro l; rw [hw_unif]; positivity
  · push Not at hlt_ssb
    have hα_half : 1 / 2 < α := by
      have := α_path_pos (m - 1) (by omega)
      rw [← α_ssb_eq_α_path_pred m (by omega)] at this
      linarith
    by_cases hall_pos : ∀ l : Fin m, 0 < w l
    · exact Or.inl hall_pos
    · right
      push Not at hall_pos
      obtain ⟨i0, hi0_le⟩ := hall_pos
      have hi0 : w i0 = 0 := le_antisymm hi0_le (hw_nn i0)
      let sh : ℕ := i0.val + 1
      let u : Fin m → ℝ := cycleShift m sh w
      have hsh := cycleShift_props m (by omega) sh α w
      have hu_nn : ∀ l, 0 ≤ u l := hsh.2.2.1 hw_nn
      have hu_sum : ∑ l, u l = 1 := by dsimp [u]; rw [hsh.1, hw_sum]
      have hu_last : u ⟨m - 1, by omega⟩ = 0 := by
        dsimp [u, cycleShift, sh]
        have hmod : (m - 1 + (i0.val + 1)) % m = i0.val := by
          rw [show m - 1 + (i0.val + 1) = i0.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
        rw [show (⟨(m - 1 + (i0.val + 1)) % m, _⟩ : Fin m) = i0 from Fin.ext hmod, hi0]
      have hu_max : ∀ w' : Fin m → ℝ, (∀ l, 0 ≤ w' l) → ∑ l, w' l = 1 → F_cycle m α w' ≤ F_cycle m α u := by
        intro w' hnn' hsum'; dsimp [u]; rw [hsh.2.1]; exact hmax w' hnn' hsum'
      have hu_gt1 : 1 < F_cycle m α u := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hge := hu_max (fun _ => 1 / (m : ℝ)) (fun _ => by positivity) (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hm_pos.ne'])
        rw [F_cycle_uniform m (by omega)] at hge
        have : 0 < (2 * α - 1) / (m : ℝ) := div_pos (by linarith) hm_pos
        linarith
      -- Nonempty support `S` of `u`:
      let S : Finset ℕ := (Finset.univ.filter (fun l : Fin m => 0 < u l)).image Fin.val
      have hS_ne : S.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hall0 : ∀ l : Fin m, u l = 0 := fun l => by
          by_contra hne
          have hpos : 0 < u l := lt_of_le_of_ne (hu_nn l) (Ne.symm hne)
          have hmem : l.val ∈ S := Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩, rfl⟩
          rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
        have : ∑ l : Fin m, u l = 0 := Finset.sum_eq_zero fun l _ => hall0 l
        linarith
      let a : ℕ := S.min' hS_ne
      let b : ℕ := S.max' hS_ne
      have ha_mem : a ∈ S := Finset.min'_mem S hS_ne
      have hb_mem : b ∈ S := Finset.max'_mem S hS_ne
      obtain ⟨la, hla_f, hla_v⟩ := Finset.mem_image.mp ha_mem
      obtain ⟨lb, hlb_f, hlb_v⟩ := Finset.mem_image.mp hb_mem
      have ha_pos : 0 < u la := (Finset.mem_filter.mp hla_f).2
      have hb_pos : 0 < u lb := (Finset.mem_filter.mp hlb_f).2
      have hb_lt : b < m - 1 := by
        have hne : lb ≠ ⟨m - 1, by omega⟩ := fun h => by rw [h, hu_last] at hb_pos; linarith
        have := lb.isLt
        have : lb.val ≠ m - 1 := fun h => hne (Fin.ext h)
        omega
      have hab : a ≤ b := Finset.min'_le S b hb_mem
      -- No interior zero in `[a, b]` (by `F_cycle_disconnected_collapse`!):
      have hno_gap : ∀ l : Fin m, a ≤ l.val → l.val ≤ b → 0 < u l := by
        intro c hca hcb
        by_contra hle0
        have hc0 : u c = 0 := le_antisymm (not_lt.mp hle0) (hu_nn c)
        have hca_lt : a < c.val := by
          rcases eq_or_lt_of_le hca with heq | hlt
          · exfalso; have : c = la := Fin.ext (by omega); rw [this] at hc0; linarith
          · exact hlt
        have hcb_lt : c.val < b := by
          rcases eq_or_lt_of_le hcb with heq | hlt
          · exfalso; have : c = lb := Fin.ext (by omega); rw [this] at hc0; linarith
          · exact hlt
        let wA : Fin m → ℝ := fun l => if l.val < c.val then u l else 0
        let wB : Fin m → ℝ := fun l => if c.val < l.val then u l else 0
        let MA : ℝ := ∑ l : Fin m, wA l
        let MB : ℝ := ∑ l : Fin m, wB l
        have hsplit : ∀ l : Fin m, u l = wA l + wB l := fun l => by
          dsimp [wA, wB]
          rcases lt_trichotomy l.val c.val with hlt | heq | hgt
          · simp [hlt, not_lt.mpr hlt.le]
          · have : l = c := Fin.ext heq; rw [this, hc0]; simp
          · simp [hgt, not_lt.mpr hgt.le]
        have hdisj : ∀ l : Fin m, wA l = 0 ∨ wB l = 0 := fun l => by
          dsimp [wA, wB]; by_cases h : l.val < c.val
          · right; simp [not_lt.mpr h.le]
          · left; simp [h]
        have hno_edge : ∀ l : Fin m,
            wA l * wB ⟨(l.val + 1) % m, Nat.mod_lt _ (Fin.pos l)⟩ = 0 ∧
            wB l * wA ⟨(l.val + 1) % m, Nat.mod_lt _ (Fin.pos l)⟩ = 0 := by
          intro l
          have hl := l.isLt; have hc := c.isLt
          constructor
          · dsimp [wA, wB]; split_ifs with h1 h2
            · have hlt : l.val + 1 < m := by omega
              rw [Nat.mod_eq_of_lt hlt] at h2; omega
            · ring
            · ring
            · ring
          · dsimp [wA, wB]; split_ifs with h1 h2
            · by_cases hlt : l.val + 1 < m
              · rw [Nat.mod_eq_of_lt hlt] at h2; omega
              · have hlm : l = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hlm, hu_last]; ring
            · ring
            · ring
            · ring
        have hMA_pos : 0 < MA := by
          have h1 : wA la ≤ MA := Finset.single_le_sum (fun l _ => by dsimp [wA]; split_ifs <;> [exact hu_nn l; exact le_refl 0]) (Finset.mem_univ la)
          have h2 : wA la = u la := by dsimp [wA]; simp [show la.val < c.val by omega]
          linarith
        have hMB_pos : 0 < MB := by
          have h1 : wB lb ≤ MB := Finset.single_le_sum (fun l _ => by dsimp [wB]; split_ifs <;> [exact hu_nn l; exact le_refl 0]) (Finset.mem_univ lb)
          have h2 : wB lb = u lb := by dsimp [wB]; simp [show c.val < lb.val by omega]
          linarith
        have hM1 : MA + MB = 1 := by
          dsimp [MA, MB]; rw [← Finset.sum_add_distrib]
          rw [show ∑ l : Fin m, (wA l + wB l) = ∑ l : Fin m, u l from Finset.sum_congr rfl fun l _ => (hsplit l).symm]
          exact hu_sum
        have hcol := F_cycle_disconnected_collapse m α u wA wB hsplit hdisj hno_edge MA MB hMA_pos hMB_pos hM1 hu_gt1
        have hA_le : F_cycle m α (fun l => wA l / MA) ≤ F_cycle m α u :=
          hu_max _ (fun l => div_nonneg (by dsimp [wA]; split_ifs <;> [exact hu_nn l; exact le_refl 0]) hMA_pos.le)
            (by rw [← Finset.sum_div]; exact div_self hMA_pos.ne')
        have hB_le : F_cycle m α (fun l => wB l / MB) ≤ F_cycle m α u :=
          hu_max _ (fun l => div_nonneg (by dsimp [wB]; split_ifs <;> [exact hu_nn l; exact le_refl 0]) hMB_pos.le)
            (by rw [← Finset.sum_div]; exact div_self hMB_pos.ne')
        linarith [max_le hA_le hB_le]
      -- Support iff `[a, b]`:
      have hsupp_iff : ∀ l : Fin m, 0 < u l ↔ a ≤ l.val ∧ l.val ≤ b := fun l =>
        ⟨fun hpos =>
          let hmem : l.val ∈ S := Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩, rfl⟩
          ⟨Finset.min'_le S l.val hmem, Finset.le_max' S l.val hmem⟩,
         fun ⟨h1, h2⟩ => hno_gap l h1 h2⟩
      -- Prove `a + 2 ≤ b` (by `F_path_two_le_and_three_beats`!):
      have hlen3 : a + 2 ≤ b := by
        by_contra hlt2; push Not at hlt2
        -- Support of `u` is contained in `{a, a + 1}` (`a + 1 < m`)!
        have ha1_lt : a + 1 < m := by omega
        let p0 : Fin m := ⟨a, by omega⟩
        let p1 : Fin m := ⟨a + 1, ha1_lt⟩
        have hu_rest : ∀ l : Fin m, l ≠ p0 → l ≠ p1 → u l = 0 := by
          intro l hne0 hne1
          by_contra hne
          have hpos : 0 < u l := lt_of_le_of_ne (hu_nn l) (Ne.symm hne)
          have ⟨h1, h2⟩ := (hsupp_iff l).mp hpos
          have : l.val = a ∨ l.val = a + 1 := by omega
          rcases this with h | h
          · exact hne0 (Fin.ext h)
          · exact hne1 (Fin.ext h)
        have hsum_2 : u p0 + u p1 = 1 := by
          have hp_ne : p0 ≠ p1 := fun h => by have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
          rw [← hu_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ p0),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hp_ne.symm, Finset.mem_univ p1⟩)]
          have hz : ∑ l ∈ (Finset.univ.erase p0).erase p1, u l = 0 :=
            Finset.sum_eq_zero fun l hl => hu_rest l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 (Finset.mem_erase.mp hl).1
          rw [hz, add_zero]
        have hFu_eq : F_cycle m α u = F_path 2 α ![u p0, u p1] := by
          have hp_ne : p0 ≠ p1 := fun h => by have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
          unfold F_cycle F_path
          have hsq : ∑ l : Fin m, (u l) ^ 2 = (u p0) ^ 2 + (u p1) ^ 2 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hp_ne.symm, Finset.mem_univ p1⟩)]
            have hz : ∑ l ∈ (Finset.univ.erase p0).erase p1, (u l) ^ 2 = 0 :=
              Finset.sum_eq_zero fun l hl => by
                rw [hu_rest l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 (Finset.mem_erase.mp hl).1]; ring
            rw [hz, add_zero]
          have hedge : ∑ l : Fin m, u l * u ⟨(l.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = u p0 * u p1 := by
            rw [Finset.sum_eq_single p0]
            · have hnext : (⟨(p0.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = p1 :=
                Fin.ext (by dsimp [p0, p1]; exact Nat.mod_eq_of_lt ha1_lt)
              rw [hnext]
            · intro l _ hne0
              by_cases hne1 : l = p1
              · subst hne1
                have hnext_ne0 : (⟨(p1.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ≠ p0 := by
                  intro h; have hv := congrArg Fin.val h; dsimp [p0, p1] at hv
                  by_cases hlt2 : a + 2 < m
                  · rw [show a + 1 + 1 = a + 2 by omega, Nat.mod_eq_of_lt hlt2] at hv; omega
                  · have ha_eq : a + 2 = m := by omega
                    rw [show a + 1 + 1 = m by omega, Nat.mod_self] at hv; omega
                have hnext_ne1 : (⟨(p1.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) ≠ p1 := by
                  intro h; have hv := congrArg Fin.val h; dsimp [p1] at hv
                  by_cases hlt2 : a + 2 < m
                  · rw [show a + 1 + 1 = a + 2 by omega, Nat.mod_eq_of_lt hlt2] at hv; omega
                  · have ha_eq : a + 2 = m := by omega
                    rw [show a + 1 + 1 = m by omega, Nat.mod_self] at hv; omega
                rw [hu_rest _ hnext_ne0 hnext_ne1, mul_zero]
              · rw [hu_rest l hne0 hne1, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsq, hedge]
          simp [Fin.sum_univ_two]
        have hP23 := F_path_two_le_and_three_beats α (by linarith)
        have hFu_le : F_cycle m α u ≤ (1 + α) / 2 := by
          rw [hFu_eq]; exact hP23.1 ![u p0, u p1] (by simpa using hsum_2)
        -- Construct `P_3` competitor `embedPath 0 _ ![1/4, 1/2, 1/4]` in `Δ_m`!
        let w3 : Fin m → ℝ := embedPath (r := 3) (s := m) 0 (by omega) ![1 / 4, 1 / 2, 1 / 4]
        have hw3_nn : ∀ l, 0 ≤ w3 l := fun l => by
          dsimp [w3]; unfold embedPath; split_ifs with h
          · have h3 : ∀ i : Fin 3, 0 ≤ (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) i := fun i => by
              fin_cases i <;> norm_num
            exact h3 _
          · exact le_refl 0
        have hw3_last : w3 ⟨m - 1, by omega⟩ = 0 := by
          dsimp [w3]; unfold embedPath; dsimp only
          have hnot : ¬ (0 ≤ m - 1 ∧ m - 1 < 0 + 3) := by omega
          simp only [hnot, ↓reduceDIte]
        have hw3_res : (fun j : Fin (m - 1) => w3 ⟨j.val, by omega⟩) =
            embedPath (r := 3) (s := m - 1) 0 (by omega) ![1 / 4, 1 / 2, 1 / 4] := by
          ext j; dsimp [w3]; unfold embedPath; simp
        have hred3 := F_cycle_eq_F_path_of_last_zero m (by omega) α w3 hw3_last
        have hw3_sum : ∑ l, w3 l = 1 := by
          rw [hred3.1, hw3_res, (embedPath0_sum_and_F (r := 3) (s := m - 1) (by omega) α ![1 / 4, 1 / 2, 1 / 4]).1]
          simp [Fin.sum_univ_three]; norm_num
        have hw3_val : F_cycle m α w3 = (1 + α) / 2 + 1 / 8 := by
          rw [hred3.2, hw3_res, (embedPath0_sum_and_F (r := 3) (s := m - 1) (by omega) α ![1 / 4, 1 / 2, 1 / 4]).2, hP23.2]
        linarith [hu_max w3 hw3_nn hw3_sum]
      exact ⟨sh, a, b, hlen3, hb_lt, hsupp_iff⟩

/-- **Theorem T02-D4 (Universal 3-Cycle Atomic Rigidity Theorem on `UnitAddCircle`)**:
    For EVERY odd `m = 2k + 1 ≥ 5` (`k ≥ 2`), EVERY `α > 0`, and EVERY Borel probability measure
    `μ` on `UnitAddCircle`: if `μ` maximizes `twoThresholdMetricEnergy (1 / m) (k / m) α` over
    ALL Borel probability measures on `UnitAddCircle`, then
      `∃ u0 ∈ [0, 1), μ = starAtomicMeasure k u0 (starWeight k μ)`
    AND `starWeight k μ` maximizes `F_cycle m α` over `Δ_m`!
    In particular, NO atomless, singular-continuous, or non-lattice measure can attain the maximum! -/
theorem circle_odd_three_cycle_atomic_rigidity (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (hα : 0 < α)
    (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    (hopt : ∀ ν : Measure UnitAddCircle, IsProbabilityMeasure ν →
      twoThresholdMetricEnergy (1 / ((2 * k + 1 : ℕ) : ℝ)) ((k : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) α ν ≤
      twoThresholdMetricEnergy (1 / ((2 * k + 1 : ℕ) : ℝ)) ((k : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) α μ) :
    let m : ℕ := 2 * k + 1
    (∃ u0 : ℝ, u0 ∈ Set.Ico (0 : ℝ) 1 ∧ μ = starAtomicMeasure k u0 (starWeight k μ)) ∧
    (∀ w' : Fin m → ℝ, (∀ l, 0 ≤ w' l) → ∑ l, w' l = 1 →
      F_cycle m α w' ≤ F_cycle m α (starWeight k μ)) := by
  intro m
  have hm5 : 5 ≤ m := by omega
  have hG := star_bin_geometry k hk
  dsimp only at hG
  have hw_simp := hG.2.2.2.1 μ
  have hfold := circle_odd_borel_folding k hk α hα.le μ
  dsimp only at hfold
  -- Step 1: `starWeight k μ` maximizes `F_cycle m α` AND folding holds with exact equality!
  have hw_max : ∀ w' : Fin m → ℝ, (∀ l, 0 ≤ w' l) → ∑ l, w' l = 1 →
      F_cycle m α w' ≤ F_cycle m α (starWeight k μ) := by
    intro w' hnn' hsum'
    have hatt := starAtomicMeasure_attains k hk ⟨le_refl 0, zero_lt_one⟩ α w' hnn' hsum'
    have hle1 := hopt (starAtomicMeasure k 0 w') hatt.1
    rw [hatt.2.2] at hle1
    exact le_trans hle1 hfold.1
  have hfold_eq : twoThresholdMetricEnergy (1 / (m : ℝ)) ((k : ℝ) / (m : ℝ)) α μ =
      F_cycle m α (starWeight k μ) := by
    have hatt := starAtomicMeasure_attains k hk ⟨le_refl 0, zero_lt_one⟩ α (starWeight k μ) hw_simp.1 hw_simp.2
    have hle1 := hopt (starAtomicMeasure k 0 (starWeight k μ)) hatt.1
    rw [hatt.2.2] at hle1
    exact le_antisymm hfold.1 hle1
  have ⟨hzero_s, hzero_t⟩ := (hfold.2 hα).mp hfold_eq
  -- Step 2: Essential endpoints `σ l, τ l ∈ [0, 1]` for every active bin `l`!
  let subIco : Fin m → ℝ → Set UnitAddCircle := fun l a => starBin k l ∩ {x | uCoord k l x < a}
  let subIoi : Fin m → ℝ → Set UnitAddCircle := fun l b => starBin k l ∩ {x | b < uCoord k l x}
  let σ : Fin m → ℝ := fun l => sSup {a : ℝ | a ∈ Set.Icc (0 : ℝ) 1 ∧ μ (subIco l a) = 0}
  let τ : Fin m → ℝ := fun l => sInf {b : ℝ | b ∈ Set.Icc (0 : ℝ) 1 ∧ μ (subIoi l b) = 0}
  have hu_ge0 : ∀ (l : Fin m) (x : UnitAddCircle), x ∈ starBin k l → 0 ≤ uCoord k l x := by
    intro l x hx
    change liftIco x ∈ Set.Ico _ _ at hx
    unfold uCoord; have := (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < m))).mp hx.1; linarith
  have hu_lt1 : ∀ (l : Fin m) (x : UnitAddCircle), x ∈ starBin k l → uCoord k l x < 1 := by
    intro l x hx
    change liftIco x ∈ Set.Ico _ _ at hx
    unfold uCoord
    have h1 := (lt_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < m))).mp hx.2
    have hcast : (((starIdx k l).val + 1 : ℕ) : ℝ) = ((starIdx k l).val : ℝ) + 1 := by push_cast; ring
    rw [hcast] at h1; linarith
  have hSσ_ne : ∀ l : Fin m, ({a : ℝ | a ∈ Set.Icc (0 : ℝ) 1 ∧ μ (subIco l a) = 0}).Nonempty := fun l => by
    refine ⟨0, ⟨le_refl 0, zero_le_one⟩, ?_⟩
    have hemp : subIco l 0 = ∅ := by
      ext x; simp only [subIco, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      exact hu_ge0 l x
    rw [hemp, measure_empty]
  have hSσ_bdd : ∀ l : Fin m, BddAbove {a : ℝ | a ∈ Set.Icc (0 : ℝ) 1 ∧ μ (subIco l a) = 0} :=
    fun _ => ⟨1, fun _ ha => ha.1.2⟩
  have hSτ_ne : ∀ l : Fin m, ({b : ℝ | b ∈ Set.Icc (0 : ℝ) 1 ∧ μ (subIoi l b) = 0}).Nonempty := fun l => by
    refine ⟨1, ⟨zero_le_one, le_refl 1⟩, ?_⟩
    have hemp : subIoi l 1 = ∅ := by
      ext x; simp only [subIoi, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hx; exact (hu_lt1 l x hx).le
    rw [hemp, measure_empty]
  have hSτ_bdd : ∀ l : Fin m, BddBelow {b : ℝ | b ∈ Set.Icc (0 : ℝ) 1 ∧ μ (subIoi l b) = 0} :=
    fun _ => ⟨0, fun _ hb => hb.1.1⟩
  have hσ_mem : ∀ l : Fin m, σ l ∈ Set.Icc (0 : ℝ) 1 := fun l =>
    ⟨le_csSup (hSσ_bdd l) (hSσ_ne l).choose_spec |> le_trans (hSσ_ne l).choose_spec.1.1,
     csSup_le (hSσ_ne l) (fun _ ha => ha.1.2)⟩
  have hτ_mem : ∀ l : Fin m, τ l ∈ Set.Icc (0 : ℝ) 1 := fun l =>
    ⟨le_csInf (hSτ_ne l) (fun _ hb => hb.1.1),
     le_trans (csInf_le (hSτ_bdd l) (hSτ_ne l).choose_spec) (hSτ_ne l).choose_spec.1.2⟩
  have hsubIco_zero : ∀ (l : Fin m) (a : ℝ), a < σ l → μ (subIco l a) = 0 := by
    intro l a hlt
    obtain ⟨a', ⟨_, ha'0⟩, ha'lt⟩ := exists_lt_of_lt_csSup (hSσ_ne l) hlt
    have hsub : subIco l a ⊆ subIco l a' := fun x hx => ⟨hx.1, lt_trans hx.2 ha'lt⟩
    exact measure_mono_null hsub ha'0
  have hsubIoi_zero : ∀ (l : Fin m) (b : ℝ), τ l < b → μ (subIoi l b) = 0 := by
    intro l b hlt
    obtain ⟨b', ⟨_, hb'0⟩, hb'lt⟩ := exists_lt_of_csInf_lt (hSτ_ne l) hlt
    have hsub : subIoi l b ⊆ subIoi l b' := fun x hx => ⟨hx.1, lt_trans hb'lt hx.2⟩
    exact measure_mono_null hsub hb'0
  have hsubIco_pos : ∀ (l : Fin m), 0 < starWeight k μ l → ∀ c : ℝ, σ l < c → μ (subIco l c) ≠ 0 := by
    intro l hpos c hlt hc0
    by_cases hc1 : c ≤ 1
    · have hmem : c ∈ {a : ℝ | a ∈ Set.Icc (0 : ℝ) 1 ∧ μ (subIco l a) = 0} :=
        ⟨⟨le_trans (hσ_mem l).1 hlt.le, hc1⟩, hc0⟩
      linarith [le_csSup (hSσ_bdd l) hmem]
    · push Not at hc1
      have hsub : starBin k l ⊆ subIco l c := fun x hx => ⟨hx, lt_trans (hu_lt1 l x hx) hc1⟩
      have h0 : μ (starBin k l) = 0 := measure_mono_null hsub hc0
      unfold starWeight at hpos; rw [h0, ENNReal.toReal_zero] at hpos; linarith
  have hsubIoi_pos : ∀ (l : Fin m), 0 < starWeight k μ l → ∀ c : ℝ, c < τ l → μ (subIoi l c) ≠ 0 := by
    intro l hpos c hlt hc0
    by_cases hc0' : 0 ≤ c
    · have hmem : c ∈ {b : ℝ | b ∈ Set.Icc (0 : ℝ) 1 ∧ μ (subIoi l b) = 0} :=
        ⟨⟨hc0', le_trans hlt.le (hτ_mem l).2⟩, hc0⟩
      linarith [csInf_le (hSτ_bdd l) hmem]
    · push Not at hc0'
      have hsub : starBin k l ⊆ subIoi l c := fun x hx => ⟨hx, lt_of_lt_of_le hc0' (hu_ge0 l x hx)⟩
      have h0 : μ (starBin k l) = 0 := measure_mono_null hsub hc0
      unfold starWeight at hpos; rw [h0, ENNReal.toReal_zero] at hpos; linarith
  have hστ : ∀ l : Fin m, 0 < starWeight k μ l → σ l ≤ τ l := by
    intro l hpos
    by_contra hlt; push Not at hlt
    let c1 : ℝ := (2 * τ l + σ l) / 3
    let c2 : ℝ := (τ l + 2 * σ l) / 3
    have hsub : starBin k l ⊆ subIco l c2 ∪ subIoi l c1 := fun x hx => by
      by_cases h : uCoord k l x < c2
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, by dsimp [c1, c2] at h ⊢; linarith⟩
    have h0 : μ (starBin k l) = 0 :=
      measure_mono_null hsub (measure_union_null (hsubIco_zero l c2 (by dsimp [c2]; linarith))
        (hsubIoi_zero l c1 (by dsimp [c1]; linarith)))
    unfold starWeight at hpos; rw [h0, ENNReal.toReal_zero] at hpos; linarith
  -- Step 3: Universal 6-line directed ordering lemma (`τ l1 ≤ σ l2`)!
  have horder : ∀ l1 l2 : Fin m, 0 < starWeight k μ l1 → 0 < starWeight k μ l2 →
      μ.prod μ ({p : UnitAddCircle × UnitAddCircle | p.1 ∈ starBin k l1 ∧ p.2 ∈ starBin k l2 ∧
        uCoord k l2 p.2 < uCoord k l1 p.1}) = 0 →
      τ l1 ≤ σ l2 := by
    intro l1 l2 hp1 hp2 hnull
    by_contra hlt; push Not at hlt
    let c : ℝ := (σ l2 + τ l1) / 2
    have hrect : subIoi l1 c ×ˢ subIco l2 c ⊆
        {p : UnitAddCircle × UnitAddCircle | p.1 ∈ starBin k l1 ∧ p.2 ∈ starBin k l2 ∧
          uCoord k l2 p.2 < uCoord k l1 p.1} := by
      rintro ⟨x, y⟩ ⟨⟨hx1, hxc⟩, ⟨hy2, hyc⟩⟩
      exact ⟨hx1, hy2, lt_trans hyc hxc⟩
    have hprod0 : μ (subIoi l1 c) * μ (subIco l2 c) = 0 := by
      rw [← Measure.prod_prod]
      exact measure_mono_null hrect hnull
    rcases mul_eq_zero.mp hprod0 with h1 | h2
    · exact hsubIoi_pos l1 hp1 c (by dsimp [c]; linarith) h1
    · exact hsubIco_pos l2 hp2 c (by dsimp [c]; linarith) h2
  -- Instantiate directed ordering on every `t`-edge `l → l + 1` and `s`-edge `l + 2 → l`!
  have hstep_t : ∀ l : Fin m,
      let l1 : Fin m := ⟨(l.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      0 < starWeight k μ l → 0 < starWeight k μ l1 → τ l ≤ σ l1 := by
    intro l l1 hp0 hp1
    refine horder l l1 hp0 hp1 (measure_mono_null ?_ (hzero_t l))
    rintro ⟨x, y⟩ ⟨hx, hy, hlt⟩
    refine ⟨?_, hx, hy⟩
    change ¬ ((k : ℝ) / (m : ℝ) ≤ dist x y)
    rw [hG.2.2.2.2.2.2.1 l l1 rfl x y hx hy]
    exact not_le_of_gt hlt
  have hstep_s : ∀ l : Fin m,
      let l2 : Fin m := ⟨(l.val + 2) % m, Nat.mod_lt _ (by omega)⟩
      0 < starWeight k μ l → 0 < starWeight k μ l2 → τ l2 ≤ σ l := by
    intro l l2 hp0 hp2
    have hne : l2 ≠ l := by
      intro h; have hv := congrArg Fin.val h; dsimp [l2] at hv
      have hl := l.isLt
      by_cases hlt : l.val + 2 < m
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show l.val + 2 = (l.val + 2 - m) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hv; omega
    refine horder l2 l hp2 hp0 (measure_mono_null ?_ (hzero_s l2 l hne))
    rintro ⟨x, y⟩ ⟨hx, hy, hlt⟩
    refine ⟨?_, hx, hy⟩
    change ¬ (1 / (m : ℝ) ≤ dist x y)
    rw [hG.2.2.2.2.2.2.2 l2 l rfl x y hx hy]
    exact not_le_of_gt hlt
  -- Step 4: The 3-Cycle Lock (`σ l = τ l = σ(l+1) = τ(l+1) = σ(l+2) = τ(l+2)`)!
  have h3lock : ∀ l : Fin m,
      let l1 : Fin m := ⟨(l.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      let l2 : Fin m := ⟨(l.val + 2) % m, Nat.mod_lt _ (by omega)⟩
      0 < starWeight k μ l → 0 < starWeight k μ l1 → 0 < starWeight k μ l2 →
      σ l = τ l ∧ τ l = σ l1 ∧ σ l1 = τ l1 ∧ τ l1 = σ l2 ∧ σ l2 = τ l2 := by
    intro l l1 l2 hp0 hp1 hp2
    have h0 := hστ l hp0
    have h1 := hstep_t l hp0 hp1
    have h2 := hστ l1 hp1
    have hl1_next : (⟨(l1.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = l2 := by
      apply Fin.ext; dsimp [l1, l2]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    have h3 : τ l1 ≤ σ l2 := by have := hstep_t l1 hp1 (by rwa [hl1_next]); rwa [hl1_next] at this
    have h4 := hστ l2 hp2
    have h5 := hstep_s l hp0 hp2
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  -- Step 5: Chain across ALL active bins using `cycle_maximizer_connected_support_ge3`!
  have hcommon_u0 : ∃ u0 : ℝ, u0 ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ l : Fin m, 0 < starWeight k μ l → σ l = u0 ∧ τ l = u0 := by
    have hconn := cycle_maximizer_connected_support_ge3 m hm5 α hα (starWeight k μ) hw_simp.1 hw_simp.2 hw_max
    have hval_lt1 : ∀ l : Fin m, 0 < starWeight k μ l → σ l = τ l → σ l < 1 := by
      intro l hpos heq
      by_contra hge1
      have h1 : σ l = 1 := le_antisymm (hσ_mem l).2 (not_lt.mp hge1)
      have hnull1 : μ (subIco l 1) = 0 := by
        have hunion : subIco l 1 = ⋃ n : ℕ, subIco l (1 - 1 / ((n : ℝ) + 1)) := by
          ext x; simp only [subIco, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
          constructor
          · rintro ⟨hx, hlt⟩
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
            exact ⟨n, hx, by linarith⟩
          · rintro ⟨n, hx, hlt⟩
            exact ⟨hx, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
        rw [hunion]
        exact measure_iUnion_null fun n => hsubIco_zero l _ (by rw [h1]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      have hfull : starBin k l ⊆ subIco l 1 := fun x hx => ⟨hx, hu_lt1 l x hx⟩
      have h0 : μ (starBin k l) = 0 := measure_mono_null hfull hnull1
      unfold starWeight at hpos; rw [h0, ENNReal.toReal_zero] at hpos; linarith
    rcases hconn with hall_pos | ⟨sh, a, b, hlen3, hb_lt, hsupp_iff⟩
    · -- Full support `m ≥ 5`: chain from `0` to every `l`!
      let l0 : Fin m := ⟨0, by omega⟩
      have hind : ∀ n : ℕ, (hn : n < m) → σ ⟨n, hn⟩ = σ l0 ∧ τ ⟨n, hn⟩ = σ l0 := by
        intro n
        induction n with
        | zero =>
          intro hn
          have hL := h3lock l0 (hall_pos _) (hall_pos _) (hall_pos _)
          exact ⟨rfl, hL.1.symm⟩
        | succ n ih =>
          intro hn
          have hprev := ih (by omega)
          have hL := h3lock ⟨n, by omega⟩ (hall_pos _) (hall_pos _) (hall_pos _)
          have hnext : (⟨(n + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨n + 1, hn⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hn)
          rw [hnext] at hL
          exact ⟨by linarith [hprev.2, hL.2.1], by linarith [hprev.2, hL.2.1, hL.2.2.1]⟩
      refine ⟨σ l0, ⟨(hσ_mem l0).1, hval_lt1 l0 (hall_pos l0) (hind 0 (by omega)).2.symm⟩, fun l _ => ?_⟩
      exact hind l.val l.isLt
    · -- Connected shifted interval `[a, b]` of length `≥ 3` (`a + 2 ≤ b < m - 1`)!
      let idxOf : ℕ → Fin m := fun n => ⟨(n + sh) % m, Nat.mod_lt _ (by omega)⟩
      have hidx_pos : ∀ n : ℕ, a ≤ n → n ≤ b → 0 < starWeight k μ (idxOf n) := by
        intro n hna hnb
        have hlt : n < m := by omega
        have := (hsupp_iff ⟨n, hlt⟩).mpr ⟨hna, hnb⟩
        exact this
      have hind : ∀ d : ℕ, a + d ≤ b → σ (idxOf (a + d)) = σ (idxOf a) ∧ τ (idxOf (a + d)) = σ (idxOf a) := by
        intro d
        induction d with
        | zero =>
          intro _
          have hL := h3lock (idxOf a) (hidx_pos a (le_refl a) (by omega))
            (by
              have heq : (⟨((idxOf a).val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = idxOf (a + 1) := by
                apply Fin.ext; dsimp [idxOf]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
              rw [heq]; exact hidx_pos (a + 1) (by omega) (by omega))
            (by
              have heq : (⟨((idxOf a).val + 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = idxOf (a + 2) := by
                apply Fin.ext; dsimp [idxOf]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
              rw [heq]; exact hidx_pos (a + 2) (by omega) (by omega))
          exact ⟨by simp, by simp [hL.1.symm]⟩
        | succ d ih =>
          intro hle
          rcases eq_or_lt_of_le (show a + d + 1 ≤ b by omega) with hlast | hmid
          · -- Rightmost step `a + d + 1 = b`: use 3-cycle rooted at `b - 2 = a + d - 1` (`d ≥ 1`)!
            have hd1 : 1 ≤ d := by omega
            have hprev := ih (by omega)
            have heq1 : (⟨((idxOf (a + (d - 1))).val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = idxOf (a + d) := by
              apply Fin.ext; dsimp [idxOf]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
            have heq2 : (⟨((idxOf (a + (d - 1))).val + 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = idxOf (a + (d + 1)) := by
              apply Fin.ext; dsimp [idxOf]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
            have hL := h3lock (idxOf (a + (d - 1)))
              (hidx_pos (a + (d - 1)) (by omega) (by omega))
              (by rw [heq1]; exact hidx_pos (a + d) (by omega) (by omega))
              (by rw [heq2]; exact hidx_pos (a + (d + 1)) (by omega) (by omega))
            rw [heq1, heq2] at hL
            exact ⟨by linarith [hprev.2, hL.2.2.2.1], by linarith [hprev.2, hL.2.2.2.1, hL.2.2.2.2]⟩
          · -- Interior step `a + d + 1 < b`: use 3-cycle rooted at `a + d`!
            have hprev := ih (by omega)
            have heq1 : (⟨((idxOf (a + d)).val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = idxOf (a + (d + 1)) := by
              apply Fin.ext; dsimp [idxOf]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
            have heq2 : (⟨((idxOf (a + d)).val + 2) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = idxOf (a + d + 2) := by
              apply Fin.ext; dsimp [idxOf]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
            have hL := h3lock (idxOf (a + d))
              (hidx_pos (a + d) (by omega) (by omega))
              (by rw [heq1]; exact hidx_pos (a + (d + 1)) (by omega) (by omega))
              (by rw [heq2]; exact hidx_pos (a + d + 2) (by omega) (by omega))
            rw [heq1] at hL
            exact ⟨by linarith [hprev.2, hL.2.1], by linarith [hprev.2, hL.2.1, hL.2.2.1]⟩
      have h0_eq := hind 0 (by omega)
      simp only [add_zero] at h0_eq
      refine ⟨σ (idxOf a), ⟨(hσ_mem _).1, hval_lt1 (idxOf a) (hidx_pos a (le_refl _) (by omega)) h0_eq.2.symm⟩, ?_⟩
      intro l hl_pos
      let n : ℕ := (l.val + m - sh % m) % m
      have hn_lt : n < m := Nat.mod_lt _ (by omega)
      have hidx_eq : idxOf n = l := by
        apply Fin.ext; dsimp [idxOf, n]
        have hdm := Nat.div_add_mod sh m
        have hsh_lt : sh % m < m := Nat.mod_lt _ (by omega)
        have hl_lt := l.isLt
        have hmul : m * (sh / m + 1) = m * (sh / m) + m := by rw [Nat.mul_add, mul_one]
        rw [Nat.mod_add_mod,
            show l.val + m - sh % m + sh = l.val + m * (sh / m + 1) by omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl_lt]
      have hn_pos : 0 < cycleShift m sh (starWeight k μ) ⟨n, hn_lt⟩ := by
        unfold cycleShift; dsimp only
        have : (⟨(n + sh) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = l := hidx_eq
        rwa [this]
      have ⟨hna, hnb⟩ := (hsupp_iff ⟨n, hn_lt⟩).mp hn_pos
      dsimp only at hna hnb
      have hres := hind (n - a) (by omega)
      rw [show a + (n - a) = n by omega, hidx_eq] at hres
      exact hres
  -- Step 6: Countable-union Dirac collapse `μ = starAtomicMeasure k u0 (starWeight k μ)`!
  obtain ⟨u0, hu0_mem, hu0_all⟩ := hcommon_u0
  refine ⟨⟨u0, hu0_mem, ?_⟩, hw_max⟩
  ext A hA
  -- Decompose `μ A = ∑ l, μ (A ∩ starBin k l)` and evaluate each bin!
  have hdecomp : μ A = ∑ l : Fin m, μ (A ∩ starBin k l) := by
    rw [← measure_biUnion_finset (fun a _ b _ h => (hG.2.1 h).mono inter_subset_right inter_subset_right)
        (fun l _ => hA.inter (hG.1 l))]
    have hunion : (⋃ l ∈ (Finset.univ : Finset (Fin m)), A ∩ starBin k l) = A := by
      rw [← Set.inter_iUnion₂]
      have : (⋃ l ∈ (Finset.univ : Finset (Fin m)), starBin k l) = Set.univ := by simpa using hG.2.2.1
      rw [this, Set.inter_univ]
    rw [hunion]
  have hdirac_sum : starAtomicMeasure k u0 (starWeight k μ) A =
      ∑ l : Fin m, μ (starBin k l) * A.indicator 1 (starPt k u0 l) := by
    unfold starAtomicMeasure
    rw [Measure.sum_apply _ hA, tsum_fintype]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA,
        starWeight, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hdecomp, hdirac_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hpos : 0 < starWeight k μ l
  · obtain ⟨hσ_eq, hτ_eq⟩ := hu0_all l hpos
    -- Prove `μ (starBin k l \ {starPt k u0 l}) = 0`!
    have hnull_lo : μ (subIco l u0) = 0 := by
      have hunion : subIco l u0 = ⋃ n : ℕ, subIco l (u0 - 1 / ((n : ℝ) + 1)) := by
        ext x; simp only [subIco, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
        constructor
        · rintro ⟨hx, hlt⟩
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
          exact ⟨n, hx, by linarith⟩
        · rintro ⟨n, hx, hlt⟩
          exact ⟨hx, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
      rw [hunion]
      exact measure_iUnion_null fun n => hsubIco_zero l _ (by rw [hσ_eq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    have hnull_hi : μ (subIoi l u0) = 0 := by
      have hunion : subIoi l u0 = ⋃ n : ℕ, subIoi l (u0 + 1 / ((n : ℝ) + 1)) := by
        ext x; simp only [subIoi, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
        constructor
        · rintro ⟨hx, hlt⟩
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
          exact ⟨n, hx, by linarith⟩
        · rintro ⟨n, hx, hlt⟩
          exact ⟨hx, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
      rw [hunion]
      exact measure_iUnion_null fun n => hsubIoi_zero l _ (by rw [hτ_eq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    have hdiff_null : μ (starBin k l \ {starPt k u0 l}) = 0 := by
      have hsub : starBin k l \ {starPt k u0 l} ⊆ subIco l u0 ∪ subIoi l u0 := fun x ⟨hx, hne⟩ => by
        rcases lt_trichotomy (uCoord k l x) u0 with hlt | heq | hgt
        · exact Or.inl ⟨hx, hlt⟩
        · exfalso; apply hne
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
          have hlift : liftIco x = (((starIdx k l).val : ℝ) + u0) / (m : ℝ) := by
            unfold uCoord at heq; field_simp [hm_pos.ne']; linarith
          change x = starPt k u0 l
          rw [← coeC_liftIco x, hlift]; rfl
        · exact Or.inr ⟨hx, hgt⟩
      exact measure_mono_null hsub (measure_union_null hnull_lo hnull_hi)
    have hpt_in : starPt k u0 l ∈ starBin k l := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      change liftIco (starPt k u0 l) ∈ Set.Ico _ _
      have hlift : liftIco (starPt k u0 l) = (((starIdx k l).val : ℝ) + u0) / (m : ℝ) := by
        unfold starPt
        refine liftIco_coe_of_mem ⟨div_nonneg (by linarith [hu0_mem.1, (Nat.cast_nonneg (starIdx k l).val : (0 : ℝ) ≤ _)]) hm_pos.le, ?_⟩
        rw [div_lt_one hm_pos]
        have hlt : ((starIdx k l).val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (starIdx k l).isLt
        linarith [hu0_mem.2]
      rw [hlift]
      exact ⟨div_le_div_of_nonneg_right (by linarith [hu0_mem.1]) hm_pos.le,
             div_lt_div_of_pos_right (by push_cast; linarith [hu0_mem.2]) hm_pos⟩
    have hsing_eq : μ {starPt k u0 l} = μ (starBin k l) := by
      have h1 := measure_inter_add_sdiff (μ := μ) (starBin k l) (measurableSet_singleton (starPt k u0 l))
      rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hpt_in), hdiff_null, add_zero] at h1
      exact h1
    by_cases hmem : starPt k u0 l ∈ A
    · simp only [hmem, indicator_of_mem, Pi.one_apply, mul_one]
      refine le_antisymm (measure_mono inter_subset_right) ?_
      rw [← hsing_eq]
      exact measure_mono (Set.singleton_subset_iff.mpr ⟨hmem, hpt_in⟩)
    · simp only [hmem, not_false_eq_true, indicator_of_notMem, mul_zero]
      have hsub : A ∩ starBin k l ⊆ starBin k l \ {starPt k u0 l} :=
        fun x ⟨hxA, hxB⟩ => ⟨hxB, fun heq => hmem (by rwa [← heq])⟩
      exact measure_mono_null hsub hdiff_null
  · have hw0 : starWeight k μ l = 0 := le_antisymm (not_lt.mp hpos) (hw_simp.1 l)
    have hμ0 : μ (starBin k l) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hw0 |>.resolve_right (measure_ne_top _ _)
    rw [hμ0, zero_mul]
    exact measure_mono_null inter_subset_right hμ0

/-- **Corollary T02-D4' (Unique Rotation Offset `∃! u0 ∈ [0, 1)`)**:
    Upgrades `circle_odd_three_cycle_atomic_rigidity` from existence `∃ u0` to unique existence
    `∃! u0 ∈ Set.Ico 0 1` by evaluating both atomic measures at a positive-weight bin singleton. -/
theorem circle_odd_three_cycle_atomic_rigidity_unique (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (hα : 0 < α)
    (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    (hopt : ∀ ν : Measure UnitAddCircle, IsProbabilityMeasure ν →
      twoThresholdMetricEnergy (1 / ((2 * k + 1 : ℕ) : ℝ)) ((k : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) α ν ≤
      twoThresholdMetricEnergy (1 / ((2 * k + 1 : ℕ) : ℝ)) ((k : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) α μ) :
    let m : ℕ := 2 * k + 1
    (∃! u0 : ℝ, u0 ∈ Set.Ico (0 : ℝ) 1 ∧ μ = starAtomicMeasure k u0 (starWeight k μ)) ∧
    (∀ w' : Fin m → ℝ, (∀ l, 0 ≤ w' l) → ∑ l, w' l = 1 →
      F_cycle m α w' ≤ F_cycle m α (starWeight k μ)) := by
  intro m
  have hrig := circle_odd_three_cycle_atomic_rigidity k hk α hα μ hopt
  dsimp only at hrig
  refine ⟨?_, hrig.2⟩
  obtain ⟨u0, hu0, hμ0⟩ := hrig.1
  refine ⟨u0, ⟨hu0, hμ0⟩, ?_⟩
  rintro u1 ⟨hu1, hμ1⟩
  have hG := star_bin_geometry k hk
  dsimp only at hG
  have hw_simp := hG.2.2.2.1 μ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Pick an active bin `l` with `starWeight k μ l > 0`
  have ⟨l, hl_pos⟩ : ∃ l : Fin m, 0 < starWeight k μ l := by
    by_contra hall
    push Not at hall
    have h0 : ∑ l : Fin m, starWeight k μ l = 0 :=
      Finset.sum_eq_zero fun l _ => le_antisymm (hall l) (hw_simp.1 l)
    linarith [hw_simp.2]
  -- Helper: `starPt k u j` has exact `liftIco` and lies in `starBin k j` with `uCoord = u`
  have hpt_lift : ∀ (u : ℝ), u ∈ Set.Ico (0 : ℝ) 1 → ∀ j : Fin m,
      liftIco (starPt k u j) = (((starIdx k j).val : ℝ) + u) / (m : ℝ) := by
    intro u hu j
    unfold starPt
    refine liftIco_coe_of_mem ⟨div_nonneg (by linarith [hu.1, (Nat.cast_nonneg (starIdx k j).val : (0 : ℝ) ≤ _)]) hm_pos.le, ?_⟩
    rw [div_lt_one hm_pos]
    have hlt : ((starIdx k j).val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (starIdx k j).isLt
    linarith [hu.2]
  have hpt_in : ∀ (u : ℝ), u ∈ Set.Ico (0 : ℝ) 1 → ∀ j : Fin m, starPt k u j ∈ starBin k j := by
    intro u hu j
    change liftIco (starPt k u j) ∈ Set.Ico _ _
    rw [hpt_lift u hu j]
    exact ⟨div_le_div_of_nonneg_right (by linarith [hu.1]) hm_pos.le,
           div_lt_div_of_pos_right (by push_cast; linarith [hu.2]) hm_pos⟩
  -- Evaluate `starAtomicMeasure k u1 w = starAtomicMeasure k u0 w` on `{starPt k u1 l}`
  have happly : ∀ (u : ℝ) (S : Set UnitAddCircle), MeasurableSet S →
      starAtomicMeasure k u (starWeight k μ) S =
      ∑ j : Fin m, ENNReal.ofReal (starWeight k μ j) * S.indicator (1 : UnitAddCircle → ℝ≥0∞) (starPt k u j) := fun u S hS => by
    unfold starAtomicMeasure
    rw [Measure.sum_apply _ hS, tsum_fintype]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
  have hmeas_eq : starAtomicMeasure k u1 (starWeight k μ) {starPt k u1 l} =
      starAtomicMeasure k u0 (starWeight k μ) {starPt k u1 l} := by
    rw [← hμ1, ← hμ0]
  have hpos_lhs : (0 : ℝ≥0∞) < starAtomicMeasure k u1 (starWeight k μ) {starPt k u1 l} := by
    rw [happly u1 _ (measurableSet_singleton _)]
    have hle : ENNReal.ofReal (starWeight k μ l) * ({starPt k u1 l} : Set UnitAddCircle).indicator (1 : UnitAddCircle → ℝ≥0∞) (starPt k u1 l) ≤
        ∑ j : Fin m, ENNReal.ofReal (starWeight k μ j) * ({starPt k u1 l} : Set UnitAddCircle).indicator (1 : UnitAddCircle → ℝ≥0∞) (starPt k u1 j) :=
      Finset.single_le_sum (f := fun j : Fin m =>
        ENNReal.ofReal (starWeight k μ j) * ({starPt k u1 l} : Set UnitAddCircle).indicator (1 : UnitAddCircle → ℝ≥0∞) (starPt k u1 j))
        (fun _ _ => zero_le) (Finset.mem_univ l)
    rw [Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one] at hle
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hl_pos) hle
  rw [hmeas_eq, happly u0 _ (measurableSet_singleton _)] at hpos_lhs
  -- Some `j` in the sum on the RHS must be nonzero, forcing `starPt k u0 j = starPt k u1 l`
  have ⟨j, hj_eq⟩ : ∃ j : Fin m, starPt k u0 j = starPt k u1 l := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ j : Fin m, ENNReal.ofReal (starWeight k μ j) *
        ({starPt k u1 l} : Set UnitAddCircle).indicator (1 : UnitAddCircle → ℝ≥0∞) (starPt k u0 j) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hnot : starPt k u0 j ∉ ({starPt k u1 l} : Set UnitAddCircle) := hnone j
        rw [Set.indicator_of_notMem hnot, mul_zero]
    rw [h0] at hpos_lhs
    exact lt_irrefl _ hpos_lhs
  have hj_eq_l : j = l := by
    by_contra hne
    exact Set.disjoint_left.mp (hG.2.1 hne) (hpt_in u0 hu0 j) (hj_eq ▸ hpt_in u1 hu1 l)
  subst hj_eq_l
  have hlift_eq := congrArg liftIco hj_eq
  rw [hpt_lift u0 hu0 j, hpt_lift u1 hu1 j] at hlift_eq
  have := (div_left_inj₀ hm_pos.ne').mp hlift_eq
  linarith

/-! =========================================================================
    PART 4: CONTINUOUS `O(2)` SYMMETRY-BREAKING CHEBYSHEV PATH-CASCADE MASTER
    ========================================================================= -/

/-- **Theorem T02-D5 (Complete Continuous `O(2)` Symmetry-Breaking Chebyshev Path-Cascade Master Theorem)**:
    For EVERY odd `m = 2k + 1 ≥ 5` (`k ≥ 2`) with `s = 1 / m`, `t = k / m`, and EVERY Borel
    probability measure `μ` on `UnitAddCircle = ℝ / ℤ`:
    (1) **Uniform Regular `m`-gon Phase (`0 < α < α_ssb m`)**:
        `I(μ) ≤ 1 + (2α - 1) / m`, attained iff `∃ u0 ∈ [0, 1), μ = starAtomicMeasure k u0 (1/m)`;
    (2) **Triple-Point 2D Regular `m`-gon Coexistence (`α = α_ssb m`, Skipping `P_{m-1}`)**:
        `I(μ) ≤ 1 + (2 α_ssb m - 1) / m`, attained iff `∃ u0 ∈ [0, 1), ∃ c1 c2, w_j = 1/m + c1 cos(2πj/m) + c2 sin(2πj/m) ≥ 0 ∧ μ = starAtomicMeasure k u0 w`;
    (3) **Strict Chebyshev Path Cascade (`4 ≤ r ≤ m - 2`, `α_path (r+1) < α < α_path r`)**:
        `I(μ) ≤ V_path_trig r θ`, attained iff `∃ u0 ∈ [0, 1), ∃ shift, ∃ w, cycleShift m shift w = embedPath 0 _ (w_path_trig r θ) ∧ μ = starAtomicMeasure k u0 w`;
    (4) **Critical Chiral-Sliding 1D Coexistence Necklace (`4 ≤ r ≤ m - 2`, `α = α_path r`)**:
        `I(μ) ≤ V_path_trig r θr`, attained iff `∃ u0 ∈ [0, 1), ∃ shift, ∃ t, |t| ≤ tan(π/(r+1))/(r+1) ∧ ∃ w, cycleShift m shift w = embedPath 0 _ (w_path_trig r θr + t sin) ∧ μ = starAtomicMeasure k u0 w`;
    (5) **Immortal `P_3` Terminal Phase (`α > φ_gold`)**:
        `I(μ) ≤ 2(α + 1)^2 / (4α + 3)`, attained iff `∃ u0 ∈ [0, 1), ∃ shift, ∃ w, cycleShift m shift w = embedPath 0 _ (w_path3_rat α) ∧ μ = starAtomicMeasure k u0 w`! -/
theorem circle_odd_O2_chebyshev_cascade_master (k : ℕ) (hk : 2 ≤ k) :
    let m : ℕ := 2 * k + 1
    let s : ℝ := 1 / (m : ℝ)
    let t : ℝ := (k : ℝ) / (m : ℝ)
    -- (1) Uniform Regular `m`-gon Phase `0 < α < α_ssb m`
    (∀ α : ℝ, 0 < α → α < α_ssb m → ∀ (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ],
      twoThresholdMetricEnergy s t α μ ≤ 1 + (2 * α - 1) / (m : ℝ) ∧
      (twoThresholdMetricEnergy s t α μ = 1 + (2 * α - 1) / (m : ℝ) ↔
        ∃ u0 : ℝ, u0 ∈ Set.Ico (0 : ℝ) 1 ∧ μ = starAtomicMeasure k u0 (fun _ => 1 / (m : ℝ)))) ∧
    -- (2) Triple-Point 2D Regular `m`-gon Coexistence `α = α_ssb m`
    (∀ (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ],
      twoThresholdMetricEnergy s t (α_ssb m) μ ≤ 1 + (2 * α_ssb m - 1) / (m : ℝ) ∧
      (twoThresholdMetricEnergy s t (α_ssb m) μ = 1 + (2 * α_ssb m - 1) / (m : ℝ) ↔
        ∃ u0 : ℝ, u0 ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ c1 c2 : ℝ,
          let w : Fin m → ℝ := fun j => 1 / (m : ℝ) +
            c1 * Real.cos (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) +
            c2 * Real.sin (2 * Real.pi * (j.val : ℝ) / (m : ℝ))
          (∀ j : Fin m, 0 ≤ w j) ∧ μ = starAtomicMeasure k u0 w)) ∧
    -- (3) Strict Chebyshev Path Cascade `4 ≤ r ≤ m - 2`, `α_path (r + 1) < α < α_path r`
    (∀ r : ℕ, (hr4 : 4 ≤ r) → (hrm2 : r ≤ m - 2) →
      ∀ α : ℝ, α_path (r + 1) < α → α < α_path r →
      let θ : ℝ := Real.arccos (1 / (2 * α))
      ∀ (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ],
        twoThresholdMetricEnergy s t α μ ≤ V_path_trig r θ ∧
        (twoThresholdMetricEnergy s t α μ = V_path_trig r θ ↔
          ∃ u0 : ℝ, u0 ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ shift : ℕ, ∃ w : Fin m → ℝ,
            cycleShift m shift w = embedPath (s := m) 0 (by omega) (w_path_trig r θ) ∧
            μ = starAtomicMeasure k u0 w)) ∧
    -- (4) Critical Chiral-Sliding 1D Coexistence Necklace `4 ≤ r ≤ m - 2`, `α = α_path r`
    (∀ r : ℕ, (hr4 : 4 ≤ r) → (hrm2 : r ≤ m - 2) →
      let θr : ℝ := 2 * Real.pi / ((r + 1 : ℕ) : ℝ)
      let tmax : ℝ := Real.tan (Real.pi / ((r + 1 : ℕ) : ℝ)) / ((r + 1 : ℕ) : ℝ)
      ∀ (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ],
        twoThresholdMetricEnergy s t (α_path r) μ ≤ V_path_trig r θr ∧
        (twoThresholdMetricEnergy s t (α_path r) μ = V_path_trig r θr ↔
          ∃ u0 : ℝ, u0 ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ shift : ℕ, ∃ c : ℝ, |c| ≤ tmax ∧
            ∃ w : Fin m → ℝ,
              cycleShift m shift w = embedPath (s := m) 0 (by omega)
                (fun j : Fin r => w_path_trig r θr j +
                  c * Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ))) ∧
              μ = starAtomicMeasure k u0 w)) ∧
    -- (5) Immortal `P_3` Terminal Phase `α > φ_gold`
    (∀ α : ℝ, φ_gold < α → ∀ (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ],
      twoThresholdMetricEnergy s t α μ ≤ 2 * (α + 1) ^ 2 / (4 * α + 3) ∧
      (twoThresholdMetricEnergy s t α μ = 2 * (α + 1) ^ 2 / (4 * α + 3) ↔
        ∃ u0 : ℝ, u0 ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ shift : ℕ, ∃ w : Fin m → ℝ,
          cycleShift m shift w = embedPath (s := m) 0 (by omega) (w_path3_rat α) ∧
          μ = starAtomicMeasure k u0 w)) := by
  intro m s t
  have hm5 : 5 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hG := star_bin_geometry k hk
  dsimp only at hG
  have hCas := cycle_complete_chebyshev_cascade m hm5
  -- Helper: given an upper bound `V` for `F_cycle m α` on `Δ_m`, lifting to `P(UnitAddCircle)` + rigidity!
  have hlift : ∀ (α : ℝ) (hα : 0 < α) (V : ℝ),
      (∀ w : Fin m → ℝ, (∀ l, 0 ≤ w l) → ∑ l, w l = 1 → F_cycle m α w ≤ V) →
      ∀ (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ],
        twoThresholdMetricEnergy s t α μ ≤ V ∧
        (twoThresholdMetricEnergy s t α μ = V →
          ∃ u0 : ℝ, u0 ∈ Set.Ico (0 : ℝ) 1 ∧
            μ = starAtomicMeasure k u0 (starWeight k μ) ∧
            F_cycle m α (starWeight k μ) = V) := by
    intro α hα V hV μ hprob
    have hw := hG.2.2.2.1 μ
    have hfold := (circle_odd_borel_folding k hk α hα.le μ).1
    have hle : twoThresholdMetricEnergy s t α μ ≤ V := le_trans hfold (hV _ hw.1 hw.2)
    refine ⟨hle, fun heq => ?_⟩
    have hopt : ∀ ν : Measure UnitAddCircle, IsProbabilityMeasure ν →
        twoThresholdMetricEnergy s t α ν ≤ twoThresholdMetricEnergy s t α μ := fun ν hν => by
      have hwν := hG.2.2.2.1 ν
      have hfoldν := (circle_odd_borel_folding k hk α hα.le ν).1
      rw [heq]; exact le_trans hfoldν (hV _ hwν.1 hwν.2)
    obtain ⟨⟨u0, hu0, hμ_eq⟩, _⟩ := circle_odd_three_cycle_atomic_rigidity k hk α hα μ hopt
    have hFw : F_cycle m α (starWeight k μ) = V := le_antisymm (hV _ hw.1 hw.2) (by linarith)
    exact ⟨u0, hu0, hμ_eq, hFw⟩
  -- Helper: `cycleShift m shift w` preserves nonnegativity and sum = 1!
  have hshift_simplex : ∀ (shift : ℕ) (w : Fin m → ℝ) (u : Fin m → ℝ),
      cycleShift m shift w = u → (∀ l, 0 ≤ u l) → ∑ l, u l = 1 →
      (∀ l, 0 ≤ w l) ∧ ∑ l, w l = 1 := by
    intro shift w u heq hu_nn hu_sum
    have hsh := cycleShift_props m (by omega) shift 0 w
    have hsum_w : ∑ l, w l = 1 := by rw [← hsh.1, heq, hu_sum]
    have hnn_w : ∀ l : Fin m, 0 ≤ w l := by
      intro l
      let j : Fin m := ⟨(l.val + m - shift % m) % m, Nat.mod_lt _ (by omega)⟩
      have hj_eq : (⟨(j.val + shift) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = l := by
        apply Fin.ext; dsimp [j]
        have hdm := Nat.div_add_mod shift m
        have hsh_lt : shift % m < m := Nat.mod_lt _ (by omega)
        have hl_lt := l.isLt
        have hmul : m * (shift / m + 1) = m * (shift / m) + m := by rw [Nat.mul_add, mul_one]
        rw [Nat.mod_add_mod,
            show l.val + m - shift % m + shift = l.val + m * (shift / m + 1) by omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl_lt]
      have : w l = u j := by rw [← heq]; unfold cycleShift; rw [hj_eq]
      rw [this]; exact hu_nn j
    exact ⟨hnn_w, hsum_w⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Uniform Phase `0 < α < α_ssb m`
    intro α hα0 hαlt μ hprob
    have hL := hlift α hα0 (1 + (2 * α - 1) / (m : ℝ)) (fun w hnn hsum => (hCas.1 α hα0 hαlt w hnn hsum).1) μ
    refine ⟨hL.1, ⟨fun heq => ?_, ?_⟩⟩
    · obtain ⟨u0, hu0, hμ_eq, hFw⟩ := hL.2 heq
      have hw := hG.2.2.2.1 μ
      have hw_eq := (hCas.1 α hα0 hαlt _ hw.1 hw.2).2.mp hFw
      rw [hw_eq] at hμ_eq
      exact ⟨u0, hu0, hμ_eq⟩
    · rintro ⟨u0, hu0, rfl⟩
      have hatt := starAtomicMeasure_attains k hk hu0 α (fun _ => 1 / (m : ℝ)) (fun _ => by positivity) (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_one_div_cancel hm_pos.ne')
      rw [hatt.2.2, F_cycle_uniform m (by omega)]
  · -- (2) Triple-Point 2D Regular `m`-gon Coexistence `α = α_ssb m`
    intro μ hprob
    have hα_pos : 0 < α_ssb m := by
      rw [α_ssb_eq_α_path_pred m (by omega)]; linarith [α_path_pos (m - 1) (by omega)]
    have hL := hlift (α_ssb m) hα_pos (1 + (2 * α_ssb m - 1) / (m : ℝ))
      (fun w hnn hsum => hCas.2.1.1 w hnn hsum) μ
    have hPoly := (cycle_ssb_coexistence_polygon m hm5).1
    refine ⟨hL.1, ⟨fun heq => ?_, ?_⟩⟩
    · obtain ⟨u0, hu0, hμ_eq, hFw⟩ := hL.2 heq
      have hw := hG.2.2.2.1 μ
      obtain ⟨c1, c2, hwc⟩ := (hPoly _ hw.2).mp hFw
      have hweq : starWeight k μ = fun j : Fin m => 1 / (m : ℝ) +
          c1 * Real.cos (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) +
          c2 * Real.sin (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) := by ext j; exact hwc j
      rw [hweq] at hμ_eq hw
      exact ⟨u0, hu0, c1, c2, hw.1, hμ_eq⟩
    · rintro ⟨u0, hu0, c1, c2, hw_nn, rfl⟩
      let w : Fin m → ℝ := fun j => 1 / (m : ℝ) +
        c1 * Real.cos (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) +
        c2 * Real.sin (2 * Real.pi * (j.val : ℝ) / (m : ℝ))
      have hw_sum : ∑ j : Fin m, w j = 1 := by
        dsimp [w]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hndvd : ¬ ((m : ℤ) ∣ (1 : ℤ)) := by
          rintro ⟨q, hq⟩; rcases eq_or_ne q 0 with rfl | hq0
          · simp at hq
          · have : (5 : ℤ) ≤ |(m : ℤ) * q| := by
              rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ m)]; nlinarith [Int.one_le_abs hq0]
            rw [← hq] at this; norm_num at this
        have hc0 : ∑ j : Fin m, Real.cos (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) = 0 := by
          have := sum_cos_two_pi_div m (by omega) 1
          simp only [hndvd, ↓reduceIte, Int.cast_one, mul_one] at this; exact this
        have hs0 : ∑ j : Fin m, Real.sin (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) = 0 := by
          have := sum_sin_two_pi_div m (by omega) 1
          simp only [Int.cast_one, mul_one] at this; exact this
        rw [hc0, hs0]; field_simp [hm_pos.ne']; ring
      have hatt := starAtomicMeasure_attains k hk hu0 (α_ssb m) w hw_nn hw_sum
      rw [hatt.2.2, (hPoly w hw_sum).mpr ⟨c1, c2, fun _ => rfl⟩]
  · -- (3) Strict Chebyshev Path Cascade `4 ≤ r ≤ m - 2`, `α_path (r + 1) < α < α_path r`
    intro r hr4 hrm2 α hα_lo hα_hi θ μ hprob
    have hα_pos : 0 < α := by linarith [α_path_pos (r + 1) (by omega)]
    have hL := hlift α hα_pos (V_path_trig r θ)
      (fun w hnn hsum => (hCas.2.2.1 r hr4 hrm2 α hα_lo hα_hi w hnn hsum).1) μ
    refine ⟨hL.1, ⟨fun heq => ?_, ?_⟩⟩
    · obtain ⟨u0, hu0, hμ_eq, hFw⟩ := hL.2 heq
      have hw := hG.2.2.2.1 μ
      obtain ⟨sh, hsh⟩ := (hCas.2.2.1 r hr4 hrm2 α hα_lo hα_hi _ hw.1 hw.2).2.mp hFw
      exact ⟨u0, hu0, sh, starWeight k μ, hsh, hμ_eq⟩
    · rintro ⟨u0, hu0, sh, w, hsh, rfl⟩
      -- Show `w ∈ Δ_m` via `embedPath` of `w_path_trig r θ`!
      have hα_half : 1 / 2 < α := lt_trans (α_path_pos (r + 1) (by omega)) hα_lo
      have hcos_lt : 1 / (2 * α) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have hcos_pos : 0 < 1 / (2 * α) := by positivity
      have hθ_lo : Real.pi / ((r + 1 : ℕ) : ℝ) < θ := by
        have h1 : Real.pi / ((r + 1 : ℕ) : ℝ) < 2 * Real.pi / ((r + 2 : ℕ) : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          have : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
          push_cast; nlinarith [Real.pi_pos]
        have h2 : 2 * Real.pi / ((r + 2 : ℕ) : ℝ) < θ := by
          dsimp [θ]
          have harg_le : 2 * Real.pi / ((r + 2 : ℕ) : ℝ) ≤ Real.pi := by
            rw [div_le_iff₀ (by positivity)]
            have : (6 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ r + 2)
            nlinarith [Real.pi_pos]
          rw [← Real.arccos_cos (by positivity) harg_le]
          refine Real.strictAntiOn_arccos ⟨by linarith, by linarith⟩
            ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ ?_
          unfold α_path at hα_lo
          have hc_pos : 0 < Real.cos (2 * Real.pi / ((r + 2 : ℕ) : ℝ)) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [show (0 : ℝ) < 2 * Real.pi / ((r + 2 : ℕ) : ℝ) by positivity],
              by rw [div_lt_div_iff₀ (by positivity) two_pos]
                 have : (6 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ r + 2)
                 nlinarith [Real.pi_pos]⟩
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ (by positivity)).mp hα_lo; linarith
        linarith
      have hθ_hi : θ < 2 * Real.pi / ((r + 1 : ℕ) : ℝ) := by
        dsimp [θ]
        have harg_le : 2 * Real.pi / ((r + 1 : ℕ) : ℝ) ≤ Real.pi := by
          rw [div_le_iff₀ (by positivity)]
          have : (5 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ r + 1)
          nlinarith [Real.pi_pos]
        rw [← Real.arccos_cos (by positivity) harg_le]
        refine Real.strictAntiOn_arccos ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
          ⟨by linarith, by linarith⟩ ?_
        unfold α_path at hα_hi
        have hc_pos : 0 < Real.cos (2 * Real.pi / ((r + 1 : ℕ) : ℝ)) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [show (0 : ℝ) < 2 * Real.pi / ((r + 1 : ℕ) : ℝ) by positivity],
            by rw [div_lt_div_iff₀ (by positivity) two_pos]
               have : (5 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ r + 1)
               nlinarith [Real.pi_pos]⟩
        rw [lt_div_iff₀ (by positivity)]
        have := (lt_div_iff₀ (by positivity)).mp hα_hi; linarith
      have hθ_pi2 : θ < Real.pi / 2 := by
        dsimp [θ]
        rw [← Real.arccos_zero]
        exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ hcos_pos
      have hM := (path_max_le_and_char r (by omega) θ hθ_lo hθ_hi.le hθ_pi2).2.1
      have hEmb_nn : ∀ l : Fin m, 0 ≤ embedPath (s := m) 0 (by omega) (w_path_trig r θ) l := fun l => by
        unfold embedPath; split_ifs with h
        · exact (hM.1 _).le
        · exact le_refl 0
      have hEmb_sum : ∑ l : Fin m, embedPath (s := m) 0 (by omega) (w_path_trig r θ) l = 1 := by
        rw [(embedPath0_sum_and_F (r := r) (s := m) (by omega) α (w_path_trig r θ)).1, hM.2.1]
      have ⟨hw_nn, hw_sum⟩ := hshift_simplex sh w _ hsh hEmb_nn hEmb_sum
      have hatt := starAtomicMeasure_attains k hk hu0 α w hw_nn hw_sum
      rw [hatt.2.2]
      exact (hCas.2.2.1 r hr4 hrm2 α hα_lo hα_hi w hw_nn hw_sum).2.mpr ⟨sh, hsh⟩
  · -- (4) Critical Chiral-Sliding 1D Coexistence Necklace `4 ≤ r ≤ m - 2`, `α = α_path r`
    intro r hr4 hrm2 θr tmax μ hprob
    have hα_pos : 0 < α_path r := by linarith [α_path_pos r hr4]
    have hL := hlift (α_path r) hα_pos (V_path_trig r θr)
      (fun w hnn hsum => (hCas.2.2.2.1 r hr4 hrm2 w hnn hsum).1) μ
    have hSeg := path_crit_coexistence_segment_bounds r hr4
    dsimp only at hSeg
    refine ⟨hL.1, ⟨fun heq => ?_, ?_⟩⟩
    · obtain ⟨u0, hu0, hμ_eq, hFw⟩ := hL.2 heq
      have hw := hG.2.2.2.1 μ
      obtain ⟨sh, c, hsh⟩ := (hCas.2.2.2.1 r hr4 hrm2 _ hw.1 hw.2).2.mp hFw
      have hc_bd : |c| ≤ tmax := by
        refine (hSeg.2.1 c).mp fun j => ?_
        have hj_nn : 0 ≤ cycleShift m sh (starWeight k μ) ⟨j.val, by omega⟩ :=
          (cycleShift_props m (by omega) sh (α_path r) _).2.2.1 hw.1 _
        rw [hsh] at hj_nn
        unfold embedPath at hj_nn; dsimp only at hj_nn
        have hcond : 0 ≤ j.val ∧ j.val < 0 + r := ⟨Nat.zero_le _, by have := j.isLt; omega⟩
        simp only [hcond, and_self, ↓reduceDIte] at hj_nn
        exact hj_nn
      exact ⟨u0, hu0, sh, c, hc_bd, starWeight k μ, hsh, hμ_eq⟩
    · rintro ⟨u0, hu0, sh, c, hc_bd, w, hsh, rfl⟩
      let u : Fin r → ℝ := fun j => w_path_trig r θr j +
        c * Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ))
      have hu_nn : ∀ j : Fin r, 0 ≤ u j := (hSeg.2.1 c).mpr hc_bd
      have hu_sum : ∑ j : Fin r, u j = 1 := by
        dsimp [u]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hsin0 : ∑ j : Fin r, Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) = 0 := by
          have hfull := sum_sin_two_pi_div (r + 1) (by omega) 1
          simp only [Int.cast_one, mul_one] at hfull
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (r + 1)))] at hfull
          simp only [Nat.cast_zero, mul_zero, zero_div, Real.sin_zero, zero_add] at hfull
          have hbij : ∑ j : Fin r, Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) =
              ∑ x ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (r + 1)),
                Real.sin (2 * Real.pi * (x.val : ℝ) / ((r + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_bij (fun j _ => ⟨j.val + 1, by omega⟩)
              (fun j _ => Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩)
              (fun a _ b _ heq => Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
              (fun x hx => ⟨⟨x.val - 1, by have := x.isLt; have hne : x.val ≠ 0 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h); omega⟩,
                Finset.mem_univ _, Fin.ext (by have hne : x.val ≠ 0 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h); dsimp; omega)⟩)
              (fun _ _ => rfl)
          rw [hbij, hfull]
        have hw_r_sum : ∑ j : Fin r, w_path_trig r θr j = 1 := by
          have hθ_lo : Real.pi / ((r + 1 : ℕ) : ℝ) < θr := by
            dsimp [θr]; exact div_lt_div_of_pos_right (by linarith [Real.pi_pos]) (by positivity)
          have hθ_pi2 : θr < Real.pi / 2 := by
            dsimp [θr]; rw [div_lt_div_iff₀ (by positivity) two_pos]
            have : (5 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ r + 1)
            nlinarith [Real.pi_pos]
          exact (path_max_le_and_char r (by omega) θr hθ_lo (le_refl _) hθ_pi2).2.1.2.1
        rw [hsin0, hw_r_sum]; ring
      have hEmb_nn : ∀ l : Fin m, 0 ≤ embedPath (s := m) 0 (by omega) u l := fun l => by
        unfold embedPath; split_ifs with h
        · exact hu_nn _
        · exact le_refl 0
      have hEmb_sum : ∑ l : Fin m, embedPath (s := m) 0 (by omega) u l = 1 := by
        rw [(embedPath0_sum_and_F (r := r) (s := m) (by omega) (α_path r) u).1, hu_sum]
      have ⟨hw_nn, hw_sum⟩ := hshift_simplex sh w _ hsh hEmb_nn hEmb_sum
      have hatt := starAtomicMeasure_attains k hk hu0 (α_path r) w hw_nn hw_sum
      rw [hatt.2.2]
      exact (hCas.2.2.2.1 r hr4 hrm2 w hw_nn hw_sum).2.mpr ⟨sh, c, hsh⟩
  · -- (5) Immortal `P_3` Terminal Phase `α > φ_gold`
    intro α hα_phi μ hprob
    have hα_pos : 0 < α := by
      have : 1 / 2 < φ_gold := by rw [← α_path_four_eq_φ]; exact α_path_pos 4 (le_refl 4)
      linarith
    have hL := hlift α hα_pos (2 * (α + 1) ^ 2 / (4 * α + 3))
      (fun w hnn hsum => (hCas.2.2.2.2 α hα_phi w hnn hsum).1) μ
    refine ⟨hL.1, ⟨fun heq => ?_, ?_⟩⟩
    · obtain ⟨u0, hu0, hμ_eq, hFw⟩ := hL.2 heq
      have hw := hG.2.2.2.1 μ
      obtain ⟨sh, hsh⟩ := (hCas.2.2.2.2 α hα_phi _ hw.1 hw.2).2.mp hFw
      exact ⟨u0, hu0, sh, starWeight k μ, hsh, hμ_eq⟩
    · rintro ⟨u0, hu0, sh, w, hsh, rfl⟩
      have hEmb_nn : ∀ l : Fin m, 0 ≤ embedPath (s := m) 0 (by omega) (w_path3_rat α) l := fun l => by
        unfold embedPath; split_ifs with h
        · have h3 : ∀ i : Fin 3, 0 ≤ w_path3_rat α i := fun i => by
            unfold w_path3_rat; fin_cases i <;> (dsimp; positivity)
          exact h3 _
        · exact le_refl 0
      have hEmb_sum : ∑ l : Fin m, embedPath (s := m) 0 (by omega) (w_path3_rat α) l = 1 := by
        rw [(embedPath0_sum_and_F (r := 3) (s := m) (by omega) α (w_path3_rat α)).1]
        exact (V_path_rational_P3_P4 α (by linarith)).1
      have ⟨hw_nn, hw_sum⟩ := hshift_simplex sh w _ hsh hEmb_nn hEmb_sum
      have hatt := starAtomicMeasure_attains k hk hu0 α w hw_nn hw_sum
      rw [hatt.2.2]
      exact (hCas.2.2.2.2 α hα_phi w hw_nn hw_sum).2.mpr ⟨sh, hsh⟩

end TheoremataNoctis.T02
