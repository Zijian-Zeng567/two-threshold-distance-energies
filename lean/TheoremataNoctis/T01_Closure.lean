import TheoremataNoctis.T01_CompleteExt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Theoremata Noctis — T01 Closure Module (Corners 1, 2 & 3)
## Corner 1: General Odd `N = 2r + 1` (`k = r + 1 ≥ 1`) Binned Weight Vector Uniqueness
## Corner 2: Even `N = 2r` Non-Symmetric Core 6-Variable Zero-Residual SOS (`Q_even6`)
##           & Non-Skewed Full-Graph KKT Tail Elimination (`1 - 3α² + α⁴ ≤ 0`)
##           (skewed full-graph tail `p_{r+2} > 0, q_{r+1} = 0` honestly left open)
## Corner 3: Universal Anti-Triangular Chebyshev Spectrum `α_L = 2 cos(Lπ/(2L+1))`,
##           Exact Global Waterline `Q_N(p, q; α) ≤ 1`, Continuous Middle-Gap Breakdown,
##           and One-Sided Sharpness Counterexamples Below `2 cos(3π/7)` and `1/φ`

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, standard axioms only.
-/

namespace TheoremataNoctis.T01

open MeasureTheory
open scoped BigOperators ENNReal Classical

/-! =========================================================================
    PART A (CORNER 1): GENERAL ODD `N = 2r + 1` BINNED UNIQUENESS (`∀ r, α ≥ 1`)
    ========================================================================= -/

/-- Exact Cauchy–Schwarz equality on any `Finset`:
    `(∑ i ∈ s, f i)^2 = s.card * ∑ i ∈ s, (f i)^2` iff `f` is constant on `s`. -/
theorem sq_sum_eq_card_mul_sum_sq_iff {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 = (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 ↔
      ∀ i ∈ s, ∀ j ∈ s, f i = f j := by
  have hid : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * (∑ i ∈ s, (f i) ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
    have hexp : ∀ i j : ι, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * (f i * f j) + (f j) ^ 2 := fun i j => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
             ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  constructor
  · intro heq i hi j hj
    have hsum0 : ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 = 0 := by linarith
    have houter : (∑ b ∈ s, (f i - f b) ^ 2) = 0 := by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        Finset.sum_nonneg (fun b _ => sq_nonneg (f a - f b)))).mp hsum0 i hi
      exact h1
    have hinner : (f i - f j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (f i - f b))).mp houter j hj
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hinner)
  · intro hconst
    have hsum0 : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by
        rw [hconst i hi j hj, sub_self, zero_pow (by norm_num : 2 ≠ 0)]
    linarith

/-- Helper: when tail vertices `p_{k+1}..p_{2k-1}` and `q_{k+1}..q_{2k-1}` vanish on `G_{2r+1}(α)`,
    `Q_tri (2r+1) α p q` equals `Q_red6 (r+1) α A0 B0 av bv 0 0` minus the two Cauchy–Schwarz slacks! -/
private lemma Q_tri_odd_zero_tail_eq (r : ℕ) (α : ℝ) (p q : Fin (2 * r + 2) → ℝ)
    (hp_tail : ∀ i : Fin (2 * r + 2), r + 1 < i.val → p i = 0)
    (hq_tail : ∀ j : Fin (2 * r + 2), r + 1 < j.val → q j = 0) :
    let A0 : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1), p i
    let B0 : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 2) => j.val < r + 1), q j
    let av : ℝ := p ⟨r + 1, by omega⟩
    let bv : ℝ := q ⟨r + 1, by omega⟩
    Q_red6 (r + 1) α A0 B0 av bv 0 0 - Q_tri (2 * r + 1) α p q =
      ((∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1), (p i) ^ 2) -
        A0 ^ 2 / ((r + 1 : ℕ) : ℝ)) +
      ((∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 2) => j.val < r + 1), (q j) ^ 2) -
        B0 ^ 2 / ((r + 1 : ℕ) : ℝ)) := by
  intro A0 B0 av bv
  let idxK : Fin (2 * r + 2) := ⟨r + 1, by omega⟩
  have hsplit3 : ∀ g : Fin (2 * r + 2) → ℝ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1), g i) +
      g idxK +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => r + 1 < i.val), g i) =
      ∑ i : Fin (2 * r + 2), g i := by
    intro g
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * r + 2) => i.val < r + 1) g
    have h2 : Finset.univ.filter (fun i : Fin (2 * r + 2) => ¬ i.val < r + 1) =
        insert idxK (Finset.univ.filter (fun i : Fin (2 * r + 2) => r + 1 < i.val)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idxK]
      omega
    have hnot : idxK ∉ Finset.univ.filter (fun i : Fin (2 * r + 2) => r + 1 < i.val) := by
      simp [idxK]
    rw [h2, Finset.sum_insert hnot] at h1
    linarith
  have hLp : ∑ i : Fin (2 * r + 2), p i = A0 + av := by
    have h := hsplit3 p
    have ht : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => r + 1 < i.val), p i = 0 :=
      Finset.sum_eq_zero fun i hi => hp_tail i (Finset.mem_filter.mp hi).2
    linarith
  have hRq : ∑ j : Fin (2 * r + 2), q j = B0 + bv := by
    have h := hsplit3 q
    have ht : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 2) => r + 1 < j.val), q j = 0 :=
      Finset.sum_eq_zero fun j hj => hq_tail j (Finset.mem_filter.mp hj).2
    linarith
  have hp2 : ∑ i : Fin (2 * r + 2), (p i) ^ 2 =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1), (p i) ^ 2) + av ^ 2 := by
    have h := hsplit3 (fun i => (p i) ^ 2)
    have ht : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => r + 1 < i.val), (p i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hp_tail i (Finset.mem_filter.mp hi).2]; ring
    linarith
  have hq2 : ∑ j : Fin (2 * r + 2), (q j) ^ 2 =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 2) => j.val < r + 1), (q j) ^ 2) + bv ^ 2 := by
    have h := hsplit3 (fun j => (q j) ^ 2)
    have ht : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 2) => r + 1 < j.val), (q j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hq_tail j (Finset.mem_filter.mp hj).2]; ring
    linarith
  have hcross : ∑ i : Fin (2 * r + 2), ∑ j : Fin (2 * r + 2),
      (if i.val + j.val ≤ 2 * r + 1 then p i * q j else 0) = A0 * B0 + A0 * bv + B0 * av := by
    have htot : (∑ i : Fin (2 * r + 2), ∑ j : Fin (2 * r + 2),
        if i.val + j.val ≤ 2 * r + 1 then p i * q j else 0) +
        (∑ i : Fin (2 * r + 2), ∑ j : Fin (2 * r + 2),
        if 2 * r + 1 < i.val + j.val then p i * q j else 0) =
        (∑ i : Fin (2 * r + 2), p i) * (∑ j : Fin (2 * r + 2), q j) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i.val + j.val ≤ 2 * r + 1
      · simp [h, show ¬ (2 * r + 1 < i.val + j.val) by omega]
      · simp [h, show 2 * r + 1 < i.val + j.val by omega]
    have hmiss : (∑ i : Fin (2 * r + 2), ∑ j : Fin (2 * r + 2),
        if 2 * r + 1 < i.val + j.val then p i * q j else 0) = av * bv := by
      rw [Finset.sum_eq_single idxK]
      · rw [Finset.sum_eq_single idxK]
        · simp [idxK, show 2 * r + 1 < (r + 1) + (r + 1) by omega]; rfl
        · intro j _ hne
          by_cases hj : r + 1 < j.val
          · rw [hq_tail j hj, mul_zero, ite_self]
          · have : ¬ (2 * r + 1 < idxK.val + j.val) := by
              have : j.val ≠ r + 1 := fun h => hne (Fin.ext h)
              dsimp [idxK]; omega
            simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hne
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hi : r + 1 < i.val
        · rw [hp_tail i hi, zero_mul, ite_self]
        · by_cases hj : r + 1 < j.val
          · rw [hq_tail j hj, mul_zero, ite_self]
          · have : ¬ (2 * r + 1 < i.val + j.val) := by
              have : i.val ≠ r + 1 := fun h => hne (Fin.ext h)
              omega
            simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hLp, hRq, hmiss] at htot
    linarith
  unfold Q_tri Q_red6
  rw [hLp, hRq, hp2, hq2, hcross]
  ring

private lemma eq_zero_of_sum7_eq_zero {t1 t2 t3 t4 t5 t6 t7 : ℝ}
    (h : 0 = t1 + t2 + t3 + t4 + t5 + t6 + t7)
    (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (h3 : 0 ≤ t3) (h4 : 0 ≤ t4)
    (h5 : 0 ≤ t5) (h6 : 0 ≤ t6) (h7 : 0 ≤ t7) :
    t1 = 0 ∧ t2 = 0 ∧ t3 = 0 ∧ t4 = 0 ∧ t5 = 0 ∧ t6 = 0 ∧ t7 = 0 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Theorem T01-H1 (General Odd `N = 2r + 1` Symmetric Phase Uniqueness, ALL `r ≥ 0`, `1 ≤ α < α_crit (r+1)`)**:
    Every nonnegative probability vector `(p, q)` on the FULL graph `G_{2r+1}(α)` achieving `V_sym (r+1) α`
    is UNIQUELY the reflection-symmetric `(2r + 4)`-atom core state (all `2r` tail vertices vanish!). -/
theorem Q_tri_odd_sym_unique (r : ℕ) (α : ℝ) (hα1 : 1 ≤ α) (hαlt : α < α_crit (r + 1))
    (p q : Fin (2 * r + 2) → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hsum : ∑ i : Fin (2 * r + 2), p i + ∑ j : Fin (2 * r + 2), q j = 1)
    (heq : Q_tri (2 * r + 1) α p q = V_sym (r + 1) α) :
    let k := r + 1
    let D : ℝ := 2 * ((k : ℝ) * α + (k : ℝ) + 1)
    (∀ i : Fin (2 * r + 2),
      p i = if i.val < r + 1 then (α + 1) / D else if i.val = r + 1 then 1 / D else 0) ∧
    (∀ j : Fin (2 * r + 2),
      q j = if j.val < r + 1 then (α + 1) / D else if j.val = r + 1 then 1 / D else 0) := by
  intro k D
  have hk : 1 ≤ k := Nat.succ_pos r
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hα0 : 0 ≤ α := by linarith
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨hL, hR, hA0, hB0, hav, hbv, hTL, hTR, hred⟩ := Q_tri_odd_le_Q_red6 r α hα1 p q hp hq
  set A0 : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1), p i
  set B0 : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 2) => j.val < r + 1), q j
  set av : ℝ := p ⟨r + 1, by omega⟩
  set bv : ℝ := q ⟨r + 1, by omega⟩
  set TL : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => r + 1 < i.val), p i
  set TR : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 2) => r + 1 < j.val), q j
  have hS1 : A0 + B0 + av + bv + TL + TR = 1 := by linarith [hL, hR, hsum]
  have h6le := Q_red6_sym_le k hk α hα1 hαlt.le A0 B0 av bv TL TR hav hbv hTL hTR
  rw [hS1, one_pow, mul_one] at h6le
  have hQ6_eq : Q_red6 k α A0 B0 av bv TL TR = V_sym k α := by linarith
  -- Extract all 7 nonnegative summands = 0 from `Q_red6_sym_identity`!
  have hid := Q_red6_sym_identity k hk α hα0 A0 B0 av bv TL TR
  dsimp only at hid
  have hS_grp : A0 + B0 + (av + bv) + (TL + TR) = 1 := by linarith
  rw [hS_grp, one_pow, mul_one, hQ6_eq, sub_self, mul_zero] at hid
  have hDs : 0 < (k : ℝ) * α + (k : ℝ) + 1 := by positivity
  have hka1 : 0 ≤ (k : ℝ) * α - 1 := by nlinarith
  have hquad_pos : 0 < 1 + (k : ℝ) * α - (k : ℝ) * α ^ 2 := by
    have hlt_iff := (quad_sign_iff_α_crit k hk α hα0).2
    have hnot : ¬ (0 ≤ (k : ℝ) * α ^ 2 - (k : ℝ) * α - 1) := fun h => not_le_of_gt hαlt (hlt_iff.mp h)
    linarith
  have ht1 : 0 ≤ ((k : ℝ) * α + 1) * (A0 + B0 + (TL + TR) - (k : ℝ) * (α + 1) * (av + bv)) ^ 2 := by positivity
  have ht2 : 0 ≤ ((k : ℝ) * α + (k : ℝ) + 1) *
      (((k : ℝ) * α + 1) * (A0 - B0) + (k : ℝ) * α * (av - bv) + ((k : ℝ) * α - 1) * (TL - TR)) ^ 2 := by positivity
  have ht3 : 0 ≤ (k : ℝ) * (1 + (k : ℝ) * α - (k : ℝ) * α ^ 2) * ((k : ℝ) * α + (k : ℝ) + 1) * (av - bv) ^ 2 := by positivity
  have ht4 : 0 ≤ 4 * (k : ℝ) * α * ((k : ℝ) * α + (k : ℝ) + 1) * (TL - TR) ^ 2 := by positivity
  have ht5 : 0 ≤ 4 * (k : ℝ) * α * ((k : ℝ) * α + 1) * ((k : ℝ) * α + (k : ℝ) + 1) * (TL * TR) := by positivity
  have ht6 : 0 ≤ 4 * (k : ℝ) * α * ((k : ℝ) * α - 1) * ((k : ℝ) * α + (k : ℝ) + 1) * (av * TR + bv * TL) := by positivity
  have ht7 : 0 ≤ 4 * (k : ℝ) * α * ((k : ℝ) * α + (k : ℝ) + 1) * ((av + bv) * (TL + TR)) := by positivity
  obtain ⟨hz1, hz2, hz3, hz4, hz5, _, _⟩ := eq_zero_of_sum7_eq_zero hid ht1 ht2 ht3 ht4 ht5 ht6 ht7
  have hdw0 : TL - TR = 0 := by
    have hc : 0 < 4 * (k : ℝ) * α * ((k : ℝ) * α + (k : ℝ) + 1) := by positivity
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz4).resolve_left hc.ne')
  have hTLTR0 : TL * TR = 0 := by
    have hc : 0 < 4 * (k : ℝ) * α * ((k : ℝ) * α + 1) * ((k : ℝ) * α + (k : ℝ) + 1) := by positivity
    exact (mul_eq_zero.mp hz5).resolve_left hc.ne'
  have hTR0 : TR = 0 := sq_eq_zero_iff.mp (by rw [sq]; rw [sub_eq_zero.mp hdw0] at hTLTR0; exact hTLTR0)
  have hTL0 : TL = 0 := by linarith [hdw0, hTR0]
  have hdv0 : av - bv = 0 := by
    have hc : 0 < (k : ℝ) * (1 + (k : ℝ) * α - (k : ℝ) * α ^ 2) * ((k : ℝ) * α + (k : ℝ) + 1) := by positivity
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz3).resolve_left hc.ne')
  have hdu0 : A0 - B0 = 0 := by
    have hsq := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left hDs.ne')
    rw [hdv0, hdw0, mul_zero, mul_zero, add_zero, add_zero] at hsq
    exact (mul_eq_zero.mp hsq).resolve_left (by positivity : (0 : ℝ) < (k : ℝ) * α + 1).ne'
  have huv : A0 + B0 = (k : ℝ) * (α + 1) * (av + bv) := by
    have hsq := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left (by positivity : (0 : ℝ) < (k : ℝ) * α + 1).ne')
    linarith [hsq, hTL0, hTR0]
  have hav_eq : av = 1 / D := by
    have h1 : D * av = 1 := by
      dsimp [D]
      linear_combination hS1 - hTL0 - hTR0 - huv + ((k : ℝ) * (α + 1) + 1) * hdv0
    rw [eq_div_iff hD.ne']; linarith
  have hbv_eq : bv = 1 / D := by linarith [hdv0, hav_eq]
  have hA0_eq : A0 = (k : ℝ) * ((α + 1) / D) := by
    rw [hav_eq, hbv_eq] at huv
    linear_combination (huv + hdu0) / 2
  have hB0_eq : B0 = (k : ℝ) * ((α + 1) / D) := by linarith [hdu0, hA0_eq]
  -- All `2r` tail vertices vanish!
  have hp_tail : ∀ i : Fin (2 * r + 2), r + 1 < i.val → p i = 0 := fun i hi =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hp x)).mp hTL0 i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have hq_tail : ∀ j : Fin (2 * r + 2), r + 1 < j.val → q j = 0 := fun j hj =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hq x)).mp hTR0 j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  -- Cauchy–Schwarz equality on `{i | i.val < r + 1}` forces `p` and `q` constant on `{0..r}`!
  set coreSet : Finset (Fin (2 * r + 2)) := Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1)
  have hzero := Q_tri_odd_zero_tail_eq r α p q hp_tail hq_tail
  dsimp only at hzero
  rw [hTL0, hTR0] at hQ6_eq
  have hzero' : (∑ i ∈ coreSet, (p i) ^ 2 - A0 ^ 2 / (k : ℝ)) +
      (∑ j ∈ coreSet, (q j) ^ 2 - B0 ^ 2 / (k : ℝ)) = 0 := by
    change Q_red6 k α A0 B0 av bv 0 0 - Q_tri (2 * r + 1) α p q =
      (∑ i ∈ coreSet, (p i) ^ 2 - A0 ^ 2 / (k : ℝ)) + (∑ j ∈ coreSet, (q j) ^ 2 - B0 ^ 2 / (k : ℝ)) at hzero
    linarith [hzero, hQ6_eq, heq]
  have hcard : coreSet.card = k := by
    have hbij : coreSet.card = (Finset.univ : Finset (Fin (r + 1))).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (congrArg (fun x : Fin (r + 1) => x.val) h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    simpa [k] using hbij
  have hCS_p : A0 ^ 2 / (k : ℝ) ≤ ∑ i ∈ coreSet, (p i) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := coreSet) (f := p)
    rw [hcard] at h
    exact (div_le_iff₀ hk_pos).mpr (by linarith)
  have hCS_q : B0 ^ 2 / (k : ℝ) ≤ ∑ j ∈ coreSet, (q j) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := coreSet) (f := q)
    rw [hcard] at h
    exact (div_le_iff₀ hk_pos).mpr (by linarith)
  have hCS_p_eq : (∑ i ∈ coreSet, p i) ^ 2 = (coreSet.card : ℝ) * ∑ i ∈ coreSet, (p i) ^ 2 := by
    have heq' : ∑ i ∈ coreSet, (p i) ^ 2 = A0 ^ 2 / (k : ℝ) := by linarith [hzero', hCS_p, hCS_q]
    rw [hcard, heq']; field_simp [hk_pos.ne']; rfl
  have hCS_q_eq : (∑ j ∈ coreSet, q j) ^ 2 = (coreSet.card : ℝ) * ∑ j ∈ coreSet, (q j) ^ 2 := by
    have heq' : ∑ j ∈ coreSet, (q j) ^ 2 = B0 ^ 2 / (k : ℝ) := by linarith [hzero', hCS_p, hCS_q]
    rw [hcard, heq']; field_simp [hk_pos.ne']; rfl
  have hp_const := (sq_sum_eq_card_mul_sum_sq_iff coreSet p).mp hCS_p_eq
  have hq_const := (sq_sum_eq_card_mul_sum_sq_iff coreSet q).mp hCS_q_eq
  constructor
  · intro i
    by_cases hlt : i.val < r + 1
    · simp only [hlt, ↓reduceIte]
      have himem : i ∈ coreSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hsum_c : ∑ x ∈ coreSet, p x = (k : ℝ) * p i := by
        rw [Finset.sum_congr rfl (fun x hx => hp_const x hx i himem), Finset.sum_const, nsmul_eq_mul, hcard]
      have : (k : ℝ) * p i = (k : ℝ) * ((α + 1) / D) := by linarith [hsum_c, hA0_eq]
      exact mul_left_cancel₀ hk_pos.ne' this
    · by_cases heqi : i.val = r + 1
      · simp only [heqi, show ¬ r + 1 < r + 1 by omega, ↓reduceIte]
        have : i = ⟨r + 1, by omega⟩ := Fin.ext heqi
        rw [this]; exact hav_eq
      · simp only [hlt, heqi, ↓reduceIte]
        exact hp_tail i (by omega)
  · intro j
    by_cases hlt : j.val < r + 1
    · simp only [hlt, ↓reduceIte]
      have hjmem : j ∈ coreSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hsum_c : ∑ x ∈ coreSet, q x = (k : ℝ) * q j := by
        rw [Finset.sum_congr rfl (fun x hx => hq_const x hx j hjmem), Finset.sum_const, nsmul_eq_mul, hcard]
      have : (k : ℝ) * q j = (k : ℝ) * ((α + 1) / D) := by linarith [hsum_c, hB0_eq]
      exact mul_left_cancel₀ hk_pos.ne' this
    · by_cases heqj : j.val = r + 1
      · simp only [heqj, show ¬ r + 1 < r + 1 by omega, ↓reduceIte]
        have : j = ⟨r + 1, by omega⟩ := Fin.ext heqj
        rw [this]; exact hbv_eq
      · simp only [hlt, heqj, ↓reduceIte]
        exact hq_tail j (by omega)

/-- **Theorem T01-H2 (General Odd `N = 2r + 1` Symmetry-Broken Phase Uniqueness, ALL `r ≥ 0`, `α > α_crit (r+1)`)**:
    Every nonnegative probability vector `(p, q)` on the FULL graph `G_{2r+1}(α)` achieving `V_asym (r+1) α`
    is UNIQUELY (up to mirror swap `p ↔ q`) the `(2r + 3)`-atom symmetry-broken core state! -/
theorem Q_tri_odd_asym_unique (r : ℕ) (α : ℝ) (hαgt : α_crit (r + 1) < α)
    (p q : Fin (2 * r + 2) → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hsum : ∑ i : Fin (2 * r + 2), p i + ∑ j : Fin (2 * r + 2), q j = 1)
    (heq : Q_tri (2 * r + 1) α p q = V_asym (r + 1) α) :
    let k := r + 1
    let Da : ℝ := 2 * (k : ℝ) * ((k : ℝ) + 1) * α + 2 * (k : ℝ) + 1
    let u : ℝ := ((k : ℝ) * α + 1) / Da
    let w : ℝ := (((k : ℝ) + 1) * α + 1) / Da
    ((∀ i : Fin (2 * r + 2), p i = if i.val ≤ r + 1 then u else 0) ∧
     (∀ j : Fin (2 * r + 2), q j = if j.val < r + 1 then w else 0)) ∨
    ((∀ i : Fin (2 * r + 2), p i = if i.val < r + 1 then w else 0) ∧
     (∀ j : Fin (2 * r + 2), q j = if j.val ≤ r + 1 then u else 0)) := by
  intro k Da u w
  have hk : 1 ≤ k := Nat.succ_pos r
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hα1 : 1 < α := lt_trans (α_crit_gt_one k hk) hαgt
  have hα0 : 0 ≤ α := by linarith
  have hDa : 0 < Da := by dsimp [Da]; positivity
  obtain ⟨hL, hR, hA0, hB0, hav, hbv, hTL, hTR, hred⟩ := Q_tri_odd_le_Q_red6 r α hα1.le p q hp hq
  set A0 : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1), p i
  set B0 : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 2) => j.val < r + 1), q j
  set av : ℝ := p ⟨r + 1, by omega⟩
  set bv : ℝ := q ⟨r + 1, by omega⟩
  set TL : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => r + 1 < i.val), p i
  set TR : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 2) => r + 1 < j.val), q j
  have hS1 : A0 + B0 + av + bv + TL + TR = 1 := by linarith [hL, hR, hsum]
  have h6le := Q_red6_asym_le k hk α hαgt.le A0 B0 av bv TL TR hav hbv hTL hTR
  rw [hS1, one_pow, mul_one] at h6le
  have hQ6_eq : Q_red6 k α A0 B0 av bv TL TR = V_asym k α := by linarith
  have hid := Q_red6_asym_identity k hk α hα0 A0 B0 av bv TL TR
  dsimp only at hid
  have hS_grp : A0 + B0 + (av + bv) + (TL + TR) = 1 := by linarith
  rw [hS_grp, one_pow, mul_one, hQ6_eq, sub_self, mul_zero] at hid
  have hka1 : 0 ≤ (k : ℝ) * α - 1 := by nlinarith
  have hquad_pos : 0 < (k : ℝ) * α ^ 2 - (k : ℝ) * α - 1 := by
    have hle_iff := (quad_sign_iff_α_crit k hk α hα0).1
    have hnot : ¬ ((k : ℝ) * α ^ 2 - (k : ℝ) * α - 1 ≤ 0) := fun h => not_le_of_gt hαgt (hle_iff.mp h)
    linarith
  have ht1 : 0 ≤ (((k : ℝ) * α + 1) * (A0 + B0 + (TL + TR)) - (k : ℝ) * (2 * (k : ℝ) * α + α + 2) * (av + bv)) ^ 2 := by positivity
  have ht2 : 0 ≤ Da * (((k : ℝ) * α + 1) * (A0 - B0) + (k : ℝ) * α * (av - bv) + ((k : ℝ) * α - 1) * (TL - TR)) ^ 2 := by positivity
  have ht3 : 0 ≤ 4 * (k : ℝ) * ((k : ℝ) * α ^ 2 - (k : ℝ) * α - 1) * Da * (av * bv) := by positivity
  have ht4 : 0 ≤ 4 * (k : ℝ) * α * Da * (TL - TR) ^ 2 := by positivity
  have ht5 : 0 ≤ 4 * (k : ℝ) * α * ((k : ℝ) * α + 1) * Da * (TL * TR) := by positivity
  have ht6 : 0 ≤ 4 * (k : ℝ) * α * ((k : ℝ) * α - 1) * Da * (av * TR + bv * TL) := by positivity
  have ht7 : 0 ≤ 4 * (k : ℝ) * α * Da * ((av + bv) * (TL + TR)) := by positivity
  obtain ⟨hz1, hz2, hz3, hz4, hz5, _, _⟩ := eq_zero_of_sum7_eq_zero hid ht1 ht2 ht3 ht4 ht5 ht6 ht7
  have hdw0 : TL - TR = 0 := by
    have hc : 0 < 4 * (k : ℝ) * α * Da := by positivity
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz4).resolve_left hc.ne')
  have hTLTR0 : TL * TR = 0 := by
    have hc : 0 < 4 * (k : ℝ) * α * ((k : ℝ) * α + 1) * Da := by positivity
    exact (mul_eq_zero.mp hz5).resolve_left hc.ne'
  have hTR0 : TR = 0 := sq_eq_zero_iff.mp (by rw [sq]; rw [sub_eq_zero.mp hdw0] at hTLTR0; exact hTLTR0)
  have hTL0 : TL = 0 := by linarith [hdw0, hTR0]
  have hab0 : av * bv = 0 := by
    have hc : 0 < 4 * (k : ℝ) * ((k : ℝ) * α ^ 2 - (k : ℝ) * α - 1) * Da := by positivity
    exact (mul_eq_zero.mp hz3).resolve_left hc.ne'
  have hlin1 : ((k : ℝ) * α + 1) * (A0 + B0) = (k : ℝ) * (2 * (k : ℝ) * α + α + 2) * (av + bv) := by
    have hsq := sq_eq_zero_iff.mp hz1
    rw [hTL0, hTR0, add_zero, add_zero] at hsq
    linarith [hsq]
  have hlin2 : ((k : ℝ) * α + 1) * (A0 - B0) + (k : ℝ) * α * (av - bv) = 0 := by
    have hsq := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left hDa.ne')
    rw [hdw0, mul_zero, add_zero] at hsq
    exact hsq
  -- Tail vertices vanish + Cauchy–Schwarz equality on `{0..r}`!
  have hp_tail : ∀ i : Fin (2 * r + 2), r + 1 < i.val → p i = 0 := fun i hi =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hp x)).mp hTL0 i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have hq_tail : ∀ j : Fin (2 * r + 2), r + 1 < j.val → q j = 0 := fun j hj =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hq x)).mp hTR0 j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  set coreSet : Finset (Fin (2 * r + 2)) := Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1)
  have hzero := Q_tri_odd_zero_tail_eq r α p q hp_tail hq_tail
  dsimp only at hzero
  rw [hTL0, hTR0] at hQ6_eq
  have hzero' : (∑ i ∈ coreSet, (p i) ^ 2 - A0 ^ 2 / (k : ℝ)) +
      (∑ j ∈ coreSet, (q j) ^ 2 - B0 ^ 2 / (k : ℝ)) = 0 := by
    change Q_red6 k α A0 B0 av bv 0 0 - Q_tri (2 * r + 1) α p q =
      (∑ i ∈ coreSet, (p i) ^ 2 - A0 ^ 2 / (k : ℝ)) + (∑ j ∈ coreSet, (q j) ^ 2 - B0 ^ 2 / (k : ℝ)) at hzero
    linarith [hzero, hQ6_eq, heq]
  have hcard : coreSet.card = k := by
    have hbij : coreSet.card = (Finset.univ : Finset (Fin (r + 1))).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (congrArg (fun x : Fin (r + 1) => x.val) h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    simpa [k] using hbij
  have hCS_p : A0 ^ 2 / (k : ℝ) ≤ ∑ i ∈ coreSet, (p i) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := coreSet) (f := p)
    rw [hcard] at h; exact (div_le_iff₀ hk_pos).mpr (by linarith)
  have hCS_q : B0 ^ 2 / (k : ℝ) ≤ ∑ j ∈ coreSet, (q j) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := coreSet) (f := q)
    rw [hcard] at h; exact (div_le_iff₀ hk_pos).mpr (by linarith)
  have hp_const : ∀ i ∈ coreSet, ∀ j ∈ coreSet, p i = p j := by
    apply (sq_sum_eq_card_mul_sum_sq_iff coreSet p).mp
    have heq' : ∑ i ∈ coreSet, (p i) ^ 2 = A0 ^ 2 / (k : ℝ) := by linarith [hzero', hCS_p, hCS_q]
    rw [hcard, heq']; field_simp [hk_pos.ne']; rfl
  have hq_const : ∀ i ∈ coreSet, ∀ j ∈ coreSet, q i = q j := by
    apply (sq_sum_eq_card_mul_sum_sq_iff coreSet q).mp
    have heq' : ∑ j ∈ coreSet, (q j) ^ 2 = B0 ^ 2 / (k : ℝ) := by linarith [hzero', hCS_p, hCS_q]
    rw [hcard, heq']; field_simp [hk_pos.ne']; rfl
  have hka_pos : 0 < (k : ℝ) * α + 1 := by positivity
  -- Split `av * bv = 0` into the two mirror cases `bv = 0` vs `av = 0`!
  rcases mul_eq_zero.mp hab0 with hav0 | hbv0
  · -- Case `av = 0`: `(q, p)` is the `(k+1, k)` state (`p = w` on `< k`, `q = u` on `≤ k`)!
    right
    have hbv_eq : bv = u := by
      have h1 : Da * bv = (k : ℝ) * α + 1 := by
        dsimp [Da]
        linear_combination ((k : ℝ) * α + 1) * (hS1 - hTL0 - hTR0) - hlin1
          - (2 * (k : ℝ) * ((k : ℝ) + 1) * α + 2 * (k : ℝ) + 1) * hav0
      dsimp [u]; rw [eq_div_iff hDa.ne']; linarith
    have hA0_eq : A0 = (k : ℝ) * w := by
      have h1 : 2 * ((k : ℝ) * α + 1) * A0 = 2 * ((k : ℝ) * α + 1) * ((k : ℝ) * w) := by
        rw [hav0, hbv_eq] at hlin1 hlin2
        dsimp [u, w] at hlin1 hlin2 ⊢
        linear_combination hlin1 + hlin2
      exact mul_left_cancel₀ (by positivity : (0 : ℝ) < 2 * ((k : ℝ) * α + 1)).ne' h1
    have hB0_eq : B0 = (k : ℝ) * u := by
      have h1 : 2 * ((k : ℝ) * α + 1) * B0 = 2 * ((k : ℝ) * α + 1) * ((k : ℝ) * u) := by
        rw [hav0, hbv_eq] at hlin1 hlin2
        linear_combination hlin1 - hlin2
      exact mul_left_cancel₀ (by positivity : (0 : ℝ) < 2 * ((k : ℝ) * α + 1)).ne' h1
    constructor
    · intro i
      by_cases hlt : i.val < r + 1
      · simp only [hlt, ↓reduceIte]
        have himem : i ∈ coreSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hsum_c : ∑ x ∈ coreSet, p x = (k : ℝ) * p i := by
          rw [Finset.sum_congr rfl (fun x hx => hp_const x hx i himem), Finset.sum_const, nsmul_eq_mul, hcard]
        exact mul_left_cancel₀ hk_pos.ne' (by linarith [hsum_c, hA0_eq])
      · simp only [hlt, ↓reduceIte]
        by_cases heqi : i.val = r + 1
        · rw [show i = ⟨r + 1, by omega⟩ from Fin.ext heqi]; exact hav0
        · exact hp_tail i (by omega)
    · intro j
      by_cases hle : j.val ≤ r + 1
      · simp only [hle, ↓reduceIte]
        by_cases hlt : j.val < r + 1
        · have hjmem : j ∈ coreSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
          have hsum_c : ∑ x ∈ coreSet, q x = (k : ℝ) * q j := by
            rw [Finset.sum_congr rfl (fun x hx => hq_const x hx j hjmem), Finset.sum_const, nsmul_eq_mul, hcard]
          exact mul_left_cancel₀ hk_pos.ne' (by linarith [hsum_c, hB0_eq])
        · rw [show j = ⟨r + 1, by omega⟩ from Fin.ext (show j.val = r + 1 by omega)]; exact hbv_eq
      · simp only [hle, ↓reduceIte]; exact hq_tail j (by omega)
  · -- Case `bv = 0`: `(p, q)` is the `(k+1, k)` state (`p = u` on `≤ k`, `q = w` on `< k`)!
    left
    have hav_eq : av = u := by
      have h1 : Da * av = (k : ℝ) * α + 1 := by
        dsimp [Da]
        linear_combination ((k : ℝ) * α + 1) * (hS1 - hTL0 - hTR0) - hlin1
          - (2 * (k : ℝ) * ((k : ℝ) + 1) * α + 2 * (k : ℝ) + 1) * hbv0
      dsimp [u]; rw [eq_div_iff hDa.ne']; linarith
    have hA0_eq : A0 = (k : ℝ) * u := by
      have h1 : 2 * ((k : ℝ) * α + 1) * A0 = 2 * ((k : ℝ) * α + 1) * ((k : ℝ) * u) := by
        rw [hbv0, hav_eq] at hlin1 hlin2
        linear_combination hlin1 + hlin2
      exact mul_left_cancel₀ (by positivity : (0 : ℝ) < 2 * ((k : ℝ) * α + 1)).ne' h1
    have hB0_eq : B0 = (k : ℝ) * w := by
      have h1 : 2 * ((k : ℝ) * α + 1) * B0 = 2 * ((k : ℝ) * α + 1) * ((k : ℝ) * w) := by
        rw [hbv0, hav_eq] at hlin1 hlin2
        dsimp [u, w] at hlin1 hlin2 ⊢
        linear_combination hlin1 - hlin2
      exact mul_left_cancel₀ (by positivity : (0 : ℝ) < 2 * ((k : ℝ) * α + 1)).ne' h1
    constructor
    · intro i
      by_cases hle : i.val ≤ r + 1
      · simp only [hle, ↓reduceIte]
        by_cases hlt : i.val < r + 1
        · have himem : i ∈ coreSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
          have hsum_c : ∑ x ∈ coreSet, p x = (k : ℝ) * p i := by
            rw [Finset.sum_congr rfl (fun x hx => hp_const x hx i himem), Finset.sum_const, nsmul_eq_mul, hcard]
          exact mul_left_cancel₀ hk_pos.ne' (by linarith [hsum_c, hA0_eq])
        · rw [show i = ⟨r + 1, by omega⟩ from Fin.ext (show i.val = r + 1 by omega)]; exact hav_eq
      · simp only [hle, ↓reduceIte]; exact hp_tail i (by omega)
    · intro j
      by_cases hlt : j.val < r + 1
      · simp only [hlt, ↓reduceIte]
        have hjmem : j ∈ coreSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hsum_c : ∑ x ∈ coreSet, q x = (k : ℝ) * q j := by
          rw [Finset.sum_congr rfl (fun x hx => hq_const x hx j hjmem), Finset.sum_const, nsmul_eq_mul, hcard]
        exact mul_left_cancel₀ hk_pos.ne' (by linarith [hsum_c, hB0_eq])
      · simp only [hlt, ↓reduceIte]
        by_cases heqj : j.val = r + 1
        · rw [show j = ⟨r + 1, by omega⟩ from Fin.ext heqj]; exact hbv0
        · exact hq_tail j (by omega)

/-! =========================================================================
    PART B (CORNER 2): EVEN `N = 2r` NON-SYMMETRIC 6-VARIABLE CORE `Q_even6`
    EXACT ZERO-RESIDUAL SOS + NON-SKEWED FULL-GRAPH KKT TAIL ELIMINATION
    ========================================================================= -/

/-- Exact 6-variable quadratic form `Q_even6(r, α; A, B, a0, b0, a1, b1)` obtained by collapsing
    the homogeneous core `{0..r-1}` on both sides of `G_{2r}(α)` for distributions supported on `{0..r+1}`. -/
noncomputable def Q_even6 (r : ℕ) (α A B a0 b0 a1 b1 : ℝ) : ℝ :=
  (A + B + a0 + b0 + a1 + b1) ^ 2
    - (A ^ 2 + B ^ 2) / (r : ℝ) - a0 ^ 2 - b0 ^ 2 - a1 ^ 2 - b1 ^ 2
    + 2 * α * (A * B + A * b0 + A * b1 + B * a0 + B * a1 + a0 * b0)

/-- **Exact 5-Square Pure SOS Identity for `V_even_sym_ext * S^2 - Q_even6`**
    (holds for ALL `r ≥ 1`, ALL `0 < α < 1`, with zero residual; the 5th square carries `-reentrantCubic (r+1) α`)! -/
theorem Q_even6_sym_identity (r : ℕ) (hr : 1 ≤ r) (α : ℝ) (h0 : 0 < α) (h1 : α < 1)
    (A B a0 b0 a1 b1 : ℝ) :
    let m := r + 1
    let u := A + B; let v0 := a0 + b0; let v1 := a1 + b1
    let du := A - B; let dv0 := a0 - b0; let dv1 := a1 - b1
    let D1 := ((m : ℝ) - 1) * α ^ 2 - ((m : ℝ) - 2) * α - ((m : ℝ) + 1)
    V_even_sym_ext m α * (u + v0 + v1) ^ 2 - Q_even6 r α A B a0 b0 a1 b1 =
      ((2 - α) * u - (r : ℝ) * (1 + α - α ^ 2) * (v0 + v1)) ^ 2 / (2 * (r : ℝ) * (-D1) * (2 - α)) +
      ((1 - α) * v0 - v1) ^ 2 / (2 * (2 - α)) +
      ((α * (r : ℝ) + 1) * du + α * (r : ℝ) * (dv0 + dv1)) ^ 2 / (2 * (r : ℝ) * (α * (r : ℝ) + 1)) +
      (((m : ℝ) * α + 1) * dv0 - α ^ 2 * (r : ℝ) * dv1) ^ 2 / (2 * (α * (r : ℝ) + 1) * ((m : ℝ) * α + 1)) +
      (-reentrantCubic m α / (2 * ((m : ℝ) * α + 1))) * dv1 ^ 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hm2 : 2 ≤ r + 1 := by omega
  have hD1 : (((r + 1 : ℕ) : ℝ) - 1) * α ^ 2 - (((r + 1 : ℕ) : ℝ) - 2) * α - (((r + 1 : ℕ) : ℝ) + 1) < 0 :=
    D1_neg (r + 1) hm2 α h0 h1
  have h2a : 0 < 2 - α := by linarith
  have har1 : 0 < α * (r : ℝ) + 1 := by positivity
  dsimp only
  unfold V_even_sym_ext Q_even6 reentrantCubic
  push_cast
  have hD1_lt : ((r : ℝ) + 1 - 1) * α ^ 2 - ((r : ℝ) + 1 - 2) * α - ((r : ℝ) + 1 + 1) < 0 := by
    have hcast : (((r + 1 : ℕ) : ℝ)) = (r : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hD1; exact hD1
  have hma1' : 0 < ((r : ℝ) + 1) * α + 1 := by positivity
  set d1v : ℝ := ((r : ℝ) + 1 - 1) * α ^ 2 - ((r : ℝ) + 1 - 2) * α - ((r : ℝ) + 1 + 1)
  have hd1v : d1v ≠ 0 := hD1_lt.ne
  have hnegd1v : -d1v ≠ 0 := neg_ne_zero.mpr hd1v
  have hmul_ne : (2 * (r : ℝ) * (-d1v) * (2 - α) * (α * (r : ℝ) + 1) * (((r : ℝ) + 1) * α + 1)) ≠ 0 := by
    have : 0 < -d1v := by linarith [hD1_lt]
    positivity
  apply mul_left_cancel₀ hmul_ne
  have hc1 : (2 * (r : ℝ) * (-d1v) * (2 - α) * (α * (r : ℝ) + 1) * (((r : ℝ) + 1) * α + 1)) *
      ((((r : ℝ) + 1 - 1) * α ^ 3 + ((r : ℝ) + 1 - 1) * α ^ 2 - 3 * ((r : ℝ) + 1) * α + 4 * α -
          2 * ((r : ℝ) + 1) - 1) / (2 * d1v) * (A + B + (a0 + b0) + (a1 + b1)) ^ 2 -
        ((A + B + a0 + b0 + a1 + b1) ^ 2 - (A ^ 2 + B ^ 2) / (r : ℝ) - a0 ^ 2 - b0 ^ 2 - a1 ^ 2 - b1 ^ 2 +
          2 * α * (A * B + A * b0 + A * b1 + B * a0 + B * a1 + a0 * b0))) =
      -((r : ℝ) * (2 - α) * (α * (r : ℝ) + 1) * (((r : ℝ) + 1) * α + 1)) *
        (((r : ℝ) + 1 - 1) * α ^ 3 + ((r : ℝ) + 1 - 1) * α ^ 2 - 3 * ((r : ℝ) + 1) * α + 4 * α -
          2 * ((r : ℝ) + 1) - 1) * (A + B + (a0 + b0) + (a1 + b1)) ^ 2 -
      (2 * (-d1v) * (2 - α) * (α * (r : ℝ) + 1) * (((r : ℝ) + 1) * α + 1)) *
        ((r : ℝ) * (A + B + a0 + b0 + a1 + b1) ^ 2 - (A ^ 2 + B ^ 2) -
          (r : ℝ) * (a0 ^ 2 + b0 ^ 2 + a1 ^ 2 + b1 ^ 2) +
          2 * α * (r : ℝ) * (A * B + A * b0 + A * b1 + B * a0 + B * a1 + a0 * b0)) := by
    field_simp [hr_pos.ne', hd1v]; ring
  have hc2 : (2 * (r : ℝ) * (-d1v) * (2 - α) * (α * (r : ℝ) + 1) * (((r : ℝ) + 1) * α + 1)) *
      (((2 - α) * (A + B) - (r : ℝ) * (1 + α - α ^ 2) * (a0 + b0 + (a1 + b1))) ^ 2 /
          (2 * (r : ℝ) * (-d1v) * (2 - α)) +
        ((1 - α) * (a0 + b0) - (a1 + b1)) ^ 2 / (2 * (2 - α)) +
        ((α * (r : ℝ) + 1) * (A - B) + α * (r : ℝ) * (a0 - b0 + (a1 - b1))) ^ 2 /
          (2 * (r : ℝ) * (α * (r : ℝ) + 1)) +
        ((((r : ℝ) + 1) * α + 1) * (a0 - b0) - α ^ 2 * (r : ℝ) * (a1 - b1)) ^ 2 /
          (2 * (α * (r : ℝ) + 1) * (((r : ℝ) + 1) * α + 1)) +
        (-(((r : ℝ) + 1 - 1) * α ^ 3 + ((r : ℝ) + 1 - 1) * α ^ 2 - ((r : ℝ) + 1) * α - 1) /
          (2 * (((r : ℝ) + 1) * α + 1))) * (a1 - b1) ^ 2) =
      ((α * (r : ℝ) + 1) * (((r : ℝ) + 1) * α + 1)) *
        ((2 - α) * (A + B) - (r : ℝ) * (1 + α - α ^ 2) * (a0 + b0 + (a1 + b1))) ^ 2 +
      ((r : ℝ) * (-d1v) * (α * (r : ℝ) + 1) * (((r : ℝ) + 1) * α + 1)) *
        ((1 - α) * (a0 + b0) - (a1 + b1)) ^ 2 +
      ((-d1v) * (2 - α) * (((r : ℝ) + 1) * α + 1)) *
        ((α * (r : ℝ) + 1) * (A - B) + α * (r : ℝ) * (a0 - b0 + (a1 - b1))) ^ 2 +
      ((r : ℝ) * (-d1v) * (2 - α)) *
        ((((r : ℝ) + 1) * α + 1) * (a0 - b0) - α ^ 2 * (r : ℝ) * (a1 - b1)) ^ 2 +
      ((r : ℝ) * (-d1v) * (2 - α) * (α * (r : ℝ) + 1)) *
        (-(((r : ℝ) + 1 - 1) * α ^ 3 + ((r : ℝ) + 1 - 1) * α ^ 2 - ((r : ℝ) + 1) * α - 1)) * (a1 - b1) ^ 2 := by
    field_simp [hr_pos.ne', hnegd1v, h2a.ne', har1.ne', hma1'.ne']; ring
  rw [hc1, hc2]
  dsimp only [d1v]
  ring

/-- **Exact 4-Square + `a1 * b1` Identity for `V_even_asym_ext * S^2 - Q_even6`**
    (holds for ALL `r ≥ 1`, ALL `0 < α < 1`, with zero residual; the copositive term carries `+reentrantCubic (r+1) α`)! -/
theorem Q_even6_asym_identity (r : ℕ) (hr : 1 ≤ r) (α : ℝ) (h0 : 0 < α) (h1 : α < 1)
    (A B a0 b0 a1 b1 : ℝ) :
    let m := r + 1
    let u := A + B; let v0 := a0 + b0; let v1 := a1 + b1
    let du := A - B; let dv0 := a0 - b0; let dv1 := a1 - b1
    let D2 := 2 * (m : ℝ) * ((m : ℝ) - 1) * α ^ 3 + (2 * (m : ℝ) - 1) * α ^ 2
              - 2 * ((m : ℝ) ^ 2 + (m : ℝ) - 1) * α - (2 * (m : ℝ) + 1)
    let K := ((r : ℝ) * α + 1) * (1 - α) * (α + 3) + 4 * α
    V_even_asym_ext m α * (u + v0 + v1) ^ 2 - Q_even6 r α A B a0 b0 a1 b1 =
      (K * u + (r : ℝ) * (α + 1) * (2 * (r : ℝ) * α ^ 2 + α ^ 2 - 2 * (r : ℝ) * α - α - 2) * (v0 + v1)) ^ 2 /
        (2 * (r : ℝ) * (-D2) * K) +
      ((1 - α) * ((m : ℝ) * α + 1) * v0 + ((r : ℝ) * α ^ 3 + (r : ℝ) * α ^ 2 - 2 * (r : ℝ) * α - 2 * α - 2) * v1) ^ 2 /
        (2 * K * ((m : ℝ) * α + 1)) +
      ((α * (r : ℝ) + 1) * du + α * (r : ℝ) * (dv0 + dv1)) ^ 2 / (2 * (r : ℝ) * (α * (r : ℝ) + 1)) +
      (((m : ℝ) * α + 1) * dv0 - α ^ 2 * (r : ℝ) * dv1) ^ 2 / (2 * (α * (r : ℝ) + 1) * ((m : ℝ) * α + 1)) +
      (2 * reentrantCubic m α / ((m : ℝ) * α + 1)) * (a1 * b1) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hm2 : 2 ≤ r + 1 := by omega
  have hD2 := D2_neg (r + 1) hm2 α h0 h1
  have hK : 0 < ((r : ℝ) * α + 1) * (1 - α) * (α + 3) + 4 * α := by
    have : 0 < 1 - α := by linarith
    positivity
  have har1 : 0 < α * (r : ℝ) + 1 := by positivity
  dsimp only
  unfold V_even_asym_ext Q_even6 reentrantCubic
  push_cast
  have hD2_lt : 2 * ((r : ℝ) + 1) * ((r : ℝ) + 1 - 1) * α ^ 3 + (2 * ((r : ℝ) + 1) - 1) * α ^ 2
      - 2 * (((r : ℝ) + 1) ^ 2 + ((r : ℝ) + 1) - 1) * α - (2 * ((r : ℝ) + 1) + 1) < 0 := by
    have hcast : (((r + 1 : ℕ) : ℝ)) = (r : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hD2; exact hD2
  have hma1' : 0 < ((r : ℝ) + 1) * α + 1 := by positivity
  set d2v : ℝ := 2 * ((r : ℝ) + 1) * ((r : ℝ) + 1 - 1) * α ^ 3 + (2 * ((r : ℝ) + 1) - 1) * α ^ 2
      - 2 * (((r : ℝ) + 1) ^ 2 + ((r : ℝ) + 1) - 1) * α - (2 * ((r : ℝ) + 1) + 1)
  set Kv : ℝ := ((r : ℝ) * α + 1) * (1 - α) * (α + 3) + 4 * α
  have hd2v : d2v ≠ 0 := hD2_lt.ne
  have hnegd2v : -d2v ≠ 0 := neg_ne_zero.mpr hd2v
  have hmul_ne : (2 * (r : ℝ) * (-d2v) * Kv * (α * (r : ℝ) + 1) * (((r : ℝ) + 1) * α + 1)) ≠ 0 := by
    have : 0 < -d2v := by linarith [hD2_lt]
    positivity
  apply mul_left_cancel₀ hmul_ne
  have hc1 : (2 * (r : ℝ) * (-d2v) * Kv * (α * (r : ℝ) + 1) * (((r : ℝ) + 1) * α + 1)) *
      ((((r : ℝ) + 1) * ((r : ℝ) + 1 - 1) * α ^ 4 + 2 * ((r : ℝ) + 1) * ((r : ℝ) + 1 - 1) * α ^ 3 -
          ((r : ℝ) + 1) * ((r : ℝ) + 1 - 1) * α ^ 2 - 2 * ((r : ℝ) + 1) * ((r : ℝ) + 1 + 1) * α +
          2 * α - 2 * ((r : ℝ) + 1)) / d2v * (A + B + (a0 + b0) + (a1 + b1)) ^ 2 -
        ((A + B + a0 + b0 + a1 + b1) ^ 2 - (A ^ 2 + B ^ 2) / (r : ℝ) - a0 ^ 2 - b0 ^ 2 - a1 ^ 2 - b1 ^ 2 +
          2 * α * (A * B + A * b0 + A * b1 + B * a0 + B * a1 + a0 * b0))) =
      -(2 * (r : ℝ) * Kv * (α * (r : ℝ) + 1) * (((r : ℝ) + 1) * α + 1)) *
        (((r : ℝ) + 1) * ((r : ℝ) + 1 - 1) * α ^ 4 + 2 * ((r : ℝ) + 1) * ((r : ℝ) + 1 - 1) * α ^ 3 -
          ((r : ℝ) + 1) * ((r : ℝ) + 1 - 1) * α ^ 2 - 2 * ((r : ℝ) + 1) * ((r : ℝ) + 1 + 1) * α +
          2 * α - 2 * ((r : ℝ) + 1)) * (A + B + (a0 + b0) + (a1 + b1)) ^ 2 -
      (2 * (-d2v) * Kv * (α * (r : ℝ) + 1) * (((r : ℝ) + 1) * α + 1)) *
        ((r : ℝ) * (A + B + a0 + b0 + a1 + b1) ^ 2 - (A ^ 2 + B ^ 2) -
          (r : ℝ) * (a0 ^ 2 + b0 ^ 2 + a1 ^ 2 + b1 ^ 2) +
          2 * α * (r : ℝ) * (A * B + A * b0 + A * b1 + B * a0 + B * a1 + a0 * b0)) := by
    field_simp [hr_pos.ne', hd2v]; ring
  have hc2 : (2 * (r : ℝ) * (-d2v) * Kv * (α * (r : ℝ) + 1) * (((r : ℝ) + 1) * α + 1)) *
      ((Kv * (A + B) + (r : ℝ) * (α + 1) * (2 * (r : ℝ) * α ^ 2 + α ^ 2 - 2 * (r : ℝ) * α - α - 2) *
          (a0 + b0 + (a1 + b1))) ^ 2 / (2 * (r : ℝ) * (-d2v) * Kv) +
        ((1 - α) * (((r : ℝ) + 1) * α + 1) * (a0 + b0) +
          ((r : ℝ) * α ^ 3 + (r : ℝ) * α ^ 2 - 2 * (r : ℝ) * α - 2 * α - 2) * (a1 + b1)) ^ 2 /
          (2 * Kv * (((r : ℝ) + 1) * α + 1)) +
        ((α * (r : ℝ) + 1) * (A - B) + α * (r : ℝ) * (a0 - b0 + (a1 - b1))) ^ 2 /
          (2 * (r : ℝ) * (α * (r : ℝ) + 1)) +
        ((((r : ℝ) + 1) * α + 1) * (a0 - b0) - α ^ 2 * (r : ℝ) * (a1 - b1)) ^ 2 /
          (2 * (α * (r : ℝ) + 1) * (((r : ℝ) + 1) * α + 1)) +
        (2 * (((r : ℝ) + 1 - 1) * α ^ 3 + ((r : ℝ) + 1 - 1) * α ^ 2 - ((r : ℝ) + 1) * α - 1) /
          (((r : ℝ) + 1) * α + 1)) * (a1 * b1)) =
      ((α * (r : ℝ) + 1) * (((r : ℝ) + 1) * α + 1)) *
        (Kv * (A + B) + (r : ℝ) * (α + 1) * (2 * (r : ℝ) * α ^ 2 + α ^ 2 - 2 * (r : ℝ) * α - α - 2) *
          (a0 + b0 + (a1 + b1))) ^ 2 +
      ((r : ℝ) * (-d2v) * (α * (r : ℝ) + 1)) *
        ((1 - α) * (((r : ℝ) + 1) * α + 1) * (a0 + b0) +
          ((r : ℝ) * α ^ 3 + (r : ℝ) * α ^ 2 - 2 * (r : ℝ) * α - 2 * α - 2) * (a1 + b1)) ^ 2 +
      ((-d2v) * Kv * (((r : ℝ) + 1) * α + 1)) *
        ((α * (r : ℝ) + 1) * (A - B) + α * (r : ℝ) * (a0 - b0 + (a1 - b1))) ^ 2 +
      ((r : ℝ) * (-d2v) * Kv) *
        ((((r : ℝ) + 1) * α + 1) * (a0 - b0) - α ^ 2 * (r : ℝ) * (a1 - b1)) ^ 2 +
      (4 * (r : ℝ) * (-d2v) * Kv * (α * (r : ℝ) + 1)) *
        (((r : ℝ) + 1 - 1) * α ^ 3 + ((r : ℝ) + 1 - 1) * α ^ 2 - ((r : ℝ) + 1) * α - 1) * (a1 * b1) := by
    field_simp [hr_pos.ne', hnegd2v, hK.ne', har1.ne', hma1'.ne']; ring
  rw [hc1, hc2]
  dsimp only [d2v, Kv]
  ring

/-- **Theorem T01-I1 (Complete Non-Symmetric Even Core Theorem on `{0..r+1} × {0..r+1}`, ALL `r ≥ 1`, `0 < α < 1`)**:
    For ANY non-symmetric nonnegative `(p, q)` on `G_{2r}(α)` supported on `{0..r+1}`:
    1. When `reentrantCubic (r+1) α ≤ 0` (covering ALL `α ∈ (0, 1)` for `m = 2, 3`, and ALL `α ∈ (0, α_re(m)]` for `m ≥ 4`),
       `Q_tri (2r) α p q ≤ V_even_sym_ext (r+1) α * S^2`;
    2. When `0 ≤ reentrantCubic (r+1) α` (covering ALL `α ∈ [α_re(m), 1)` for `m ≥ 4`),
       `Q_tri (2r) α p q ≤ V_even_asym_ext (r+1) α * S^2`! -/
theorem Q_tri_even_core_complete (r : ℕ) (hr : 1 ≤ r) (α : ℝ) (h0 : 0 < α) (h1 : α < 1)
    (p q : Fin (2 * r + 1) → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hp_supp : ∀ i : Fin (2 * r + 1), r + 1 < i.val → p i = 0)
    (hq_supp : ∀ j : Fin (2 * r + 1), r + 1 < j.val → q j = 0) :
    let S : ℝ := ∑ i : Fin (2 * r + 1), p i + ∑ j : Fin (2 * r + 1), q j
    (reentrantCubic (r + 1) α ≤ 0 → Q_tri (2 * r) α p q ≤ V_even_sym_ext (r + 1) α * S ^ 2) ∧
    (0 ≤ reentrantCubic (r + 1) α → Q_tri (2 * r) α p q ≤ V_even_asym_ext (r + 1) α * S ^ 2) := by
  intro S
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  let idxR : Fin (2 * r + 1) := ⟨r, by omega⟩
  let idxR1 : Fin (2 * r + 1) := ⟨r + 1, by omega⟩
  set coreSet : Finset (Fin (2 * r + 1)) := Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r)
  set A : ℝ := ∑ i ∈ coreSet, p i
  set B : ℝ := ∑ j ∈ coreSet, q j
  set a0 : ℝ := p idxR
  set b0 : ℝ := q idxR
  set a1 : ℝ := p idxR1
  set b1 : ℝ := q idxR1
  have hsplit4 : ∀ g : Fin (2 * r + 1) → ℝ,
      (∑ i ∈ coreSet, g i) + g idxR + g idxR1 +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => r + 1 < i.val), g i) =
      ∑ i : Fin (2 * r + 1), g i := by
    intro g
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * r + 1) => i.val < r) g
    have h2 : Finset.univ.filter (fun i : Fin (2 * r + 1) => ¬ i.val < r) =
        insert idxR (insert idxR1 (Finset.univ.filter (fun i : Fin (2 * r + 1) => r + 1 < i.val))) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idxR, idxR1]
      omega
    have hnot1 : idxR1 ∉ Finset.univ.filter (fun i : Fin (2 * r + 1) => r + 1 < i.val) := by simp [idxR1]
    have hnot0 : idxR ∉ insert idxR1 (Finset.univ.filter (fun i : Fin (2 * r + 1) => r + 1 < i.val)) := by
      simp [Fin.ext_iff, idxR, idxR1]
    rw [h2, Finset.sum_insert hnot0, Finset.sum_insert hnot1] at h1
    linarith
  have hLp : ∑ i : Fin (2 * r + 1), p i = A + a0 + a1 := by
    have h := hsplit4 p
    have ht : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => r + 1 < i.val), p i = 0 :=
      Finset.sum_eq_zero fun i hi => hp_supp i (Finset.mem_filter.mp hi).2
    linarith
  have hRq : ∑ j : Fin (2 * r + 1), q j = B + b0 + b1 := by
    have h := hsplit4 q
    have ht : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => r + 1 < j.val), q j = 0 :=
      Finset.sum_eq_zero fun j hj => hq_supp j (Finset.mem_filter.mp hj).2
    linarith
  have hS_eq : A + B + a0 + b0 + a1 + b1 = S := by dsimp [S]; linarith [hLp, hRq]
  have hp2 : ∑ i : Fin (2 * r + 1), (p i) ^ 2 = (∑ i ∈ coreSet, (p i) ^ 2) + a0 ^ 2 + a1 ^ 2 := by
    have h := hsplit4 (fun i => (p i) ^ 2)
    have ht : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => r + 1 < i.val), (p i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hp_supp i (Finset.mem_filter.mp hi).2]; ring
    linarith
  have hq2 : ∑ j : Fin (2 * r + 1), (q j) ^ 2 = (∑ j ∈ coreSet, (q j) ^ 2) + b0 ^ 2 + b1 ^ 2 := by
    have h := hsplit4 (fun j => (q j) ^ 2)
    have ht : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => r + 1 < j.val), (q j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hq_supp j (Finset.mem_filter.mp hj).2]; ring
    linarith
  have hcard : coreSet.card = r := by
    have hbij : coreSet.card = (Finset.univ : Finset (Fin r)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (congrArg (fun x : Fin r => x.val) h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    simpa using hbij
  have hCS_p : A ^ 2 / (r : ℝ) ≤ ∑ i ∈ coreSet, (p i) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := coreSet) (f := p)
    rw [hcard] at h; exact (div_le_iff₀ hr_pos).mpr (by linarith)
  have hCS_q : B ^ 2 / (r : ℝ) ≤ ∑ j ∈ coreSet, (q j) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := coreSet) (f := q)
    rw [hcard] at h; exact (div_le_iff₀ hr_pos).mpr (by linarith)
  -- Exact cross sum on `{0..r+1} × {0..r+1}`: missing pairs are ONLY `(r, r+1), (r+1, r), (r+1, r+1)`!
  have hcross : ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
      (if i.val + j.val ≤ 2 * r then p i * q j else 0) =
      A * B + A * b0 + A * b1 + B * a0 + B * a1 + a0 * b0 := by
    have htot : (∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
        if i.val + j.val ≤ 2 * r then p i * q j else 0) +
        (∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
        if 2 * r < i.val + j.val then p i * q j else 0) =
        (∑ i : Fin (2 * r + 1), p i) * (∑ j : Fin (2 * r + 1), q j) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i.val + j.val ≤ 2 * r
      · simp [h, show ¬ (2 * r < i.val + j.val) by omega]
      · simp [h, show 2 * r < i.val + j.val by omega]
    have hmiss : (∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
        if 2 * r < i.val + j.val then p i * q j else 0) = a0 * b1 + a1 * b0 + a1 * b1 := by
      have hsp := hsplit4 (fun i => ∑ j : Fin (2 * r + 1), if 2 * r < i.val + j.val then p i * q j else 0)
      have hc0 : ∑ i ∈ coreSet, ∑ j : Fin (2 * r + 1), (if 2 * r < i.val + j.val then p i * q j else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
        have hilt : i.val < r := (Finset.mem_filter.mp hi).2
        by_cases hj : r + 1 < j.val
        · rw [hq_supp j hj, mul_zero, ite_self]
        · simp [show ¬ (2 * r < i.val + j.val) by omega]
      have ht0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => r + 1 < i.val),
          ∑ j : Fin (2 * r + 1), (if 2 * r < i.val + j.val then p i * q j else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => by
          rw [hp_supp i (Finset.mem_filter.mp hi).2, zero_mul, ite_self]
      have hR : ∑ j : Fin (2 * r + 1), (if 2 * r < idxR.val + j.val then p idxR * q j else 0) = a0 * b1 := by
        rw [Finset.sum_eq_single idxR1]
        · simp [idxR, idxR1, show 2 * r < r + (r + 1) by omega]; rfl
        · intro j _ hne
          by_cases hj : r + 1 < j.val
          · rw [hq_supp j hj, mul_zero, ite_self]
          · have : j.val ≠ r + 1 := fun h => hne (Fin.ext h)
            simp [idxR, show ¬ (2 * r < r + j.val) by omega]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR1 : ∑ j : Fin (2 * r + 1), (if 2 * r < idxR1.val + j.val then p idxR1 * q j else 0) = a1 * b0 + a1 * b1 := by
        have hspj := hsplit4 (fun j => if 2 * r < idxR1.val + j.val then p idxR1 * q j else 0)
        have hjc0 : ∑ j ∈ coreSet, (if 2 * r < idxR1.val + j.val then p idxR1 * q j else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have := (Finset.mem_filter.mp hj).2
            simp [idxR1, show ¬ (2 * r < r + 1 + j.val) by omega]
        have hjt0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => r + 1 < j.val),
            (if 2 * r < idxR1.val + j.val then p idxR1 * q j else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hq_supp j (Finset.mem_filter.mp hj).2, mul_zero, ite_self]
        have hjR : (if 2 * r < idxR1.val + idxR.val then p idxR1 * q idxR else 0) = a1 * b0 := by
          simp [idxR, idxR1, show 2 * r < r + 1 + r by omega]; rfl
        have hjR1 : (if 2 * r < idxR1.val + idxR1.val then p idxR1 * q idxR1 else 0) = a1 * b1 := by
          simp [idxR1, show 2 * r < r + 1 + (r + 1) by omega]; rfl
        linarith
      linarith
    rw [hLp, hRq, hmiss] at htot
    linarith
  have hQ_le_6 : Q_tri (2 * r) α p q ≤ Q_even6 r α A B a0 b0 a1 b1 := by
    unfold Q_tri Q_even6
    rw [hLp, hRq, hp2, hq2, hcross]
    have hdiv : (A ^ 2 + B ^ 2) / (r : ℝ) = A ^ 2 / (r : ℝ) + B ^ 2 / (r : ℝ) := by ring
    have hS' : (A + a0 + a1 + (B + b0 + b1)) ^ 2 = (A + B + a0 + b0 + a1 + b1) ^ 2 := by ring
    linarith [hCS_p, hCS_q, hdiv, hS']
  have hS_grp : A + B + (a0 + b0) + (a1 + b1) = S := by linarith
  have hm2 : 2 ≤ r + 1 := by omega
  constructor
  · intro hP_le
    have hid := Q_even6_sym_identity r hr α h0 h1 A B a0 b0 a1 b1
    dsimp only at hid
    rw [hS_grp] at hid
    have hD1 := D1_neg (r + 1) hm2 α h0 h1
    have hnegD1 : 0 < -((((r + 1 : ℕ) : ℝ) - 1) * α ^ 2 - (((r + 1 : ℕ) : ℝ) - 2) * α - (((r + 1 : ℕ) : ℝ) + 1)) := by linarith
    have h2a : 0 < 2 - α := by linarith
    have hma1 : 0 < ((r + 1 : ℕ) : ℝ) * α + 1 := by positivity
    have hnegP : 0 ≤ -reentrantCubic (r + 1) α := by linarith
    have hdiff_nn : 0 ≤ V_even_sym_ext (r + 1) α * S ^ 2 - Q_even6 r α A B a0 b0 a1 b1 := by
      rw [hid]; positivity
    linarith
  · intro hP_ge
    have hid := Q_even6_asym_identity r hr α h0 h1 A B a0 b0 a1 b1
    dsimp only at hid
    rw [hS_grp] at hid
    have hD2 := D2_neg (r + 1) hm2 α h0 h1
    have hnegD2 : 0 < -(2 * ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - 1) * α ^ 3
        + (2 * ((r + 1 : ℕ) : ℝ) - 1) * α ^ 2
        - 2 * (((r + 1 : ℕ) : ℝ) ^ 2 + ((r + 1 : ℕ) : ℝ) - 1) * α
        - (2 * ((r + 1 : ℕ) : ℝ) + 1)) := by linarith
    have hK : 0 < ((r : ℝ) * α + 1) * (1 - α) * (α + 3) + 4 * α := by
      have : 0 < 1 - α := by linarith
      positivity
    have ha1 : 0 ≤ a1 := hp idxR1
    have hb1 : 0 ≤ b1 := hq idxR1
    have hdiff_nn : 0 ≤ V_even_asym_ext (r + 1) α * S ^ 2 - Q_even6 r α A B a0 b0 a1 b1 := by
      rw [hid]; positivity
    linarith

/-- **Theorem T01-I2 (3-Line Non-Skewed Full-Graph KKT Tail Elimination for Even `N = 2r`, ALL `r ≥ 2`, `α ∈ [1/φ, 1)`)**:
    For ANY simplex KKT stationary point `(p, q)` of the FULL triangular graph `G_{2r}(α)`
    (satisfying `p_i = c + α ∑_{j ≤ 2r-i} q_j` whenever `p_i > 0` and `q_j = c + α ∑_{i ≤ 2r-j} p_i`
    whenever `q_j > 0`, with monotone nonincreasing weights), NO stationary point can have BOTH
    `p_{r+2} > 0` and `q_{r+1} > 0` (and symmetrically, by swapping `p ↔ q`, no stationary point can have
    `q_{r+2} > 0` and `p_{r+1} > 0`) for ANY `α ∈ [1/φ, 1)`!
    Proof: the 3-line identity `(1 - 3α^2 + α^4) p_r = p_{r+2} + α(2 - α^2) q_{r+1} > 0` directly contradicts
    `1 - 3α^2 + α^4 = (α^2 + α - 1)(α^2 - α - 1) ≤ 0`! -/
theorem even_kkt_no_tail_when_both_extended (r : ℕ) (hr : 2 ≤ r) (α : ℝ)
    (hφ : φ_inv ≤ α) (h1 : α < 1) (c : ℝ)
    (p q : Fin (2 * r + 1) → ℝ)
    (hp_kkt : ∀ i : Fin (2 * r + 1), 0 < p i →
      p i = c + α * ∑ j : Fin (2 * r + 1), if i.val + j.val ≤ 2 * r then q j else 0)
    (hq_kkt : ∀ j : Fin (2 * r + 1), 0 < q j →
      q j = c + α * ∑ i : Fin (2 * r + 1), if i.val + j.val ≤ 2 * r then p i else 0)
    (hp_mono : ∀ i₁ i₂ : Fin (2 * r + 1), i₁.val ≤ i₂.val → p i₂ ≤ p i₁)
    (hq_mono : ∀ j₁ j₂ : Fin (2 * r + 1), j₁.val ≤ j₂.val → q j₂ ≤ q j₁) :
    ¬ (0 < p ⟨r + 2, by omega⟩ ∧ 0 < q ⟨r + 1, by omega⟩) := by
  rintro ⟨hp2, hq1⟩
  have hα0 : 0 < α := lt_of_lt_of_le φ_inv_pos hφ
  let ip0 : Fin (2 * r + 1) := ⟨r, by omega⟩
  let ip1 : Fin (2 * r + 1) := ⟨r + 1, by omega⟩
  let ip2 : Fin (2 * r + 1) := ⟨r + 2, by omega⟩
  let iq_m1 : Fin (2 * r + 1) := ⟨r - 1, by omega⟩
  let iq0 : Fin (2 * r + 1) := ⟨r, by omega⟩
  let iq1 : Fin (2 * r + 1) := ⟨r + 1, by omega⟩
  have hp1 : 0 < p ip1 := lt_of_lt_of_le hp2 (hp_mono ip1 ip2 (by dsimp [ip1, ip2]; omega))
  have hp0 : 0 < p ip0 := lt_of_lt_of_le hp1 (hp_mono ip0 ip1 (by dsimp [ip0, ip1]; omega))
  have hq0 : 0 < q iq0 := lt_of_lt_of_le hq1 (hq_mono iq0 iq1 (by dsimp [iq0, iq1]; omega))
  have hqm1 : 0 < q iq_m1 := lt_of_lt_of_le hq0 (hq_mono iq_m1 iq0 (by dsimp [iq_m1, iq0]; omega))
  -- Step-difference helper: `(∑_{j ≤ k+1} f j) - (∑_{j ≤ k} f j) = f (k+1)`!
  have hstep : ∀ (f : Fin (2 * r + 1) → ℝ) (k : ℕ) (hk : k + 1 < 2 * r + 1),
      (∑ j : Fin (2 * r + 1), if j.val ≤ k + 1 then f j else 0) -
      (∑ j : Fin (2 * r + 1), if j.val ≤ k then f j else 0) = f ⟨k + 1, hk⟩ := by
    intro f k hk
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (⟨k + 1, hk⟩ : Fin (2 * r + 1))]
    · simp
    · intro j _ hne
      have hjne : j.val ≠ k + 1 := fun h => hne (Fin.ext h)
      by_cases h : j.val ≤ k
      · simp [h, show j.val ≤ k + 1 by omega]
      · simp [h, show ¬ (j.val ≤ k + 1) by omega]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Extract the 4 exact adjacent KKT differences:
  have hd_p12 : p ip1 - p ip2 = α * q iq_m1 := by
    rw [hp_kkt ip1 hp1, hp_kkt ip2 hp2]
    have hs1 : (∑ j : Fin (2 * r + 1), if ip1.val + j.val ≤ 2 * r then q j else 0) =
        ∑ j : Fin (2 * r + 1), if j.val ≤ (r - 2) + 1 then q j else 0 :=
      Finset.sum_congr rfl fun j _ => by dsimp [ip1]; congr 1; exact propext (by omega)
    have hs2 : (∑ j : Fin (2 * r + 1), if ip2.val + j.val ≤ 2 * r then q j else 0) =
        ∑ j : Fin (2 * r + 1), if j.val ≤ r - 2 then q j else 0 :=
      Finset.sum_congr rfl fun j _ => by dsimp [ip2]; congr 1; exact propext (by omega)
    rw [hs1, hs2]
    have hst := hstep q (r - 2) (by omega)
    have hidx : (⟨(r - 2) + 1, by omega⟩ : Fin (2 * r + 1)) = iq_m1 := by ext; dsimp [iq_m1]; omega
    rw [hidx] at hst
    linarith [congrArg (fun x => α * x) hst]
  have hd_p01 : p ip0 - p ip1 = α * q iq0 := by
    rw [hp_kkt ip0 hp0, hp_kkt ip1 hp1]
    have hs0 : (∑ j : Fin (2 * r + 1), if ip0.val + j.val ≤ 2 * r then q j else 0) =
        ∑ j : Fin (2 * r + 1), if j.val ≤ (r - 1) + 1 then q j else 0 :=
      Finset.sum_congr rfl fun j _ => by dsimp [ip0]; congr 1; exact propext (by omega)
    have hs1 : (∑ j : Fin (2 * r + 1), if ip1.val + j.val ≤ 2 * r then q j else 0) =
        ∑ j : Fin (2 * r + 1), if j.val ≤ r - 1 then q j else 0 :=
      Finset.sum_congr rfl fun j _ => by dsimp [ip1]; congr 1; exact propext (by omega)
    rw [hs0, hs1]
    have hst := hstep q (r - 1) (by omega)
    have hidx : (⟨(r - 1) + 1, by omega⟩ : Fin (2 * r + 1)) = iq0 := by ext; dsimp [iq0]; omega
    rw [hidx] at hst
    linarith [congrArg (fun x => α * x) hst]
  have hd_q01 : q iq0 - q iq1 = α * p ip0 := by
    rw [hq_kkt iq0 hq0, hq_kkt iq1 hq1]
    have hs0 : (∑ i : Fin (2 * r + 1), if i.val + iq0.val ≤ 2 * r then p i else 0) =
        ∑ i : Fin (2 * r + 1), if i.val ≤ (r - 1) + 1 then p i else 0 :=
      Finset.sum_congr rfl fun i _ => by dsimp [iq0]; congr 1; exact propext (by omega)
    have hs1 : (∑ i : Fin (2 * r + 1), if i.val + iq1.val ≤ 2 * r then p i else 0) =
        ∑ i : Fin (2 * r + 1), if i.val ≤ r - 1 then p i else 0 :=
      Finset.sum_congr rfl fun i _ => by dsimp [iq1]; congr 1; exact propext (by omega)
    rw [hs0, hs1]
    have hst := hstep p (r - 1) (by omega)
    have hidx : (⟨(r - 1) + 1, by omega⟩ : Fin (2 * r + 1)) = ip0 := by ext; dsimp [ip0]; omega
    rw [hidx] at hst
    linarith [congrArg (fun x => α * x) hst]
  have hd_qm10 : q iq_m1 - q iq0 = α * p ip1 := by
    rw [hq_kkt iq_m1 hqm1, hq_kkt iq0 hq0]
    have hsm : (∑ i : Fin (2 * r + 1), if i.val + iq_m1.val ≤ 2 * r then p i else 0) =
        ∑ i : Fin (2 * r + 1), if i.val ≤ r + 1 then p i else 0 :=
      Finset.sum_congr rfl fun i _ => by dsimp [iq_m1]; congr 1; exact propext (by omega)
    have hs0 : (∑ i : Fin (2 * r + 1), if i.val + iq0.val ≤ 2 * r then p i else 0) =
        ∑ i : Fin (2 * r + 1), if i.val ≤ r then p i else 0 :=
      Finset.sum_congr rfl fun i _ => by dsimp [iq0]; congr 1; exact propext (by omega)
    rw [hsm, hs0]
    have hst := hstep p r (by omega)
    have hidx : (⟨r + 1, by omega⟩ : Fin (2 * r + 1)) = ip1 := rfl
    rw [hidx] at hst
    linarith [congrArg (fun x => α * x) hst]
  -- 3-Line Gem: `(1 - 3α^2 + α^4) * p_r = p_{r+2} + α(2 - α^2) * q_{r+1} > 0`!
  have hgem : (1 - 3 * α ^ 2 + α ^ 4) * p ip0 = p ip2 + α * (2 - α ^ 2) * q iq1 := by
    have hq0_eq : q iq0 = q iq1 + α * p ip0 := by linarith [hd_q01]
    have hqm1_eq : q iq_m1 = q iq1 + α * p ip0 + α * p ip1 := by linarith [hd_qm10, hq0_eq]
    have hp1_eq : p ip1 = (1 - α ^ 2) * p ip0 - α * q iq1 := by nlinarith [hd_p01, hq0_eq]
    have hp2_eq : p ip2 = p ip1 - α * (q iq1 + α * p ip0 + α * p ip1) := by nlinarith [hd_p12, hqm1_eq]
    rw [hp1_eq] at hp2_eq
    linear_combination -hp2_eq
  have hquad1 : 0 ≤ α ^ 2 + α - 1 := by
    have hsq := φ_inv_sq
    nlinarith [φ_inv_pos]
  have hquad2 : α ^ 2 - α - 1 < 0 := by nlinarith
  have hdet_le : 1 - 3 * α ^ 2 + α ^ 4 ≤ 0 := by
    have hfac : 1 - 3 * α ^ 2 + α ^ 4 = (α ^ 2 + α - 1) * (α ^ 2 - α - 1) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos hquad1 hquad2.le
  have hlhs_le : (1 - 3 * α ^ 2 + α ^ 4) * p ip0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hdet_le hp0.le
  have hrhs_pos : 0 < p ip2 + α * (2 - α ^ 2) * q iq1 := by
    have h2a2 : 0 < 2 - α ^ 2 := by nlinarith
    positivity
  linarith

/-! =========================================================================
    PART C (CORNER 3): ANTI-TRIANGULAR CHEBYSHEV SPECTRUM `α_L = 2 cos(Lπ/(2L+1))`,
    EXACT GLOBAL WATERLINE `Q_N(p, q; α) ≤ 1`, CONTINUOUS BREAKDOWN & SHARPNESS
    ========================================================================= -/

/-- Universal Chebyshev cosine critical sequence `α_L := 2 cos(Lπ / (2L + 1)) = 2 sin(π / (4L + 2))`. -/
noncomputable def chebyshevAlpha (L : ℕ) : ℝ :=
  2 * Real.cos ((L : ℝ) * Real.pi / (2 * (L : ℝ) + 1))

/-- Exact trig identity: `chebyshevAlpha L = 2 sin(π / (2 * (2L + 1)))`. -/
lemma chebyshevAlpha_eq_two_sin (L : ℕ) :
    chebyshevAlpha L = 2 * Real.sin (Real.pi / (2 * (2 * (L : ℝ) + 1))) := by
  unfold chebyshevAlpha
  congr 1
  rw [← Real.sin_pi_div_two_sub]
  congr 1
  have hd : (2 * (L : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hd]
  ring

lemma chebyshevAlpha_pos (L : ℕ) : 0 < chebyshevAlpha L := by
  rw [chebyshevAlpha_eq_two_sin]
  have hpos : 0 < Real.pi / (2 * (2 * (L : ℝ) + 1)) := by
    have := Real.pi_pos; positivity
  have hlt : Real.pi / (2 * (2 * (L : ℝ) + 1)) < Real.pi := by
    have hpi := Real.pi_pos
    have hd : (2 : ℝ) ≤ 2 * (2 * (L : ℝ) + 1) := by
      have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      linarith
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (2 * (L : ℝ) + 1))]
    nlinarith
  exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hpos hlt)

lemma chebyshevAlpha_one : chebyshevAlpha 1 = 1 := by
  unfold chebyshevAlpha
  have h : ((1 : ℕ) : ℝ) * Real.pi / (2 * ((1 : ℕ) : ℝ) + 1) = Real.pi / 3 := by push_cast; ring
  rw [h, Real.cos_pi_div_three]; ring

/-- Exact duality link: `chebyshevAlpha 2 = 2 cos(2π/5) = (√5 - 1)/2 = φ_inv`! -/
theorem chebyshevAlpha_two : chebyshevAlpha 2 = φ_inv := by
  unfold chebyshevAlpha
  set c : ℝ := Real.cos (2 * Real.pi / 5)
  have heq_arg : ((2 : ℕ) : ℝ) * Real.pi / (2 * ((2 : ℕ) : ℝ) + 1) = 2 * Real.pi / 5 := by push_cast; ring
  rw [heq_arg]
  have hc_pos : 0 < c := by
    apply Real.cos_pos_of_mem_Ioo
    have := Real.pi_pos
    exact ⟨by linarith, by linarith⟩
  have hc_lt1 : c < 1 := by
    have hle := Real.cos_le_one (2 * Real.pi / 5)
    have hne : c ≠ 1 := by
      intro h1
      have hsin : Real.sin (2 * Real.pi / 5) = 0 := by
        have := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
        have : Real.sin (2 * Real.pi / 5) ^ 2 = 0 := by nlinarith
        exact sq_eq_zero_iff.mp this
      have hpos : 0 < Real.sin (2 * Real.pi / 5) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      linarith
    exact lt_of_le_of_ne hle hne
  have hcos32 : Real.cos (3 * (2 * Real.pi / 5)) = Real.cos (2 * (2 * Real.pi / 5)) := by
    rw [show 3 * (2 * Real.pi / 5) = 2 * Real.pi - 2 * (2 * Real.pi / 5) by ring, Real.cos_two_pi_sub]
  rw [Real.cos_three_mul, Real.cos_two_mul] at hcos32
  have hquad : (2 * c) ^ 2 + (2 * c) - 1 = 0 := by
    have hfac : (c - 1) * ((2 * c) ^ 2 + (2 * c) - 1) = 4 * c ^ 3 - 3 * c - (2 * c ^ 2 - 1) := by ring
    have h0 : (c - 1) * ((2 * c) ^ 2 + (2 * c) - 1) = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left (by linarith)
  have hphi_sq := φ_inv_sq
  have hphi_pos := φ_inv_pos
  have hfac2 : (2 * c - φ_inv) * (2 * c + φ_inv + 1) = ((2 * c) ^ 2 + (2 * c) - 1) - (φ_inv ^ 2 + φ_inv - 1) := by ring
  have h0' : (2 * c - φ_inv) * (2 * c + φ_inv + 1) = 0 := by linarith
  have hpos_sum : 0 < 2 * c + φ_inv + 1 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0').resolve_right hpos_sum.ne')

/-- Exact heptagonal cubic: `α_3 = 2 cos(3π/7)` satisfies `α_3^3 - α_3^2 - 2α_3 + 1 = 0` and `0 < α_3 < 1`! -/
theorem chebyshevAlpha_three_cubic :
    chebyshevAlpha 3 ^ 3 - chebyshevAlpha 3 ^ 2 - 2 * chebyshevAlpha 3 + 1 = 0 ∧
    0 < chebyshevAlpha 3 ∧ chebyshevAlpha 3 < 1 := by
  have hpos := chebyshevAlpha_pos 3
  unfold chebyshevAlpha at hpos ⊢
  set c : ℝ := Real.cos (3 * Real.pi / 7)
  have heq_arg : ((3 : ℕ) : ℝ) * Real.pi / (2 * ((3 : ℕ) : ℝ) + 1) = 3 * Real.pi / 7 := by push_cast; ring
  rw [heq_arg] at hpos ⊢
  have hc_pos : 0 < c := by linarith
  have hc_lt_half : c < 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    apply Real.strictAntiOn_cos
    · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · linarith [Real.pi_pos]
  have hcos43 : Real.cos (4 * (3 * Real.pi / 7)) = -Real.cos (3 * (3 * Real.pi / 7)) := by
    rw [show 4 * (3 * Real.pi / 7) = 3 * Real.pi - 3 * (3 * Real.pi / 7) by ring,
        show 3 * Real.pi - 3 * (3 * Real.pi / 7) = (Real.pi - 3 * (3 * Real.pi / 7)) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_pi_sub]
  have hcos4 : Real.cos (4 * (3 * Real.pi / 7)) = 8 * c ^ 4 - 8 * c ^ 2 + 1 := by
    rw [show 4 * (3 * Real.pi / 7) = 2 * (2 * (3 * Real.pi / 7)) by ring, Real.cos_two_mul, Real.cos_two_mul]
    ring
  have hcos3 : Real.cos (3 * (3 * Real.pi / 7)) = 4 * c ^ 3 - 3 * c := Real.cos_three_mul _
  have hfac : (c + 1) * ((2 * c) ^ 3 - (2 * c) ^ 2 - 2 * (2 * c) + 1) =
      (8 * c ^ 4 - 8 * c ^ 2 + 1) + (4 * c ^ 3 - 3 * c) := by ring
  have h0 : (c + 1) * ((2 * c) ^ 3 - (2 * c) ^ 2 - 2 * (2 * c) + 1) = 0 := by linarith
  have hcub := (mul_eq_zero.mp h0).resolve_left (by linarith : c + 1 ≠ 0)
  exact ⟨hcub, hpos, by linarith⟩

/-- **Theorem T01-J1 (Exact Anti-Triangular Perron–Frobenius Eigenvector, ALL `L ≥ 1`)**:
    For every `L ≥ 1`, the positive cosine vector `v_k = cos((2k + 1)π / (2(2L + 1))) > 0`
    satisfies the exact anti-triangular eigenvalue equation `α_L · ∑_{j : i + j < L} v_j = v_i`! -/
theorem antiTriangular_eigen_identity (L : ℕ) (hL : 1 ≤ L) :
    let θ : ℝ := Real.pi / (2 * (2 * (L : ℝ) + 1))
    let v : Fin L → ℝ := fun k => Real.cos ((2 * (k.val : ℝ) + 1) * θ)
    (∀ k : Fin L, 0 < v k) ∧
    (∀ i : Fin L, chebyshevAlpha L * ∑ j : Fin L, (if i.val + j.val < L then v j else 0) = v i) := by
  intro θ v
  have hL_pos : (0 : ℝ) < 2 * (L : ℝ) + 1 := by positivity
  have hθ_pos : 0 < θ := by dsimp [θ]; have := Real.pi_pos; positivity
  constructor
  · intro k
    apply Real.cos_pos_of_mem_Ioo
    have hpi := Real.pi_pos
    have hk_lt : (2 * (k.val : ℝ) + 1) < 2 * (L : ℝ) + 1 := by
      have : k.val < L := k.isLt
      have : (k.val : ℝ) < (L : ℝ) := by exact_mod_cast this
      linarith
    have hlt_half : (2 * (k.val : ℝ) + 1) * θ < Real.pi / 2 := by
      dsimp [θ]
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith
    exact ⟨by nlinarith, hlt_half⟩
  · intro i
    have hα_sin : chebyshevAlpha L = 2 * Real.sin θ := chebyshevAlpha_eq_two_sin L
    rw [hα_sin]
    -- Rewrite the `Fin L` sum as a `Finset.range (L - i.val)` telescoping sum!
    have hsum_range :
        (∑ j : Fin L, if i.val + j.val < L then v j else 0) =
        ∑ j ∈ Finset.range (L - i.val), Real.cos ((2 * (j : ℝ) + 1) * θ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ => j.val)
        (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
        (fun a _ b _ h => Fin.ext h)
        (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; have := i.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := Finset.mem_range.mp hn; have := i.isLt; omega⟩, rfl⟩)
        (fun j _ => rfl)
    rw [hsum_range, Finset.mul_sum]
    have htel : ∀ j : ℕ,
        2 * Real.sin θ * Real.cos ((2 * (j : ℝ) + 1) * θ) =
        Real.sin ((2 * ((j + 1 : ℕ) : ℝ)) * θ) - Real.sin ((2 * (j : ℝ)) * θ) := by
      intro j
      push_cast
      rw [show 2 * ((j : ℝ) + 1) * θ = (2 * (j : ℝ) + 1) * θ + θ by ring,
          show 2 * (j : ℝ) * θ = (2 * (j : ℝ) + 1) * θ - θ by ring,
          Real.sin_add, Real.sin_sub]
      ring
    simp_rw [htel]
    rw [Finset.sum_range_sub (fun j => Real.sin ((2 * (j : ℝ)) * θ)) (L - i.val)]
    have h0_sin : Real.sin (2 * ((0 : ℕ) : ℝ) * θ) = 0 := by simp
    rw [h0_sin, sub_zero]
    have hcast : ((L - i.val : ℕ) : ℝ) = (L : ℝ) - (i.val : ℝ) :=
      Nat.cast_sub (Nat.le_of_lt i.isLt)
    rw [hcast]
    have harg : 2 * ((L : ℝ) - (i.val : ℝ)) * θ = Real.pi / 2 - (2 * (i.val : ℝ) + 1) * θ := by
      dsimp [θ]
      field_simp [hL_pos.ne']
      ring
    rw [harg, Real.sin_pi_div_two_sub]

/-- **Theorem T01-J2 (Universal Global Waterline Theorem on `G_N(α)`, ALL `N ≥ 0`, ALL NON-SYMMETRIC `p, q`)**:
    For EVERY `N : ℕ`, EVERY `0 ≤ α ≤ chebyshevAlpha (N + 1) = 2 cos((N+1)π/(2N+3))`, and EVERY (even non-symmetric!)
    vectors `p, q : Fin (N + 1) → ℝ`:
      `Q_tri N α p q ≤ (1 - (1 - α / chebyshevAlpha (N + 1)) / (2 * (N + 1))) * (∑ p + ∑ q)^2`!
    Proof: 4-line weighted AM–GM using the positive cosine eigenvector `v_k` of `T_{N+1}`! -/
theorem Q_tri_waterline_le (N : ℕ) (α : ℝ) (hα0 : 0 ≤ α) (hαle : α ≤ chebyshevAlpha (N + 1))
    (p q : Fin (N + 1) → ℝ) :
    let S : ℝ := ∑ i : Fin (N + 1), p i + ∑ j : Fin (N + 1), q j
    Q_tri N α p q ≤ (1 - (1 - α / chebyshevAlpha (N + 1)) / (2 * ((N + 1 : ℕ) : ℝ))) * S ^ 2 := by
  intro S
  have hL : 1 ≤ N + 1 := Nat.succ_pos N
  have hαL_pos : 0 < chebyshevAlpha (N + 1) := chebyshevAlpha_pos (N + 1)
  obtain ⟨hv_pos, heig⟩ := antiTriangular_eigen_identity (N + 1) hL
  set θ : ℝ := Real.pi / (2 * (2 * ((N + 1 : ℕ) : ℝ) + 1))
  set v : Fin (N + 1) → ℝ := fun k => Real.cos ((2 * (k.val : ℝ) + 1) * θ)
  -- Step 1: Weighted AM–GM `2 p_i q_j ≤ (v_j / v_i) p_i^2 + (v_i / v_j) q_j^2` on every `i + j ≤ N`!
  have hcross_le :
      2 * ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (if i.val + j.val ≤ N then p i * q j else 0) ≤
      (1 / chebyshevAlpha (N + 1)) * (∑ i : Fin (N + 1), (p i) ^ 2 + ∑ j : Fin (N + 1), (q j) ^ 2) := by
    have hpt : ∀ i j : Fin (N + 1),
        (if i.val + j.val ≤ N then 2 * (p i * q j) else 0) ≤
        (if i.val + j.val ≤ N then (v j / v i) * (p i) ^ 2 else 0) +
        (if i.val + j.val ≤ N then (v i / v j) * (q j) ^ 2 else 0) := by
      intro i j
      by_cases h : i.val + j.val ≤ N
      · simp only [h, ↓reduceIte]
        have hvi : 0 < v i := hv_pos i
        have hvj : 0 < v j := hv_pos j
        have hsq : 0 ≤ (p i * v j - q j * v i) ^ 2 / (v i * v j) := by positivity
        have hid : (v j / v i) * (p i) ^ 2 + (v i / v j) * (q j) ^ 2 - 2 * (p i * q j) =
            (p i * v j - q j * v i) ^ 2 / (v i * v j) := by
          field_simp [hvi.ne', hvj.ne']; ring
        linarith
      · simp [h]
    have hsum :
        (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if i.val + j.val ≤ N then 2 * (p i * q j) else 0) ≤
        (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if i.val + j.val ≤ N then (v j / v i) * (p i) ^ 2 else 0) +
        (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if i.val + j.val ≤ N then (v i / v j) * (q j) ^ 2 else 0) := by
      have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (N + 1)))) fun i _ =>
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (N + 1)))) fun j _ => hpt i j
      simp_rw [Finset.sum_add_distrib] at h1
      exact h1
    -- Collapse the `p_i^2` sum using `heig i`:
    have hp_term :
        (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if i.val + j.val ≤ N then (v j / v i) * (p i) ^ 2 else 0) =
        (1 / chebyshevAlpha (N + 1)) * ∑ i : Fin (N + 1), (p i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hvi : 0 < v i := hv_pos i
      have hfac : ∀ j : Fin (N + 1),
          (if i.val + j.val ≤ N then (v j / v i) * (p i) ^ 2 else 0) =
          ((p i) ^ 2 / v i) * (if i.val + j.val < N + 1 then v j else 0) := by
        intro j
        by_cases h : i.val + j.val ≤ N
        · have h' : i.val + j.val < N + 1 := by omega
          simp only [h, h', ↓reduceIte]; ring
        · have h' : ¬ (i.val + j.val < N + 1) := by omega
          simp only [h, h', ↓reduceIte, mul_zero]
      simp_rw [hfac, ← Finset.mul_sum]
      have hei := heig i
      have hsum_v : (∑ j : Fin (N + 1), if i.val + j.val < N + 1 then v j else 0) =
          v i / chebyshevAlpha (N + 1) := by
        rw [eq_div_iff hαL_pos.ne']; linarith
      rw [hsum_v]
      field_simp [hvi.ne', hαL_pos.ne']
    -- Collapse the `q_j^2` sum by swapping sums and using `heig j`:
    have hq_term :
        (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if i.val + j.val ≤ N then (v i / v j) * (q j) ^ 2 else 0) =
        (1 / chebyshevAlpha (N + 1)) * ∑ j : Fin (N + 1), (q j) ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hvj : 0 < v j := hv_pos j
      have hfac : ∀ i : Fin (N + 1),
          (if i.val + j.val ≤ N then (v i / v j) * (q j) ^ 2 else 0) =
          ((q j) ^ 2 / v j) * (if j.val + i.val < N + 1 then v i else 0) := by
        intro i
        by_cases h : i.val + j.val ≤ N
        · have h' : j.val + i.val < N + 1 := by omega
          simp only [h, h', ↓reduceIte]; ring
        · have h' : ¬ (j.val + i.val < N + 1) := by omega
          simp only [h, h', ↓reduceIte, mul_zero]
      simp_rw [hfac, ← Finset.mul_sum]
      have hej := heig j
      have hsum_v : (∑ i : Fin (N + 1), if j.val + i.val < N + 1 then v i else 0) =
          v j / chebyshevAlpha (N + 1) := by
        rw [eq_div_iff hαL_pos.ne']; linarith
      rw [hsum_v]
      field_simp [hvj.ne', hαL_pos.ne']
    have hlhs : 2 * ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (if i.val + j.val ≤ N then p i * q j else 0) =
        ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if i.val + j.val ≤ N then 2 * (p i * q j) else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    linarith [hsum, hp_term, hq_term, hlhs]
  -- Step 2: Apply Cauchy–Schwarz `S^2 / (2*(N+1)) ≤ ∑ p^2 + ∑ q^2`!
  have hCS_tot : S ^ 2 / (2 * ((N + 1 : ℕ) : ℝ)) ≤
      ∑ i : Fin (N + 1), (p i) ^ 2 + ∑ j : Fin (N + 1), (q j) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (N + 1) ⊕ Fin (N + 1))))
      (f := Sum.elim p q)
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.sum_sum_type,
               Sum.elim_inl, Sum.elim_inr] at h
    have h2N : (0 : ℝ) < 2 * ((N + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ h2N]
    push_cast at h ⊢
    dsimp [S]; linarith
  have hcoef : 0 ≤ 1 - α / chebyshevAlpha (N + 1) := by
    have : α / chebyshevAlpha (N + 1) ≤ 1 := (div_le_one hαL_pos).mpr hαle
    linarith
  have hmul_α := mul_le_mul_of_nonneg_left hcross_le hα0
  have hmul_CS := mul_le_mul_of_nonneg_left hCS_tot hcoef
  unfold Q_tri
  have halg1 : α * ((1 / chebyshevAlpha (N + 1)) * (∑ i : Fin (N + 1), (p i) ^ 2 + ∑ j : Fin (N + 1), (q j) ^ 2)) =
      (α / chebyshevAlpha (N + 1)) * (∑ i : Fin (N + 1), (p i) ^ 2 + ∑ j : Fin (N + 1), (q j) ^ 2) := by ring
  have halg2 : (1 - (1 - α / chebyshevAlpha (N + 1)) / (2 * ((N + 1 : ℕ) : ℝ))) * S ^ 2 =
      S ^ 2 - (1 - α / chebyshevAlpha (N + 1)) * (S ^ 2 / (2 * ((N + 1 : ℕ) : ℝ))) := by ring
  have h2α_eq : 2 * α * ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (if i.val + j.val ≤ N then p i * q j else 0) =
      α * (2 * ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if i.val + j.val ≤ N then p i * q j else 0) := by ring
  have hlin_comb : (1 - α / chebyshevAlpha (N + 1)) * (∑ i : Fin (N + 1), (p i) ^ 2 + ∑ j : Fin (N + 1), (q j) ^ 2) =
      (∑ i : Fin (N + 1), (p i) ^ 2 + ∑ j : Fin (N + 1), (q j) ^ 2) -
      (α / chebyshevAlpha (N + 1)) * (∑ i : Fin (N + 1), (p i) ^ 2 + ∑ j : Fin (N + 1), (q j) ^ 2) := by ring
  rw [halg1] at hmul_α
  dsimp [S] at halg2 hmul_CS ⊢
  linarith [hmul_α, hmul_CS, halg2, h2α_eq, hlin_comb]

/-- **Theorem T01-J3 (Exact Attainment of `Q_N = 1` at the Chebyshev Waterline `α = α_{N+1}`)**:
    For EVERY `N : ℕ`, at `α = chebyshevAlpha (N + 1)`, the normalized cosine eigenvector `p* > 0`
    attains `Q_tri N (chebyshevAlpha (N + 1)) p* p* = 1` EXACTLY! -/
theorem Q_tri_waterline_attained (N : ℕ) :
    ∃ p : Fin (N + 1) → ℝ,
      (∀ i, 0 < p i) ∧
      2 * ∑ i : Fin (N + 1), p i = 1 ∧
      Q_tri N (chebyshevAlpha (N + 1)) p p = 1 := by
  have hL : 1 ≤ N + 1 := Nat.succ_pos N
  obtain ⟨hv_pos, heig⟩ := antiTriangular_eigen_identity (N + 1) hL
  set θ : ℝ := Real.pi / (2 * (2 * ((N + 1 : ℕ) : ℝ) + 1))
  set v : Fin (N + 1) → ℝ := fun k => Real.cos ((2 * (k.val : ℝ) + 1) * θ)
  set Vsum : ℝ := ∑ i : Fin (N + 1), v i
  have hVsum_pos : 0 < Vsum := by
    have h0 : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) ∈ Finset.univ := Finset.mem_univ _
    exact lt_of_lt_of_le (hv_pos ⟨0, Nat.succ_pos N⟩)
      (Finset.single_le_sum (fun i _ => (hv_pos i).le) h0)
  let p : Fin (N + 1) → ℝ := fun i => v i / (2 * Vsum)
  refine ⟨p, fun i => div_pos (hv_pos i) (by positivity), ?_, ?_⟩
  · have : ∑ i : Fin (N + 1), p i = Vsum / (2 * Vsum) := by
      dsimp [p, Vsum]; rw [← Finset.sum_div]
    rw [this]; field_simp [hVsum_pos.ne']
  · have hsum_p : ∑ i : Fin (N + 1), p i = 1 / 2 := by
      have : ∑ i : Fin (N + 1), p i = Vsum / (2 * Vsum) := by dsimp [p, Vsum]; rw [← Finset.sum_div]
      rw [this]; field_simp [hVsum_pos.ne']
    have hcross : chebyshevAlpha (N + 1) *
        ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (if i.val + j.val ≤ N then p i * p j else 0) =
        ∑ i : Fin (N + 1), (p i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfac : ∀ j : Fin (N + 1),
          (if i.val + j.val ≤ N then p i * p j else 0) =
          (p i / (2 * Vsum)) * (if i.val + j.val < N + 1 then v j else 0) := by
        intro j
        by_cases h : i.val + j.val ≤ N
        · have h' : i.val + j.val < N + 1 := by omega
          simp only [h, h', ↓reduceIte, p]; ring
        · have h' : ¬ (i.val + j.val < N + 1) := by omega
          simp only [h, h', ↓reduceIte, mul_zero]
      simp_rw [hfac, ← Finset.mul_sum]
      have hei := heig i
      have hre : chebyshevAlpha (N + 1) * ((p i / (2 * Vsum)) * ∑ j : Fin (N + 1), if i.val + j.val < N + 1 then v j else 0) =
          (p i / (2 * Vsum)) * (chebyshevAlpha (N + 1) * ∑ j : Fin (N + 1), if i.val + j.val < N + 1 then v j else 0) := by ring
      rw [hre, hei]; dsimp [p]; ring
    unfold Q_tri
    rw [hsum_p]
    linarith [hcross]

/-- **Theorem T01-J4 (Continuous Middle-Gap Collapse Breakdown Below `α_{N+1}`)**:
    For EVERY `N ≥ 1` and EVERY `0 ≤ α < chebyshevAlpha (N + 1)`, there exist valid parameters
    `0 < s, t ≤ 1` with `2t - 1 ≥ s` and `N*s ≤ 1 - t < (N+1)*s` AND an explicit Borel probability
    measure `μ ∈ P([0, 1])` (utilizing the middle gap `(1 - t, t)`) that STRICTLY beats EVERY
    probability vector on the two-sided graph `G_N(α)`! -/
theorem continuous_waterline_breakdown (N : ℕ) (hN : 1 ≤ N) (α : ℝ)
    (hα0 : 0 ≤ α) (hαlt : α < chebyshevAlpha (N + 1)) :
    ∃ (s t : ℝ) (μ : Measure ℝ),
      0 < s ∧ t ≤ 1 ∧ s ≤ 2 * t - 1 ∧
      (N : ℝ) * s ≤ 1 - t ∧ 1 - t < ((N + 1 : ℕ) : ℝ) * s ∧
      IsUnitIntervalProb μ ∧
      (∀ p q : Fin (N + 1) → ℝ,
        ∑ i : Fin (N + 1), p i + ∑ j : Fin (N + 1), q j = 1 →
        Q_tri N α p q < twoThresholdEnergy s t α μ) := by
  have hαL_pos : 0 < chebyshevAlpha (N + 1) := chebyshevAlpha_pos (N + 1)
  set δ : ℝ := (1 - α / chebyshevAlpha (N + 1)) / (2 * ((N + 1 : ℕ) : ℝ))
  have hδ_pos : 0 < δ := by
    have hlt1 : α / chebyshevAlpha (N + 1) < 1 := (div_lt_one hαL_pos).mpr hαlt
    have : 0 < 1 - α / chebyshevAlpha (N + 1) := by linarith
    dsimp [δ]; positivity
  obtain ⟨M0, hM0⟩ := exists_nat_gt (1 / δ)
  set M : ℕ := max M0 (2 * N + 3)
  have hM_ge : 2 * N + 3 ≤ M := le_max_right _ _
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_gt : 1 / δ < (M : ℝ) := lt_of_lt_of_le hM0 (by exact_mod_cast le_max_left M0 (2 * N + 3))
  have hinvM_lt : 1 / (M : ℝ) < δ := by
    rw [div_lt_iff₀ hM_pos]
    have h1 := (div_lt_iff₀ hδ_pos).mp hM_gt
    linarith
  set s : ℝ := 1 / (M : ℝ)
  set t : ℝ := 1 - ((N : ℝ) + 1 / 2) * s
  have hs : 0 < s := by dsimp [s]; positivity
  have ht1 : t ≤ 1 := by dsimp [t]; nlinarith
  have h2t : s ≤ 2 * t - 1 := by
    dsimp [t, s]
    have hM2 : (2 * (N : ℝ) + 2) ≤ (M : ℝ) := by exact_mod_cast (show 2 * N + 2 ≤ M by omega)
    rw [show 2 * (1 - ((N : ℝ) + 1 / 2) * (1 / (M : ℝ))) - 1 = 1 - (2 * (N : ℝ) + 1) / (M : ℝ) by ring]
    rw [le_sub_iff_add_le, ← add_div, div_le_one hM_pos]
    linarith
  have hNs : (N : ℝ) * s ≤ 1 - t := by dsimp [t]; nlinarith
  have hNs_lt : 1 - t < ((N + 1 : ℕ) : ℝ) * s := by dsimp [t]; push_cast; nlinarith
  -- Construct uniform atomic Borel probability measure on `{0, s, 2s, ..., (M-1)s} ⊆ [0, 1]`!
  let w : Fin M → ℝ := fun _ => 1 / (M : ℝ)
  let x : Fin M → ℝ := fun j => (j.val : ℝ) * s
  have hw : ∀ j, 0 ≤ w j := fun _ => by dsimp [w]; positivity
  have hsum_w : ∑ j : Fin M, w j = 1 := by
    dsimp [w]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hM_pos.ne']
  have hx : ∀ j : Fin M, x j ∈ Set.Icc (0 : ℝ) 1 := fun j => by
    dsimp [x, s]
    have hj : (j.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_of_lt j.isLt
    exact ⟨by positivity, by rw [mul_one_div, div_le_one hM_pos]; exact hj⟩
  let μ : Measure ℝ := atomicMeasure w x
  have hprob : IsUnitIntervalProb μ := atomicMeasure_isUnitIntervalProb w x hw hsum_w hx
  have hE_s : (μ.prod μ (distSet s)).toReal = 1 - 1 / (M : ℝ) := by
    dsimp [μ]
    rw [atomicMeasure_prod_apply w x hw hsum_w (measurableSet_distSet s)]
    have hterm : ∀ i j : Fin M,
        (if (x i, x j) ∈ distSet s then w i * w j else 0) =
        if i ≠ j then 1 / (M : ℝ) ^ 2 else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        have hnot : (x i, x i) ∉ distSet s := by
          simp only [distSet, Set.mem_ofPred_eq, sub_self, abs_zero, not_le]; exact hs
        simp [hnot]
      · have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hmem : (x i, x j) ∈ distSet s := by
          simp only [distSet, Set.mem_ofPred_eq, x]
          have h1 : (1 : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
            rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
            · have hsub : ((j.val - i.val : ℕ) : ℝ) = (j.val : ℝ) - (i.val : ℝ) := Nat.cast_sub (Nat.le_of_lt hlt)
              have hge : (1 : ℝ) ≤ ((j.val - i.val : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j.val - i.val by omega)
              rw [abs_of_neg (by linarith)]; linarith
            · have hsub : ((i.val - j.val : ℕ) : ℝ) = (i.val : ℝ) - (j.val : ℝ) := Nat.cast_sub (Nat.le_of_lt hgt)
              have hge : (1 : ℝ) ≤ ((i.val - j.val : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i.val - j.val by omega)
              rw [abs_of_pos (by linarith)]; linarith
          have hfac : |(i.val : ℝ) * s - (j.val : ℝ) * s| = |(i.val : ℝ) - (j.val : ℝ)| * s := by
            rw [← sub_mul, abs_mul, abs_of_pos hs]
          rw [hfac]; nlinarith
        simp only [hmem, hij, ne_eq, not_false_eq_true, ↓reduceIte, w]; ring
    simp_rw [hterm]
    have hrow : ∀ i : Fin M, (∑ j : Fin M, if i ≠ j then 1 / (M : ℝ) ^ 2 else 0) =
        ((M : ℝ) - 1) / (M : ℝ) ^ 2 := by
      intro i
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin M)) (fun _ => 1 / (M : ℝ) ^ 2) (Finset.mem_univ i)
      have heq1 : (∑ j : Fin M, if i ≠ j then 1 / (M : ℝ) ^ 2 else 0) =
          ∑ j ∈ Finset.univ.erase i, (1 / (M : ℝ) ^ 2) := by
        rw [← Finset.sum_filter]
        congr 1; ext j; simp [Finset.mem_erase, ne_comm]
      rw [← heq1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsplit
      field_simp [hM_pos.ne'] at hsplit ⊢; linarith
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hM_pos.ne']
  have hE_ge : 1 - 1 / (M : ℝ) ≤ twoThresholdEnergy s t α μ := by
    unfold twoThresholdEnergy
    rw [hE_s]
    have hnn : 0 ≤ α * (μ.prod μ (distSet t)).toReal := mul_nonneg hα0 ENNReal.toReal_nonneg
    linarith
  refine ⟨s, t, μ, hs, ht1, h2t, hNs, hNs_lt, hprob, ?_⟩
  intro p q hsum
  have hle := Q_tri_waterline_le N α hα0 hαlt.le p q
  dsimp only at hle
  rw [hsum, one_pow, mul_one] at hle
  linarith

/-- **Theorem T01-J5 (Sharpness Failure Below `α_3 = 2 cos(3π/7)` for ALL Even `N = 2r ≥ 4`)**:
    For EVERY `r ≥ 2` (`N = 2r ≥ 4`, `m = r + 1 ≥ 3`) and EVERY `0 < α < chebyshevAlpha 3`,
    there exists an explicit symmetric probability vector `p'` (constructed on `{0..r+2}`)
    with `Q_tri (2r) α p' p' > V_even_sym_ext (r+1) α`!
    This proves the one-sided failure bound: the even `(m+1, m+1)` symmetric phase CANNOT extend
    below `2 cos(3π/7) ≈ 0.445042` (note: the formalized full-support upper bound in `T01_CompleteExt`
    currently covers `[1/φ, 1)`). -/
theorem even_sym_ext_sharpness_below_alpha3 (r : ℕ) (hr : 2 ≤ r) (α : ℝ)
    (h0 : 0 < α) (hα3 : α < chebyshevAlpha 3) :
    ∃ p : Fin (2 * r + 1) → ℝ,
      (∀ i, 0 ≤ p i) ∧
      2 * ∑ i : Fin (2 * r + 1), p i = 1 ∧
      V_even_sym_ext (r + 1) α < Q_tri (2 * r) α p p := by
  obtain ⟨hcub, hα3_pos, hα3_lt1⟩ := chebyshevAlpha_three_cubic
  have h1 : α < 1 := lt_trans hα3 hα3_lt1
  have hpoly_pos : 0 < α ^ 3 - α ^ 2 - 2 * α + 1 := by
    set c3 := chebyshevAlpha 3
    have hfac : α ^ 3 - α ^ 2 - 2 * α + 1 =
        (α - c3) * (α ^ 2 + (c3 - 1) * α + (c3 ^ 2 - c3 - 2)) := by
      have hid : α ^ 3 - α ^ 2 - 2 * α + 1 -
          (α - c3) * (α ^ 2 + (c3 - 1) * α + (c3 ^ 2 - c3 - 2)) =
          c3 ^ 3 - c3 ^ 2 - 2 * c3 + 1 := by ring
      linarith [hid, hcub]
    have hneg1 : α - c3 < 0 := by linarith
    have hneg2 : α ^ 2 + (c3 - 1) * α + (c3 ^ 2 - c3 - 2) < 0 := by nlinarith
    rw [hfac]; exact mul_pos_of_neg_of_neg hneg1 hneg2
  have hm2 : 2 ≤ r + 1 := by omega
  set D1 : ℝ := (((r + 1 : ℕ) : ℝ) - 1) * α ^ 2 - (((r + 1 : ℕ) : ℝ) - 2) * α - (((r + 1 : ℕ) : ℝ) + 1)
  have hD1 : D1 < 0 := D1_neg (r + 1) hm2 α h0 h1
  have hnegD1 : 0 < -D1 := by linarith
  -- Base `(m+1, m+1)` KKT vector `p0`: `x0` on `{0..r-1}`, `x1` at `r`, `x2` at `r+1`:
  set x1 : ℝ := 1 / (2 * (-D1))
  set x0 : ℝ := (1 + α - α ^ 2) * x1
  set x2 : ℝ := (1 - α) * x1
  have hx1_pos : 0 < x1 := by dsimp [x1]; positivity
  have hx0_pos : 0 < x0 := by
    dsimp [x0]; have : 0 < 1 + α - α ^ 2 := by nlinarith
    positivity
  have hx2_pos : 0 < x2 := by
    dsimp [x2]
    have : 0 < 1 - α := by linarith
    positivity
  -- Exact gap `g := x2 - α * x0 = (α^3 - α^2 - 2α + 1) / (2 * (-D1)) > 0`:
  set g : ℝ := x2 - α * x0
  have hg_pos : 0 < g := by
    have heq : g = (α ^ 3 - α ^ 2 - 2 * α + 1) * x1 := by dsimp [g, x2, x0]; ring
    rw [heq]; positivity
  -- Perturbation `ε = g / 2`: clearly `0 < ε < x2` since `α * x0 > 0`!
  set ε : ℝ := g / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hε_lt : ε < x2 := by dsimp [ε, g]; nlinarith
  let idxR : Fin (2 * r + 1) := ⟨r, by omega⟩
  let idxR1 : Fin (2 * r + 1) := ⟨r + 1, by omega⟩
  let idxR2 : Fin (2 * r + 1) := ⟨r + 2, by omega⟩
  let p0 : Fin (2 * r + 1) → ℝ := fun i =>
    if i.val < r then x0 else if i.val = r then x1 else if i.val = r + 1 then x2 else 0
  let p : Fin (2 * r + 1) → ℝ := fun i =>
    if i.val < r then x0 else if i.val = r then x1
    else if i.val = r + 1 then x2 - ε else if i.val = r + 2 then ε else 0
  have hp_nn : ∀ i, 0 ≤ p i := fun i => by
    dsimp [p]; split_ifs <;> linarith
  -- Sum of `p` equals sum of `p0` = `1/2`!
  have hsum_p0 : ∑ i : Fin (2 * r + 1), p0 i = 1 / 2 := by
    have hsp : ∑ i : Fin (2 * r + 1), p0 i = (r : ℝ) * x0 + x1 + x2 := by
      have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * r + 1) => i.val < r) p0
      have hcard : (Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r)).card = r := by
        have hbij : (Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r)).card =
            (Finset.univ : Finset (Fin r)).card := by
          refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (congrArg (fun x : Fin r => x.val) h))
            (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        simpa using hbij
      have hc : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r), p0 i = (r : ℝ) * x0 := by
        have h1' : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r), p0 i =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r), x0 :=
          Finset.sum_congr rfl fun i hi => by dsimp [p0]; simp [(Finset.mem_filter.mp hi).2]
        rw [h1', Finset.sum_const, nsmul_eq_mul, hcard]
      have hrest : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => ¬ i.val < r), p0 i = x1 + x2 := by
        have h2 : Finset.univ.filter (fun i : Fin (2 * r + 1) => ¬ i.val < r) =
            insert idxR (insert idxR1 (Finset.univ.filter (fun i : Fin (2 * r + 1) => r + 1 < i.val))) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idxR, idxR1]; omega
        rw [h2, Finset.sum_insert (by simp [Fin.ext_iff, idxR, idxR1]),
            Finset.sum_insert (by simp [idxR1])]
        have ht0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => r + 1 < i.val), p0 i = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have := (Finset.mem_filter.mp hi).2
            dsimp [p0]; simp [show ¬ i.val < r by omega, show i.val ≠ r by omega, show i.val ≠ r + 1 by omega]
        have hR : p0 idxR = x1 := by dsimp [p0, idxR]; simp
        have hR1 : p0 idxR1 = x2 := by dsimp [p0, idxR1]; simp [show ¬ r + 1 < r by omega]
        linarith
      linarith
    rw [hsp]
    have hD1_eq : -D1 = (r : ℝ) * (1 + α - α ^ 2) + (2 - α) := by dsimp [D1]; push_cast; ring
    dsimp [x0, x2, x1]; rw [hD1_eq]; field_simp [show (r : ℝ) * (1 + α - α ^ 2) + (2 - α) ≠ 0 by linarith]
    ring
  have hp_eq_diff : ∀ i : Fin (2 * r + 1),
      p i = p0 i + (if i = idxR2 then ε else 0) - (if i = idxR1 then ε else 0) := by
    intro i
    dsimp [p, p0]
    by_cases hlt : i.val < r
    · have h1' : i ≠ idxR1 := fun h => by subst h; dsimp [idxR1] at hlt; omega
      have h2' : i ≠ idxR2 := fun h => by subst h; dsimp [idxR2] at hlt; omega
      simp [hlt, h1', h2']
    · by_cases hr0 : i.val = r
      · have h1' : i ≠ idxR1 := fun h => by subst h; dsimp [idxR1] at hr0; omega
        have h2' : i ≠ idxR2 := fun h => by subst h; dsimp [idxR2] at hr0; omega
        simp [hr0, h1', h2']
      · by_cases hr1 : i.val = r + 1
        · have h1' : i = idxR1 := Fin.ext hr1
          subst h1'
          have h2' : idxR1 ≠ idxR2 := fun h => by have := congrArg Fin.val h; dsimp [idxR1, idxR2] at this; omega
          simp only [idxR1, show ¬ r + 1 < r by omega, show r + 1 ≠ r by omega, h2', ↓reduceIte]; ring
        · by_cases hr2 : i.val = r + 2
          · have h2' : i = idxR2 := Fin.ext hr2
            subst h2'
            have h1' : idxR2 ≠ idxR1 := fun h => by have := congrArg Fin.val h; dsimp [idxR1, idxR2] at this; omega
            simp only [idxR2, show ¬ r + 2 < r by omega, show r + 2 ≠ r by omega, show r + 2 ≠ r + 1 by omega, h1', ↓reduceIte]; ring
          · have h1' : i ≠ idxR1 := fun h => hr1 (congrArg Fin.val h)
            have h2' : i ≠ idxR2 := fun h => hr2 (congrArg Fin.val h)
            simp [hlt, hr0, hr1, hr2, h1', h2']
  have hsum_p : ∑ i : Fin (2 * r + 1), p i = 1 / 2 := by
    simp_rw [hp_eq_diff, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    linarith [hsum_p0]
  -- Exact evaluation `Q_tri (2r) α p0 p0 = V_even_sym_ext (r+1) α`:
  have hQ0 : Q_tri (2 * r) α p0 p0 = V_even_sym_ext (r + 1) α := by
    have hcard : (Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r)).card = r := by
      have hbij : (Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r)).card =
          (Finset.univ : Finset (Fin r)).card := by
        refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (congrArg (fun x : Fin r => x.val) h))
          (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      simpa using hbij
    have hsp4 : ∀ f : Fin (2 * r + 1) → ℝ,
        (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r), f i) +
        f idxR + f idxR1 +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => r + 1 < i.val), f i) =
        ∑ i : Fin (2 * r + 1), f i := by
      intro f
      have h1' := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * r + 1) => i.val < r) f
      have h2' : Finset.univ.filter (fun i : Fin (2 * r + 1) => ¬ i.val < r) =
          insert idxR (insert idxR1 (Finset.univ.filter (fun i : Fin (2 * r + 1) => r + 1 < i.val))) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idxR, idxR1]; omega
      rw [h2', Finset.sum_insert (by simp [Fin.ext_iff, idxR, idxR1]),
          Finset.sum_insert (by simp [idxR1])] at h1'
      linarith
    have hp0_tail : ∀ i : Fin (2 * r + 1), r + 1 < i.val → p0 i = 0 := fun i hi => by
      dsimp [p0]; simp [show ¬ i.val < r by omega, show i.val ≠ r by omega, show i.val ≠ r + 1 by omega]
    have hp0_R : p0 idxR = x1 := by dsimp [p0, idxR]; simp
    have hp0_R1 : p0 idxR1 = x2 := by dsimp [p0, idxR1]; simp [show ¬ r + 1 < r by omega]
    have hp0_sq : ∑ i : Fin (2 * r + 1), (p0 i) ^ 2 = (r : ℝ) * x0 ^ 2 + x1 ^ 2 + x2 ^ 2 := by
      have h := hsp4 (fun i => (p0 i) ^ 2)
      have hc : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r), (p0 i) ^ 2 = (r : ℝ) * x0 ^ 2 := by
        have h1' : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r), (p0 i) ^ 2 =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r), x0 ^ 2 :=
          Finset.sum_congr rfl fun i hi => by dsimp [p0]; simp [(Finset.mem_filter.mp hi).2]
        rw [h1', Finset.sum_const, nsmul_eq_mul, hcard]
      have ht : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => r + 1 < i.val), (p0 i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hp0_tail i (Finset.mem_filter.mp hi).2]; ring
      rw [hc, ht, hp0_R, hp0_R1] at h; linarith
    have hp0_miss : ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
        (if 2 * r < i.val + j.val then p0 i * p0 j else 0) = 2 * x1 * x2 + x2 ^ 2 := by
      have h := hsp4 (fun i => ∑ j : Fin (2 * r + 1), if 2 * r < i.val + j.val then p0 i * p0 j else 0)
      have hc : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r),
          ∑ j : Fin (2 * r + 1), (if 2 * r < i.val + j.val then p0 i * p0 j else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => by
          have hilt := (Finset.mem_filter.mp hi).2
          by_cases hj : r + 1 < j.val
          · rw [hp0_tail j hj, mul_zero, ite_self]
          · simp [show ¬ (2 * r < i.val + j.val) by omega]
      have ht : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => r + 1 < i.val),
          ∑ j : Fin (2 * r + 1), (if 2 * r < i.val + j.val then p0 i * p0 j else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => by
          rw [hp0_tail i (Finset.mem_filter.mp hi).2, zero_mul, ite_self]
      have hR : ∑ j : Fin (2 * r + 1), (if 2 * r < idxR.val + j.val then p0 idxR * p0 j else 0) = x1 * x2 := by
        rw [Finset.sum_eq_single idxR1]
        · simp [idxR, idxR1, show 2 * r < r + (r + 1) by omega, hp0_R, hp0_R1]
        · intro j _ hne
          by_cases hj : r + 1 < j.val
          · rw [hp0_tail j hj, mul_zero, ite_self]
          · have : j.val ≠ r + 1 := fun h => hne (Fin.ext h)
            simp [idxR, show ¬ (2 * r < r + j.val) by omega]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      have hR1 : ∑ j : Fin (2 * r + 1), (if 2 * r < idxR1.val + j.val then p0 idxR1 * p0 j else 0) = x2 * x1 + x2 ^ 2 := by
        have hj := hsp4 (fun j => if 2 * r < idxR1.val + j.val then p0 idxR1 * p0 j else 0)
        have hjc : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => j.val < r),
            (if 2 * r < idxR1.val + j.val then p0 idxR1 * p0 j else 0) = 0 :=
          Finset.sum_eq_zero fun j hj' => by
            have := (Finset.mem_filter.mp hj').2
            simp [idxR1, show ¬ (2 * r < r + 1 + j.val) by omega]
        have hjt : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => r + 1 < j.val),
            (if 2 * r < idxR1.val + j.val then p0 idxR1 * p0 j else 0) = 0 :=
          Finset.sum_eq_zero fun j hj' => by rw [hp0_tail j (Finset.mem_filter.mp hj').2, mul_zero, ite_self]
        have hjR : (if 2 * r < idxR1.val + idxR.val then p0 idxR1 * p0 idxR else 0) = x2 * x1 := by
          simp [idxR, idxR1, show 2 * r < r + 1 + r by omega, hp0_R, hp0_R1]
        have hjR1 : (if 2 * r < idxR1.val + idxR1.val then p0 idxR1 * p0 idxR1 else 0) = x2 ^ 2 := by
          simp [idxR1, show 2 * r < r + 1 + (r + 1) by omega, hp0_R1, sq]
        linarith
      linarith
    have hp0_cross : ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
        (if i.val + j.val ≤ 2 * r then p0 i * p0 j else 0) = (1 / 2 : ℝ) ^ 2 - (2 * x1 * x2 + x2 ^ 2) := by
      have htot : (∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), if i.val + j.val ≤ 2 * r then p0 i * p0 j else 0) +
          (∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), if 2 * r < i.val + j.val then p0 i * p0 j else 0) =
          (∑ i : Fin (2 * r + 1), p0 i) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i.val + j.val ≤ 2 * r
        · simp [h, show ¬ (2 * r < i.val + j.val) by omega]
        · simp [h, show 2 * r < i.val + j.val by omega]
      rw [hsum_p0, hp0_miss] at htot; linarith
    have hQ0_eq6 : Q_tri (2 * r) α p0 p0 = Q_even6 r α ((r : ℝ) * x0) ((r : ℝ) * x0) x1 x1 x2 x2 := by
      unfold Q_tri Q_even6
      rw [hsum_p0, hp0_sq, hp0_cross]
      have hA_eq : (r : ℝ) * x0 + x1 + x2 = 1 / 2 := by
        have hD1_eq : -D1 = (r : ℝ) * (1 + α - α ^ 2) + (2 - α) := by dsimp [D1]; push_cast; ring
        dsimp [x0, x2, x1]; rw [hD1_eq]; field_simp [show (r : ℝ) * (1 + α - α ^ 2) + (2 - α) ≠ 0 by linarith]; ring
      have hr_ne : (r : ℝ) ≠ 0 := by positivity
      have hsq_id : (((r : ℝ) * x0) ^ 2 + ((r : ℝ) * x0) ^ 2) / (r : ℝ) = 2 * ((r : ℝ) * x0 ^ 2) := by
        field_simp [hr_ne]; ring
      have hcr_id : ((r : ℝ) * x0) * ((r : ℝ) * x0) + ((r : ℝ) * x0) * x1 + ((r : ℝ) * x0) * x2 +
          ((r : ℝ) * x0) * x1 + ((r : ℝ) * x0) * x2 + x1 * x1 =
          ((r : ℝ) * x0 + x1 + x2) ^ 2 - (2 * x1 * x2 + x2 ^ 2) := by ring
      have hS_eq' : (r : ℝ) * x0 + (r : ℝ) * x0 + x1 + x1 + x2 + x2 = 1 := by linarith [hA_eq]
      rw [hsq_id, hcr_id, hA_eq, hS_eq']; ring
    have hid := Q_even6_sym_identity r (by omega) α h0 h1 ((r : ℝ) * x0) ((r : ℝ) * x0) x1 x1 x2 x2
    dsimp only at hid
    have hS1 : (r : ℝ) * x0 + (r : ℝ) * x0 + (x1 + x1) + (x2 + x2) = 1 := by
      have hD1_eq : -D1 = (r : ℝ) * (1 + α - α ^ 2) + (2 - α) := by dsimp [D1]; push_cast; ring
      dsimp [x0, x2, x1]; rw [hD1_eq]; field_simp [show (r : ℝ) * (1 + α - α ^ 2) + (2 - α) ≠ 0 by linarith]; ring
    have hz1 : (2 - α) * ((r : ℝ) * x0 + (r : ℝ) * x0) - (r : ℝ) * (1 + α - α ^ 2) * (x1 + x1 + (x2 + x2)) = 0 := by
      dsimp [x0, x2]; ring
    have hz2 : (1 - α) * (x1 + x1) - (x2 + x2) = 0 := by dsimp [x2]; ring
    rw [hS1, one_pow, mul_one, hz1, hz2, sub_self, sub_self, sub_self] at hid
    simp only [add_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero] at hid
    linarith [hQ0_eq6, hid]
  -- Exact perturbation gain: `Q_tri (2r) α p p - Q_tri (2r) α p0 p0 = g^2 > 0`!
  have hsq_diff : ∑ i : Fin (2 * r + 1), (p i) ^ 2 - ∑ i : Fin (2 * r + 1), (p0 i) ^ 2 = 2 * ε ^ 2 - 2 * x2 * ε := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin (2 * r + 1), (p i) ^ 2 - (p0 i) ^ 2 =
        (if i = idxR1 then (x2 - ε) ^ 2 - x2 ^ 2 else 0) + (if i = idxR2 then ε ^ 2 else 0) := by
      intro i
      by_cases h1' : i = idxR1
      · subst h1'
        have hne : idxR1 ≠ idxR2 := fun h => by have := congrArg Fin.val h; dsimp [idxR1, idxR2] at this; omega
        simp only [hne, ↓reduceIte, add_zero, p, p0, idxR1, show ¬ r + 1 < r by omega, show r + 1 ≠ r by omega]
      · by_cases h2' : i = idxR2
        · subst h2'
          simp only [h1', ↓reduceIte, zero_add, p, p0, idxR2,
            show ¬ r + 2 < r by omega, show r + 2 ≠ r by omega, show r + 2 ≠ r + 1 by omega]
          ring
        · have heq : p i = p0 i := by rw [hp_eq_diff i]; simp [h1', h2']
          simp [h1', h2', heq]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hcross_diff :
      (∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), if i.val + j.val ≤ 2 * r then p i * p j else 0) -
      (∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), if i.val + j.val ≤ 2 * r then p0 i * p0 j else 0) =
      -2 * x0 * ε := by
    let Δ : Fin (2 * r + 1) → ℝ := fun i => (if i = idxR2 then ε else 0) - (if i = idxR1 then ε else 0)
    have hp_add : ∀ i, p i = p0 i + Δ i := fun i => by dsimp [Δ]; linarith [hp_eq_diff i]
    have hexp : ∀ i j : Fin (2 * r + 1),
        (if i.val + j.val ≤ 2 * r then p i * p j else 0) -
        (if i.val + j.val ≤ 2 * r then p0 i * p0 j else 0) =
        (if i.val + j.val ≤ 2 * r then Δ i * p0 j else 0) +
        (if i.val + j.val ≤ 2 * r then p0 i * Δ j else 0) +
        (if i.val + j.val ≤ 2 * r then Δ i * Δ j else 0) := by
      intro i j; by_cases h : i.val + j.val ≤ 2 * r
      · simp only [h, ↓reduceIte, hp_add]; ring
      · simp [h]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, hexp, Finset.sum_add_distrib]
    have hDD : ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
        (if i.val + j.val ≤ 2 * r then Δ i * Δ j else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        by_cases h1' : i = idxR1 ∨ i = idxR2
        · by_cases h2' : j = idxR1 ∨ j = idxR2
          · have hgt : ¬ (i.val + j.val ≤ 2 * r) := by
              rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl <;> dsimp [idxR1, idxR2] <;> omega
            simp [hgt]
          · have hΔ0 : Δ j = 0 := by
              push Not at h2'; dsimp [Δ]; simp [h2'.1, h2'.2]
            rw [hΔ0, mul_zero, ite_self]
        · have hΔ0 : Δ i = 0 := by
            push Not at h1'; dsimp [Δ]; simp [h1'.1, h1'.2]
          rw [hΔ0, zero_mul, ite_self]
    have hDp0 : ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
        (if i.val + j.val ≤ 2 * r then Δ i * p0 j else 0) = -x0 * ε := by
      have hsplit_i : ∀ i : Fin (2 * r + 1),
          (∑ j : Fin (2 * r + 1), if i.val + j.val ≤ 2 * r then Δ i * p0 j else 0) =
          (if i = idxR2 then ε * ∑ j : Fin (2 * r + 1), if r + 2 + j.val ≤ 2 * r then p0 j else 0 else 0) -
          (if i = idxR1 then ε * ∑ j : Fin (2 * r + 1), if r + 1 + j.val ≤ 2 * r then p0 j else 0 else 0) := by
        intro i
        by_cases h1' : i = idxR1
        · subst h1'
          have hne : idxR1 ≠ idxR2 := fun h => by have := congrArg Fin.val h; dsimp [idxR1, idxR2] at this; omega
          simp only [hne, ↓reduceIte, zero_sub, Δ, idxR1]
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        · by_cases h2' : i = idxR2
          · subst h2'
            simp only [h1', ↓reduceIte, sub_zero, Δ, idxR2]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          · have hΔ0 : Δ i = 0 := by dsimp [Δ]; simp [h1', h2']
            simp [h1', h2', hΔ0]
      simp_rw [hsplit_i, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      have hsub : (∑ j : Fin (2 * r + 1), if r + 1 + j.val ≤ 2 * r then p0 j else 0) -
          (∑ j : Fin (2 * r + 1), if r + 2 + j.val ≤ 2 * r then p0 j else 0) = x0 := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (⟨r - 1, by omega⟩ : Fin (2 * r + 1))]
        · simp [show r + 1 + (r - 1) ≤ 2 * r by omega, show ¬ (r + 2 + (r - 1) ≤ 2 * r) by omega, p0, show r - 1 < r by omega]
        · intro j _ hne
          have hjne : j.val ≠ r - 1 := fun h => hne (Fin.ext h)
          by_cases h : r + 2 + j.val ≤ 2 * r
          · simp [h, show r + 1 + j.val ≤ 2 * r by omega]
          · simp [h, show ¬ (r + 1 + j.val ≤ 2 * r) by omega]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      linear_combination -ε * hsub
    have hp0D : ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
        (if i.val + j.val ≤ 2 * r then p0 i * Δ j else 0) = -x0 * ε := by
      rw [Finset.sum_comm]
      have hsym : ∀ j i : Fin (2 * r + 1),
          (if i.val + j.val ≤ 2 * r then p0 i * Δ j else 0) =
          (if j.val + i.val ≤ 2 * r then Δ j * p0 i else 0) := by
        intro j i; rw [add_comm i.val j.val, mul_comm (p0 i) (Δ j)]
      simp_rw [hsym]; exact hDp0
    linarith
  have hQ_gain : Q_tri (2 * r) α p p - Q_tri (2 * r) α p0 p0 = g ^ 2 := by
    unfold Q_tri
    rw [hsum_p, hsum_p0]
    have hmul := congrArg (fun x => 2 * α * x) hcross_diff
    dsimp [ε, g] at hsq_diff hmul ⊢
    linarith
  exact ⟨p, hp_nn, by linarith, by linarith [hQ0, hQ_gain, sq_pos_of_pos hg_pos]⟩

/-- **Theorem T01-J6 (Sharpness Failure Below `φ_inv = α_2 = 2 cos(2π/5)` for ALL Odd `N = 2k - 1 ≥ 3`)**:
    For EVERY `r ≥ 1` (`k = r + 1 ≥ 2`, `N = 2r + 1 ≥ 3`) and EVERY `0 < α < φ_inv`,
    there exists an explicit symmetric probability vector `p'` (constructed on `{0..k+1}`)
    with `Q_tri (2r+1) α p' p' > V_sym (r+1) α`!
    This proves the one-sided failure bound: the odd `(k+1, k+1)` symmetric phase CANNOT extend
    below `1/φ = 2 cos(2π/5) ≈ 0.618034` (note: the formalized odd full-graph upper bound in
    `T01_CompleteExt` currently covers `[1, ∞)`). -/
theorem odd_sym_sharpness_below_phi_inv (r : ℕ) (hr : 1 ≤ r) (α : ℝ)
    (h0 : 0 < α) (hφ : α < φ_inv) :
    ∃ p : Fin (2 * r + 2) → ℝ,
      (∀ i, 0 ≤ p i) ∧
      2 * ∑ i : Fin (2 * r + 2), p i = 1 ∧
      V_sym (r + 1) α < Q_tri (2 * r + 1) α p p := by
  set k := r + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
  set D : ℝ := 2 * ((k : ℝ) * α + (k : ℝ) + 1)
  have hD : 0 < D := by dsimp [D]; positivity
  set x0 : ℝ := (α + 1) / D
  set x1 : ℝ := 1 / D
  have hquad_pos : 0 < 1 - α - α ^ 2 := by
    have hsq := φ_inv_sq
    have hpos := φ_inv_pos
    nlinarith
  set g : ℝ := x1 - α * x0
  have hg_pos : 0 < g := by
    have heq : g = (1 - α - α ^ 2) / D := by dsimp [g, x1, x0]; field_simp [hD.ne']; ring
    rw [heq]; positivity
  set ε : ℝ := g / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hε_lt : ε < x1 := by
    have hx0_pos : 0 < x0 := by dsimp [x0]; positivity
    dsimp [ε, g]; nlinarith
  let idxK : Fin (2 * r + 2) := ⟨r + 1, by omega⟩
  let idxK1 : Fin (2 * r + 2) := ⟨r + 2, by omega⟩
  let p0 : Fin (2 * r + 2) → ℝ := fun i =>
    if i.val < r + 1 then x0 else if i.val = r + 1 then x1 else 0
  let p : Fin (2 * r + 2) → ℝ := fun i =>
    if i.val < r + 1 then x0 else if i.val = r + 1 then x1 - ε
    else if i.val = r + 2 then ε else 0
  have hp_nn : ∀ i, 0 ≤ p i := fun i => by
    have hx0_nn : 0 ≤ x0 := by dsimp [x0]; positivity
    dsimp [p]; split_ifs <;> linarith
  have hcard : (Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1)).card = k := by
    have hbij : (Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1)).card =
        (Finset.univ : Finset (Fin (r + 1))).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (congrArg (fun x : Fin (r + 1) => x.val) h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    simpa [k] using hbij
  have hsum_p0 : ∑ i : Fin (2 * r + 2), p0 i = 1 / 2 := by
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * r + 2) => i.val < r + 1) p0
    have hc : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1), p0 i = (k : ℝ) * x0 := by
      have h1' : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1), p0 i =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1), x0 :=
        Finset.sum_congr rfl fun i hi => by dsimp [p0]; simp [(Finset.mem_filter.mp hi).2]
      rw [h1', Finset.sum_const, nsmul_eq_mul, hcard]
    have h2 : Finset.univ.filter (fun i : Fin (2 * r + 2) => ¬ i.val < r + 1) =
        insert idxK (Finset.univ.filter (fun i : Fin (2 * r + 2) => r + 1 < i.val)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idxK]; omega
    rw [h2, Finset.sum_insert (by simp [idxK])] at h1
    have ht0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => r + 1 < i.val), p0 i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have := (Finset.mem_filter.mp hi).2
        dsimp [p0]; simp [show ¬ i.val < r + 1 by omega, show i.val ≠ r + 1 by omega]
    have hK : p0 idxK = x1 := by dsimp [p0, idxK]; simp
    have htot : (k : ℝ) * x0 + x1 = 1 / 2 := by
      dsimp [x0, x1, D]; field_simp [hD.ne']
    linarith
  have hp_eq_diff : ∀ i : Fin (2 * r + 2),
      p i = p0 i + (if i = idxK1 then ε else 0) - (if i = idxK then ε else 0) := by
    intro i; dsimp [p, p0]
    by_cases hlt : i.val < r + 1
    · have h1' : i ≠ idxK := fun h => by subst h; dsimp [idxK] at hlt; omega
      have h2' : i ≠ idxK1 := fun h => by subst h; dsimp [idxK1] at hlt; omega
      simp [hlt, h1', h2']
    · by_cases hk0 : i.val = r + 1
      · have h1' : i = idxK := Fin.ext hk0
        subst h1'
        have h2' : idxK ≠ idxK1 := fun h => by have := congrArg Fin.val h; dsimp [idxK, idxK1] at this; omega
        simp only [idxK, show ¬ r + 1 < r + 1 by omega, h2', ↓reduceIte]; ring
      · by_cases hk1 : i.val = r + 2
        · have h2' : i = idxK1 := Fin.ext hk1
          subst h2'
          have h1' : idxK1 ≠ idxK := fun h => by have := congrArg Fin.val h; dsimp [idxK, idxK1] at this; omega
          simp only [idxK1, show ¬ r + 2 < r + 1 by omega, show r + 2 ≠ r + 1 by omega, h1', ↓reduceIte]; ring
        · have h1' : i ≠ idxK := fun h => hk0 (congrArg Fin.val h)
          have h2' : i ≠ idxK1 := fun h => hk1 (congrArg Fin.val h)
          simp [hlt, hk0, hk1, h1', h2']
  have hsum_p : ∑ i : Fin (2 * r + 2), p i = 1 / 2 := by
    simp_rw [hp_eq_diff, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    linarith [hsum_p0]
  -- Exact evaluation `Q_tri (2r+1) α p0 p0 = V_sym k α` using `Q_tri_odd_zero_tail_eq` + `Q_red6_sym_identity`!
  have hQ0 : Q_tri (2 * r + 1) α p0 p0 = V_sym k α := by
    have hp0_tail : ∀ i : Fin (2 * r + 2), r + 1 < i.val → p0 i = 0 := fun i hi => by
      dsimp [p0]; simp [show ¬ i.val < r + 1 by omega, show i.val ≠ r + 1 by omega]
    have hzt := Q_tri_odd_zero_tail_eq r α p0 p0 hp0_tail hp0_tail
    dsimp only at hzt
    have hA0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1), p0 i = (k : ℝ) * x0 := by
      have h1' : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1), p0 i =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1), x0 :=
        Finset.sum_congr rfl fun i hi => by dsimp [p0]; simp [(Finset.mem_filter.mp hi).2]
      rw [h1', Finset.sum_const, nsmul_eq_mul, hcard]
    have hA0_sq : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1), (p0 i) ^ 2 = (k : ℝ) * x0 ^ 2 := by
      have h1' : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1), (p0 i) ^ 2 =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1), x0 ^ 2 :=
        Finset.sum_congr rfl fun i hi => by dsimp [p0]; simp [(Finset.mem_filter.mp hi).2]
      rw [h1', Finset.sum_const, nsmul_eq_mul, hcard]
    have hK : p0 ⟨r + 1, by omega⟩ = x1 := by dsimp [p0]; simp
    rw [hA0, hA0_sq, hK] at hzt
    have hcs0 : (k : ℝ) * x0 ^ 2 - ((k : ℝ) * x0) ^ 2 / ((r + 1 : ℕ) : ℝ) = 0 := by
      dsimp [k]; field_simp [hk_pos.ne']; ring
    have hQ6_eq : Q_red6 k α ((k : ℝ) * x0) ((k : ℝ) * x0) x1 x1 0 0 = V_sym k α := by
      unfold Q_red6 V_sym
      dsimp [x0, x1, D]
      field_simp [hk_pos.ne', hD.ne']
      ring
    linarith [hzt, hcs0, hQ6_eq]
  -- Exact perturbation gain `Q_tri (2r+1) α p p - Q_tri (2r+1) α p0 p0 = g^2 > 0`!
  have hsq_diff : ∑ i : Fin (2 * r + 2), (p i) ^ 2 - ∑ i : Fin (2 * r + 2), (p0 i) ^ 2 = 2 * ε ^ 2 - 2 * x1 * ε := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin (2 * r + 2), (p i) ^ 2 - (p0 i) ^ 2 =
        (if i = idxK then (x1 - ε) ^ 2 - x1 ^ 2 else 0) + (if i = idxK1 then ε ^ 2 else 0) := by
      intro i
      by_cases h1' : i = idxK
      · subst h1'
        have hne : idxK ≠ idxK1 := fun h => by have := congrArg Fin.val h; dsimp [idxK, idxK1] at this; omega
        simp only [hne, ↓reduceIte, add_zero, p, p0, idxK, show ¬ r + 1 < r + 1 by omega]
      · by_cases h2' : i = idxK1
        · subst h2'
          simp only [h1', ↓reduceIte, zero_add, p, p0, idxK1,
            show ¬ r + 2 < r + 1 by omega, show r + 2 ≠ r + 1 by omega]
          ring
        · have heq : p i = p0 i := by rw [hp_eq_diff i]; simp [h1', h2']
          simp [h1', h2', heq]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hcross_diff :
      (∑ i : Fin (2 * r + 2), ∑ j : Fin (2 * r + 2), if i.val + j.val ≤ 2 * r + 1 then p i * p j else 0) -
      (∑ i : Fin (2 * r + 2), ∑ j : Fin (2 * r + 2), if i.val + j.val ≤ 2 * r + 1 then p0 i * p0 j else 0) =
      -2 * x0 * ε := by
    let Δ : Fin (2 * r + 2) → ℝ := fun i => (if i = idxK1 then ε else 0) - (if i = idxK then ε else 0)
    have hp_add : ∀ i, p i = p0 i + Δ i := fun i => by dsimp [Δ]; linarith [hp_eq_diff i]
    have hexp : ∀ i j : Fin (2 * r + 2),
        (if i.val + j.val ≤ 2 * r + 1 then p i * p j else 0) -
        (if i.val + j.val ≤ 2 * r + 1 then p0 i * p0 j else 0) =
        (if i.val + j.val ≤ 2 * r + 1 then Δ i * p0 j else 0) +
        (if i.val + j.val ≤ 2 * r + 1 then p0 i * Δ j else 0) +
        (if i.val + j.val ≤ 2 * r + 1 then Δ i * Δ j else 0) := by
      intro i j; by_cases h : i.val + j.val ≤ 2 * r + 1
      · simp only [h, ↓reduceIte, hp_add]; ring
      · simp [h]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, hexp, Finset.sum_add_distrib]
    have hDD : ∑ i : Fin (2 * r + 2), ∑ j : Fin (2 * r + 2),
        (if i.val + j.val ≤ 2 * r + 1 then Δ i * Δ j else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        by_cases h1' : i = idxK ∨ i = idxK1
        · by_cases h2' : j = idxK ∨ j = idxK1
          · have hgt : ¬ (i.val + j.val ≤ 2 * r + 1) := by
              rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl <;> dsimp [idxK, idxK1] <;> omega
            simp [hgt]
          · have hΔ0 : Δ j = 0 := by push Not at h2'; dsimp [Δ]; simp [h2'.1, h2'.2]
            rw [hΔ0, mul_zero, ite_self]
        · have hΔ0 : Δ i = 0 := by push Not at h1'; dsimp [Δ]; simp [h1'.1, h1'.2]
          rw [hΔ0, zero_mul, ite_self]
    have hDp0 : ∑ i : Fin (2 * r + 2), ∑ j : Fin (2 * r + 2),
        (if i.val + j.val ≤ 2 * r + 1 then Δ i * p0 j else 0) = -x0 * ε := by
      have hsplit_i : ∀ i : Fin (2 * r + 2),
          (∑ j : Fin (2 * r + 2), if i.val + j.val ≤ 2 * r + 1 then Δ i * p0 j else 0) =
          (if i = idxK1 then ε * ∑ j : Fin (2 * r + 2), if r + 2 + j.val ≤ 2 * r + 1 then p0 j else 0 else 0) -
          (if i = idxK then ε * ∑ j : Fin (2 * r + 2), if r + 1 + j.val ≤ 2 * r + 1 then p0 j else 0 else 0) := by
        intro i
        by_cases h1' : i = idxK
        · subst h1'
          have hne : idxK ≠ idxK1 := fun h => by have := congrArg Fin.val h; dsimp [idxK, idxK1] at this; omega
          simp only [hne, ↓reduceIte, zero_sub, Δ, idxK]
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        · by_cases h2' : i = idxK1
          · subst h2'
            simp only [h1', ↓reduceIte, sub_zero, Δ, idxK1]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          · have hΔ0 : Δ i = 0 := by dsimp [Δ]; simp [h1', h2']
            simp [h1', h2', hΔ0]
      simp_rw [hsplit_i, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      have hsub : (∑ j : Fin (2 * r + 2), if r + 1 + j.val ≤ 2 * r + 1 then p0 j else 0) -
          (∑ j : Fin (2 * r + 2), if r + 2 + j.val ≤ 2 * r + 1 then p0 j else 0) = x0 := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (⟨r, by omega⟩ : Fin (2 * r + 2))]
        · simp [show r + 1 + r ≤ 2 * r + 1 by omega, show ¬ (r + 2 + r ≤ 2 * r + 1) by omega, p0]
        · intro j _ hne
          have hjne : j.val ≠ r := fun h => hne (Fin.ext h)
          by_cases h : r + 2 + j.val ≤ 2 * r + 1
          · simp [h, show r + 1 + j.val ≤ 2 * r + 1 by omega]
          · simp [h, show ¬ (r + 1 + j.val ≤ 2 * r + 1) by omega]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      nlinarith
    have hp0D : ∑ i : Fin (2 * r + 2), ∑ j : Fin (2 * r + 2),
        (if i.val + j.val ≤ 2 * r + 1 then p0 i * Δ j else 0) = -x0 * ε := by
      rw [Finset.sum_comm]
      have hsym : ∀ j i : Fin (2 * r + 2),
          (if i.val + j.val ≤ 2 * r + 1 then p0 i * Δ j else 0) =
          (if j.val + i.val ≤ 2 * r + 1 then Δ j * p0 i else 0) := by
        intro j i; rw [add_comm i.val j.val, mul_comm (p0 i) (Δ j)]
      simp_rw [hsym]; exact hDp0
    linarith
  have hQ_gain : Q_tri (2 * r + 1) α p p - Q_tri (2 * r + 1) α p0 p0 = g ^ 2 := by
    unfold Q_tri
    rw [hsum_p, hsum_p0]
    have hmul := congrArg (fun x => 2 * α * x) hcross_diff
    dsimp [ε, g] at hsq_diff hmul ⊢
    linarith
  exact ⟨p, hp_nn, by linarith, by nlinarith [hQ0, hQ_gain, sq_pos_of_pos hg_pos]⟩

end TheoremataNoctis.T01
