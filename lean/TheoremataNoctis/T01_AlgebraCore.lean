import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Theoremata Noctis — T01 (Algebraic Core)
## Parity-Driven Spontaneous Symmetry Breaking & Re-Entrant Bubble Theorem
## for Two-Threshold Distance Energies on the Triangular Threshold Graph `G_N(α)`

All theorems in this module are proved cleanly with `0 sorry` and standard axioms only.
-/

namespace TheoremataNoctis.T01

open scoped BigOperators

/-! ### 0. Core Definitions and Elementary Cauchy-Schwarz -/

/-- Golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def φ_golden : ℝ := (1 + Real.sqrt 5) / 2

/-- Universal odd-index metallic-ratio critical threshold `α_c(k) = (1 + √(1 + 4/k)) / 2`. -/
noncomputable def α_crit (k : ℕ) : ℝ := (1 + Real.sqrt (1 + 4 / (k : ℝ))) / 2

/-- Exact value of the balanced symmetric `(m, m)` state on `G_{2m-2}(α)`. -/
noncomputable def V_even (m : ℕ) (α : ℝ) : ℝ := 1 - 1 / (2 * (m : ℝ)) + α / 2

/-- Exact value of the symmetric `(k+1, k+1)` core state on `G_{2k-1}(α)`. -/
noncomputable def V_sym (k : ℕ) (α : ℝ) : ℝ :=
  ((k : ℝ) * α ^ 2 + 3 * (k : ℝ) * α + 2 * (k : ℝ) + 1) / (2 * ((k : ℝ) * α + (k : ℝ) + 1))

/-- Exact value of the asymmetric `(k+1, k)` core state on `G_{2k-1}(α)`. -/
noncomputable def V_asym (k : ℕ) (α : ℝ) : ℝ :=
  (k : ℝ) * (((k : ℝ) + 1) * α ^ 2 + 2 * ((k : ℝ) + 1) * α + 2) /
    (2 * (k : ℝ) * ((k : ℝ) + 1) * α + 2 * (k : ℝ) + 1)

/-- Triangular threshold graph quadratic energy `Q_N(p, q; α)` on `Fin (N + 1) × Fin (N + 1)`. -/
def Q_tri (N : ℕ) (α : ℝ) (p q : Fin (N + 1) → ℝ) : ℝ :=
  (∑ i : Fin (N + 1), p i + ∑ j : Fin (N + 1), q j) ^ 2
    - ∑ i : Fin (N + 1), (p i) ^ 2
    - ∑ j : Fin (N + 1), (q j) ^ 2
    + 2 * α * ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if i.val + j.val ≤ N then p i * q j else 0

/-- Elementary Cauchy-Schwarz inequality on a finite index set. -/
lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * ∑ j ∈ s, f j + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      calc
        ∑ j ∈ s, (f i - f j) ^ 2
            = ∑ j ∈ s, ((f i) ^ 2 - 2 * f i * f j + (f j) ^ 2) := by
              refine Finset.sum_congr rfl fun j _ => ?_; ring
        _ = (∑ _j ∈ s, (f i) ^ 2) - (∑ j ∈ s, 2 * f i * f j) + ∑ j ∈ s, (f j) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℝ) * (f i) ^ 2 - 2 * f i * ∑ j ∈ s, f j + ∑ j ∈ s, (f j) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    calc
      ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2
          = ∑ i ∈ s, ((s.card : ℝ) * (f i) ^ 2 - 2 * f i * ∑ j ∈ s, f j + ∑ j ∈ s, (f j) ^ 2) :=
            Finset.sum_congr rfl h1
      _ = (∑ i ∈ s, (s.card : ℝ) * (f i) ^ 2)
            - (∑ i ∈ s, 2 * f i * ∑ j ∈ s, f j)
            + (∑ _i ∈ s, ∑ j ∈ s, (f j) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (s.card : ℝ) * (∑ i ∈ s, (f i) ^ 2)
            - 2 * (∑ i ∈ s, f i) * (∑ j ∈ s, f j)
            + (s.card : ℝ) * (∑ j ∈ s, (f j) ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            have hmid : ∑ i ∈ s, 2 * f i * ∑ j ∈ s, f j = 2 * (∑ i ∈ s, f i) * ∑ j ∈ s, f j := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
            rw [hmid]
      _ = 2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by ring
  linarith

lemma α_crit_one : α_crit 1 = φ_golden := by
  unfold α_crit φ_golden
  norm_num

lemma φ_golden_sq : φ_golden ^ 2 = φ_golden + 1 := by
  unfold φ_golden
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma φ_golden_gt_one : 1 < φ_golden := by
  unfold φ_golden
  have : (1 : ℝ) < Real.sqrt 5 := by
    calc (1 : ℝ) = Real.sqrt 1 := by norm_num
    _ < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma φ_golden_pos : 0 < φ_golden := lt_trans zero_lt_one φ_golden_gt_one

lemma α_crit_quad (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * (α_crit k) ^ 2 - (k : ℝ) * (α_crit k) - 1 = 0 := by
  unfold α_crit
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnonneg : 0 ≤ 1 + 4 / (k : ℝ) := by positivity
  have hsq : (Real.sqrt (1 + 4 / (k : ℝ))) ^ 2 = 1 + 4 / (k : ℝ) := Real.sq_sqrt hnonneg
  field_simp [hkpos.ne'] at hsq ⊢
  nlinarith

lemma α_crit_gt_one (k : ℕ) (hk : 1 ≤ k) : 1 < α_crit k := by
  unfold α_crit
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 : (1 : ℝ) < Real.sqrt (1 + 4 / (k : ℝ)) := by
    have : (1 : ℝ) < 1 + 4 / (k : ℝ) := by
      have : 0 < 4 / (k : ℝ) := by positivity
      linarith
    calc (1 : ℝ) = Real.sqrt 1 := by norm_num
    _ < Real.sqrt (1 + 4 / (k : ℝ)) := Real.sqrt_lt_sqrt (by norm_num) this
  linarith

lemma quad_sign_iff_α_crit (k : ℕ) (hk : 1 ≤ k) (α : ℝ) (hα : 0 ≤ α) :
    ((k : ℝ) * α ^ 2 - (k : ℝ) * α - 1 ≤ 0 ↔ α ≤ α_crit k) ∧
    (0 ≤ (k : ℝ) * α ^ 2 - (k : ℝ) * α - 1 ↔ α_crit k ≤ α) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hroot := α_crit_quad k hk
  have hcrit_gt1 := α_crit_gt_one k hk
  have hfact :
      (k : ℝ) * α ^ 2 - (k : ℝ) * α - 1 =
        (α - α_crit k) * ((k : ℝ) * (α + (α_crit k - 1))) := by
    nlinarith [hroot]
  have hpos2 : 0 < (k : ℝ) * (α + (α_crit k - 1)) := by
    have : 0 < α + (α_crit k - 1) := by linarith
    positivity
  constructor
  · rw [hfact]
    constructor
    · intro hle
      by_contra hlt
      have hlt' : α_crit k < α := lt_of_not_ge hlt
      have : 0 < (α - α_crit k) * ((k : ℝ) * (α + (α_crit k - 1))) :=
        mul_pos (by linarith) hpos2
      linarith
    · intro hle
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos2.le
  · rw [hfact]
    constructor
    · intro hge
      by_contra hlt
      have hlt' : α < α_crit k := lt_of_not_ge hlt
      have : (α - α_crit k) * ((k : ℝ) * (α + (α_crit k - 1))) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) hpos2
      linarith
    · intro hge
      exact mul_nonneg (by linarith) hpos2.le

/-! ### 1. Theorem 2 (Algebraic Book Proof): Even `N = 2r` (`m = r + 1`) Permanent Symmetry Locking -/

/-- Exact `2(r+1)`-term Cauchy-Schwarz pairing proof:
    for every `r : ℕ` (so even `N = 2r`, `m = r + 1 ≥ 1`), every `α ≥ 1`, and nonnegative
    `p, q : Fin (2r + 1) → ℝ` with total mass `S`,
    `Q_tri (2r) α p q ≤ V_even (r + 1) α * S^2`. -/
theorem Q_tri_even_le (r : ℕ) (α : ℝ) (hα : 1 ≤ α)
    (p q : Fin (2 * r + 1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) :
    Q_tri (2 * r) α p q ≤
      V_even (r + 1) α * (∑ i : Fin (2 * r + 1), p i + ∑ j : Fin (2 * r + 1), q j) ^ 2 := by
  set L : ℝ := ∑ i : Fin (2 * r + 1), p i
  set R : ℝ := ∑ j : Fin (2 * r + 1), q j
  set S : ℝ := L + R
  have hsplit :
      (∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
          if i.val + j.val ≤ 2 * r then p i * q j else 0) +
      (∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
          if 2 * r < i.val + j.val then p i * q j else 0) = L * R := by
    calc
      _ = ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
            ((if i.val + j.val ≤ 2 * r then p i * q j else 0) +
             (if 2 * r < i.val + j.val then p i * q j else 0)) := by
            simp only [Finset.sum_add_distrib]
      _ = ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), p i * q j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            by_cases h : i.val + j.val ≤ 2 * r
            · have h2 : ¬ (2 * r < i.val + j.val) := by omega
              simp [h, h2]
            · have h2 : 2 * r < i.val + j.val := by omega
              simp [h, h2]
      _ = L * R := by
            dsimp [L, R]
            rw [Finset.sum_mul_sum]
  set M_miss : ℝ := ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
      if 2 * r < i.val + j.val then p i * q j else 0
  have hM_ge :
      ∑ i : Fin (2 * r + 1),
          (if h : 1 ≤ i.val then p i * q ⟨2 * r + 1 - i.val, by omega⟩ else 0) ≤ M_miss := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : 1 ≤ i.val
    · simp only [h, ↓reduceDIte]
      let j0 : Fin (2 * r + 1) := ⟨2 * r + 1 - i.val, by omega⟩
      have hj0_gt : 2 * r < i.val + j0.val := by dsimp [j0]; omega
      have hterm : (if 2 * r < i.val + j0.val then p i * q j0 else 0) = p i * q j0 :=
        ite_eq_left_iff.mpr fun hnot => absurd hj0_gt hnot
      rw [← hterm]
      exact Finset.single_le_sum
        (f := fun j : Fin (2 * r + 1) => if 2 * r < i.val + j.val then p i * q j else 0)
        (fun j _ => by by_cases hj : 2 * r < i.val + j.val <;> simp [hj, mul_nonneg (hp i) (hq j)])
        (Finset.mem_univ j0)
    · simp only [h, ↓reduceDIte]
      exact Finset.sum_nonneg fun j _ => by
        by_cases hj : 2 * r < i.val + j.val <;> simp [hj, mul_nonneg (hp i) (hq j)]
  let f : Fin (2 * r + 2) → ℝ := fun idx =>
    if h0 : idx.val = 0 then p ⟨0, by omega⟩
    else if hlast : idx.val = 2 * r + 1 then q ⟨0, by omega⟩
    else p ⟨idx.val, by omega⟩ + q ⟨2 * r + 1 - idx.val, by omega⟩
  let rev : Fin (2 * r + 1) ≃ Fin (2 * r + 1) :=
    { toFun := fun i => if h : i.val = 0 then ⟨0, by omega⟩ else ⟨2 * r + 1 - i.val, by omega⟩
      invFun := fun i => if h : i.val = 0 then ⟨0, by omega⟩ else ⟨2 * r + 1 - i.val, by omega⟩
      left_inv := fun i => by
        ext; dsimp
        by_cases h0 : i.val = 0
        · simp [h0]
        · have hne : 2 * r + 1 - i.val ≠ 0 := by omega
          simp [h0, hne]; omega
      right_inv := fun i => by
        ext; dsimp
        by_cases h0 : i.val = 0
        · simp [h0]
        · have hne : 2 * r + 1 - i.val ≠ 0 := by omega
          simp [h0, hne]; omega }
  have hsum_f : ∑ idx : Fin (2 * r + 2), f idx = S := by
    have hq_rev : ∑ i : Fin (2 * r + 1), q (rev i) = R := Equiv.sum_comp rev q
    rw [Fin.sum_univ_castSucc]
    have hlast_f : f (Fin.last (2 * r + 1)) = q ⟨0, by omega⟩ := by simp [f]
    rw [hlast_f]
    have hcast_f : ∀ i : Fin (2 * r + 1),
        f i.castSucc = p i + (if i.val = 0 then 0 else q (rev i)) := by
      intro i
      have hne : i.val ≠ 2 * r + 1 := by omega
      by_cases h0 : i.val = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
        dsimp [f]; simp [hi0]
      · have hrev_ne : rev i = ⟨2 * r + 1 - i.val, by omega⟩ := by
          change (if h : i.val = 0 then (⟨0, by omega⟩ : Fin (2 * r + 1))
            else ⟨2 * r + 1 - i.val, by omega⟩) = _
          simp only [h0, ↓reduceDIte]
        rw [hrev_ne]
        dsimp [f]
        simp only [h0, hne, ↓reduceDIte, ↓reduceIte]
    simp_rw [hcast_f]
    rw [Finset.sum_add_distrib]
    have hq_split :
        (∑ i : Fin (2 * r + 1), if i.val = 0 then (0 : ℝ) else q (rev i)) + q ⟨0, by omega⟩ =
          ∑ i : Fin (2 * r + 1), q (rev i) := by
      have h0_mem : (⟨0, by omega⟩ : Fin (2 * r + 1)) ∈ Finset.univ := Finset.mem_univ _
      have hrev0 : rev ⟨0, by omega⟩ = ⟨0, by omega⟩ := by ext; simp [rev]
      have hsum_er :
          ∑ i : Fin (2 * r + 1), (if i.val = 0 then (0 : ℝ) else q (rev i)) =
            ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, q (rev i) := by
        rw [← Finset.add_sum_erase _ _ h0_mem]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp [hne]
      rw [hsum_er, add_comm]
      calc q ⟨0, by omega⟩ + ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, q (rev i)
          = q (rev ⟨0, by omega⟩) + ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, q (rev i) := by rw [hrev0]
        _ = ∑ i : Fin (2 * r + 1), q (rev i) := Finset.add_sum_erase _ (fun i => q (rev i)) h0_mem
    linarith [hq_rev, hq_split]
  have hsum_f_sq :
      ∑ idx : Fin (2 * r + 2), (f idx) ^ 2 =
        (∑ i : Fin (2 * r + 1), (p i) ^ 2) +
        (∑ j : Fin (2 * r + 1), (q j) ^ 2) +
        2 * ∑ i : Fin (2 * r + 1),
          (if h : 1 ≤ i.val then p i * q ⟨2 * r + 1 - i.val, by omega⟩ else 0) := by
    have hq2_rev : ∑ i : Fin (2 * r + 1), (q (rev i)) ^ 2 = ∑ j : Fin (2 * r + 1), (q j) ^ 2 :=
      Equiv.sum_comp rev (fun j => (q j) ^ 2)
    rw [Fin.sum_univ_castSucc]
    have hlast_f : (f (Fin.last (2 * r + 1))) ^ 2 = (q ⟨0, by omega⟩) ^ 2 := by simp [f]
    rw [hlast_f]
    have hcast_sq : ∀ i : Fin (2 * r + 1),
        (f i.castSucc) ^ 2 =
          (p i) ^ 2 + (if i.val = 0 then (0 : ℝ) else (q (rev i)) ^ 2) +
          2 * (if h : 1 ≤ i.val then p i * q ⟨2 * r + 1 - i.val, by omega⟩ else 0) := by
      intro i
      have hne : i.val ≠ 2 * r + 1 := by omega
      by_cases h0 : i.val = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
        dsimp [f]; simp [hi0]
      · have h1 : 1 ≤ i.val := by omega
        have hrev_ne : rev i = ⟨2 * r + 1 - i.val, by omega⟩ := by
          change (if h : i.val = 0 then (⟨0, by omega⟩ : Fin (2 * r + 1))
            else ⟨2 * r + 1 - i.val, by omega⟩) = _
          simp only [h0, ↓reduceDIte]
        rw [hrev_ne]
        dsimp [f]
        simp only [h0, h1, hne, ↓reduceDIte, ↓reduceIte]
        ring
    simp_rw [hcast_sq]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hq2_split :
        (∑ i : Fin (2 * r + 1), if i.val = 0 then (0 : ℝ) else (q (rev i)) ^ 2) +
          (q ⟨0, by omega⟩) ^ 2 = ∑ i : Fin (2 * r + 1), (q (rev i)) ^ 2 := by
      have h0_mem : (⟨0, by omega⟩ : Fin (2 * r + 1)) ∈ Finset.univ := Finset.mem_univ _
      have hrev0 : rev ⟨0, by omega⟩ = ⟨0, by omega⟩ := by ext; simp [rev]
      have hsum_er :
          ∑ i : Fin (2 * r + 1), (if i.val = 0 then (0 : ℝ) else (q (rev i)) ^ 2) =
            ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, (q (rev i)) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ h0_mem]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp [hne]
      rw [hsum_er, add_comm]
      calc (q ⟨0, by omega⟩) ^ 2 + ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, (q (rev i)) ^ 2
          = (q (rev ⟨0, by omega⟩)) ^ 2 + ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, (q (rev i)) ^ 2 := by rw [hrev0]
        _ = ∑ i : Fin (2 * r + 1), (q (rev i)) ^ 2 := Finset.add_sum_erase _ (fun i => (q (rev i)) ^ 2) h0_mem
    linarith [hq2_rev, hq2_split]
  have hcs := sq_sum_le_card_mul_sum_sq Finset.univ f
  rw [Finset.card_univ, Fintype.card_fin, hsum_f, hsum_f_sq] at hcs
  have hM_nonneg : 0 ≤ M_miss :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      by_cases hj : 2 * r < i.val + j.val <;> simp [hj, mul_nonneg (hp i) (hq j)]
  have h2m_pos : (0 : ℝ) < 2 * ((r + 1 : ℕ) : ℝ) := by positivity
  have hcast_card : ((2 * r + 2 : ℕ) : ℝ) = 2 * ((r + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast_card] at hcs
  have hdiag_bound :
      S ^ 2 / (2 * ((r + 1 : ℕ) : ℝ)) ≤
        (∑ i : Fin (2 * r + 1), (p i) ^ 2) +
        (∑ j : Fin (2 * r + 1), (q j) ^ 2) + 2 * α * M_miss := by
    have h1 : S ^ 2 / (2 * ((r + 1 : ℕ) : ℝ)) ≤
        (∑ i : Fin (2 * r + 1), (p i) ^ 2) +
        (∑ j : Fin (2 * r + 1), (q j) ^ 2) +
        2 * ∑ i : Fin (2 * r + 1),
          (if h : 1 ≤ i.val then p i * q ⟨2 * r + 1 - i.val, by omega⟩ else 0) :=
      (div_le_iff₀ h2m_pos).mpr (by linarith)
    have hαM : 2 * M_miss ≤ 2 * α * M_miss := by nlinarith
    linarith
  unfold Q_tri V_even
  have hLR : 2 * α * (L * R) ≤ (α / 2) * S ^ 2 := by
    have hsq : 0 ≤ (L - R) ^ 2 := sq_nonneg _
    have : 4 * (L * R) ≤ S ^ 2 := by dsimp [S]; nlinarith
    nlinarith
  have hsum_le :
      (∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
        if i.val + j.val ≤ 2 * r then p i * q j else 0) = L * R - M_miss := by
    linarith [hsplit]
  rw [hsum_le]
  have hgoal_eq : (1 - 1 / (2 * ((r + 1 : ℕ) : ℝ)) + α / 2) * S ^ 2 =
      S ^ 2 - S ^ 2 / (2 * ((r + 1 : ℕ) : ℝ)) + (α / 2) * S ^ 2 := by ring
  rw [show ∑ i : Fin (2 * r + 1), p i + ∑ j : Fin (2 * r + 1), q j = S from rfl]
  rw [hgoal_eq]
  linarith

/-- Attainment of `V_even (r + 1) α` by the symmetric uniform `2(r + 1)`-atom state on `G_{2r}(α)`. -/
theorem Q_tri_even_attained (r : ℕ) (α : ℝ) :
    let w : Fin (2 * r + 1) → ℝ := fun i => if i.val < r + 1 then 1 / (2 * ((r + 1 : ℕ) : ℝ)) else 0
    (∀ i, 0 ≤ w i) ∧
    (∑ i : Fin (2 * r + 1), w i + ∑ j : Fin (2 * r + 1), w j = 1) ∧
    Q_tri (2 * r) α w w = V_even (r + 1) α := by
  intro w
  have hm_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hw_nonneg : ∀ i : Fin (2 * r + 1), 0 ≤ w i := by
    intro i; dsimp [w]; split_ifs <;> positivity
  have hcard_lt : (Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r + 1)).card = r + 1 := by
    have hsub : Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r + 1) =
        Finset.univ.image (fun j : Fin (r + 1) => (⟨j.val, by omega⟩ : Fin (2 * r + 1))) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
    rw [hsub, Finset.card_image_of_injective]
    · simp
    · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
  have hsum_w : ∑ i : Fin (2 * r + 1), w i = 1 / 2 := by
    dsimp [w]
    rw [← Finset.sum_filter, Finset.sum_const, hcard_lt, nsmul_eq_mul]
    field_simp [hm_pos.ne']
  have hsum_w2 : ∑ i : Fin (2 * r + 1), (w i) ^ 2 = 1 / (4 * ((r + 1 : ℕ) : ℝ)) := by
    have hsq : ∀ i : Fin (2 * r + 1),
        (w i) ^ 2 = if i.val < r + 1 then (1 / (2 * ((r + 1 : ℕ) : ℝ))) ^ 2 else 0 := by
      intro i; dsimp [w]; split_ifs <;> simp
    simp_rw [hsq]
    rw [← Finset.sum_filter, Finset.sum_const, hcard_lt, nsmul_eq_mul]
    field_simp [hm_pos.ne']
    ring
  have hcross :
      ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
        (if i.val + j.val ≤ 2 * r then w i * w j else 0) = 1 / 4 := by
    have hterm : ∀ i j : Fin (2 * r + 1),
        (if i.val + j.val ≤ 2 * r then w i * w j else 0) = w i * w j := by
      intro i j
      by_cases h : i.val + j.val ≤ 2 * r
      · simp [h]
      · simp only [h, ↓reduceIte]
        dsimp [w]
        by_cases hi : i.val < r + 1
        · have hj : ¬ (j.val < r + 1) := by omega
          simp [hi, hj]
        · simp [hi]
    simp_rw [hterm]
    rw [← Finset.sum_mul_sum, hsum_w]
    norm_num
  refine ⟨hw_nonneg, by linarith, ?_⟩
  unfold Q_tri V_even
  rw [hsum_w, hsum_w2, hcross]
  field_simp [hm_pos.ne']
  ring

/-! ### 2. Theorem 4 (General Odd Core `k ≥ 1`): Exact 3-Square & 2-Square+Cross Book Proofs -/

/-- Four-block quadratic energy `Q_core k α A B a b` representing `k` core vertices on each side
    (total masses `A, B`) plus the single boundary pair `(a, b)` missing only `(a, b)`. -/
noncomputable def Q_core (k : ℕ) (α A B a b : ℝ) : ℝ :=
  (A + B + a + b) ^ 2 - A ^ 2 / (k : ℝ) - B ^ 2 / (k : ℝ) - a ^ 2 - b ^ 2 +
    2 * α * (A * B + A * b + B * a)

/-- Exact 3-square identity for the symmetric phase (ALL `k ≥ 1`, `α ≥ 0`). -/
theorem Q_core_odd_sym_identity (k : ℕ) (hk : 1 ≤ k) (α : ℝ) (hα : 0 ≤ α) (A B a b : ℝ) :
    2 * (k : ℝ) * ((k : ℝ) * α + 1) * ((k : ℝ) * α + (k : ℝ) + 1) *
        (V_sym k α * (A + B + a + b) ^ 2 - Q_core k α A B a b) =
      ((k : ℝ) * α + 1) * (A + B - (k : ℝ) * (α + 1) * (a + b)) ^ 2 +
      ((k : ℝ) * α + (k : ℝ) + 1) * (((k : ℝ) * α + 1) * (A - B) + (k : ℝ) * α * (a - b)) ^ 2 +
      (k : ℝ) * ((k : ℝ) * α + (k : ℝ) + 1) * (1 + (k : ℝ) * α - (k : ℝ) * α ^ 2) * (a - b) ^ 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hden : (0 : ℝ) < (k : ℝ) * α + (k : ℝ) + 1 := by positivity
  unfold V_sym Q_core
  field_simp [hkpos.ne', hden.ne']
  ring

/-- Upper bound for `Q_core k α` in the symmetric phase `0 ≤ α ≤ α_crit k` (ALL `k ≥ 1`). -/
theorem Q_core_odd_sym_le (k : ℕ) (hk : 1 ≤ k) (α : ℝ) (hα0 : 0 ≤ α) (hαc : α ≤ α_crit k)
    (A B a b : ℝ) :
    Q_core k α A B a b ≤ V_sym k α * (A + B + a + b) ^ 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hq := (quad_sign_iff_α_crit k hk α hα0).1.mpr hαc
  have hid := Q_core_odd_sym_identity k hk α hα0 A B a b
  have h1 : 0 < (k : ℝ) * α + 1 := by positivity
  have h2 : 0 < (k : ℝ) * α + (k : ℝ) + 1 := by positivity
  have hcoeff : 0 ≤ 1 + (k : ℝ) * α - (k : ℝ) * α ^ 2 := by linarith
  have hrhs : 0 ≤
      ((k : ℝ) * α + 1) * (A + B - (k : ℝ) * (α + 1) * (a + b)) ^ 2 +
      ((k : ℝ) * α + (k : ℝ) + 1) * (((k : ℝ) * α + 1) * (A - B) + (k : ℝ) * α * (a - b)) ^ 2 +
      (k : ℝ) * ((k : ℝ) * α + (k : ℝ) + 1) * (1 + (k : ℝ) * α - (k : ℝ) * α ^ 2) * (a - b) ^ 2 := by
    positivity
  have hpref : 0 < 2 * (k : ℝ) * ((k : ℝ) * α + 1) * ((k : ℝ) * α + (k : ℝ) + 1) := by positivity
  have hprod : 0 ≤ 2 * (k : ℝ) * ((k : ℝ) * α + 1) * ((k : ℝ) * α + (k : ℝ) + 1) *
      (V_sym k α * (A + B + a + b) ^ 2 - Q_core k α A B a b) := by
    linarith [hid, hrhs]
  have hsub := nonneg_of_mul_nonneg_right hprod hpref
  linarith

/-- Exact 2-square + `a * b` identity for the symmetry-broken phase (ALL `k ≥ 1`, `α ≥ 0`). -/
theorem Q_core_odd_asym_identity (k : ℕ) (hk : 1 ≤ k) (α : ℝ) (hα : 0 ≤ α) (A B a b : ℝ) :
    2 * (k : ℝ) * ((k : ℝ) * α + 1) * (2 * (k : ℝ) * ((k : ℝ) + 1) * α + 2 * (k : ℝ) + 1) *
        (V_asym k α * (A + B + a + b) ^ 2 - Q_core k α A B a b) =
      (((k : ℝ) * α + 1) * (A + B) - (k : ℝ) * (2 * (k : ℝ) * α + α + 2) * (a + b)) ^ 2 +
      (2 * (k : ℝ) * ((k : ℝ) + 1) * α + 2 * (k : ℝ) + 1) *
        (((k : ℝ) * α + 1) * (A - B) + (k : ℝ) * α * (a - b)) ^ 2 +
      4 * (k : ℝ) * ((k : ℝ) * α ^ 2 - (k : ℝ) * α - 1) *
        (2 * (k : ℝ) * ((k : ℝ) + 1) * α + 2 * (k : ℝ) + 1) * (a * b) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hD : (0 : ℝ) < 2 * (k : ℝ) * ((k : ℝ) + 1) * α + 2 * (k : ℝ) + 1 := by positivity
  unfold V_asym Q_core
  field_simp [hkpos.ne', hD.ne']
  ring

/-- Upper bound for `Q_core k α` in the symmetry-broken phase `α ≥ α_crit k` (ALL `k ≥ 1`, `a, b ≥ 0`). -/
theorem Q_core_odd_asym_le (k : ℕ) (hk : 1 ≤ k) (α : ℝ) (hαc : α_crit k ≤ α)
    (A B a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Q_core k α A B a b ≤ V_asym k α * (A + B + a + b) ^ 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hα0 : 0 ≤ α := by
    have : 0 ≤ α_crit k := by unfold α_crit; positivity
    linarith
  have hq := (quad_sign_iff_α_crit k hk α hα0).2.mpr hαc
  have hid := Q_core_odd_asym_identity k hk α hα0 A B a b
  have h1 : 0 < (k : ℝ) * α + 1 := by positivity
  have hD : 0 < 2 * (k : ℝ) * ((k : ℝ) + 1) * α + 2 * (k : ℝ) + 1 := by positivity
  have hrhs : 0 ≤
      (((k : ℝ) * α + 1) * (A + B) - (k : ℝ) * (2 * (k : ℝ) * α + α + 2) * (a + b)) ^ 2 +
      (2 * (k : ℝ) * ((k : ℝ) + 1) * α + 2 * (k : ℝ) + 1) *
        (((k : ℝ) * α + 1) * (A - B) + (k : ℝ) * α * (a - b)) ^ 2 +
      4 * (k : ℝ) * ((k : ℝ) * α ^ 2 - (k : ℝ) * α - 1) *
        (2 * (k : ℝ) * ((k : ℝ) + 1) * α + 2 * (k : ℝ) + 1) * (a * b) := by
    positivity
  have hpref : 0 < 2 * (k : ℝ) * ((k : ℝ) * α + 1) *
      (2 * (k : ℝ) * ((k : ℝ) + 1) * α + 2 * (k : ℝ) + 1) := by positivity
  have hprod : 0 ≤ 2 * (k : ℝ) * ((k : ℝ) * α + 1) *
      (2 * (k : ℝ) * ((k : ℝ) + 1) * α + 2 * (k : ℝ) + 1) *
      (V_asym k α * (A + B + a + b) ^ 2 - Q_core k α A B a b) := by
    linarith [hid, hrhs]
  have hsub := nonneg_of_mul_nonneg_right hprod hpref
  linarith

/-- Exact difference between `V_asym k α` and `V_sym k α`, showing strict crossing at `α_crit k`. -/
theorem V_asym_sub_V_sym (k : ℕ) (hk : 1 ≤ k) (α : ℝ) (hα : 0 ≤ α) :
    V_asym k α - V_sym k α =
      ((k : ℝ) * α ^ 2 - (k : ℝ) * α - 1) /
        (2 * ((k : ℝ) * α + (k : ℝ) + 1) * (2 * (k : ℝ) * ((k : ℝ) + 1) * α + 2 * (k : ℝ) + 1)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hd1 : (0 : ℝ) < (k : ℝ) * α + (k : ℝ) + 1 := by positivity
  have hd2 : (0 : ℝ) < 2 * (k : ℝ) * ((k : ℝ) + 1) * α + 2 * (k : ℝ) + 1 := by positivity
  unfold V_asym V_sym
  field_simp [hd1.ne', hd2.ne']
  ring

/-- Exact attainment of `V_sym k α` on `Q_core k α` by a symmetric nonnegative state (ALL `k ≥ 1`, `α ≥ 0`). -/
theorem Q_core_odd_sym_attained (k : ℕ) (hk : 1 ≤ k) (α : ℝ) (hα : 0 ≤ α) :
    ∃ A a : ℝ, 0 ≤ A ∧ 0 ≤ a ∧ A + A + a + a = 1 ∧ Q_core k α A A a a = V_sym k α := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hden : (0 : ℝ) < (k : ℝ) * α + (k : ℝ) + 1 := by positivity
  refine ⟨(k : ℝ) * (α + 1) / (2 * ((k : ℝ) * α + (k : ℝ) + 1)),
          1 / (2 * ((k : ℝ) * α + (k : ℝ) + 1)), by positivity, by positivity, ?_, ?_⟩
  · field_simp [hden.ne']; ring
  · unfold Q_core V_sym
    field_simp [hkpos.ne', hden.ne']
    ring

/-- Exact attainment of `V_asym k α` on `Q_core k α` by an asymmetric `b = 0` nonnegative state (ALL `k ≥ 1`, `α ≥ 0`). -/
theorem Q_core_odd_asym_attained (k : ℕ) (hk : 1 ≤ k) (α : ℝ) (hα : 0 ≤ α) :
    ∃ A B a : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ a ∧ A + B + a + 0 = 1 ∧ Q_core k α A B a 0 = V_asym k α := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set D : ℝ := 2 * (k : ℝ) * ((k : ℝ) + 1) * α + 2 * (k : ℝ) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨(k : ℝ) * ((k : ℝ) * α + 1) / D,
          (k : ℝ) * (((k : ℝ) + 1) * α + 1) / D,
          ((k : ℝ) * α + 1) / D, by positivity, by positivity, by positivity, ?_, ?_⟩
  · dsimp [D]; field_simp [hD.ne']; ring
  · unfold Q_core V_asym
    dsimp [D]
    field_simp [hkpos.ne', hD.ne']
    ring

/-- Strict spontaneous symmetry-breaking crossing on `Q_core k α` at `α_crit k` (ALL `k ≥ 1`):
    for every `α > α_crit k`, every symmetric core state `(A, A, a, a)` satisfies
    `Q_core k α A A a a ≤ V_sym k α * (2 * (A + a))^2` and `V_sym k α < V_asym k α`. -/
theorem Q_core_odd_ssb_crossing (k : ℕ) (hk : 1 ≤ k) (α : ℝ) (hαc : α_crit k < α) :
    V_sym k α < V_asym k α ∧
    ∀ A a : ℝ, Q_core k α A A a a ≤ V_sym k α * (2 * (A + a)) ^ 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hα0 : 0 ≤ α := by
    have : 0 < α_crit k := by unfold α_crit; positivity
    linarith
  constructor
  · have hq := (quad_sign_iff_α_crit k hk α hα0).2.mpr hαc.le
    have hq_ne : (k : ℝ) * α ^ 2 - (k : ℝ) * α - 1 ≠ 0 := by
      intro hzero
      have hge := (quad_sign_iff_α_crit k hk α hα0).1.mp (by linarith)
      linarith
    have hq_pos : 0 < (k : ℝ) * α ^ 2 - (k : ℝ) * α - 1 := lt_of_le_of_ne hq hq_ne.symm
    have hdiff := V_asym_sub_V_sym k hk α hα0
    have hden : 0 < 2 * ((k : ℝ) * α + (k : ℝ) + 1) * (2 * (k : ℝ) * ((k : ℝ) + 1) * α + 2 * (k : ℝ) + 1) := by
      positivity
    have hpos : 0 < V_asym k α - V_sym k α := by rw [hdiff]; exact div_pos hq_pos hden
    linarith
  · intro A a
    have hid := Q_core_odd_sym_identity k hk α hα0 A A a a
    have hsum : A + A + a + a = 2 * (A + a) := by ring
    rw [hsum] at hid
    have hrhs : 0 ≤ ((k : ℝ) * α + 1) * (A + A - (k : ℝ) * (α + 1) * (a + a)) ^ 2 := by positivity
    have hpref : 0 < 2 * (k : ℝ) * ((k : ℝ) * α + 1) * ((k : ℝ) * α + (k : ℝ) + 1) := by positivity
    have hprod : 0 ≤ 2 * (k : ℝ) * ((k : ℝ) * α + 1) * ((k : ℝ) * α + (k : ℝ) + 1) *
        (V_sym k α * (2 * (A + a)) ^ 2 - Q_core k α A A a a) := by
      have hid' : 2 * (k : ℝ) * ((k : ℝ) * α + 1) * ((k : ℝ) * α + (k : ℝ) + 1) *
          (V_sym k α * (2 * (A + a)) ^ 2 - Q_core k α A A a a) =
        ((k : ℝ) * α + 1) * (A + A - (k : ℝ) * (α + 1) * (a + a)) ^ 2 := by
        linarith [hid]
      linarith [hid', hrhs]
    have hsub := nonneg_of_mul_nonneg_right hprod hpref
    linarith

/-- Four-block quadratic energy `Q_4(p, q, α; A, B, a, b)` around a missing `α`-edge `(a, b)`. -/
noncomputable def Q_fourBlock (p q : ℕ) (α A B a b : ℝ) : ℝ :=
  (A + B + a + b) ^ 2 - A ^ 2 / (p : ℝ) - B ^ 2 / (q : ℝ) - a ^ 2 - b ^ 2 +
    2 * α * (A * B + A * b + a * B)

/-- Universal 4-block curvature instability criterion. -/
theorem four_block_curvature_identity (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (α : ℝ) (hα : 0 ≤ α) :
    let inv := 1 / (p : ℝ) + 1 / (q : ℝ);
    let c := 2 * α / (2 * α + inv);
    -(inv * c ^ 2 + 2) + 2 * α * (-c ^ 2 + 2 * c) =
      2 * (2 * α ^ 2 - 2 * α - inv) / (2 * α + inv) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  dsimp only
  set inv := 1 / (p : ℝ) + 1 / (q : ℝ)
  set c := 2 * α / (2 * α + inv)
  have hinv_pos : 0 < inv := by dsimp [inv]; positivity
  have hden : 0 < 2 * α + inv := by linarith
  dsimp [c]
  field_simp [hden.ne']
  ring

/-- Exact second-variation identity tying `four_block_curvature_identity` directly to `Q_fourBlock`:
    the central second difference along the zero-sum symmetry-breaking mode `(-cε, +cε, +ε, -ε)`
    equals `2 * (2α^2 - 2α - (1/p + 1/q)) / (2α + 1/p + 1/q) * ε^2` identically. -/
theorem four_block_second_variation (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (α : ℝ) (hα : 0 ≤ α) (A B a b ε : ℝ) :
    let inv := 1 / (p : ℝ) + 1 / (q : ℝ);
    let c := 2 * α / (2 * α + inv);
    (Q_fourBlock p q α (A - c * ε) (B + c * ε) (a + ε) (b - ε) +
     Q_fourBlock p q α (A + c * ε) (B - c * ε) (a - ε) (b + ε)) / 2 -
      Q_fourBlock p q α A B a b =
    (2 * (2 * α ^ 2 - 2 * α - inv) / (2 * α + inv)) * ε ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  dsimp only
  set inv := 1 / (p : ℝ) + 1 / (q : ℝ)
  set c := 2 * α / (2 * α + inv)
  have hinv_pos : 0 < inv := by dsimp [inv]; positivity
  have hden : 0 < 2 * α + inv := by linarith
  have hcurv := four_block_curvature_identity p q hp hq α hα
  dsimp only at hcurv
  have hexp :
      (Q_fourBlock p q α (A - c * ε) (B + c * ε) (a + ε) (b - ε) +
       Q_fourBlock p q α (A + c * ε) (B - c * ε) (a - ε) (b + ε)) / 2 -
        Q_fourBlock p q α A B a b =
      (-(inv * c ^ 2 + 2) + 2 * α * (-c ^ 2 + 2 * c)) * ε ^ 2 := by
    unfold Q_fourBlock
    dsimp [inv]
    field_simp [hp_pos.ne', hq_pos.ne']
    ring
  rw [hexp, hcurv]

/-! ### 3. Theorem 3 (`N = 1`, Golden Ratio `φ`): Complete Exact Phase Diagram & Uniqueness -/

/-- `Q_tri 1 α p q` equals `Q_core 1 α (p 0) (q 0) (p 1) (q 1)` identically. -/
lemma Q_tri_one_eq_Q_core (α : ℝ) (p q : Fin 2 → ℝ) :
    Q_tri 1 α p q = Q_core 1 α (p 0) (q 0) (p 1) (q 1) := by
  simp [Q_tri, Q_core, Fin.sum_univ_two]
  ring

/-- At the critical Golden Ratio `α = φ`, both phases meet at exact energy `1 + 1 / √5`. -/
theorem golden_critical_energy :
    V_sym 1 φ_golden = 1 + 1 / Real.sqrt 5 ∧
    V_asym 1 φ_golden = 1 + 1 / Real.sqrt 5 := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · unfold V_sym φ_golden
    simp only [Nat.cast_one, one_mul]
    have hden1 : (1 + Real.sqrt 5) / 2 + 1 + 1 ≠ 0 := by linarith
    field_simp [hsqrt5_pos.ne', hden1]
    nlinarith [h5]
  · unfold V_asym φ_golden
    simp only [Nat.cast_one, one_mul]
    have hden2 : 2 * (1 + 1) * ((1 + Real.sqrt 5) / 2) + 2 + 1 ≠ 0 := by linarith
    field_simp [hsqrt5_pos.ne', hden2]
    nlinarith [h5]

/-- Exact upper bound on `G_1(α)` in the symmetric phase `0 ≤ α ≤ φ`. -/
theorem Q_tri_one_sym_le (α : ℝ) (hα0 : 0 ≤ α) (hαφ : α ≤ φ_golden) (p q : Fin 2 → ℝ) :
    Q_tri 1 α p q ≤ V_sym 1 α * (p 0 + p 1 + q 0 + q 1) ^ 2 := by
  rw [Q_tri_one_eq_Q_core]
  have hle : α ≤ α_crit 1 := by rwa [α_crit_one]
  have h := Q_core_odd_sym_le 1 le_rfl α hα0 hle (p 0) (q 0) (p 1) (q 1)
  have hsum : p 0 + q 0 + p 1 + q 1 = p 0 + p 1 + q 0 + q 1 := by ring
  rwa [hsum] at h

/-- Exact uniqueness of the symmetric 4-atom maximizer on `G_1(α)` for `0 ≤ α < φ`. -/
theorem Q_tri_one_sym_unique (α : ℝ) (hα0 : 0 ≤ α) (hαφ : α < φ_golden)
    (p q : Fin 2 → ℝ) (hS : p 0 + p 1 + q 0 + q 1 = 1)
    (heq : Q_tri 1 α p q = V_sym 1 α) :
    p 0 = (α + 1) / (2 * (α + 2)) ∧
    p 1 = 1 / (2 * (α + 2)) ∧
    q 0 = (α + 1) / (2 * (α + 2)) ∧
    q 1 = 1 / (2 * (α + 2)) := by
  rw [Q_tri_one_eq_Q_core] at heq
  have hid := Q_core_odd_sym_identity 1 le_rfl α hα0 (p 0) (q 0) (p 1) (q 1)
  have hS' : p 0 + q 0 + p 1 + q 1 = 1 := by linarith
  rw [hS', one_pow, mul_one, heq, sub_self, mul_zero] at hid
  simp only [Nat.cast_one, one_mul] at hid
  have hpos1 : 0 < α + 1 := by linarith
  have hpos2 : 0 < α + 1 + 1 := by linarith
  have hquad_pos : 0 < 1 + α - α ^ 2 := by nlinarith [φ_golden_sq, φ_golden_gt_one]
  have ht1 : 0 ≤ (α + 1) * (p 0 + q 0 - (α + 1) * (p 1 + q 1)) ^ 2 := by positivity
  have ht2 : 0 ≤ (α + 1 + 1) * ((α + 1) * (p 0 - q 0) + α * (p 1 - q 1)) ^ 2 := by positivity
  have ht3 : 0 ≤ (α + 1 + 1) * (1 + α - α ^ 2) * (p 1 - q 1) ^ 2 := by positivity
  have hz1 : (α + 1) * (p 0 + q 0 - (α + 1) * (p 1 + q 1)) ^ 2 = 0 := by linarith
  have hz2 : (α + 1 + 1) * ((α + 1) * (p 0 - q 0) + α * (p 1 - q 1)) ^ 2 = 0 := by linarith
  have hz3 : (α + 1 + 1) * (1 + α - α ^ 2) * (p 1 - q 1) ^ 2 = 0 := by linarith
  have hv1 : p 1 - q 1 = 0 := by
    have hc : (α + 1 + 1) * (1 + α - α ^ 2) ≠ 0 := by positivity
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz3).resolve_left hc)
  have hv0 : p 0 - q 0 = 0 := by
    have hlin := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left hpos2.ne')
    rw [hv1, mul_zero, add_zero] at hlin
    exact (mul_eq_zero.mp hlin).resolve_left hpos1.ne'
  have hu : p 0 + q 0 - (α + 1) * (p 1 + q 1) = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left hpos1.ne')
  have hq1 : q 1 = p 1 := by linarith
  have hq0 : q 0 = p 0 := by linarith
  rw [hq0, hq1] at hS hu
  have hp0_eq : p 0 = (α + 1) * p 1 := by linarith
  have hp1_mul : 2 * (α + 2) * p 1 = 1 := by linarith
  have hden : 2 * (α + 2) ≠ 0 := by linarith
  have hp1 : p 1 = 1 / (2 * (α + 2)) := by
    rw [eq_div_iff hden]; linarith
  have hp0 : p 0 = (α + 1) / (2 * (α + 2)) := by
    rw [hp0_eq, hp1]; ring
  exact ⟨hp0, hp1, by rw [hq0, hp0], by rw [hq1, hp1]⟩

/-- Exact upper bound on `G_1(α)` in the symmetry-broken phase `α ≥ φ`. -/
theorem Q_tri_one_asym_le (α : ℝ) (hαφ : φ_golden ≤ α) (p q : Fin 2 → ℝ)
    (hp1 : 0 ≤ p 1) (hq1 : 0 ≤ q 1) :
    Q_tri 1 α p q ≤ V_asym 1 α * (p 0 + p 1 + q 0 + q 1) ^ 2 := by
  rw [Q_tri_one_eq_Q_core]
  have hge : α_crit 1 ≤ α := by rwa [α_crit_one]
  have h := Q_core_odd_asym_le 1 le_rfl α hge (p 0) (q 0) (p 1) (q 1) hp1 hq1
  have hsum : p 0 + q 0 + p 1 + q 1 = p 0 + p 1 + q 0 + q 1 := by ring
  rwa [hsum] at h

/-- Exact uniqueness (up to mirror reflection) of the symmetry-broken 3-atom maximizers on `G_1(α)`
    for every `α > φ`. -/
theorem Q_tri_one_asym_unique (α : ℝ) (hαφ : φ_golden < α)
    (p q : Fin 2 → ℝ) (hp1 : 0 ≤ p 1) (hq1 : 0 ≤ q 1)
    (hS : p 0 + p 1 + q 0 + q 1 = 1)
    (heq : Q_tri 1 α p q = V_asym 1 α) :
    (p 0 = (α + 1) / (4 * α + 3) ∧ p 1 = (α + 1) / (4 * α + 3) ∧
     q 0 = (2 * α + 1) / (4 * α + 3) ∧ q 1 = 0) ∨
    (p 0 = (2 * α + 1) / (4 * α + 3) ∧ p 1 = 0 ∧
     q 0 = (α + 1) / (4 * α + 3) ∧ q 1 = (α + 1) / (4 * α + 3)) := by
  rw [Q_tri_one_eq_Q_core] at heq
  have hαpos : 0 < α := lt_trans φ_golden_pos hαφ
  have hid := Q_core_odd_asym_identity 1 le_rfl α hαpos.le (p 0) (q 0) (p 1) (q 1)
  have hS' : p 0 + q 0 + p 1 + q 1 = 1 := by linarith
  rw [hS', one_pow, mul_one, heq, sub_self, mul_zero] at hid
  simp only [Nat.cast_one, one_mul] at hid
  have hD : 0 < 2 * (1 + 1) * α + 2 + 1 := by linarith
  have hquad_pos : 0 < α ^ 2 - α - 1 := by nlinarith [φ_golden_sq, φ_golden_gt_one]
  have ht1 : 0 ≤ ((α + 1) * (p 0 + q 0) - (2 * α + α + 2) * (p 1 + q 1)) ^ 2 := sq_nonneg _
  have ht2 : 0 ≤ (2 * (1 + 1) * α + 2 + 1) * ((α + 1) * (p 0 - q 0) + α * (p 1 - q 1)) ^ 2 := by
    positivity
  have ht3 : 0 ≤ 4 * (α ^ 2 - α - 1) * (2 * (1 + 1) * α + 2 + 1) * (p 1 * q 1) := by positivity
  have hz1 : ((α + 1) * (p 0 + q 0) - (2 * α + α + 2) * (p 1 + q 1)) ^ 2 = 0 := by linarith
  have hz2 : (2 * (1 + 1) * α + 2 + 1) * ((α + 1) * (p 0 - q 0) + α * (p 1 - q 1)) ^ 2 = 0 := by
    linarith
  have hz3 : 4 * (α ^ 2 - α - 1) * (2 * (1 + 1) * α + 2 + 1) * (p 1 * q 1) = 0 := by linarith
  have hu : (α + 1) * (p 0 + q 0) - (2 * α + α + 2) * (p 1 + q 1) = 0 := sq_eq_zero_iff.mp hz1
  have hv : (α + 1) * (p 0 - q 0) + α * (p 1 - q 1) = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left hD.ne')
  have hpq : p 1 * q 1 = 0 := by
    have hc : 4 * (α ^ 2 - α - 1) * (2 * (1 + 1) * α + 2 + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hz3).resolve_left hc
  have hden : 4 * α + 3 ≠ 0 := by linarith
  have hα1ne : α + 1 ≠ 0 := by linarith
  rcases mul_eq_zero.mp hpq with hp1z | hq1z
  · right
    rw [hp1z] at hS hu hv
    have hsum_p0q0 : p 0 + q 0 = 1 - q 1 := by linarith
    rw [hsum_p0q0] at hu
    have hq1_mul : (4 * α + 3) * q 1 = α + 1 := by linarith
    have hq1 : q 1 = (α + 1) / (4 * α + 3) := by rw [eq_div_iff hden]; linarith
    have hdiff_mul : (α + 1) * (p 0 - q 0) = α * q 1 := by linarith
    have hdiff : p 0 - q 0 = α / (4 * α + 3) := by
      have h1 : (α + 1) * ((4 * α + 3) * (p 0 - q 0) - α) = 0 := by
        rw [mul_sub, show (α + 1) * ((4 * α + 3) * (p 0 - q 0)) = (4 * α + 3) * ((α + 1) * (p 0 - q 0)) by ring,
            hdiff_mul, show (4 * α + 3) * (α * q 1) = α * ((4 * α + 3) * q 1) by ring, hq1_mul]
        ring
      have h2 : (4 * α + 3) * (p 0 - q 0) - α = 0 := (mul_eq_zero.mp h1).resolve_left hα1ne
      rw [eq_div_iff hden]; linarith
    have hp0 : p 0 = (2 * α + 1) / (4 * α + 3) := by
      have : 2 * p 0 = (1 - q 1) + (p 0 - q 0) := by linarith
      rw [hq1, hdiff] at this; field_simp [hden] at this ⊢; linarith
    have hq0 : q 0 = (α + 1) / (4 * α + 3) := by
      have : 2 * q 0 = (1 - q 1) - (p 0 - q 0) := by linarith
      rw [hq1, hdiff] at this; field_simp [hden] at this ⊢; linarith
    exact ⟨hp0, hp1z, hq0, hq1⟩
  · left
    rw [hq1z] at hS hu hv
    have hsum_p0q0 : p 0 + q 0 = 1 - p 1 := by linarith
    rw [hsum_p0q0] at hu
    have hp1_mul : (4 * α + 3) * p 1 = α + 1 := by linarith
    have hp1 : p 1 = (α + 1) / (4 * α + 3) := by rw [eq_div_iff hden]; linarith
    have hdiff_mul : (α + 1) * (q 0 - p 0) = α * p 1 := by linarith
    have hdiff : q 0 - p 0 = α / (4 * α + 3) := by
      have h1 : (α + 1) * ((4 * α + 3) * (q 0 - p 0) - α) = 0 := by
        rw [mul_sub, show (α + 1) * ((4 * α + 3) * (q 0 - p 0)) = (4 * α + 3) * ((α + 1) * (q 0 - p 0)) by ring,
            hdiff_mul, show (4 * α + 3) * (α * p 1) = α * ((4 * α + 3) * p 1) by ring, hp1_mul]
        ring
      have h2 : (4 * α + 3) * (q 0 - p 0) - α = 0 := (mul_eq_zero.mp h1).resolve_left hα1ne
      rw [eq_div_iff hden]; linarith
    have hq0 : q 0 = (2 * α + 1) / (4 * α + 3) := by
      have : 2 * q 0 = (1 - p 1) + (q 0 - p 0) := by linarith
      rw [hp1, hdiff] at this; field_simp [hden] at this ⊢; linarith
    have hp0 : p 0 = (α + 1) / (4 * α + 3) := by
      have : 2 * p 0 = (1 - p 1) - (q 0 - p 0) := by linarith
      rw [hp1, hdiff] at this; field_simp [hden] at this ⊢; linarith
    exact ⟨hp0, hp1, hq0, hq1z⟩

/-- Any reflection-symmetric distribution (`p = q`) on `G_1(α)` is bounded by `V_sym 1 α`
    for ALL `α ≥ 0` — hence strictly suboptimal for EVERY `α > φ`! -/
theorem Q_tri_one_symmetric_le (α : ℝ) (hα : 0 ≤ α) (p : Fin 2 → ℝ) :
    Q_tri 1 α p p ≤ V_sym 1 α * (2 * (p 0 + p 1)) ^ 2 := by
  rw [Q_tri_one_eq_Q_core]
  have hid := Q_core_odd_sym_identity 1 le_rfl α hα (p 0) (p 0) (p 1) (p 1)
  have hsum : p 0 + p 0 + p 1 + p 1 = 2 * (p 0 + p 1) := by ring
  rw [hsum] at hid
  have hid' : 2 * (α + 1) * (α + 1 + 1) *
      (V_sym 1 α * (2 * (p 0 + p 1)) ^ 2 - Q_core 1 α (p 0) (p 0) (p 1) (p 1)) =
      (α + 1) * (p 0 + p 0 - (α + 1) * (p 1 + p 1)) ^ 2 := by
    simp only [Nat.cast_one, one_mul, sub_self, mul_zero, add_zero] at hid
    linarith [hid, show (0 : ℝ) ^ 2 = 0 by norm_num]
  have h1 : 0 < α + 1 := by linarith
  have h2 : 0 < α + 1 + 1 := by linarith
  have hrhs : 0 ≤ (α + 1) * (p 0 + p 0 - (α + 1) * (p 1 + p 1)) ^ 2 := by positivity
  have hpref : 0 < 2 * (α + 1) * (α + 1 + 1) := by positivity
  have hprod : 0 ≤ 2 * (α + 1) * (α + 1 + 1) *
      (V_sym 1 α * (2 * (p 0 + p 1)) ^ 2 - Q_core 1 α (p 0) (p 0) (p 1) (p 1)) := by
    linarith [hid', hrhs]
  have hsub := nonneg_of_mul_nonneg_right hprod hpref
  linarith

/-- Strict spontaneous symmetry-breaking gap on `G_1(α)` for every `α > φ`. -/
theorem V_sym_lt_V_asym_one (α : ℝ) (hαφ : φ_golden < α) :
    V_sym 1 α < V_asym 1 α := by
  have hα0 : 0 ≤ α := (lt_trans φ_golden_pos hαφ).le
  have hdiff := V_asym_sub_V_sym 1 le_rfl α hα0
  simp only [Nat.cast_one, one_mul, mul_one] at hdiff
  have hquad_pos : 0 < α ^ 2 - α - 1 := by nlinarith [φ_golden_sq, φ_golden_gt_one]
  have hden : 0 < 2 * (α + 1 + 1) * (2 * (1 + 1) * α + 2 + 1) := by positivity
  have hpos : 0 < V_asym 1 α - V_sym 1 α := by
    rw [hdiff]
    exact div_pos hquad_pos hden
  linarith

/-! ### 4. Theorem 5: Tricriticality at `m = 3` (`N = 4`) & Re-Entrant Asymmetry Bubble (`m ≥ 4`) -/

/-- The tricritical cubic `P_m(α) = (m - 1)α^3 + (m - 1)α^2 - mα - 1`. -/
def reentrantCubic (m : ℕ) (α : ℝ) : ℝ :=
  ((m : ℝ) - 1) * α ^ 3 + ((m : ℝ) - 1) * α ^ 2 - (m : ℝ) * α - 1

/-- Exact value of the tricritical cubic at `α = 1`: `P_m(1) = m - 3`. -/
lemma reentrantCubic_at_one (m : ℕ) : reentrantCubic m 1 = (m : ℝ) - 3 := by
  unfold reentrantCubic; ring

/-- For `m = 2` (`N = 2`) and `m = 3` (`N = 4`), `P_m(α) < 0` on the entire interval `(0, 1)`. -/
theorem reentrant_cubic_neg_for_m2_m3 (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    reentrantCubic 2 α < 0 ∧ reentrantCubic 3 α < 0 := by
  unfold reentrantCubic
  push_cast
  constructor
  · nlinarith [sq_nonneg α]
  · have hpos : 0 < 2 * α ^ 2 + 4 * α + 1 := by positivity
    nlinarith

/-- Value of the symmetric `(m + 1, m + 1)` KKT state on even `G_{2m - 2}(α)`. -/
noncomputable def V_even_sym_ext (m : ℕ) (α : ℝ) : ℝ :=
  (((m : ℝ) - 1) * α ^ 3 + ((m : ℝ) - 1) * α ^ 2 - 3 * (m : ℝ) * α + 4 * α - 2 * (m : ℝ) - 1) /
    (2 * (((m : ℝ) - 1) * α ^ 2 - ((m : ℝ) - 2) * α - ((m : ℝ) + 1)))

/-- Value of the asymmetric `(m + 1, m)` KKT state on even `G_{2m - 2}(α)`. -/
noncomputable def V_even_asym_ext (m : ℕ) (α : ℝ) : ℝ :=
  ((m : ℝ) * ((m : ℝ) - 1) * α ^ 4 + 2 * (m : ℝ) * ((m : ℝ) - 1) * α ^ 3
    - (m : ℝ) * ((m : ℝ) - 1) * α ^ 2 - 2 * (m : ℝ) * ((m : ℝ) + 1) * α + 2 * α - 2 * (m : ℝ)) /
    (2 * (m : ℝ) * ((m : ℝ) - 1) * α ^ 3 + (2 * (m : ℝ) - 1) * α ^ 2
      - 2 * ((m : ℝ) ^ 2 + (m : ℝ) - 1) * α - (2 * (m : ℝ) + 1))

/-- Denominator `D1(m, α)` of `V_even_sym_ext` is strictly negative on `(0, 1)` for all `m ≥ 2`. -/
lemma D1_neg (m : ℕ) (hm : 2 ≤ m) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    ((m : ℝ) - 1) * α ^ 2 - ((m : ℝ) - 2) * α - ((m : ℝ) + 1) < 0 := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hα2 : α ^ 2 ≤ α := by nlinarith
  nlinarith

/-- Denominator `D2(m, α)` of `V_even_asym_ext` is strictly negative on `(0, 1)` for all `m ≥ 2`. -/
lemma D2_neg (m : ℕ) (hm : 2 ≤ m) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    2 * (m : ℝ) * ((m : ℝ) - 1) * α ^ 3 + (2 * (m : ℝ) - 1) * α ^ 2
      - 2 * ((m : ℝ) ^ 2 + (m : ℝ) - 1) * α - (2 * (m : ℝ) + 1) < 0 := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hα2 : α ^ 2 < α := by nlinarith
  have hα3 : α ^ 3 < α := by nlinarith
  have hterm1 : 2 * (m : ℝ) * ((m : ℝ) - 1) * α ^ 3 < 2 * (m : ℝ) * ((m : ℝ) - 1) * α := by
    have hcoeff : 0 < 2 * (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
    exact mul_lt_mul_of_pos_left hα3 hcoeff
  have hterm2 : (2 * (m : ℝ) - 1) * α ^ 2 < (2 * (m : ℝ) - 1) * α := by
    have hcoeff : 0 < 2 * (m : ℝ) - 1 := by linarith
    exact mul_lt_mul_of_pos_left hα2 hcoeff
  nlinarith

/-- Exact factorization of `V_even_asym_ext m α - V_even_sym_ext m α` exposing `(α - 1)^2 * P_m(α)` (for all `m ≥ 2`). -/
theorem V_even_reentrant_diff (m : ℕ) (hm : 2 ≤ m) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    V_even_asym_ext m α - V_even_sym_ext m α =
      (α - 1) ^ 2 * reentrantCubic m α /
        (2 * (((m : ℝ) - 1) * α ^ 2 - ((m : ℝ) - 2) * α - ((m : ℝ) + 1)) *
          (2 * (m : ℝ) * ((m : ℝ) - 1) * α ^ 3 + (2 * (m : ℝ) - 1) * α ^ 2
            - 2 * ((m : ℝ) ^ 2 + (m : ℝ) - 1) * α - (2 * (m : ℝ) + 1))) := by
  have hD1 := D1_neg m hm α h0 h1
  have hD2 := D2_neg m hm α h0 h1
  unfold V_even_asym_ext V_even_sym_ext reentrantCubic
  set D1 := ((m : ℝ) - 1) * α ^ 2 - ((m : ℝ) - 2) * α - ((m : ℝ) + 1)
  set D2 := 2 * (m : ℝ) * ((m : ℝ) - 1) * α ^ 3 + (2 * (m : ℝ) - 1) * α ^ 2
      - 2 * ((m : ℝ) ^ 2 + (m : ℝ) - 1) * α - (2 * (m : ℝ) + 1)
  have h2D1 : 2 * D1 ≠ 0 := mul_ne_zero (by norm_num) hD1.ne
  rw [div_sub_div _ _ hD2.ne h2D1]
  have hmul : D2 * (2 * D1) = 2 * D1 * D2 := by ring
  rw [hmul]
  congr 1
  dsimp [D1, D2]
  ring

/-- For `m = 2` (`N = 2`) and `m = 3` (`N = 4`), the asymmetric `(m + 1, m)` KKT state is
    strictly inferior to the symmetric `(m + 1, m + 1)` KKT state on the entire interval `(0, 1)`. -/
theorem V_even_asym_ext_lt_sym_ext_for_m2_m3 (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    V_even_asym_ext 2 α < V_even_sym_ext 2 α ∧ V_even_asym_ext 3 α < V_even_sym_ext 3 α := by
  obtain ⟨hP2, hP3⟩ := reentrant_cubic_neg_for_m2_m3 α h0 h1
  have hsq : 0 < (α - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
  constructor
  · have hD1 := D1_neg 2 (by omega) α h0 h1
    have hD2 := D2_neg 2 (by omega) α h0 h1
    have hdiff := V_even_reentrant_diff 2 (by omega) α h0 h1
    have hnum : (α - 1) ^ 2 * reentrantCubic 2 α < 0 := mul_neg_of_pos_of_neg hsq hP2
    have hprod : 0 < 2 * ((((2 : ℕ) : ℝ) - 1) * α ^ 2 - (((2 : ℕ) : ℝ) - 2) * α - (((2 : ℕ) : ℝ) + 1)) *
        (2 * ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) * α ^ 3 + (2 * ((2 : ℕ) : ℝ) - 1) * α ^ 2
          - 2 * (((2 : ℕ) : ℝ) ^ 2 + ((2 : ℕ) : ℝ) - 1) * α - (2 * ((2 : ℕ) : ℝ) + 1)) := by
      nlinarith
    have hneg : V_even_asym_ext 2 α - V_even_sym_ext 2 α < 0 := by
      rw [hdiff]; exact div_neg_of_neg_of_pos hnum hprod
    linarith
  · have hD1 := D1_neg 3 (by omega) α h0 h1
    have hD2 := D2_neg 3 (by omega) α h0 h1
    have hdiff := V_even_reentrant_diff 3 (by omega) α h0 h1
    have hnum : (α - 1) ^ 2 * reentrantCubic 3 α < 0 := mul_neg_of_pos_of_neg hsq hP3
    have hprod : 0 < 2 * ((((3 : ℕ) : ℝ) - 1) * α ^ 2 - (((3 : ℕ) : ℝ) - 2) * α - (((3 : ℕ) : ℝ) + 1)) *
        (2 * ((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1) * α ^ 3 + (2 * ((3 : ℕ) : ℝ) - 1) * α ^ 2
          - 2 * (((3 : ℕ) : ℝ) ^ 2 + ((3 : ℕ) : ℝ) - 1) * α - (2 * ((3 : ℕ) : ℝ) + 1)) := by
      nlinarith
    have hneg : V_even_asym_ext 3 α - V_even_sym_ext 3 α < 0 := by
      rw [hdiff]; exact div_neg_of_neg_of_pos hnum hprod
    linarith

/-- Anchor 1 for `V_even` at ALL `α : ℝ` (including `α < 1`): every symmetric `(m, m)` state
    supported on `{0, ..., r}` (`m = r + 1`) satisfies `Q_tri (2r) α p p ≤ V_even (r + 1) α * (2 ∑ p)^2`. -/
theorem Q_tri_even_sym_mm_le (r : ℕ) (α : ℝ) (p : Fin (2 * r + 1) → ℝ)
    (hsupp : ∀ i : Fin (2 * r + 1), r + 1 ≤ i.val → p i = 0) :
    Q_tri (2 * r) α p p ≤ V_even (r + 1) α * (2 * ∑ i : Fin (2 * r + 1), p i) ^ 2 := by
  set L : ℝ := ∑ i : Fin (2 * r + 1), p i
  have hm_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
  -- Every missing pair `(i, j)` with `i + j > 2r` has `i ≥ r + 1` or `j ≥ r + 1`, hence `p i * p j = 0`:
  have hcross : ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
      (if i.val + j.val ≤ 2 * r then p i * p j else 0) = L ^ 2 := by
    have heq : ∀ i j : Fin (2 * r + 1),
        (if i.val + j.val ≤ 2 * r then p i * p j else 0) = p i * p j := by
      intro i j
      by_cases h : i.val + j.val ≤ 2 * r
      · simp [h]
      · simp only [h, ↓reduceIte]
        by_cases hi : r + 1 ≤ i.val
        · rw [hsupp i hi, zero_mul]
        · have hj : r + 1 ≤ j.val := by omega
          rw [hsupp j hj, mul_zero]
    simp_rw [heq]
    rw [← Finset.sum_mul_sum, sq]
  -- Cauchy-Schwarz on the `r + 1` active coordinates `{0, ..., r}`:
  let f : Fin (r + 1) → ℝ := fun k => p ⟨k.val, by omega⟩
  have hsum_f : ∑ k : Fin (r + 1), f k = L := by
    have hsplit : ∑ i : Fin (2 * r + 1), p i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r + 1), p i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * r + 1) => i.val < r + 1) p]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => ¬ i.val < r + 1), p i = 0 :=
        Finset.sum_eq_zero fun i hi => hsupp i (by have := (Finset.mem_filter.mp hi).2; omega)
      linarith
    rw [show L = ∑ i : Fin (2 * r + 1), p i from rfl, hsplit]
    refine Finset.sum_bij (fun k _ => (⟨k.val, by omega⟩ : Fin (2 * r + 1))) ?_ ?_ ?_ ?_
    · intro k _; simp; omega
    · intro k₁ _ k₂ _ h; exact Fin.ext (congrArg (fun x : Fin (2 * r + 1) => x.val) h)
    · intro i hi; exact ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro _ _; rfl
  have hsq_f : ∑ k : Fin (r + 1), (f k) ^ 2 = ∑ i : Fin (2 * r + 1), (p i) ^ 2 := by
    have hsplit : ∑ i : Fin (2 * r + 1), (p i) ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r + 1), (p i) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * r + 1) => i.val < r + 1) (fun i => (p i) ^ 2)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => ¬ i.val < r + 1), (p i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hsupp i (by have := (Finset.mem_filter.mp hi).2; omega)]; ring
      linarith
    rw [hsplit]
    refine Finset.sum_bij (fun k _ => (⟨k.val, by omega⟩ : Fin (2 * r + 1))) ?_ ?_ ?_ ?_
    · intro k _; simp; omega
    · intro k₁ _ k₂ _ h; exact Fin.ext (congrArg (fun x : Fin (2 * r + 1) => x.val) h)
    · intro i hi; exact ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro _ _; rfl
  have hCS := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (r + 1)))) (f := f)
  simp only [Finset.card_univ, Fintype.card_fin] at hCS
  rw [hsum_f, hsq_f] at hCS
  have hdiv : L ^ 2 / ((r + 1 : ℕ) : ℝ) ≤ ∑ i : Fin (2 * r + 1), (p i) ^ 2 :=
    (div_le_iff₀ hm_pos).mpr (by linarith)
  have hQ_eq : Q_tri (2 * r) α p p = (4 + 2 * α) * L ^ 2 - 2 * ∑ i : Fin (2 * r + 1), (p i) ^ 2 := by
    unfold Q_tri
    rw [hcross]
    change (L + L) ^ 2 - ∑ i, (p i) ^ 2 - ∑ j, (p j) ^ 2 + 2 * α * L ^ 2 = _
    ring
  have hV_eq : V_even (r + 1) α * (2 * L) ^ 2 = (4 + 2 * α) * L ^ 2 - 2 * (L ^ 2 / ((r + 1 : ℕ) : ℝ)) := by
    unfold V_even
    field_simp [hm_pos.ne']
    ring
  linarith

/-- Anchor 2 for `V_even_sym_ext`: for EVERY `r ≥ 1` (`m = r + 1 ≥ 2`) and `α ∈ (0, 1)`,
    every symmetric `(m + 1, m + 1)` state supported on `{0, ..., r + 1}` satisfies
    `Q_tri (2r) α p p ≤ V_even_sym_ext (r + 1) α * (2 ∑ p)^2` via an exact 2-square SOS certificate! -/
theorem Q_tri_even_sym_ext_le (r : ℕ) (hr : 1 ≤ r) (α : ℝ) (h0 : 0 < α) (h1 : α < 1)
    (p : Fin (2 * r + 1) → ℝ)
    (hsupp : ∀ i : Fin (2 * r + 1), r + 1 < i.val → p i = 0) :
    Q_tri (2 * r) α p p ≤ V_even_sym_ext (r + 1) α * (2 * ∑ i : Fin (2 * r + 1), p i) ^ 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  let idxR : Fin (2 * r + 1) := ⟨r, by omega⟩
  let idxR1 : Fin (2 * r + 1) := ⟨r + 1, by omega⟩
  let f : Fin r → ℝ := fun k => p ⟨k.val, by omega⟩
  set U : ℝ := ∑ k : Fin r, f k
  set v : ℝ := p idxR
  set w : ℝ := p idxR1
  have hsum_split : ∀ g : Fin (2 * r + 1) → ℝ, (∀ i, r + 1 < i.val → g i = 0) →
      ∑ i : Fin (2 * r + 1), g i = (∑ k : Fin r, g ⟨k.val, by omega⟩) + g idxR + g idxR1 := by
    intro g hg
    have hcore : ∑ k : Fin r, g ⟨k.val, by omega⟩ =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r), g i := by
      refine Finset.sum_bij (fun k _ => (⟨k.val, by omega⟩ : Fin (2 * r + 1))) ?_ ?_ ?_ ?_
      · intro k _; simp [k.isLt]
      · intro k₁ _ k₂ _ h; exact Fin.ext (congrArg (fun x : Fin (2 * r + 1) => x.val) h)
      · intro i hi; exact ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by ext; rfl⟩
      · intro _ _; rfl
    rw [hcore]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * r + 1) => i.val < r) g]
    have hrest :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => ¬ i.val < r), g i = g idxR + g idxR1 := by
      have hsub : ({idxR, idxR1} : Finset (Fin (2 * r + 1))) ⊆
          Finset.univ.filter (fun i : Fin (2 * r + 1) => ¬ i.val < r) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [idxR, idxR1]
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp [idxR, idxR1] at this; omega)]
      · intro i hi hnot
        have hge : r ≤ i.val := by have := (Finset.mem_filter.mp hi).2; omega
        have hneR : i.val ≠ r := fun h => hnot (by simp [show i = idxR from Fin.ext h])
        have hneR1 : i.val ≠ r + 1 := fun h => hnot (by simp [show i = idxR1 from Fin.ext h])
        exact hg i (by omega)
    linarith
  have hL_eq : ∑ i : Fin (2 * r + 1), p i = U + v + w := hsum_split p hsupp
  have hSq_eq : ∑ i : Fin (2 * r + 1), (p i) ^ 2 = (∑ k : Fin r, (f k) ^ 2) + v ^ 2 + w ^ 2 := by
    exact hsum_split (fun i => (p i) ^ 2) (fun i hi => by rw [hsupp i hi]; ring)
  have hCS_raw := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r))) (f := f)
  simp only [Finset.card_univ, Fintype.card_fin] at hCS_raw
  have hCS : U ^ 2 / (r : ℝ) ≤ ∑ k : Fin r, (f k) ^ 2 := (div_le_iff₀ hr_pos).mpr (by linarith)
  -- Compute `∑_{i+j ≤ 2r} p_i p_j = (U + v + w)^2 - (2*v*w + w^2)`:
  have hMiss :
      ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
        (if i.val + j.val ≤ 2 * r then p i * p j else 0) =
      (U + v + w) ^ 2 - (2 * v * w + w ^ 2) := by
    have hsplit_pair :
        (∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), if i.val + j.val ≤ 2 * r then p i * p j else 0) +
        (∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), if 2 * r < i.val + j.val then p i * p j else 0) =
        (∑ i : Fin (2 * r + 1), p i) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i.val + j.val ≤ 2 * r
      · have hnot : ¬ (2 * r < i.val + j.val) := by omega
        simp [h, hnot]
      · have hgt : 2 * r < i.val + j.val := by omega
        simp [h, hgt]
    have htail :
        ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
          (if 2 * r < i.val + j.val then p i * p j else 0) = 2 * v * w + w ^ 2 := by
      rw [hsum_split (fun i => ∑ j : Fin (2 * r + 1), if 2 * r < i.val + j.val then p i * p j else 0)
            (fun i hi => Finset.sum_eq_zero fun j _ => by rw [hsupp i hi, zero_mul, ite_self])]
      have hcore0 : ∑ k : Fin r, ∑ j : Fin (2 * r + 1),
          (if 2 * r < (⟨k.val, by omega⟩ : Fin (2 * r + 1)).val + j.val then p ⟨k.val, by omega⟩ * p j else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : r + 1 < j.val
        · rw [hsupp j hj, mul_zero, ite_self]
        · have : ¬ (2 * r < k.val + j.val) := by omega
          simp [this]
      have hrowR : ∑ j : Fin (2 * r + 1),
          (if 2 * r < idxR.val + j.val then p idxR * p j else 0) = v * w := by
        rw [hsum_split (fun j => if 2 * r < idxR.val + j.val then p idxR * p j else 0)
              (fun j hj => by rw [hsupp j hj, mul_zero, ite_self])]
        have h0 : ∑ k : Fin r, (if 2 * r < idxR.val + (⟨k.val, by omega⟩ : Fin (2 * r + 1)).val then p idxR * p ⟨k.val, by omega⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => by
            have hk : ¬ (2 * r < r + k.val) := by omega
            simp [idxR, hk]
        have h1' : (if 2 * r < idxR.val + idxR.val then p idxR * p idxR else 0) = 0 := by
          have : ¬ (2 * r < r + r) := by omega
          simp [idxR, this]
        have h2' : (if 2 * r < idxR.val + idxR1.val then p idxR * p idxR1 else 0) = v * w := by
          have : 2 * r < r + (r + 1) := by omega
          simp [idxR, idxR1, this, v, w]
        linarith
      have hrowR1 : ∑ j : Fin (2 * r + 1),
          (if 2 * r < idxR1.val + j.val then p idxR1 * p j else 0) = w * v + w ^ 2 := by
        rw [hsum_split (fun j => if 2 * r < idxR1.val + j.val then p idxR1 * p j else 0)
              (fun j hj => by rw [hsupp j hj, mul_zero, ite_self])]
        have h0 : ∑ k : Fin r, (if 2 * r < idxR1.val + (⟨k.val, by omega⟩ : Fin (2 * r + 1)).val then p idxR1 * p ⟨k.val, by omega⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => by
            have hk : ¬ (2 * r < r + 1 + k.val) := by omega
            simp [idxR1, hk]
        have h1' : (if 2 * r < idxR1.val + idxR.val then p idxR1 * p idxR else 0) = w * v := by
          have : 2 * r < r + 1 + r := by omega
          simp [idxR, idxR1, this, v, w]
        have h2' : (if 2 * r < idxR1.val + idxR1.val then p idxR1 * p idxR1 else 0) = w ^ 2 := by
          have : 2 * r < r + 1 + (r + 1) := by omega
          simp [idxR1, this, w, sq]
        linarith
      linarith
    rw [hL_eq] at hsplit_pair
    linarith
  -- Upper bound `Q_tri (2r) α p p ≤ Q_up(U, v, w)` and apply exact 2-square SOS certificate!
  set Q_up : ℝ := (4 + 2 * α) * (U + v + w) ^ 2 - 2 * (U ^ 2 / (r : ℝ) + v ^ 2 + (1 + α) * w ^ 2 + 2 * α * v * w)
  have hQ_le_up : Q_tri (2 * r) α p p ≤ Q_up := by
    unfold Q_tri
    rw [hL_eq, hSq_eq, hMiss]
    dsimp [Q_up]
    linarith [hCS]
  set D1 : ℝ := (((r + 1 : ℕ) : ℝ) - 1) * α ^ 2 - (((r + 1 : ℕ) : ℝ) - 2) * α - (((r + 1 : ℕ) : ℝ) + 1)
  have hD1_neg : D1 < 0 := D1_neg (r + 1) (by omega) α h0 h1
  have hD1_eq : D1 = (r : ℝ) * α ^ 2 - ((r : ℝ) - 1) * α - ((r : ℝ) + 2) := by
    dsimp [D1]; push_cast; ring
  have hV_eq : V_even_sym_ext (r + 1) α =
      ((r : ℝ) * α ^ 3 + (r : ℝ) * α ^ 2 - 3 * ((r : ℝ) + 1) * α + 4 * α - 2 * ((r : ℝ) + 1) - 1) / (2 * D1) := by
    unfold V_even_sym_ext; dsimp [D1]; push_cast; congr 1; ring
  have hSOS :
      (-D1) ^ 2 * (r : ℝ) * ((r : ℝ) + 1) * (V_even_sym_ext (r + 1) α * (2 * (U + v + w)) ^ 2 - Q_up) =
      2 * (((r : ℝ) + 1) * ((-D1) * v - (U + v + w)) + ((r : ℝ) * α + 1) * ((-D1) * w - (1 - α) * (U + v + w))) ^ 2 +
      2 * (r : ℝ) * (-D1) * ((-D1) * w - (1 - α) * (U + v + w)) ^ 2 := by
    rw [hV_eq]
    dsimp [Q_up]
    field_simp [hr_pos.ne', hD1_neg.ne]
    rw [hD1_eq]
    ring
  have hnegD1_pos : 0 < -D1 := by linarith
  have hrhs_nonneg : 0 ≤
      2 * (((r : ℝ) + 1) * ((-D1) * v - (U + v + w)) + ((r : ℝ) * α + 1) * ((-D1) * w - (1 - α) * (U + v + w))) ^ 2 +
      2 * (r : ℝ) * (-D1) * ((-D1) * w - (1 - α) * (U + v + w)) ^ 2 := by positivity
  have hpref_pos : 0 < (-D1) ^ 2 * (r : ℝ) * ((r : ℝ) + 1) := by positivity
  have hdiff_nonneg : 0 ≤ V_even_sym_ext (r + 1) α * (2 * (U + v + w)) ^ 2 - Q_up :=
    nonneg_of_mul_nonneg_right (by linarith [hSOS, hrhs_nonneg]) hpref_pos
  rw [hL_eq]
  linarith

/-- Anchor 3 for `V_even_sym_ext`: for EVERY `r ≥ 1` (`m = r + 1 ≥ 2`) and `α ∈ (0, 1)`,
    `V_even_sym_ext (r + 1) α` is EXACTLY attained on `G_{2r}(α)` by an explicit nonnegative
    symmetric `(m + 1, m + 1)` probability distribution supported on `{0, ..., r + 1}`! -/
theorem Q_tri_even_sym_ext_attained (r : ℕ) (hr : 1 ≤ r) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    ∃ p : Fin (2 * r + 1) → ℝ,
      (∀ i, 0 ≤ p i) ∧
      (∀ i : Fin (2 * r + 1), r + 1 < i.val → p i = 0) ∧
      (∑ i : Fin (2 * r + 1), p i + ∑ j : Fin (2 * r + 1), p j = 1) ∧
      Q_tri (2 * r) α p p = V_even_sym_ext (r + 1) α := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  set D1 : ℝ := (((r + 1 : ℕ) : ℝ) - 1) * α ^ 2 - (((r + 1 : ℕ) : ℝ) - 2) * α - (((r + 1 : ℕ) : ℝ) + 1)
  have hD1_neg : D1 < 0 := D1_neg (r + 1) (by omega) α h0 h1
  have hnegD1 : 0 < -D1 := by linarith
  let u : ℝ := (1 + α - α ^ 2) / (2 * (-D1))
  let v : ℝ := 1 / (2 * (-D1))
  let w : ℝ := (1 - α) / (2 * (-D1))
  let p : Fin (2 * r + 1) → ℝ := fun i =>
    if i.val < r then u else if i.val = r then v else if i.val = r + 1 then w else 0
  have hu : 0 ≤ u := by
    have : 0 < 1 + α - α ^ 2 := by nlinarith
    dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hw : 0 ≤ w := by
    have : 0 < 1 - α := by linarith
    dsimp [w]; positivity
  have hp_nonneg : ∀ i, 0 ≤ p i := by
    intro i; dsimp [p]; split_ifs <;> [exact hu; exact hv; exact hw; exact le_rfl]
  have hp_supp : ∀ i : Fin (2 * r + 1), r + 1 < i.val → p i = 0 := by
    intro i hi; dsimp [p]
    have h1' : ¬ (i.val < r) := by omega
    have h2' : i.val ≠ r := by omega
    have h3' : i.val ≠ r + 1 := by omega
    simp [h1', h2', h3']
  let idxR : Fin (2 * r + 1) := ⟨r, by omega⟩
  let idxR1 : Fin (2 * r + 1) := ⟨r + 1, by omega⟩
  have hsum_split : ∀ g : Fin (2 * r + 1) → ℝ, (∀ i, r + 1 < i.val → g i = 0) →
      ∑ i : Fin (2 * r + 1), g i = (∑ k : Fin r, g ⟨k.val, by omega⟩) + g idxR + g idxR1 := by
    intro g hg
    have hcore : ∑ k : Fin r, g ⟨k.val, by omega⟩ =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r), g i := by
      refine Finset.sum_bij (fun k _ => (⟨k.val, by omega⟩ : Fin (2 * r + 1))) ?_ ?_ ?_ ?_
      · intro k _; simp [k.isLt]
      · intro k₁ _ k₂ _ h; exact Fin.ext (congrArg (fun x : Fin (2 * r + 1) => x.val) h)
      · intro i hi; exact ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by ext; rfl⟩
      · intro _ _; rfl
    rw [hcore, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * r + 1) => i.val < r) g]
    have hrest :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => ¬ i.val < r), g i = g idxR + g idxR1 := by
      have hsub : ({idxR, idxR1} : Finset (Fin (2 * r + 1))) ⊆
          Finset.univ.filter (fun i : Fin (2 * r + 1) => ¬ i.val < r) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [idxR, idxR1]
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp [idxR, idxR1] at this; omega)]
      · intro i hi hnot
        have hge : r ≤ i.val := by have := (Finset.mem_filter.mp hi).2; omega
        have hneR : i.val ≠ r := fun h => hnot (by simp [show i = idxR from Fin.ext h])
        have hneR1 : i.val ≠ r + 1 := fun h => hnot (by simp [show i = idxR1 from Fin.ext h])
        exact hg i (by omega)
    linarith
  have hp_core : ∀ k : Fin r, p ⟨k.val, by omega⟩ = u := fun k => by dsimp [p]; simp [k.isLt]
  have hp_R : p idxR = v := by dsimp [p, idxR]; simp
  have hp_R1 : p idxR1 = w := by dsimp [p, idxR1]; simp [show ¬ (r + 1 < r) by omega]
  have hD1_eq : D1 = (r : ℝ) * α ^ 2 - ((r : ℝ) - 1) * α - ((r : ℝ) + 2) := by
    dsimp [D1]; push_cast; ring
  have hL : ∑ i : Fin (2 * r + 1), p i = (r : ℝ) * u + v + w := by
    rw [hsum_split p hp_supp, hp_R, hp_R1]
    simp [hp_core]
  have hL_half : (r : ℝ) * u + v + w = 1 / 2 := by
    rw [show (r : ℝ) * u + v + w = ((r : ℝ) * (1 + α - α ^ 2) + 1 + (1 - α)) / (2 * (-D1)) by
          dsimp [u, v, w]; ring,
        show (r : ℝ) * (1 + α - α ^ 2) + 1 + (1 - α) = -D1 by rw [hD1_eq]; ring]
    field_simp [hnegD1.ne', hD1_neg.ne]
  have hsum_one : ∑ i : Fin (2 * r + 1), p i + ∑ j : Fin (2 * r + 1), p j = 1 := by linarith [hL, hL_half]
  have hSq : ∑ i : Fin (2 * r + 1), (p i) ^ 2 = (r : ℝ) * u ^ 2 + v ^ 2 + w ^ 2 := by
    rw [hsum_split (fun i => (p i) ^ 2) (fun i hi => by rw [hp_supp i hi]; ring), hp_R, hp_R1]
    simp [hp_core]
  have hMiss :
      ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
        (if i.val + j.val ≤ 2 * r then p i * p j else 0) =
      (1 / 2) ^ 2 - (2 * v * w + w ^ 2) := by
    have hsplit_pair :
        (∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), if i.val + j.val ≤ 2 * r then p i * p j else 0) +
        (∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), if 2 * r < i.val + j.val then p i * p j else 0) =
        (∑ i : Fin (2 * r + 1), p i) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i.val + j.val ≤ 2 * r
      · have hnot : ¬ (2 * r < i.val + j.val) := by omega
        simp [h, hnot]
      · have hgt : 2 * r < i.val + j.val := by omega
        simp [h, hgt]
    have htail :
        ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
          (if 2 * r < i.val + j.val then p i * p j else 0) = 2 * v * w + w ^ 2 := by
      rw [hsum_split (fun i => ∑ j : Fin (2 * r + 1), if 2 * r < i.val + j.val then p i * p j else 0)
            (fun i hi => Finset.sum_eq_zero fun j _ => by rw [hp_supp i hi, zero_mul, ite_self])]
      have hcore0 : ∑ k : Fin r, ∑ j : Fin (2 * r + 1),
          (if 2 * r < (⟨k.val, by omega⟩ : Fin (2 * r + 1)).val + j.val then p ⟨k.val, by omega⟩ * p j else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : r + 1 < j.val
        · rw [hp_supp j hj, mul_zero, ite_self]
        · have : ¬ (2 * r < k.val + j.val) := by omega
          simp [this]
      have hrowR : ∑ j : Fin (2 * r + 1),
          (if 2 * r < idxR.val + j.val then p idxR * p j else 0) = v * w := by
        rw [hsum_split (fun j => if 2 * r < idxR.val + j.val then p idxR * p j else 0)
              (fun j hj => by rw [hp_supp j hj, mul_zero, ite_self])]
        have h0' : ∑ k : Fin r, (if 2 * r < idxR.val + (⟨k.val, by omega⟩ : Fin (2 * r + 1)).val then p idxR * p ⟨k.val, by omega⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => by
            have hk : ¬ (2 * r < r + k.val) := by omega
            simp [idxR, hk]
        have h1' : (if 2 * r < idxR.val + idxR.val then p idxR * p idxR else 0) = 0 := by
          have : ¬ (2 * r < r + r) := by omega
          simp [idxR, this]
        have h2' : (if 2 * r < idxR.val + idxR1.val then p idxR * p idxR1 else 0) = v * w := by
          have : 2 * r < r + (r + 1) := by omega
          simp [idxR, idxR1, this, hp_R, hp_R1]
        linarith
      have hrowR1 : ∑ j : Fin (2 * r + 1),
          (if 2 * r < idxR1.val + j.val then p idxR1 * p j else 0) = w * v + w ^ 2 := by
        rw [hsum_split (fun j => if 2 * r < idxR1.val + j.val then p idxR1 * p j else 0)
              (fun j hj => by rw [hp_supp j hj, mul_zero, ite_self])]
        have h0' : ∑ k : Fin r, (if 2 * r < idxR1.val + (⟨k.val, by omega⟩ : Fin (2 * r + 1)).val then p idxR1 * p ⟨k.val, by omega⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => by
            have hk : ¬ (2 * r < r + 1 + k.val) := by omega
            simp [idxR1, hk]
        have h1' : (if 2 * r < idxR1.val + idxR.val then p idxR1 * p idxR else 0) = w * v := by
          have : 2 * r < r + 1 + r := by omega
          simp [idxR, idxR1, this, hp_R, hp_R1]
        have h2' : (if 2 * r < idxR1.val + idxR1.val then p idxR1 * p idxR1 else 0) = w ^ 2 := by
          have : 2 * r < r + 1 + (r + 1) := by omega
          simp [idxR1, this, hp_R1, sq]
        linarith
      linarith
    rw [hL, hL_half] at hsplit_pair
    linarith
  refine ⟨p, hp_nonneg, hp_supp, hsum_one, ?_⟩
  have hV_eq : V_even_sym_ext (r + 1) α =
      ((r : ℝ) * α ^ 3 + (r : ℝ) * α ^ 2 - 3 * ((r : ℝ) + 1) * α + 4 * α - 2 * ((r : ℝ) + 1) - 1) / (2 * D1) := by
    unfold V_even_sym_ext; dsimp [D1]; push_cast; congr 1; ring
  unfold Q_tri
  rw [hsum_one, hSq, hMiss, hV_eq]
  dsimp [u, v, w]
  field_simp [hD1_neg.ne, hnegD1.ne']
  rw [hD1_eq]
  ring

/-- Helper algebraic evaluation of `Q_tri` for the `(m + 1, m)` weights `(x, y, z, w)` divided by `D`. -/
private lemma reentrant_weights_algebra (M α : ℝ)
    (hD : 2 * M * (M - 1) * α ^ 3 + (2 * M - 1) * α ^ 2 - 2 * (M ^ 2 + M - 1) * α - (2 * M + 1) ≠ 0) :
    let D := 2 * M * (M - 1) * α ^ 3 + (2 * M - 1) * α ^ 2 - 2 * (M ^ 2 + M - 1) * α - (2 * M + 1)
    let x := (α + 1) * ((M - 1) * α ^ 2 - (M - 1) * α - 1) / D
    let y := (α - 1) * (M * α + 1) / D
    let z := (α + 1) * (M * α ^ 2 - M * α - 1) / D
    let w := ((M - 1) * α ^ 2 - M * α - 1) / D
    (M * x + y + ((M - 1) * z + w) = 1) ∧
    ((M * x + y) - ((M - 1) * z + w) = (α - 1) * (α + 1) / D) ∧
    ((M * x + y + ((M - 1) * z + w)) ^ 2 - (M * x ^ 2 + y ^ 2) - ((M - 1) * z ^ 2 + w ^ 2) +
      2 * α * ((M * x + y) * ((M - 1) * z + w) - y * w) =
      (M * (M - 1) * α ^ 4 + 2 * M * (M - 1) * α ^ 3 - M * (M - 1) * α ^ 2
        - 2 * M * (M + 1) * α + 2 * α - 2 * M) / D) := by
  intro D x y z w
  have hDne : D ≠ 0 := hD
  refine ⟨?_, ?_, ?_⟩
  · -- `M * x + y + (M - 1) * z + w = 1`
    have hnum :
        M * ((α + 1) * ((M - 1) * α ^ 2 - (M - 1) * α - 1)) + (α - 1) * (M * α + 1) +
        ((M - 1) * ((α + 1) * (M * α ^ 2 - M * α - 1)) + ((M - 1) * α ^ 2 - M * α - 1)) = D := by
      dsimp [D]; ring
    dsimp [x, y, z, w]
    rw [show M * ((α + 1) * ((M - 1) * α ^ 2 - (M - 1) * α - 1) / D) + (α - 1) * (M * α + 1) / D +
          ((M - 1) * ((α + 1) * (M * α ^ 2 - M * α - 1) / D) + ((M - 1) * α ^ 2 - M * α - 1) / D) =
        (M * ((α + 1) * ((M - 1) * α ^ 2 - (M - 1) * α - 1)) + (α - 1) * (M * α + 1) +
          ((M - 1) * ((α + 1) * (M * α ^ 2 - M * α - 1)) + ((M - 1) * α ^ 2 - M * α - 1))) / D by ring]
    rw [hnum, div_self hDne]
  · -- `L - R = (α - 1) * (α + 1) / D`
    dsimp [x, y, z, w]
    rw [show M * ((α + 1) * ((M - 1) * α ^ 2 - (M - 1) * α - 1) / D) + (α - 1) * (M * α + 1) / D -
          ((M - 1) * ((α + 1) * (M * α ^ 2 - M * α - 1) / D) + ((M - 1) * α ^ 2 - M * α - 1) / D) =
        (M * ((α + 1) * ((M - 1) * α ^ 2 - (M - 1) * α - 1)) + (α - 1) * (M * α + 1) -
          ((M - 1) * ((α + 1) * (M * α ^ 2 - M * α - 1)) + ((M - 1) * α ^ 2 - M * α - 1))) / D by ring]
    congr 1; ring
  · -- Quadratic energy equals `V_even_asym_ext`
    set nx := (α + 1) * ((M - 1) * α ^ 2 - (M - 1) * α - 1)
    set ny := (α - 1) * (M * α + 1)
    set nz := (α + 1) * (M * α ^ 2 - M * α - 1)
    set nw := (M - 1) * α ^ 2 - M * α - 1
    have hpoly :
        (M * nx + ny + ((M - 1) * nz + nw)) ^ 2 - (M * nx ^ 2 + ny ^ 2) - ((M - 1) * nz ^ 2 + nw ^ 2) +
          2 * α * ((M * nx + ny) * ((M - 1) * nz + nw) - ny * nw) =
        D * (M * (M - 1) * α ^ 4 + 2 * M * (M - 1) * α ^ 3 - M * (M - 1) * α ^ 2
          - 2 * M * (M + 1) * α + 2 * α - 2 * M) := by
      dsimp [nx, ny, nz, nw, D]; ring
    have hlhs :
        (M * x + y + ((M - 1) * z + w)) ^ 2 - (M * x ^ 2 + y ^ 2) - ((M - 1) * z ^ 2 + w ^ 2) +
          2 * α * ((M * x + y) * ((M - 1) * z + w) - y * w) =
        ((M * nx + ny + ((M - 1) * nz + nw)) ^ 2 - (M * nx ^ 2 + ny ^ 2) - ((M - 1) * nz ^ 2 + nw ^ 2) +
          2 * α * ((M * nx + ny) * ((M - 1) * nz + nw) - ny * nw)) / D ^ 2 := by
      dsimp [x, y, z, w, nx, ny, nz, nw]
      field_simp [hDne]
    rw [hlhs, hpoly]
    field_simp [hDne]

/-- For EVERY even `N = 2r` with `r ≥ 3` (i.e. `m = r + 1 ≥ 4`, `N ≥ 6`), on the EXPLICIT
    open re-entrant symmetry-breaking window `(1 - 1 / (6m), 1) ⊂ (0, 1)`, an explicit asymmetric
    `(m + 1, m)` probability distribution on `G_{2r}(α)` strictly beats BOTH `V_even m α` (all
    symmetric `(m, m)` states by `Q_tri_even_sym_mm_le`) AND `V_even_sym_ext m α` (all symmetric
    `(m + 1, m + 1)` states by `Q_tri_even_sym_ext_le`). -/
theorem reentrant_bubble_exists_for_m_ge_4 (r : ℕ) (hr : 3 ≤ r) :
    let m := r + 1
    let α_re : ℝ := 1 - 1 / (6 * (m : ℝ))
    α_re ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ α ∈ Set.Ioo α_re 1,
      1 < V_even_asym_ext m α ∧
      V_even m α < V_even_asym_ext m α ∧
      V_even_sym_ext m α < V_even_asym_ext m α ∧
      ∃ p q : Fin (2 * r + 1) → ℝ,
        (∀ i, 0 ≤ p i) ∧ (∀ j, 0 ≤ q j) ∧
        (∑ i : Fin (2 * r + 1), p i + ∑ j : Fin (2 * r + 1), q j = 1) ∧
        (∑ i : Fin (2 * r + 1), p i ≠ ∑ j : Fin (2 * r + 1), q j) ∧
        Q_tri (2 * r) α p q = V_even_asym_ext m α := by
  intro m α_re
  have hm : 4 ≤ m := by dsimp [m]; omega
  have hm2 : 2 ≤ m := by omega
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  refine ⟨⟨by
      have : 1 / (6 * (m : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
      dsimp [α_re]; linarith,
    by
      have : (0 : ℝ) < 1 / (6 * (m : ℝ)) := by positivity
      dsimp [α_re]; linarith⟩, ?_⟩
  intro α ⟨hα_lo, hα_hi⟩
  set ε : ℝ := 1 - α
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hε_lt : ε < 1 / (6 * (m : ℝ)) := by dsimp [ε, α_re] at *; linarith
  have h6mε : 6 * (m : ℝ) * ε < 1 := (lt_div_iff₀' (by positivity : (0 : ℝ) < 6 * (m : ℝ))).mp hε_lt
  have hα_pos : 0 < α := by
    have : 1 / (6 * (m : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    dsimp [α_re] at hα_lo; linarith
  have hα_eq : α = 1 - ε := by dsimp [ε]; ring
  have hP_pos : 0 < reentrantCubic m α := by
    unfold reentrantCubic
    rw [hα_eq]
    have hexp :
        ((m : ℝ) - 1) * (1 - ε) ^ 3 + ((m : ℝ) - 1) * (1 - ε) ^ 2 - (m : ℝ) * (1 - ε) - 1 =
          ((m : ℝ) - 3) - (4 * (m : ℝ) - 5) * ε + (4 * (m : ℝ) - 4) * ε ^ 2 - ((m : ℝ) - 1) * ε ^ 3 := by
      ring
    rw [hexp]
    have hm1 : 0 ≤ (m : ℝ) - 1 := by linarith
    have hε_le4 : ε ≤ 4 := by nlinarith
    have h2 : ((m : ℝ) - 1) * ε ^ 3 ≤ (4 * (m : ℝ) - 4) * ε ^ 2 := by
      have hsq : 0 ≤ ((m : ℝ) - 1) * ε ^ 2 := by positivity
      nlinarith
    nlinarith
  have hD1 := D1_neg m hm2 α hα_pos hα_hi
  have hD2 := D2_neg m hm2 α hα_pos hα_hi
  have hdiff_sym := V_even_reentrant_diff m hm2 α hα_pos hα_hi
  have hgt_sym_ext : V_even_sym_ext m α < V_even_asym_ext m α := by
    have hnum : 0 < (α - 1) ^ 2 * reentrantCubic m α :=
      mul_pos (sq_pos_of_ne_zero (by linarith)) hP_pos
    have hden : 0 < 2 * (((m : ℝ) - 1) * α ^ 2 - ((m : ℝ) - 2) * α - ((m : ℝ) + 1)) *
        (2 * (m : ℝ) * ((m : ℝ) - 1) * α ^ 3 + (2 * (m : ℝ) - 1) * α ^ 2
          - 2 * ((m : ℝ) ^ 2 + (m : ℝ) - 1) * α - (2 * (m : ℝ) + 1)) := by nlinarith
    have hpos : 0 < V_even_asym_ext m α - V_even_sym_ext m α := by
      rw [hdiff_sym]; exact div_pos hnum hden
    linarith
  have hVeven_gt1 : 1 < V_even m α := by
    unfold V_even
    have h1 : 1 / (2 * (m : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : 1 / 2 < α := by nlinarith
    linarith
  have hgt_even : V_even m α < V_even_asym_ext m α := by
    set D2 := 2 * (m : ℝ) * ((m : ℝ) - 1) * α ^ 3 + (2 * (m : ℝ) - 1) * α ^ 2
        - 2 * ((m : ℝ) ^ 2 + (m : ℝ) - 1) * α - (2 * (m : ℝ) + 1)
    have hident : V_even_asym_ext m α - V_even m α =
        -((α - 1) ^ 2 * ((m : ℝ) * α + 1)) / (2 * (m : ℝ) * D2) := by
      unfold V_even_asym_ext V_even
      have hVe : 1 - 1 / (2 * (m : ℝ)) + α / 2 = (2 * (m : ℝ) - 1 + (m : ℝ) * α) / (2 * (m : ℝ)) := by
        field_simp [hm_pos.ne']
      rw [hVe, div_sub_div _ _ hD2.ne (by positivity : 2 * (m : ℝ) ≠ 0)]
      have hmul : D2 * (2 * (m : ℝ)) = 2 * (m : ℝ) * D2 := by ring
      rw [hmul]
      congr 1
      dsimp [D2]
      ring
    have hnum_neg : -((α - 1) ^ 2 * ((m : ℝ) * α + 1)) < 0 := by
      have : 0 < (α - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
      have : 0 < (m : ℝ) * α + 1 := by positivity
      nlinarith
    have hden_neg : 2 * (m : ℝ) * D2 < 0 := by nlinarith
    have hpos : 0 < V_even_asym_ext m α - V_even m α := by
      rw [hident]; exact div_pos_of_neg_of_neg hnum_neg hden_neg
    linarith
  set D : ℝ := 2 * (m : ℝ) * ((m : ℝ) - 1) * α ^ 3 + (2 * (m : ℝ) - 1) * α ^ 2
      - 2 * ((m : ℝ) ^ 2 + (m : ℝ) - 1) * α - (2 * (m : ℝ) + 1)
  have hD_neg : D < 0 := hD2
  set x : ℝ := (α + 1) * (((m : ℝ) - 1) * α ^ 2 - ((m : ℝ) - 1) * α - 1) / D
  set y : ℝ := (α - 1) * ((m : ℝ) * α + 1) / D
  set z : ℝ := (α + 1) * ((m : ℝ) * α ^ 2 - (m : ℝ) * α - 1) / D
  set w : ℝ := (((m : ℝ) - 1) * α ^ 2 - (m : ℝ) * α - 1) / D
  have hx_pos : 0 < x := by
    dsimp [x]; refine div_pos_of_neg_of_neg ?_ hD_neg
    have h1 : ((m : ℝ) - 1) * α ^ 2 - ((m : ℝ) - 1) * α - 1 < 0 := by nlinarith
    nlinarith
  have hy_pos : 0 < y := by
    dsimp [y]; refine div_pos_of_neg_of_neg ?_ hD_neg
    have : 0 < (m : ℝ) * α + 1 := by positivity
    nlinarith
  have hz_pos : 0 < z := by
    dsimp [z]; refine div_pos_of_neg_of_neg ?_ hD_neg
    have h1 : (m : ℝ) * α ^ 2 - (m : ℝ) * α - 1 < 0 := by nlinarith
    nlinarith
  have hw_pos : 0 < w := by
    dsimp [w]; refine div_pos_of_neg_of_neg ?_ hD_neg
    nlinarith
  let p : Fin (2 * r + 1) → ℝ := fun i =>
    if i.val < m then x else if i.val = m then y else 0
  let q : Fin (2 * r + 1) → ℝ := fun j =>
    if j.val < r then z else if j.val = r then w else 0
  have hp_nonneg : ∀ i, 0 ≤ p i := by intro i; dsimp [p]; split_ifs <;> linarith
  have hq_nonneg : ∀ j, 0 ≤ q j := by intro j; dsimp [q]; split_ifs <;> linarith
  have hcard_lt_m : (Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < m)).card = m := by
    have hsub : Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < m) =
        Finset.univ.image (fun j : Fin m => (⟨j.val, by dsimp [m]; omega⟩ : Fin (2 * r + 1))) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
    rw [hsub, Finset.card_image_of_injective]
    · simp
    · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
  have hcard_lt_r : (Finset.univ.filter (fun j : Fin (2 * r + 1) => j.val < r)).card = r := by
    have hsub : Finset.univ.filter (fun j : Fin (2 * r + 1) => j.val < r) =
        Finset.univ.image (fun j : Fin r => (⟨j.val, by omega⟩ : Fin (2 * r + 1))) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
    rw [hsub, Finset.card_image_of_injective]
    · simp
    · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
  have hr_cast : (r : ℝ) = (m : ℝ) - 1 := by dsimp [m]; push_cast; ring
  have hsum_p : ∑ i : Fin (2 * r + 1), p i = (m : ℝ) * x + y := by
    have hdecomp : ∀ i : Fin (2 * r + 1),
        p i = (if i.val < m then x else 0) + (if i.val = m then y else 0) := by
      intro i; dsimp [p]
      by_cases h1 : i.val < m
      · simp [h1, show i.val ≠ m by omega]
      · simp [h1]
    simp_rw [hdecomp, Finset.sum_add_distrib]
    rw [← Finset.sum_filter, Finset.sum_const, hcard_lt_m, nsmul_eq_mul]
    have huniq : ∑ i : Fin (2 * r + 1), (if i.val = m then y else 0) = y := by
      rw [Finset.sum_eq_single (⟨m, by dsimp [m]; omega⟩ : Fin (2 * r + 1))]
      · simp
      · intro i _ hne; simp [show i.val ≠ m from fun h => hne (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [huniq]
  have hsum_q : ∑ j : Fin (2 * r + 1), q j = ((m : ℝ) - 1) * z + w := by
    have hdecomp : ∀ j : Fin (2 * r + 1),
        q j = (if j.val < r then z else 0) + (if j.val = r then w else 0) := by
      intro j; dsimp [q]
      by_cases h1 : j.val < r
      · simp [h1, show j.val ≠ r by omega]
      · simp [h1]
    simp_rw [hdecomp, Finset.sum_add_distrib]
    rw [← Finset.sum_filter, Finset.sum_const, hcard_lt_r, nsmul_eq_mul, hr_cast]
    have huniq : ∑ j : Fin (2 * r + 1), (if j.val = r then w else 0) = w := by
      rw [Finset.sum_eq_single (⟨r, by omega⟩ : Fin (2 * r + 1))]
      · simp
      · intro j _ hne; simp [show j.val ≠ r from fun h => hne (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [huniq]
  have hsum_p2 : ∑ i : Fin (2 * r + 1), (p i) ^ 2 = (m : ℝ) * x ^ 2 + y ^ 2 := by
    have hdecomp : ∀ i : Fin (2 * r + 1),
        (p i) ^ 2 = (if i.val < m then x ^ 2 else 0) + (if i.val = m then y ^ 2 else 0) := by
      intro i; dsimp [p]
      by_cases h1 : i.val < m
      · simp [h1, show i.val ≠ m by omega]
      · by_cases h2 : i.val = m <;> simp [h1, h2]
    simp_rw [hdecomp, Finset.sum_add_distrib]
    rw [← Finset.sum_filter, Finset.sum_const, hcard_lt_m, nsmul_eq_mul]
    have huniq : ∑ i : Fin (2 * r + 1), (if i.val = m then y ^ 2 else 0) = y ^ 2 := by
      rw [Finset.sum_eq_single (⟨m, by dsimp [m]; omega⟩ : Fin (2 * r + 1))]
      · simp
      · intro i _ hne; simp [show i.val ≠ m from fun h => hne (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [huniq]
  have hsum_q2 : ∑ j : Fin (2 * r + 1), (q j) ^ 2 = ((m : ℝ) - 1) * z ^ 2 + w ^ 2 := by
    have hdecomp : ∀ j : Fin (2 * r + 1),
        (q j) ^ 2 = (if j.val < r then z ^ 2 else 0) + (if j.val = r then w ^ 2 else 0) := by
      intro j; dsimp [q]
      by_cases h1 : j.val < r
      · simp [h1, show j.val ≠ r by omega]
      · by_cases h2 : j.val = r <;> simp [h1, h2]
    simp_rw [hdecomp, Finset.sum_add_distrib]
    rw [← Finset.sum_filter, Finset.sum_const, hcard_lt_r, nsmul_eq_mul, hr_cast]
    have huniq : ∑ j : Fin (2 * r + 1), (if j.val = r then w ^ 2 else 0) = w ^ 2 := by
      rw [Finset.sum_eq_single (⟨r, by omega⟩ : Fin (2 * r + 1))]
      · simp
      · intro j _ hne; simp [show j.val ≠ r from fun h => hne (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [huniq]
  have hcross :
      ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
        (if i.val + j.val ≤ 2 * r then p i * q j else 0) =
      (∑ i : Fin (2 * r + 1), p i) * (∑ j : Fin (2 * r + 1), q j) - y * w := by
    have hmiss :
        ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
          (if 2 * r < i.val + j.val then p i * q j else 0) = y * w := by
      rw [Finset.sum_eq_single (⟨m, by dsimp [m]; omega⟩ : Fin (2 * r + 1))]
      · rw [Finset.sum_eq_single (⟨r, by omega⟩ : Fin (2 * r + 1))]
        · have hgt : 2 * r < m + r := by dsimp [m]; omega
          have hpm : p ⟨m, by dsimp [m]; omega⟩ = y := by dsimp [p]; simp
          have hqr : q ⟨r, by omega⟩ = w := by dsimp [q]; simp
          simp [hgt, hpm, hqr]
        · intro j _ hne
          by_cases hgt : 2 * r < m + j.val
          · have hjgt : r < j.val := by
              have : j.val ≠ r := fun h => hne (Fin.ext h)
              dsimp [m] at hgt; omega
            have hqj : q j = 0 := by dsimp [q]; simp [show ¬ j.val < r by omega, show j.val ≠ r by omega]
            simp [hgt, hqj]
          · simp [hgt]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hne
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hgt : 2 * r < i.val + j.val
        · by_cases hi : i.val < m
          · have hjgt : r < j.val := by dsimp [m] at hi; omega
            have hqj : q j = 0 := by dsimp [q]; simp [show ¬ j.val < r by omega, show j.val ≠ r by omega]
            simp [hgt, hqj]
          · have higt : m < i.val := by
              have : i.val ≠ m := fun h => hne (Fin.ext h)
              omega
            have hpi : p i = 0 := by dsimp [p]; simp [show ¬ i.val < m by omega, show i.val ≠ m by omega]
            simp [hgt, hpi]
        · simp [hgt]
      · intro h; exact absurd (Finset.mem_univ _) h
    have htot :
        (∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
          if i.val + j.val ≤ 2 * r then p i * q j else 0) +
        (∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
          if 2 * r < i.val + j.val then p i * q j else 0) =
        (∑ i : Fin (2 * r + 1), p i) * (∑ j : Fin (2 * r + 1), q j) := by
      calc
        _ = ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), p i * q j := by
              simp only [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              by_cases h : i.val + j.val ≤ 2 * r
              · simp [h, show ¬ (2 * r < i.val + j.val) by omega]
              · simp [h, show 2 * r < i.val + j.val by omega]
        _ = (∑ i : Fin (2 * r + 1), p i) * (∑ j : Fin (2 * r + 1), q j) := by
              rw [Finset.sum_mul_sum]
    linarith
  obtain ⟨hsum_eq1, hdiff_LR, hQ_val⟩ := reentrant_weights_algebra (m : ℝ) α hD_neg.ne
  have hasym_ne : (m : ℝ) * x + y ≠ ((m : ℝ) - 1) * z + w := by
    intro heq
    have hnz : (α - 1) * (α + 1) / D ≠ 0 :=
      div_ne_zero (mul_ne_zero (by linarith) (by linarith)) hD_neg.ne
    exact hnz (by linarith [hdiff_LR])
  refine ⟨by linarith, hgt_even, hgt_sym_ext, p, q, hp_nonneg, hq_nonneg, ?_, ?_, ?_⟩
  · rw [hsum_p, hsum_q]; exact hsum_eq1
  · rw [hsum_p, hsum_q]; exact hasym_ne
  · unfold Q_tri V_even_asym_ext
    rw [hcross, hsum_p, hsum_q, hsum_p2, hsum_q2]
    exact hQ_val

end TheoremataNoctis.T01
