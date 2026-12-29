import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import TheoremataNoctis.T01_Closure

/-!
# Theoremata Noctis — T01 Global Low-Weight Closure (`T01_GlobalLowWeight`)
## Complete Unrestricted Global Supremum on `[0, 1]` for Even `α ∈ [β_3, 1)` and Odd `α ∈ [β_2, 1)`
## Plus Explicit Rational Skewed KKT Counterexample at `r = 29, α = 4/5`

This module completely closes the intermediate low-weight slits and the skewed-tail branch
on `[0, 1]` with `0 sorry` and standard axioms only:
1. **`Q_tri_exists_simplex_maximizer` & `Q_tri_maximizer_kkt`**:
   Pure compactness (`IsCompact.exists_isMaxOn`) proves existence of a global simplex maximizer of
   `Q_tri N α`, and elementary 1D algebraic simplex perturbation (zero calculus imports) proves the
   pointwise simplex KKT conditions `p_i = c + α ∑_{i+j ≤ N} q_j` (on active coordinates) and `≤ 0`
   (on inactive coordinates), which our internal prefix-reduction proof uses to show that any global
   maximizer with `V ≥ 1` has monotone active prefixes `{0, ..., I}` and `{0, ..., J}` (`I + J ≥ N`).
2. **`Q_tri_even_global_le_on_beta3_to_one` & `continuous_even_global_max_on_beta3_to_one`**:
   Via the exact tail recurrence `(U_j, W_j)` (`U_3 < 0` on `[φ_inv, 1)` forcing `l ≤ 2`,
   `U_4 < 0` on `[β_3, φ_inv)` forcing `l ≤ 3`) and exact sum/difference algebra (`C_0..C_3`,
   including `B > 0`, `B = 0`, `B < 0`, and the `β_2, β_3` singularities), proves for EVERY
   even `N = 2r ≥ 2` (`m = r + 1 ≥ 2`) and EVERY `α ∈ [chebyshevAlpha 3, 1)`:
     `max_{μ ∈ P([0, 1])} I_{s,t,α}(μ) = max (V_even_sym_ext m α) (V_even_asym_ext m α)`
   with **NO symmetry restriction and NO support restriction whatsoever**!
   Combined with `T01_CompleteExt.reentrant_exact_root_exists_unique` (and `reentrantCubic m α < 0` on
   `[β_3, φ_inv]`), for every `m ≥ 4`, `α_re(m)` is the exact unrestricted global SSB onset on `[β_3, 1)`.
3. **`Q_tri_odd_global_le_on_beta2_to_one` & `continuous_odd_global_max_on_beta2_to_one`**:
   For EVERY odd `N = 2k - 1 ≥ 1` (`k ≥ 1`) and EVERY `α ∈ [φ_inv, 1)`:
     `max_{μ ∈ P([0, 1])} I_{s,t,α}(μ) = V_sym k α`
   closing the entire odd intermediate slit `[φ_inv, 1)` with **NO restriction**!
4. **`skewed_kkt_counterexample_r29`**:
   Explicit rational verification at `r = 29, N = 58, α = 4/5` of a full-graph skewed KKT stationary
   point (`p_31 > 0, q_30 = 0`) that is strictly suboptimal (`533972/386005 < 106996/77345`),
   demonstrating why naive all-`r` KKT-infeasibility fails while direct energy comparison succeeds.
-/

namespace TheoremataNoctis.T01

open MeasureTheory Set
open scoped BigOperators ENNReal Classical

/-! =========================================================================
    PART 1: SIMPLEX EXISTENCE & ELEMENTARY ALGEBRAIC KKT CONDITIONS
    ========================================================================= -/

/-- The probability simplex `Δ_{2N+2}` realized on `Fin (N + 1) ⊕ Fin (N + 1) → ℝ`. -/
private def sumSimplex (N : ℕ) : Set (Fin (N + 1) ⊕ Fin (N + 1) → ℝ) :=
  {v | (∀ x, 0 ≤ v x) ∧ ∑ x : Fin (N + 1) ⊕ Fin (N + 1), v x = 1}

private lemma continuous_finset_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private lemma isCompact_sumSimplex (N : ℕ) : IsCompact (sumSimplex N) := by
  have hsub : sumSimplex N ⊆ Set.pi Set.univ fun _ : Fin (N + 1) ⊕ Fin (N + 1) => Set.Icc (0 : ℝ) 1 := by
    intro v ⟨hv, hsum⟩ x _
    refine ⟨hv x, ?_⟩
    have hle : v x ≤ ∑ y : Fin (N + 1) ⊕ Fin (N + 1), v y :=
      Finset.single_le_sum (fun y _ => hv y) (Finset.mem_univ x)
    linarith
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin (N + 1) ⊕ Fin (N + 1) => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed : IsClosed (sumSimplex N) := by
    have h1 : IsClosed {v : Fin (N + 1) ⊕ Fin (N + 1) → ℝ | ∀ x, 0 ≤ v x} := by
      have : {v : Fin (N + 1) ⊕ Fin (N + 1) → ℝ | ∀ x, 0 ≤ v x} =
          ⋂ x : Fin (N + 1) ⊕ Fin (N + 1), {v | 0 ≤ v x} := by ext; simp
      rw [this]
      exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
    have h2 : IsClosed {v : Fin (N + 1) ⊕ Fin (N + 1) → ℝ |
        ∑ x : Fin (N + 1) ⊕ Fin (N + 1), v x = 1} :=
      isClosed_eq (continuous_finset_sum _ fun x _ => continuous_apply x) continuous_const
    exact h1.inter h2
  exact hbox.of_isClosed_subset hclosed hsub

private lemma continuous_Q_tri_sum (N : ℕ) (α : ℝ) :
    Continuous (fun v : Fin (N + 1) ⊕ Fin (N + 1) → ℝ =>
      Q_tri N α (fun i => v (Sum.inl i)) (fun j => v (Sum.inr j))) := by
  unfold Q_tri
  have hS : Continuous (fun v : Fin (N + 1) ⊕ Fin (N + 1) → ℝ =>
      ∑ i : Fin (N + 1), v (Sum.inl i) + ∑ j : Fin (N + 1), v (Sum.inr j)) :=
    (continuous_finset_sum _ fun i _ => continuous_apply (Sum.inl i)).add
      (continuous_finset_sum _ fun j _ => continuous_apply (Sum.inr j))
  have hP2 : Continuous (fun v : Fin (N + 1) ⊕ Fin (N + 1) → ℝ =>
      ∑ i : Fin (N + 1), (v (Sum.inl i)) ^ 2) :=
    continuous_finset_sum _ fun i _ => (continuous_apply (Sum.inl i)).pow 2
  have hQ2 : Continuous (fun v : Fin (N + 1) ⊕ Fin (N + 1) → ℝ =>
      ∑ j : Fin (N + 1), (v (Sum.inr j)) ^ 2) :=
    continuous_finset_sum _ fun j _ => (continuous_apply (Sum.inr j)).pow 2
  have hCross : Continuous (fun v : Fin (N + 1) ⊕ Fin (N + 1) → ℝ =>
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        if i.val + j.val ≤ N then v (Sum.inl i) * v (Sum.inr j) else 0) :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => by
      by_cases h : i.val + j.val ≤ N
      · simp only [h, ↓reduceIte]
        exact (continuous_apply (Sum.inl i)).mul (continuous_apply (Sum.inr j))
      · simp only [h, ↓reduceIte]; exact continuous_const
  exact ((hS.pow 2).sub hP2).sub hQ2 |>.add (continuous_const.mul hCross)

/-- Every `Q_tri N α` attains its global maximum on the simplex `Δ_{2N+2}`. -/
theorem Q_tri_exists_simplex_maximizer (N : ℕ) (α : ℝ) :
    ∃ p q : Fin (N + 1) → ℝ,
      (∀ i, 0 ≤ p i) ∧ (∀ j, 0 ≤ q j) ∧
      ∑ i : Fin (N + 1), p i + ∑ j : Fin (N + 1), q j = 1 ∧
      ∀ p' q' : Fin (N + 1) → ℝ, (∀ i, 0 ≤ p' i) → (∀ j, 0 ≤ q' j) →
        ∑ i : Fin (N + 1), p' i + ∑ j : Fin (N + 1), q' j = 1 →
        Q_tri N α p' q' ≤ Q_tri N α p q := by
  have hne : (sumSimplex N).Nonempty := by
    let x0 : Fin (N + 1) ⊕ Fin (N + 1) := Sum.inl ⟨0, Nat.succ_pos N⟩
    refine ⟨fun x => if x = x0 then 1 else 0, ?_, ?_⟩
    · intro x; dsimp only; split_ifs <;> norm_num
    · simp
  have hcomp : IsCompact (sumSimplex N) := isCompact_sumSimplex N
  have hcont : ContinuousOn (fun v : Fin (N + 1) ⊕ Fin (N + 1) → ℝ =>
      Q_tri N α (fun i => v (Sum.inl i)) (fun j => v (Sum.inr j))) (sumSimplex N) :=
    (continuous_Q_tri_sum N α).continuousOn
  obtain ⟨v, hv_mem, hv_max⟩ := hcomp.exists_isMaxOn hne hcont
  refine ⟨fun i => v (Sum.inl i), fun j => v (Sum.inr j),
    fun i => hv_mem.1 (Sum.inl i), fun j => hv_mem.1 (Sum.inr j), ?_, ?_⟩
  · have hsum := hv_mem.2
    rw [Fintype.sum_sum_type] at hsum; exact hsum
  · intro p' q' hp' hq' hsum'
    let v' : Fin (N + 1) ⊕ Fin (N + 1) → ℝ := Sum.elim p' q'
    have hv'_mem : v' ∈ sumSimplex N := by
      refine ⟨?_, ?_⟩
      · rintro (i | j)
        · exact hp' i
        · exact hq' j
      · rw [Fintype.sum_sum_type]; exact hsum'
    have hle := isMaxOn_iff.mp hv_max v' hv'_mem
    have heq1 : (fun i => v' (Sum.inl i)) = p' := rfl
    have heq2 : (fun j => v' (Sum.inr j)) = q' := rfl
    rw [heq1, heq2] at hle
    exact hle

/-- Exact algebraic KKT conditions for any simplex maximizer of `Q_tri N α` (`α > 0`):
    all active coordinates share the multiplier `c = 1 - V` and all inactive ones satisfy `≤ 0`. -/
theorem Q_tri_maximizer_kkt (N : ℕ) (α : ℝ) (hα : 0 < α)
    (p q : Fin (N + 1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hsum : ∑ i : Fin (N + 1), p i + ∑ j : Fin (N + 1), q j = 1)
    (hmax : ∀ p' q' : Fin (N + 1) → ℝ, (∀ i, 0 ≤ p' i) → (∀ j, 0 ≤ q' j) →
      ∑ i : Fin (N + 1), p' i + ∑ j : Fin (N + 1), q' j = 1 →
      Q_tri N α p' q' ≤ Q_tri N α p q) :
    let c : ℝ := 1 - Q_tri N α p q
    let Rp : Fin (N + 1) → ℝ := fun i => c + α * ∑ j : Fin (N + 1), if i.val + j.val ≤ N then q j else 0
    let Rq : Fin (N + 1) → ℝ := fun j => c + α * ∑ i : Fin (N + 1), if i.val + j.val ≤ N then p i else 0
    (∀ i, 0 < p i → p i = Rp i) ∧ (∀ i, p i = 0 → Rp i ≤ 0) ∧
    (∀ j, 0 < q j → q j = Rq j) ∧ (∀ j, q j = 0 → Rq j ≤ 0) := by
  intro c Rp Rq
  let gp : Fin (N + 1) → ℝ := fun i => -2 * p i + 2 * α * ∑ j : Fin (N + 1), if i.val + j.val ≤ N then q j else 0
  let gq : Fin (N + 1) → ℝ := fun j => -2 * q j + 2 * α * ∑ i : Fin (N + 1), if i.val + j.val ≤ N then p i else 0
  -- Elementary 1D perturbation: moving `ε` from an active coordinate to any other coordinate
  have hgrad_pp : ∀ a b : Fin (N + 1), 0 < p a → gp b ≤ gp a := by
    intro a b ha
    by_cases hab : a = b
    · subst hab; exact le_refl _
    by_contra hlt
    push Not at hlt
    set d := gp b - gp a
    have hd : 0 < d := sub_pos.mpr hlt
    set ε := min (p a) (d / 4)
    have hε_pos : 0 < ε := lt_min ha (by linarith)
    have hε_le_pa : ε ≤ p a := min_le_left _ _
    have hε_le_d : 2 * ε < d := by
      have : ε ≤ d / 4 := min_le_right _ _
      linarith
    let p' : Fin (N + 1) → ℝ := fun i => if i = a then p a - ε else if i = b then p b + ε else p i
    have hp' : ∀ i, 0 ≤ p' i := fun i => by
      dsimp [p']; split_ifs with h1 h2
      · linarith
      · linarith [hp b]
      · exact hp i
    have hsum' : ∑ i, p' i + ∑ j, q j = 1 := by
      have hdiff : ∑ i, (p' i - p i) = 0 := by
        have hpt : ∀ i, p' i - p i = (if i = b then ε else 0) + (if i = a then -ε else 0) := fun i => by
          dsimp [p']; by_cases h1 : i = a <;> by_cases h2 : i = b
          · exact absurd (h1.symm.trans h2) hab
          · subst h1; simp [hab]
          · subst h2; simp [Ne.symm hab]
          · simp [h1, h2]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]; ring
      rw [Finset.sum_sub_distrib] at hdiff; linarith
    have hQdiff : Q_tri N α p' q - Q_tri N α p q = ε * d - 2 * ε ^ 2 := by
      unfold Q_tri
      rw [hsum, hsum']
      have hsq : ∑ i, (p' i) ^ 2 - ∑ i, (p i) ^ 2 = 2 * ε * (p b - p a) + 2 * ε ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        have hpt : ∀ i, (p' i) ^ 2 - (p i) ^ 2 =
            (if i = b then 2 * ε * p b + ε ^ 2 else 0) +
            (if i = a then -2 * ε * p a + ε ^ 2 else 0) := fun i => by
          dsimp [p']; by_cases h1 : i = a <;> by_cases h2 : i = b
          · exact absurd (h1.symm.trans h2) hab
          · subst h1; simp [hab]; ring
          · subst h2; simp [Ne.symm hab]; ring
          · simp [h1, h2]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]; ring
      have hcr : (∑ i, ∑ j, if i.val + j.val ≤ N then p' i * q j else 0) -
          (∑ i, ∑ j, if i.val + j.val ≤ N then p i * q j else 0) =
          ε * ((∑ j, if b.val + j.val ≤ N then q j else 0) - (∑ j, if a.val + j.val ≤ N then q j else 0)) := by
        rw [← Finset.sum_sub_distrib]
        have hpt : ∀ i, (∑ j, if i.val + j.val ≤ N then p' i * q j else 0) -
            (∑ j, if i.val + j.val ≤ N then p i * q j else 0) =
            (if i = b then ε * ∑ j, if b.val + j.val ≤ N then q j else 0 else 0) +
            (if i = a then -ε * ∑ j, if a.val + j.val ≤ N then q j else 0 else 0) := fun i => by
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ j, (if i.val + j.val ≤ N then p' i * q j else 0) -
              (if i.val + j.val ≤ N then p i * q j else 0) =
              (p' i - p i) * (if i.val + j.val ≤ N then q j else 0) := fun j => by
            split_ifs <;> ring
          simp_rw [hterm, ← Finset.mul_sum]
          dsimp [p']; by_cases h1 : i = a <;> by_cases h2 : i = b
          · exact absurd (h1.symm.trans h2) hab
          · subst h1; simp [hab]
          · subst h2; simp [Ne.symm hab]
          · simp [h1, h2]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]; ring
      dsimp [d, gp]; linear_combination -hsq + 2 * α * hcr
    have hle := hmax p' q hp' hq hsum'
    nlinarith
  have hgrad_qq : ∀ a b : Fin (N + 1), 0 < q a → gq b ≤ gq a := by
    intro a b ha
    -- By symmetry of `Q_tri N α p q = Q_tri N α q p`, apply the same proof to `(q, p)`!
    have hsym : ∀ u v : Fin (N + 1) → ℝ, Q_tri N α u v = Q_tri N α v u := fun u v => by
      unfold Q_tri
      have hcr : ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (if i.val + j.val ≤ N then u i * v j else 0) =
          ∑ j : Fin (N + 1), ∑ i : Fin (N + 1), (if j.val + i.val ≤ N then v j * u i else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.add_comm, mul_comm]
      rw [hcr]; ring
    by_cases hab : a = b
    · subst hab; exact le_refl _
    by_contra hlt; push Not at hlt
    set d := gq b - gq a
    have hd : 0 < d := sub_pos.mpr hlt
    set ε := min (q a) (d / 4)
    have hε_pos : 0 < ε := lt_min ha (by linarith)
    have hε_le_qa : ε ≤ q a := min_le_left _ _
    have hε_le_d : 2 * ε < d := by have : ε ≤ d / 4 := min_le_right _ _; linarith
    let q' : Fin (N + 1) → ℝ := fun j => if j = a then q a - ε else if j = b then q b + ε else q j
    have hq' : ∀ j, 0 ≤ q' j := fun j => by
      dsimp [q']; split_ifs <;> linarith [hq b, hq j]
    have hsum' : ∑ i, p i + ∑ j, q' j = 1 := by
      have hdiff : ∑ j, (q' j - q j) = 0 := by
        have hpt : ∀ j, q' j - q j = (if j = b then ε else 0) + (if j = a then -ε else 0) := fun j => by
          dsimp [q']; by_cases h1 : j = a <;> by_cases h2 : j = b
          · exact absurd (h1.symm.trans h2) hab
          · subst h1; simp [hab]
          · subst h2; simp [Ne.symm hab]
          · simp [h1, h2]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]; ring
      rw [Finset.sum_sub_distrib] at hdiff; linarith
    have hQdiff : Q_tri N α p q' - Q_tri N α p q = ε * d - 2 * ε ^ 2 := by
      rw [hsym p q', hsym p q]; unfold Q_tri
      have hs1 : ∑ j, q j + ∑ i, p i = 1 := by linarith
      have hs2 : ∑ j, q' j + ∑ i, p i = 1 := by linarith
      rw [hs1, hs2]
      have hsq : ∑ j, (q' j) ^ 2 - ∑ j, (q j) ^ 2 = 2 * ε * (q b - q a) + 2 * ε ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        have hpt : ∀ j, (q' j) ^ 2 - (q j) ^ 2 =
            (if j = b then 2 * ε * q b + ε ^ 2 else 0) +
            (if j = a then -2 * ε * q a + ε ^ 2 else 0) := fun j => by
          dsimp [q']; by_cases h1 : j = a <;> by_cases h2 : j = b
          · exact absurd (h1.symm.trans h2) hab
          · subst h1; simp [hab]; ring
          · subst h2; simp [Ne.symm hab]; ring
          · simp [h1, h2]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]; ring
      have hcr : (∑ j, ∑ i, if j.val + i.val ≤ N then q' j * p i else 0) -
          (∑ j, ∑ i, if j.val + i.val ≤ N then q j * p i else 0) =
          ε * ((∑ i, if i.val + b.val ≤ N then p i else 0) - (∑ i, if i.val + a.val ≤ N then p i else 0)) := by
        rw [← Finset.sum_sub_distrib]
        have hpt : ∀ j, (∑ i, if j.val + i.val ≤ N then q' j * p i else 0) -
            (∑ i, if j.val + i.val ≤ N then q j * p i else 0) =
            (if j = b then ε * ∑ i, if i.val + b.val ≤ N then p i else 0 else 0) +
            (if j = a then -ε * ∑ i, if i.val + a.val ≤ N then p i else 0 else 0) := fun j => by
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ i, (if j.val + i.val ≤ N then q' j * p i else 0) -
              (if j.val + i.val ≤ N then q j * p i else 0) =
              (q' j - q j) * (if i.val + j.val ≤ N then p i else 0) := fun i => by
            rw [Nat.add_comm j.val i.val]; split_ifs <;> ring
          simp_rw [hterm, ← Finset.mul_sum]
          dsimp [q']; by_cases h1 : j = a <;> by_cases h2 : j = b
          · exact absurd (h1.symm.trans h2) hab
          · subst h1; simp [hab]
          · subst h2; simp [Ne.symm hab]
          · simp [h1, h2]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]; ring
      dsimp [d, gq]; linear_combination -hsq + 2 * α * hcr
    have hle := hmax p q' hp hq' hsum'
    nlinarith
  have hgrad_pq : ∀ a b : Fin (N + 1), 0 < p a → gq b ≤ gp a := by
    intro a b ha
    by_contra hlt; push Not at hlt
    set d := gq b - gp a
    have hd : 0 < d := sub_pos.mpr hlt
    set M := 2 + 2 * α
    have hM : 0 < M := by linarith
    set ε := min (p a) (d / (2 * M))
    have hε_pos : 0 < ε := lt_min ha (div_pos hd (by linarith))
    have hε_le_pa : ε ≤ p a := min_le_left _ _
    have hε_le_d : M * ε < d := by
      have h1 : ε ≤ d / (2 * M) := min_le_right _ _
      have h2 := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * M)).mp h1
      nlinarith
    let p' : Fin (N + 1) → ℝ := fun i => if i = a then p a - ε else p i
    let q' : Fin (N + 1) → ℝ := fun j => if j = b then q b + ε else q j
    have hp' : ∀ i, 0 ≤ p' i := fun i => by dsimp [p']; split_ifs <;> linarith [hp i]
    have hq' : ∀ j, 0 ≤ q' j := fun j => by dsimp [q']; split_ifs <;> linarith [hq b, hq j]
    have hsum' : ∑ i, p' i + ∑ j, q' j = 1 := by
      have h1 : ∑ i, (p' i - p i) = -ε := by
        have : ∀ i, p' i - p i = if i = a then -ε else 0 := fun i => by
          dsimp [p']
          by_cases h : i = a
          · subst h; simp
          · simp [h]
        simp_rw [this]; simp [Finset.sum_ite_eq']
      have h2 : ∑ j, (q' j - q j) = ε := by
        have : ∀ j, q' j - q j = if j = b then ε else 0 := fun j => by
          dsimp [q']
          by_cases h : j = b
          · subst h; simp
          · simp [h]
        simp_rw [this]; simp [Finset.sum_ite_eq']
      rw [Finset.sum_sub_distrib] at h1 h2; linarith
    have hQdiff : Q_tri N α p' q' - Q_tri N α p q =
        ε * d - (2 + if a.val + b.val ≤ N then 2 * α else 0) * ε ^ 2 := by
      unfold Q_tri; rw [hsum, hsum']
      have hsqP : ∑ i, (p' i) ^ 2 - ∑ i, (p i) ^ 2 = -2 * ε * p a + ε ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        have : ∀ i, (p' i) ^ 2 - (p i) ^ 2 = if i = a then -2 * ε * p a + ε ^ 2 else 0 := fun i => by
          dsimp [p']
          by_cases h : i = a
          · subst h; simp; ring
          · simp [h]
        simp_rw [this]; simp [Finset.sum_ite_eq']
      have hsqQ : ∑ j, (q' j) ^ 2 - ∑ j, (q j) ^ 2 = 2 * ε * q b + ε ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        have : ∀ j, (q' j) ^ 2 - (q j) ^ 2 = if j = b then 2 * ε * q b + ε ^ 2 else 0 := fun j => by
          dsimp [q']
          by_cases h : j = b
          · subst h; simp; ring
          · simp [h]
        simp_rw [this]; simp [Finset.sum_ite_eq']
      have hcr : (∑ i, ∑ j, if i.val + j.val ≤ N then p' i * q' j else 0) -
          (∑ i, ∑ j, if i.val + j.val ≤ N then p i * q j else 0) =
          ε * (∑ i, if i.val + b.val ≤ N then p i else 0) -
          ε * (∑ j, if a.val + j.val ≤ N then q j else 0) -
          (if a.val + b.val ≤ N then ε ^ 2 else 0) := by
        rw [← Finset.sum_sub_distrib]
        have hpt : ∀ i, (∑ j, if i.val + j.val ≤ N then p' i * q' j else 0) -
            (∑ j, if i.val + j.val ≤ N then p i * q j else 0) =
            (if i.val + b.val ≤ N then ε * p i else 0) +
            (if i = a then -ε * ∑ j, if a.val + j.val ≤ N then q j else 0 else 0) +
            (if i = a ∧ a.val + b.val ≤ N then -(ε ^ 2) else 0) := fun i => by
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ j, (if i.val + j.val ≤ N then p' i * q' j else 0) -
              (if i.val + j.val ≤ N then p i * q j else 0) =
              (if j = b then (if i.val + b.val ≤ N then ε * p i else 0) else 0) +
              (if i = a then (if a.val + j.val ≤ N then -ε * q j else 0) else 0) +
              (if j = b then (if i = a ∧ a.val + b.val ≤ N then -(ε ^ 2) else 0) else 0) := fun j => by
            dsimp [p', q']
            by_cases hi : i = a <;> by_cases hj : j = b
            · subst hi; subst hj; by_cases hle : i.val + j.val ≤ N <;> simp [hle]; ring
            · subst hi; by_cases hle : i.val + j.val ≤ N <;> simp [hle, hj]; ring
            · subst hj; by_cases hle : i.val + j.val ≤ N <;> simp [hle, hi]; ring
            · by_cases hle : i.val + j.val ≤ N <;> simp [hle, hi, hj]
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          by_cases hi : i = a
          · subst hi; simp only [↓reduceIte]
            have hneg : ∑ j : Fin (N + 1), (if i.val + j.val ≤ N then -ε * q j else 0) =
                -ε * ∑ j : Fin (N + 1), if i.val + j.val ≤ N then q j else 0 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
            rw [hneg]
          · simp [hi]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        have h1 : ∑ i : Fin (N + 1), (if i.val + b.val ≤ N then ε * p i else 0) =
            ε * ∑ i : Fin (N + 1), if i.val + b.val ≤ N then p i else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
        have h3 : ∑ i : Fin (N + 1), (if i = a ∧ a.val + b.val ≤ N then -(ε ^ 2) else 0) =
            if a.val + b.val ≤ N then -(ε ^ 2) else 0 := by
          by_cases hle : a.val + b.val ≤ N <;> simp [hle]
        rw [h1, h3]; split_ifs <;> ring
      dsimp [d, gp, gq]; by_cases hle : a.val + b.val ≤ N <;> simp only [hle, ↓reduceIte] at hcr ⊢ <;>
        linear_combination -hsqP - hsqQ + 2 * α * hcr
    have hcoeff : (2 + if a.val + b.val ≤ N then 2 * α else 0) ≤ M := by
      dsimp [M]; split_ifs <;> linarith
    have hle := hmax p' q' hp' hq' hsum'
    nlinarith [sq_nonneg ε]
  have hgrad_qp : ∀ a b : Fin (N + 1), 0 < q a → gp b ≤ gq a := by
    intro a b ha
    by_contra hlt; push Not at hlt
    set d := gp b - gq a
    have hd : 0 < d := sub_pos.mpr hlt
    set M := 2 + 2 * α
    have hM : 0 < M := by linarith
    set ε := min (q a) (d / (2 * M))
    have hε_pos : 0 < ε := lt_min ha (div_pos hd (by linarith))
    have hε_le_qa : ε ≤ q a := min_le_left _ _
    have hε_le_d : M * ε < d := by
      have h1 := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * M)).mp (min_le_right (q a) (d / (2 * M)))
      nlinarith
    let p' : Fin (N + 1) → ℝ := fun i => if i = b then p b + ε else p i
    let q' : Fin (N + 1) → ℝ := fun j => if j = a then q a - ε else q j
    have hp' : ∀ i, 0 ≤ p' i := fun i => by dsimp [p']; split_ifs <;> linarith [hp b, hp i]
    have hq' : ∀ j, 0 ≤ q' j := fun j => by dsimp [q']; split_ifs <;> linarith [hq j]
    have hsum' : ∑ i, p' i + ∑ j, q' j = 1 := by
      have h1 : ∑ i, (p' i - p i) = ε := by
        have : ∀ i, p' i - p i = if i = b then ε else 0 := fun i => by
          dsimp [p']
          by_cases h : i = b
          · subst h; simp
          · simp [h]
        simp_rw [this]; simp [Finset.sum_ite_eq']
      have h2 : ∑ j, (q' j - q j) = -ε := by
        have : ∀ j, q' j - q j = if j = a then -ε else 0 := fun j => by
          dsimp [q']
          by_cases h : j = a
          · subst h; simp
          · simp [h]
        simp_rw [this]; simp [Finset.sum_ite_eq']
      rw [Finset.sum_sub_distrib] at h1 h2; linarith
    have hQdiff : Q_tri N α p' q' - Q_tri N α p q =
        ε * d - (2 + if b.val + a.val ≤ N then 2 * α else 0) * ε ^ 2 := by
      unfold Q_tri; rw [hsum, hsum']
      have hsqP : ∑ i, (p' i) ^ 2 - ∑ i, (p i) ^ 2 = 2 * ε * p b + ε ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        have : ∀ i, (p' i) ^ 2 - (p i) ^ 2 = if i = b then 2 * ε * p b + ε ^ 2 else 0 := fun i => by
          dsimp [p']
          by_cases h : i = b
          · subst h; simp; ring
          · simp [h]
        simp_rw [this]; simp [Finset.sum_ite_eq']
      have hsqQ : ∑ j, (q' j) ^ 2 - ∑ j, (q j) ^ 2 = -2 * ε * q a + ε ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        have : ∀ j, (q' j) ^ 2 - (q j) ^ 2 = if j = a then -2 * ε * q a + ε ^ 2 else 0 := fun j => by
          dsimp [q']
          by_cases h : j = a
          · subst h; simp; ring
          · simp [h]
        simp_rw [this]; simp [Finset.sum_ite_eq']
      have hcr : (∑ i, ∑ j, if i.val + j.val ≤ N then p' i * q' j else 0) -
          (∑ i, ∑ j, if i.val + j.val ≤ N then p i * q j else 0) =
          ε * (∑ j, if b.val + j.val ≤ N then q j else 0) -
          ε * (∑ i, if i.val + a.val ≤ N then p i else 0) -
          (if b.val + a.val ≤ N then ε ^ 2 else 0) := by
        rw [← Finset.sum_sub_distrib]
        have hpt : ∀ i, (∑ j, if i.val + j.val ≤ N then p' i * q' j else 0) -
            (∑ j, if i.val + j.val ≤ N then p i * q j else 0) =
            (if i = b then ε * ∑ j, if b.val + j.val ≤ N then q j else 0 else 0) +
            (if i.val + a.val ≤ N then -ε * p i else 0) +
            (if i = b ∧ b.val + a.val ≤ N then -(ε ^ 2) else 0) := fun i => by
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ j, (if i.val + j.val ≤ N then p' i * q' j else 0) -
              (if i.val + j.val ≤ N then p i * q j else 0) =
              (if i = b then (if b.val + j.val ≤ N then ε * q j else 0) else 0) +
              (if j = a then (if i.val + a.val ≤ N then -ε * p i else 0) else 0) +
              (if j = a then (if i = b ∧ b.val + a.val ≤ N then -(ε ^ 2) else 0) else 0) := fun j => by
            dsimp [p', q']
            by_cases hi : i = b <;> by_cases hj : j = a
            · subst hi; subst hj; by_cases hle : i.val + j.val ≤ N <;> simp [hle]; ring
            · subst hi; by_cases hle : i.val + j.val ≤ N <;> simp [hle, hj]; ring
            · subst hj; by_cases hle : i.val + j.val ≤ N <;> simp [hle, hi]; ring
            · by_cases hle : i.val + j.val ≤ N <;> simp [hle, hi, hj]
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          by_cases hi : i = b
          · subst hi; simp only [↓reduceIte]
            have hpos_q : ∑ j : Fin (N + 1), (if i.val + j.val ≤ N then ε * q j else 0) =
                ε * ∑ j : Fin (N + 1), if i.val + j.val ≤ N then q j else 0 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
            rw [hpos_q]
          · simp [hi]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        have h2 : ∑ i : Fin (N + 1), (if i.val + a.val ≤ N then -ε * p i else 0) =
            -ε * ∑ i : Fin (N + 1), if i.val + a.val ≤ N then p i else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
        have h3 : ∑ i : Fin (N + 1), (if i = b ∧ b.val + a.val ≤ N then -(ε ^ 2) else 0) =
            if b.val + a.val ≤ N then -(ε ^ 2) else 0 := by
          by_cases hle : b.val + a.val ≤ N <;> simp [hle]
        rw [h2, h3]; split_ifs <;> ring
      dsimp [d, gp, gq]; by_cases hle : b.val + a.val ≤ N <;> simp only [hle, ↓reduceIte] at hcr ⊢ <;>
        linear_combination -hsqP - hsqQ + 2 * α * hcr
    have hcoeff : (2 + if b.val + a.val ≤ N then 2 * α else 0) ≤ M := by
      dsimp [M]; split_ifs <;> linarith
    have hle := hmax p' q' hp' hq' hsum'
    nlinarith [sq_nonneg ε]
  -- Now extract the common multiplier `lam` and verify `lam = 2 * (Q_tri - 1) = -2 * c`!
  have ⟨lam, hlam_p_eq, hlam_p_le, hlam_q_eq, hlam_q_le⟩ :
      ∃ lam : ℝ,
        (∀ i, 0 < p i → gp i = lam) ∧ (∀ i, gp i ≤ lam) ∧
        (∀ j, 0 < q j → gq j = lam) ∧ (∀ j, gq j ≤ lam) := by
    by_cases hexP : ∃ a, 0 < p a
    · obtain ⟨a, ha⟩ := hexP
      refine ⟨gp a, fun i hi => le_antisymm (hgrad_pp a i ha) (hgrad_pp i a hi),
        fun i => hgrad_pp a i ha,
        fun j hj => le_antisymm (hgrad_pq a j ha) (hgrad_qp j a hj),
        fun j => hgrad_pq a j ha⟩
    · push Not at hexP
      have ⟨a, ha⟩ : ∃ a, 0 < q a := by
        by_contra hall; push Not at hall
        have hp0 : ∑ i, p i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hexP i) (hp i)
        have hq0 : ∑ j, q j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (hall j) (hq j)
        linarith
      refine ⟨gq a, fun i hi => absurd hi (not_lt.mpr (hexP i)),
        fun i => hgrad_qp a i ha,
        fun j hj => le_antisymm (hgrad_qq a j ha) (hgrad_qq j a hj),
        fun j => hgrad_qq a j ha⟩
  -- Euler identity: `∑ p_i gp_i + ∑ q_j gq_j = 2 (Q_tri - 1) = -2 c`!
  have hlam_val : lam = -2 * c := by
    have h1 : ∑ i, p i * gp i + ∑ j, q j * gq j = lam := by
      have hp_eq : ∀ i, p i * gp i = p i * lam := fun i => by
        rcases eq_or_lt_of_le (hp i) with h0 | hpos
        · rw [← h0]; ring
        · rw [hlam_p_eq i hpos]
      have hq_eq : ∀ j, q j * gq j = q j * lam := fun j => by
        rcases eq_or_lt_of_le (hq j) with h0 | hpos
        · rw [← h0]; ring
        · rw [hlam_q_eq j hpos]
      simp_rw [hp_eq, hq_eq]
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, hsum, one_mul]
    have h2 : ∑ i, p i * gp i + ∑ j, q j * gq j = 2 * (Q_tri N α p q - 1) := by
      have hP : ∑ i, p i * gp i = -2 * ∑ i, (p i) ^ 2 +
          2 * α * ∑ i, ∑ j, if i.val + j.val ≤ N then p i * q j else 0 := by
        have hpt : ∀ i, p i * gp i = (-2) * (p i) ^ 2 +
            (2 * α) * ∑ j, if i.val + j.val ≤ N then p i * q j else 0 := fun i => by
          dsimp [gp]
          rw [show 2 * α * ∑ j, (if i.val + j.val ≤ N then p i * q j else 0) =
              p i * (2 * α * ∑ j, if i.val + j.val ≤ N then q j else 0) by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring]
          ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hQ : ∑ j, q j * gq j = -2 * ∑ j, (q j) ^ 2 +
          2 * α * ∑ i, ∑ j, if i.val + j.val ≤ N then p i * q j else 0 := by
        have hpt : ∀ j, q j * gq j = (-2) * (q j) ^ 2 +
            (2 * α) * ∑ i, if i.val + j.val ≤ N then p i * q j else 0 := fun j => by
          dsimp [gq]
          rw [show 2 * α * ∑ i, (if i.val + j.val ≤ N then p i * q j else 0) =
              q j * (2 * α * ∑ i, if i.val + j.val ≤ N then p i else 0) by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring]
          ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_comm]
      unfold Q_tri; rw [hsum]
      linarith
    dsimp [c]; linarith
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have := hlam_p_eq i hi; rw [hlam_val] at this; dsimp [gp, Rp] at this ⊢; linarith
  · have := hlam_p_le i; rw [hlam_val] at this; dsimp [gp, Rp] at this ⊢; rw [hi] at this; linarith
  · have := hlam_q_eq j hj; rw [hlam_val] at this; dsimp [gq, Rq] at this ⊢; linarith
  · have := hlam_q_le j; rw [hlam_val] at this; dsimp [gq, Rq] at this ⊢; rw [hj] at this; linarith

/-! =========================================================================
    PART 2: EXACT PREFIX STRUCTURE & SHORT-TAIL RECURRENCE (`l ≤ 2` / `l ≤ 3`)
    ========================================================================= -/

/-- Helper: `chebyshevAlpha` is strictly decreasing (`L₁ < L₂ → chebyshevAlpha L₂ < chebyshevAlpha L₁`). -/
lemma chebyshevAlpha_strictAnti : StrictAnti chebyshevAlpha := by
  intro a b hab
  rw [chebyshevAlpha_eq_two_sin, chebyshevAlpha_eq_two_sin]
  have ha : (0 : ℝ) < 2 * (a : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < 2 * (b : ℝ) + 1 := by positivity
  have hlt : Real.pi / (2 * (2 * (b : ℝ) + 1)) < Real.pi / (2 * (2 * (a : ℝ) + 1)) := by
    apply div_lt_div_of_pos_left Real.pi_pos (by positivity)
    have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    linarith
  have hle_pi2 : Real.pi / (2 * (2 * (a : ℝ) + 1)) ≤ Real.pi / 2 := by
    apply div_le_div_of_nonneg_left Real.pi_pos.le two_pos
    have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    linarith
  have hsin := Real.strictMonoOn_sin
    ⟨by linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / (2 * (2 * (b : ℝ) + 1)) by positivity],
     le_trans hlt.le hle_pi2⟩
    ⟨by linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / (2 * (2 * (a : ℝ) + 1)) by positivity],
     hle_pi2⟩
    hlt
  linarith

/-- Helper: for any `N ≥ 0` and `α ≥ chebyshevAlpha (N + 1)`, `∃ (p, q) ∈ Δ_{2N+2}` with `Q_tri N α p q ≥ 1`. -/
lemma exists_Q_tri_ge_one_of_ge_waterline (N : ℕ) (α : ℝ) (hα : chebyshevAlpha (N + 1) ≤ α) :
    ∃ p q : Fin (N + 1) → ℝ,
      (∀ i, 0 ≤ p i) ∧ (∀ j, 0 ≤ q j) ∧
      ∑ i : Fin (N + 1), p i + ∑ j : Fin (N + 1), q j = 1 ∧
      1 ≤ Q_tri N α p q := by
  obtain ⟨p, hp, hsum, hQ1⟩ := Q_tri_waterline_attained N
  refine ⟨p, p, fun i => (hp i).le, fun i => (hp i).le, by linarith, ?_⟩
  have hcross_nn : 0 ≤ ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      if i.val + j.val ≤ N then p i * p j else 0 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact mul_nonneg (hp i).le (hp j).le
      · exact le_refl 0
  have hmono : Q_tri N (chebyshevAlpha (N + 1)) p p ≤ Q_tri N α p p := by
    unfold Q_tri; nlinarith
  linarith

/-- Sign of `chebyshevAlpha 3` polynomial `a^3 - a^2 - 2a + 1` on `[β_3, φ_inv)`: nonpositive! -/
lemma hept_cubic_nonpos_on_beta3_to_phi_inv (α : ℝ)
    (hlo : chebyshevAlpha 3 ≤ α) (hhi : α < φ_inv) :
    α ^ 3 - α ^ 2 - 2 * α + 1 ≤ 0 := by
  obtain ⟨hroot, hb3_pos, hb3_lt1⟩ := chebyshevAlpha_three_cubic
  set b := chebyshevAlpha 3
  -- Factor `f(α) - f(b) = (α - b) * (α^2 + (b - 1) α + (b^2 - b - 2))`
  have hfac : α ^ 3 - α ^ 2 - 2 * α + 1 =
      (α - b) * (α ^ 2 + (b - 1) * α + (b ^ 2 - b - 2)) := by
    linarith [show (α - b) * (α ^ 2 + (b - 1) * α + (b ^ 2 - b - 2)) =
        (α ^ 3 - α ^ 2 - 2 * α + 1) - (b ^ 3 - b ^ 2 - 2 * b + 1) by ring]
  rw [hfac]
  have hphi_lt : φ_inv < 1 := φ_inv_lt_one
  have hb_lt_phi : b < φ_inv := by
    rw [← chebyshevAlpha_two]
    exact chebyshevAlpha_strictAnti (by omega)
  have hquad_neg : α ^ 2 + (b - 1) * α + (b ^ 2 - b - 2) < 0 := by
    -- Since `0 < b < φ_inv`, `b^2 < φ_inv^2 = 1 - φ_inv`, and `α < φ_inv`
    have hα_pos : 0 < α := lt_of_lt_of_le hb3_pos hlo
    have hphi_sq := φ_inv_sq
    nlinarith
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlo) hquad_neg.le

private lemma V_even_sym_ext_of_Usym (m : ℕ) (hm : 2 ≤ m) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    1 + (α - 1 / (((m : ℝ) - 1) + (2 - α) / (1 + α - α ^ 2))) / 2 = V_even_sym_ext m α := by
  have h1pama2 : 0 < 1 + α - α ^ 2 := by nlinarith
  have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set N1 : ℝ := (m : ℝ) + 1 + ((m : ℝ) - 2) * α - ((m : ℝ) - 1) * α ^ 2
  have hN1_eq : ((m : ℝ) - 1) + (2 - α) / (1 + α - α ^ 2) = N1 / (1 + α - α ^ 2) := by
    rw [eq_div_iff h1pama2.ne']; dsimp [N1]; field_simp [h1pama2.ne']; ring
  have hN1_pos : 0 < N1 := by
    have h1 : 0 < (2 - α) / (1 + α - α ^ 2) := div_pos (by linarith) h1pama2
    have h2 : 0 < ((m : ℝ) - 1) + (2 - α) / (1 + α - α ^ 2) := by linarith
    have h3 := mul_pos h2 h1pama2
    rw [hN1_eq, div_mul_cancel₀ _ h1pama2.ne'] at h3; exact h3
  rw [hN1_eq, one_div_div]
  have hlhs : 1 + (α - (1 + α - α ^ 2) / N1) / 2 =
      ((2 + α) * N1 - (1 + α - α ^ 2)) / (2 * N1) := by
    rw [eq_div_iff (by positivity : 2 * N1 ≠ 0)]; field_simp [hN1_pos.ne']; ring
  rw [hlhs]; unfold V_even_sym_ext
  have hden2 : 2 * (((m : ℝ) - 1) * α ^ 2 - ((m : ℝ) - 2) * α - ((m : ℝ) + 1)) ≠ 0 := by
    have : 2 * (((m : ℝ) - 1) * α ^ 2 - ((m : ℝ) - 2) * α - ((m : ℝ) + 1)) = -2 * N1 := by dsimp [N1]; ring
    rw [this]; linarith
  rw [div_eq_div_iff (by positivity : 2 * N1 ≠ 0) hden2]; dsimp [N1]; ring

private lemma V_even_asym_ext_of_Uasym (m : ℕ) (hm : 2 ≤ m) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    1 + (α - 1 / (((m : ℝ) - 1 / 2) + 1 / (1 + α) -
      (1 / 4) / (((m : ℝ) - 1 / 2) + 1 / α + 1 / (1 - α)))) / 2 = V_even_asym_ext m α := by
  have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1ma : 0 < 1 - α := sub_pos.mpr hα1
  have h1pa : 0 < 1 + α := by linarith
  set P1 : ℝ := 2 + (2 * (m : ℝ) - 1) * α * (1 - α)
  have hP1_pos : 0 < P1 := by
    have : 0 < (2 * (m : ℝ) - 1) * α * (1 - α) := mul_pos (mul_pos (by linarith) hα0) h1ma
    dsimp [P1]; linarith
  have hB1_eq : ((m : ℝ) - 1 / 2) + 1 / α + 1 / (1 - α) = P1 / (2 * α * (1 - α)) := by
    rw [eq_div_iff (by positivity : 2 * α * (1 - α) ≠ 0)]
    dsimp [P1]; field_simp [hα0.ne', h1ma.ne']; ring
  have hB1_pos : 0 < ((m : ℝ) - 1 / 2) + 1 / α + 1 / (1 - α) := by
    rw [hB1_eq]; exact div_pos hP1_pos (by positivity)
  have hB1_gt1 : 1 < ((m : ℝ) - 1 / 2) + 1 / α + 1 / (1 - α) := by
    have h1 : 0 < 1 / α := by positivity
    have h2 : 0 < 1 / (1 - α) := by positivity
    linarith
  have hU_pos : 0 < ((m : ℝ) - 1 / 2) + 1 / (1 + α) -
      (1 / 4) / (((m : ℝ) - 1 / 2) + 1 / α + 1 / (1 - α)) := by
    have hq4 : (1 / 4) / (((m : ℝ) - 1 / 2) + 1 / α + 1 / (1 - α)) < 1 / 4 := by
      rw [div_lt_iff₀ hB1_pos]; linarith
    have h3 : 0 < 1 / (1 + α) := by positivity
    linarith
  set Nasym : ℝ := ((2 * (m : ℝ) - 1) * (1 + α) + 2) * P1 - α * (1 - α) * (1 + α)
  set Dasym : ℝ := 2 * (1 + α) * P1
  have hDasym_pos : 0 < Dasym := mul_pos (mul_pos two_pos h1pa) hP1_pos
  have hU_eq : ((m : ℝ) - 1 / 2) + 1 / (1 + α) -
      (1 / 4) / (((m : ℝ) - 1 / 2) + 1 / α + 1 / (1 - α)) = Nasym / Dasym := by
    rw [hB1_eq, div_div_eq_mul_div, eq_div_iff hDasym_pos.ne']
    have h1 : (((m : ℝ) - 1 / 2) + 1 / (1 + α) - (1 / 4) * (2 * α * (1 - α)) / P1) * (2 * (1 + α) * P1) =
        ((2 * (m : ℝ) - 1) * (1 + α) + 2) * P1 - α * (1 - α) * (1 + α) := by
      field_simp [h1pa.ne', hP1_pos.ne']; ring
    dsimp [Nasym, Dasym]; linarith
  have hNasym_pos : 0 < Nasym := by
    have h1 := mul_pos hU_pos hDasym_pos
    rw [hU_eq, div_mul_cancel₀ _ hDasym_pos.ne'] at h1; exact h1
  rw [hU_eq, one_div_div]
  have hlhs : 1 + (α - Dasym / Nasym) / 2 = ((2 + α) * Nasym - Dasym) / (2 * Nasym) := by
    rw [eq_div_iff (by positivity : 2 * Nasym ≠ 0)]; field_simp [hNasym_pos.ne']; ring
  rw [hlhs]; unfold V_even_asym_ext
  have hden_eq : 2 * (m : ℝ) * ((m : ℝ) - 1) * α ^ 3 + (2 * (m : ℝ) - 1) * α ^ 2
      - 2 * ((m : ℝ) ^ 2 + (m : ℝ) - 1) * α - (2 * (m : ℝ) + 1) = -Nasym / 2 := by
    dsimp [Nasym, P1]; ring
  have hden2 : 2 * (m : ℝ) * ((m : ℝ) - 1) * α ^ 3 + (2 * (m : ℝ) - 1) * α ^ 2
      - 2 * ((m : ℝ) ^ 2 + (m : ℝ) - 1) * α - (2 * (m : ℝ) + 1) ≠ 0 := by
    rw [hden_eq]; linarith
  rw [div_eq_div_iff (by positivity : 2 * Nasym ≠ 0) hden2]; dsimp [Nasym, Dasym, P1]; ring

private lemma V_sym_of_Uodd (k : ℕ) (hk : 1 ≤ k) (α : ℝ) (hα0 : 0 < α) :
    1 + (α - 1 / ((k : ℝ) + 1 / (1 + α))) / 2 = V_sym k α := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1pa : 0 < 1 + α := by linarith
  have hDs : 0 < (k : ℝ) * α + (k : ℝ) + 1 := by positivity
  have hU : (k : ℝ) + 1 / (1 + α) = ((k : ℝ) * α + (k : ℝ) + 1) / (1 + α) := by
    rw [eq_div_iff h1pa.ne']; field_simp [h1pa.ne']; ring
  rw [hU, one_div_div]; unfold V_sym
  have hlhs : 1 + (α - (1 + α) / ((k : ℝ) * α + (k : ℝ) + 1)) / 2 =
      ((2 + α) * ((k : ℝ) * α + (k : ℝ) + 1) - (1 + α)) / (2 * ((k : ℝ) * α + (k : ℝ) + 1)) := by
    rw [eq_div_iff (by positivity : 2 * ((k : ℝ) * α + (k : ℝ) + 1) ≠ 0)]
    field_simp [hDs.ne']; ring
  rw [hlhs]; congr 1; ring

set_option maxHeartbeats 1600000 in
/-- Core prefix-energy upper bound: for ANY simplex maximizer `(p, q)` of `Q_tri N α` with `V ≥ 1`
    and `α ∈ [chebyshevAlpha 3, 1)`:
    - If `N = 2r` (`r ≥ 1`, `m = r + 1`), then `Q_tri (2r) α p q ≤ max (V_even_sym_ext m α) (V_even_asym_ext m α)`;
    - If `N = 2k - 1` (`k ≥ 1`) and `α ≥ φ_inv`, then `Q_tri (2k - 1) α p q ≤ V_sym k α`. -/
private theorem prefix_kkt_energy_bound (N : ℕ) (α : ℝ) (hα_lo : chebyshevAlpha 3 ≤ α) (hα_lt1 : α < 1)
    (p q : Fin (N + 1) → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hsum : ∑ i : Fin (N + 1), p i + ∑ j : Fin (N + 1), q j = 1)
    (hV1 : 1 ≤ Q_tri N α p q)
    (hmax : ∀ p' q' : Fin (N + 1) → ℝ, (∀ i, 0 ≤ p' i) → (∀ j, 0 ≤ q' j) →
      ∑ i : Fin (N + 1), p' i + ∑ j : Fin (N + 1), q' j = 1 →
      Q_tri N α p' q' ≤ Q_tri N α p q) :
    (∀ r : ℕ, 1 ≤ r → N = 2 * r →
      Q_tri N α p q ≤ max (V_even_sym_ext (r + 1) α) (V_even_asym_ext (r + 1) α)) ∧
    (∀ k : ℕ, 1 ≤ k → N = 2 * k - 1 → φ_inv ≤ α →
      Q_tri N α p q ≤ V_sym k α) := by
  have hb3_pos : 0 < chebyshevAlpha 3 := chebyshevAlpha_pos 3
  have hα_pos : 0 < α := lt_of_lt_of_le hb3_pos hα_lo
  have h1ma_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
  have h1pa_pos : 0 < 1 + α := by linarith
  have h1pama2_pos : 0 < 1 + α - α ^ 2 := by nlinarith
  have hα2_lt_α : α ^ 2 < α := by rw [sq]; exact mul_lt_of_lt_one_right hα_pos hα_lt1
  have hα2_lt1 : α ^ 2 < 1 := lt_trans hα2_lt_α hα_lt1
  have hα3_lt_α2 : α ^ 3 < α ^ 2 := by rw [pow_succ]; exact mul_lt_of_lt_one_right (sq_pos_of_pos hα_pos) hα_lt1
  have hden3p_top : 0 < 1 + 2 * α - α ^ 2 - α ^ 3 := by linarith
  have hphi_gt_half : (1 : ℝ) / 2 < φ_inv := by
    unfold φ_inv
    have h5 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hq_of_ge_phi : φ_inv ≤ α → 0 ≤ α ^ 2 + α - 1 := fun h => by
    have hsq := φ_inv_sq; have hpos := φ_inv_pos
    have : φ_inv ^ 2 ≤ α ^ 2 := sq_le_sq' (by linarith) h
    linarith
  have hq_of_lt_phi : α < φ_inv → 0 < 1 - α - α ^ 2 := fun h => by
    have hsq := φ_inv_sq; have hpos := φ_inv_pos
    have : α ^ 2 < φ_inv ^ 2 := sq_lt_sq' (by linarith) h
    linarith
  have hge_phi_of_q : 1 - α - α ^ 2 < 0 → φ_inv ≤ α := fun h => by
    by_contra hlt; push Not at hlt; linarith [hq_of_lt_phi hlt]
  -- Step 1: KKT conditions and both sides active
  have hkkt := Q_tri_maximizer_kkt N α hα_pos p q hp hq hsum hmax
  dsimp only at hkkt
  set V : ℝ := Q_tri N α p q
  set c : ℝ := 1 - V
  let Rp : Fin (N + 1) → ℝ := fun i => c + α * ∑ j : Fin (N + 1), if i.val + j.val ≤ N then q j else 0
  let Rq : Fin (N + 1) → ℝ := fun j => c + α * ∑ i : Fin (N + 1), if i.val + j.val ≤ N then p i else 0
  have ⟨hp_eq, hp_le, hq_eq, hq_le⟩ := hkkt
  have hP_active : ∃ i : Fin (N + 1), 0 < p i := by
    by_contra hall; push Not at hall
    have hp0 : ∀ i, p i = 0 := fun i => le_antisymm (hall i) (hp i)
    have hsp0 : ∑ i, p i = 0 := Finset.sum_eq_zero fun i _ => hp0 i
    have hsq1 : ∑ j, q j = 1 := by linarith
    have hCS := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (N + 1)))) (f := q)
    simp only [Finset.card_univ, Fintype.card_fin] at hCS
    rw [hsq1] at hCS
    have hQ_lt : Q_tri N α p q < 1 := by
      unfold Q_tri; rw [hsum]
      have hcr0 : ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (if i.val + j.val ≤ N then p i * q j else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hp0 i]; simp
      have hsp2 : ∑ i, (p i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by rw [hp0 i]; ring
      rw [hcr0, hsp2]
      have hpos_sq : 0 < ∑ j, (q j) ^ 2 := by
        have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      linarith
    linarith
  have hQ_active : ∃ j : Fin (N + 1), 0 < q j := by
    by_contra hall; push Not at hall
    have hq0 : ∀ j, q j = 0 := fun j => le_antisymm (hall j) (hq j)
    have hsq0 : ∑ j, q j = 0 := Finset.sum_eq_zero fun j _ => hq0 j
    have hsp1 : ∑ i, p i = 1 := by linarith
    have hCS := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (N + 1)))) (f := p)
    simp only [Finset.card_univ, Fintype.card_fin] at hCS
    rw [hsp1] at hCS
    have hQ_lt : Q_tri N α p q < 1 := by
      unfold Q_tri; rw [hsum]
      have hcr0 : ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (if i.val + j.val ≤ N then p i * q j else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hq0 j]; simp
      have hsq2 : ∑ j, (q j) ^ 2 = 0 := Finset.sum_eq_zero fun j _ => by rw [hq0 j]; ring
      rw [hcr0, hsq2]
      have hpos_sq : 0 < ∑ i, (p i) ^ 2 := by
        have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      linarith
    linarith
  -- Step 2: `Rp, Rq` are antitone, so `p, q` are antitone and supported on exact prefixes `{0..I}, {0..J}`!
  have hRp_anti : ∀ i₁ i₂ : Fin (N + 1), i₁.val ≤ i₂.val → Rp i₂ ≤ Rp i₁ := fun i₁ i₂ hle => by
    dsimp [Rp]
    have hsum_le : ∑ j : Fin (N + 1), (if i₂.val + j.val ≤ N then q j else 0) ≤
        ∑ j : Fin (N + 1), (if i₁.val + j.val ≤ N then q j else 0) :=
      Finset.sum_le_sum fun j _ => by
        split_ifs with h2 h1
        · exact le_refl _
        · omega
        · exact hq j
        · exact le_refl _
    nlinarith
  have hRq_anti : ∀ j₁ j₂ : Fin (N + 1), j₁.val ≤ j₂.val → Rq j₂ ≤ Rq j₁ := fun j₁ j₂ hle => by
    dsimp [Rq]
    have hsum_le : ∑ i : Fin (N + 1), (if i.val + j₂.val ≤ N then p i else 0) ≤
        ∑ i : Fin (N + 1), (if i.val + j₁.val ≤ N then p i else 0) :=
      Finset.sum_le_sum fun i _ => by
        split_ifs with h2 h1
        · exact le_refl _
        · omega
        · exact hp i
        · exact le_refl _
    nlinarith
  have hp_anti : ∀ i₁ i₂ : Fin (N + 1), i₁.val ≤ i₂.val → p i₂ ≤ p i₁ := fun i₁ i₂ hle => by
    rcases eq_or_lt_of_le (hp i₂) with h0 | hpos2
    · rw [← h0]; exact hp i₁
    · have hRp2 : 0 < Rp i₂ := by have := hp_eq i₂ hpos2; dsimp [Rp, c, V] at this ⊢; linarith
      have hRp1 : 0 < Rp i₁ := lt_of_lt_of_le hRp2 (hRp_anti i₁ i₂ hle)
      have hpos1 : 0 < p i₁ := by
        rcases eq_or_lt_of_le (hp i₁) with h0 | hpos
        · have := hp_le i₁ h0.symm; dsimp [Rp, c, V] at this hRp1; linarith
        · exact hpos
      have he1 := hp_eq i₁ hpos1; have he2 := hp_eq i₂ hpos2
      have hanti := hRp_anti i₁ i₂ hle; dsimp [Rp, c, V] at he1 he2 hanti; linarith
  have hq_anti : ∀ j₁ j₂ : Fin (N + 1), j₁.val ≤ j₂.val → q j₂ ≤ q j₁ := fun j₁ j₂ hle => by
    rcases eq_or_lt_of_le (hq j₂) with h0 | hpos2
    · rw [← h0]; exact hq j₁
    · have hRq2 : 0 < Rq j₂ := by have := hq_eq j₂ hpos2; dsimp [Rq, c, V] at this ⊢; linarith
      have hRq1 : 0 < Rq j₁ := lt_of_lt_of_le hRq2 (hRq_anti j₁ j₂ hle)
      have hpos1 : 0 < q j₁ := by
        rcases eq_or_lt_of_le (hq j₁) with h0 | hpos
        · have := hq_le j₁ h0.symm; dsimp [Rq, c, V] at this hRq1; linarith
        · exact hpos
      have he1 := hq_eq j₁ hpos1; have he2 := hq_eq j₂ hpos2
      have hanti := hRq_anti j₁ j₂ hle; dsimp [Rq, c, V] at he1 he2 hanti; linarith
  -- Define last positive indices `I, J`
  let sP := Finset.univ.filter (fun i : Fin (N + 1) => 0 < p i)
  let sQ := Finset.univ.filter (fun j : Fin (N + 1) => 0 < q j)
  have hsP_ne : sP.Nonempty := by obtain ⟨i, hi⟩ := hP_active; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hsQ_ne : sQ.Nonempty := by obtain ⟨j, hj⟩ := hQ_active; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let I : Fin (N + 1) := sP.max' hsP_ne
  let J : Fin (N + 1) := sQ.max' hsQ_ne
  have hI_pos : 0 < p I := (Finset.mem_filter.mp (Finset.max'_mem sP hsP_ne)).2
  have hJ_pos : 0 < q J := (Finset.mem_filter.mp (Finset.max'_mem sQ hsQ_ne)).2
  have hp_pos_iff : ∀ i : Fin (N + 1), 0 < p i ↔ i.val ≤ I.val := fun i => by
    constructor
    · intro hi; exact Finset.le_max' sP i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    · intro hle; exact lt_of_lt_of_le hI_pos (hp_anti i I hle)
  have hq_pos_iff : ∀ j : Fin (N + 1), 0 < q j ↔ j.val ≤ J.val := fun j => by
    constructor
    · intro hj; exact Finset.le_max' sQ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    · intro hle; exact lt_of_lt_of_le hJ_pos (hq_anti j J hle)
  have hp_zero_of_gt : ∀ i : Fin (N + 1), I.val < i.val → p i = 0 := fun i hgt =>
    le_antisymm (not_lt.mp fun h => absurd ((hp_pos_iff i).mp h) (by omega)) (hp i)
  have hq_zero_of_gt : ∀ j : Fin (N + 1), J.val < j.val → q j = 0 := fun j hgt =>
    le_antisymm (not_lt.mp fun h => absurd ((hq_pos_iff j).mp h) (by omega)) (hq j)
  -- Step 3: `I.val + J.val ≥ N`!
  have hIJ_ge : N ≤ I.val + J.val := by
    by_contra hlt; push Not at hlt
    have hI_lt : I.val + 1 < N + 1 := by omega
    let I1 : Fin (N + 1) := ⟨I.val + 1, hI_lt⟩
    have hI1_zero : p I1 = 0 := hp_zero_of_gt I1 (by dsimp [I1]; omega)
    have hRp_eq : Rp I1 = Rp I := by
      dsimp [Rp]; congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.val ≤ J.val
      · have h1 : I1.val + j.val ≤ N := by dsimp [I1]; omega
        have h2 : I.val + j.val ≤ N := by omega
        simp [h1, h2]
      · rw [hq_zero_of_gt j (by omega)]; split_ifs <;> rfl
    have hRpI_pos : 0 < Rp I := by have := hp_eq I hI_pos; dsimp [Rp, c, V] at this ⊢; linarith
    have hI1_le := hp_le I1 hI1_zero; dsimp [Rp, c, V] at hRp_eq hRpI_pos hI1_le; linarith
  -- Step 4: Express `V = 1 + (α - X) / 2` and `Y = -α (∑ p - ∑ q)` via `P = p 0`, `Q = q 0`
  let idx0 : Fin (N + 1) := ⟨0, Nat.succ_pos N⟩
  set P : ℝ := p idx0
  set Q : ℝ := q idx0
  have hP_pos : 0 < P := (hp_pos_iff idx0).mpr (Nat.zero_le _)
  have hQ_pos : 0 < Q := (hq_pos_iff idx0).mpr (Nat.zero_le _)
  have hP_eq : P = c + α * ∑ j : Fin (N + 1), q j := by
    have h0 := hp_eq idx0 hP_pos
    have htriv : ∀ j : Fin (N + 1), (if idx0.val + j.val ≤ N then q j else 0) = q j :=
      fun j => by dsimp [idx0]; simp [Nat.le_of_lt_succ j.isLt]
    simp_rw [htriv] at h0; exact h0
  have hQ_eq : Q = c + α * ∑ i : Fin (N + 1), p i := by
    have h0 := hq_eq idx0 hQ_pos
    have htriv : ∀ i : Fin (N + 1), (if i.val + idx0.val ≤ N then p i else 0) = p i :=
      fun i => by dsimp [idx0]; simp [Nat.le_of_lt_succ i.isLt]
    simp_rw [htriv] at h0; exact h0
  set X : ℝ := P + Q
  set Y : ℝ := P - Q
  have hX_pos : 0 < X := add_pos hP_pos hQ_pos
  have hV_eq : V = 1 + (α - X) / 2 := by
    have hX : X = 2 * c + α := by dsimp [X]; linear_combination hP_eq + hQ_eq + α * hsum
    have hc : c = 1 - V := rfl; linarith
  have hY_eq : Y = -α * (∑ i : Fin (N + 1), p i - ∑ j : Fin (N + 1), q j) := by
    dsimp [Y]; linear_combination hP_eq - hQ_eq
  -- Step 5: Prefix length `h, g` and tail length `l = I + J - N`
  set l : ℕ := I.val + J.val - N
  set h : ℕ := N - J.val + 1
  set g : ℕ := N - I.val + 1
  have hh_ge1 : 1 ≤ h := by omega
  have hg_ge1 : 1 ≤ g := by omega
  have hh_add_l : h + l = I.val + 1 := by omega
  have hg_add_l : g + l = J.val + 1 := by omega
  -- Constant prefixes: `p i = P` for `i < h` and `q j = Q` for `j < g`
  have hp_prefix : ∀ i : Fin (N + 1), i.val < h → p i = P := fun i hi => by
    have hpos : 0 < p i := (hp_pos_iff i).mpr (by omega)
    have he1 := hp_eq i hpos
    have hsum_eq : (∑ j : Fin (N + 1), if i.val + j.val ≤ N then q j else 0) = ∑ j : Fin (N + 1), q j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.val ≤ J.val
      · have : i.val + j.val ≤ N := by omega
        simp [this]
      · rw [hq_zero_of_gt j (by omega)]; split_ifs <;> rfl
    rw [hsum_eq] at he1; linarith [hP_eq]
  have hq_prefix : ∀ j : Fin (N + 1), j.val < g → q j = Q := fun j hj => by
    have hpos : 0 < q j := (hq_pos_iff j).mpr (by omega)
    have he1 := hq_eq j hpos
    have hsum_eq : (∑ i : Fin (N + 1), if i.val + j.val ≤ N then p i else 0) = ∑ i : Fin (N + 1), p i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.val ≤ I.val
      · have : i.val + j.val ≤ N := by omega
        simp [this]
      · rw [hp_zero_of_gt i (by omega)]; split_ifs <;> rfl
    rw [hsum_eq] at he1; linarith [hQ_eq]
  -- Tail sequences `x : Fin l → ℝ`, `y : Fin l → ℝ` (0-indexed: `x s = p(h + s)`, `y s = q(g + s)`)
  let x : Fin l → ℝ := fun s => p ⟨h + s.val, by have := s.isLt; have := I.isLt; omega⟩
  let y : Fin l → ℝ := fun s => q ⟨g + s.val, by have := s.isLt; have := J.isLt; omega⟩
  have hx_pos : ∀ s : Fin l, 0 < x s := fun s => (hp_pos_iff _).mpr (by dsimp; have := s.isLt; omega)
  have hy_pos : ∀ s : Fin l, 0 < y s := fun s => (hq_pos_iff _).mpr (by dsimp; have := s.isLt; omega)
  -- Exact sum decomposition: `∑ p = h * P + ∑ x`, `∑ q = g * Q + ∑ y`
  have hsum_p : ∑ i : Fin (N + 1), p i = (h : ℝ) * P + ∑ s : Fin l, x s := by
    have hsplit : ∑ i : Fin (N + 1), p i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) => i.val < h), p i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) => h ≤ i.val ∧ i.val ≤ I.val), p i) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (N + 1) => i.val < h) p).symm
      rw [h1]; congr 1
      have h2 := (Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun i : Fin (N + 1) => ¬ i.val < h)) (fun i : Fin (N + 1) => i.val ≤ I.val) p).symm
      rw [h2]
      have hzero : ∑ i ∈ (Finset.univ.filter (fun i : Fin (N + 1) => ¬ i.val < h)).filter
          (fun i : Fin (N + 1) => ¬ i.val ≤ I.val), p i = 0 :=
        Finset.sum_eq_zero fun i hi => hp_zero_of_gt i (by have := (Finset.mem_filter.mp hi).2; omega)
      rw [hzero, add_zero]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hsplit]
    have hpart1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) => i.val < h), p i = (h : ℝ) * P := by
      have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) => i.val < h), p i =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin (N + 1) => i.val < h), P :=
        Finset.sum_congr rfl fun i hi => hp_prefix i (Finset.mem_filter.mp hi).2
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      congr 1; norm_cast
      have hcard : (Finset.univ.filter (fun i : Fin (N + 1) => i.val < h)).card = (Finset.range h).card :=
        Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun a _ b _ heq => Fin.ext heq)
          (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; have := I.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
      rw [hcard, Finset.card_range]
    have hpart2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) => h ≤ i.val ∧ i.val ≤ I.val), p i =
        ∑ s : Fin l, x s := by
      symm
      refine Finset.sum_bij (fun s _ => (⟨h + s.val, by have := s.isLt; have := I.isLt; omega⟩ : Fin (N + 1)))
        (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := s.isLt; omega⟩)
        (fun a _ b _ heq => Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
        (fun i hi => ⟨⟨i.val - h, by have := (Finset.mem_filter.mp hi).2; omega⟩,
          Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)
        (fun _ _ => rfl)
    rw [hpart1, hpart2]
  have hsum_q : ∑ j : Fin (N + 1), q j = (g : ℝ) * Q + ∑ s : Fin l, y s := by
    have hsplit : ∑ j : Fin (N + 1), q j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.val < g), q j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => g ≤ j.val ∧ j.val ≤ J.val), q j) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (N + 1) => j.val < g) q).symm
      rw [h1]; congr 1
      have h2 := (Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun j : Fin (N + 1) => ¬ j.val < g)) (fun j : Fin (N + 1) => j.val ≤ J.val) q).symm
      rw [h2]
      have hzero : ∑ j ∈ (Finset.univ.filter (fun j : Fin (N + 1) => ¬ j.val < g)).filter
          (fun j : Fin (N + 1) => ¬ j.val ≤ J.val), q j = 0 :=
        Finset.sum_eq_zero fun j hj => hq_zero_of_gt j (by have := (Finset.mem_filter.mp hj).2; omega)
      rw [hzero, add_zero]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hsplit]
    have hpart1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.val < g), q j = (g : ℝ) * Q := by
      have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.val < g), q j =
          ∑ _j ∈ Finset.univ.filter (fun j : Fin (N + 1) => j.val < g), Q :=
        Finset.sum_congr rfl fun j hj => hq_prefix j (Finset.mem_filter.mp hj).2
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      congr 1; norm_cast
      have hcard : (Finset.univ.filter (fun j : Fin (N + 1) => j.val < g)).card = (Finset.range g).card :=
        Finset.card_bij (fun j _ => j.val)
          (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun a _ b _ heq => Fin.ext heq)
          (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; have := J.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
      rw [hcard, Finset.card_range]
    have hpart2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => g ≤ j.val ∧ j.val ≤ J.val), q j =
        ∑ s : Fin l, y s := by
      symm
      refine Finset.sum_bij (fun s _ => (⟨g + s.val, by have := s.isLt; have := J.isLt; omega⟩ : Fin (N + 1)))
        (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := s.isLt; omega⟩)
        (fun a _ b _ heq => Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
        (fun j hj => ⟨⟨j.val - g, by have := (Finset.mem_filter.mp hj).2; omega⟩,
          Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
        (fun _ _ => rfl)
    rw [hpart1, hpart2]
  -- Tail KKT equations (0-indexed `s : Fin l`):
  -- `x s = P - α * ∑_{t ≥ l - 1 - s} y t` and `y s = Q - α * ∑_{t ≥ l - 1 - s} x t`
  have hx_kkt : ∀ s : Fin l, x s = P - α * ∑ t : Fin l, if l - 1 - s.val ≤ t.val then y t else 0 := fun s => by
    let idx : Fin (N + 1) := ⟨h + s.val, by have := s.isLt; have := I.isLt; omega⟩
    have heq := hp_eq idx (hx_pos s)
    have hdiff : (∑ j : Fin (N + 1), q j) - (∑ j : Fin (N + 1), if idx.val + j.val ≤ N then q j else 0) =
        ∑ t : Fin l, if l - 1 - s.val ≤ t.val then y t else 0 := by
      rw [← Finset.sum_sub_distrib]
      have hpt : ∀ j : Fin (N + 1), q j - (if idx.val + j.val ≤ N then q j else 0) =
          if N < idx.val + j.val ∧ j.val ≤ J.val then q j else 0 := fun j => by
        by_cases hle : idx.val + j.val ≤ N
        · simp [hle]
        · by_cases hj : j.val ≤ J.val
          · have hgt : N < idx.val + j.val ∧ j.val ≤ J.val := ⟨by omega, hj⟩
            simp [hle, hgt]
          · rw [hq_zero_of_gt j (by omega)]; simp [hle, hj]
      simp_rw [hpt, ← Finset.sum_filter]
      symm
      have hI := I.isLt; have hJ := J.isLt
      refine Finset.sum_bij (fun t _ => (⟨g + t.val, by have := t.isLt; omega⟩ : Fin (N + 1)))
        (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hlt := (Finset.mem_filter.mp ht).2; have := t.isLt; have := s.isLt
          dsimp only [idx]; omega⟩)
        (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun j hj => ⟨⟨j.val - g, by
          have hmem := (Finset.mem_filter.mp hj).2; have := s.isLt; dsimp only [idx] at hmem; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hmem := (Finset.mem_filter.mp hj).2; have := s.isLt; dsimp only [idx] at hmem; dsimp only; omega⟩,
          Fin.ext (by have hmem := (Finset.mem_filter.mp hj).2; have := s.isLt; dsimp only [idx] at hmem; dsimp only; omega)⟩)
        (fun _ _ => rfl)
    change p idx = _
    have hP' : P = c + α * ∑ j : Fin (N + 1), q j := hP_eq
    have heq' : p idx = c + α * ∑ j : Fin (N + 1), if idx.val + j.val ≤ N then q j else 0 := heq
    linear_combination heq' - hP' - α * hdiff
  have hy_kkt : ∀ s : Fin l, y s = Q - α * ∑ t : Fin l, if l - 1 - s.val ≤ t.val then x t else 0 := fun s => by
    let idx : Fin (N + 1) := ⟨g + s.val, by have := s.isLt; have := J.isLt; omega⟩
    have heq := hq_eq idx (hy_pos s)
    have hdiff : (∑ i : Fin (N + 1), p i) - (∑ i : Fin (N + 1), if i.val + idx.val ≤ N then p i else 0) =
        ∑ t : Fin l, if l - 1 - s.val ≤ t.val then x t else 0 := by
      rw [← Finset.sum_sub_distrib]
      have hpt : ∀ i : Fin (N + 1), p i - (if i.val + idx.val ≤ N then p i else 0) =
          if N < i.val + idx.val ∧ i.val ≤ I.val then p i else 0 := fun i => by
        by_cases hle : i.val + idx.val ≤ N
        · simp [hle]
        · by_cases hi : i.val ≤ I.val
          · have hgt : N < i.val + idx.val ∧ i.val ≤ I.val := ⟨by omega, hi⟩
            simp [hle, hgt]
          · rw [hp_zero_of_gt i (by omega)]; simp [hle, hi]
      simp_rw [hpt, ← Finset.sum_filter]
      symm
      have hI := I.isLt; have hJ := J.isLt
      refine Finset.sum_bij (fun t _ => (⟨h + t.val, by have := t.isLt; omega⟩ : Fin (N + 1)))
        (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hlt := (Finset.mem_filter.mp ht).2; have := t.isLt; have := s.isLt
          dsimp only [idx]; omega⟩)
        (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun i hi => ⟨⟨i.val - h, by
          have hmem := (Finset.mem_filter.mp hi).2; have := s.isLt; dsimp only [idx] at hmem; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hmem := (Finset.mem_filter.mp hi).2; have := s.isLt; dsimp only [idx] at hmem; dsimp only; omega⟩,
          Fin.ext (by have hmem := (Finset.mem_filter.mp hi).2; have := s.isLt; dsimp only [idx] at hmem; dsimp only; omega)⟩)
        (fun _ _ => rfl)
    change q idx = _
    have hQ' : Q = c + α * ∑ i : Fin (N + 1), p i := hQ_eq
    have heq' : q idx = c + α * ∑ i : Fin (N + 1), if i.val + idx.val ≤ N then p i else 0 := heq
    linear_combination heq' - hQ' - α * hdiff
  -- Adjacent tail differences (for `s + 1 < l`):
  -- `x 0 = P - α * y (l-1)`, `x (s+1) = x s - α * y (l - 2 - s)`, `y (l - 2 - s) = y (l - 1 - s) + α * x s`!
  have hx_step : ∀ (s : ℕ) (hs : s + 1 < l),
      x ⟨s + 1, hs⟩ = x ⟨s, by omega⟩ - α * y ⟨l - 2 - s, by omega⟩ := fun s hs => by
    have hx1 := hx_kkt ⟨s + 1, hs⟩; have hx2 := hx_kkt ⟨s, by omega⟩
    have hsub : (∑ t : Fin l, if l - 1 - (s + 1) ≤ t.val then y t else 0) -
        (∑ t : Fin l, if l - 1 - s ≤ t.val then y t else 0) = y ⟨l - 2 - s, by omega⟩ := by
      rw [← Finset.sum_sub_distrib]
      have hpt : ∀ t : Fin l, (if l - 1 - (s + 1) ≤ t.val then y t else 0) -
          (if l - 1 - s ≤ t.val then y t else 0) =
          if t = ⟨l - 2 - s, by omega⟩ then y ⟨l - 2 - s, by omega⟩ else 0 := fun t => by
        by_cases ht : t = ⟨l - 2 - s, by omega⟩
        · subst ht; have h1 : l - 1 - (s + 1) ≤ l - 2 - s := by omega
          have h2 : ¬ (l - 1 - s ≤ l - 2 - s) := by omega
          simp [h1, h2]
        · have hne : t.val ≠ l - 2 - s := fun h => ht (Fin.ext h)
          by_cases h1 : l - 1 - s ≤ t.val
          · have h2 : l - 1 - (s + 1) ≤ t.val := by omega
            simp [h1, h2, ht]
          · have h2 : ¬ (l - 1 - (s + 1) ≤ t.val) := by omega
            simp [h1, h2, ht]
      simp_rw [hpt]; simp [Finset.sum_ite_eq']
    linear_combination hx1 - hx2 - α * hsub
  have hy_step : ∀ (s : ℕ) (hs : s + 1 < l),
      y ⟨l - 2 - s, by omega⟩ = y ⟨l - 1 - s, by omega⟩ + α * x ⟨s, by omega⟩ := fun s hs => by
    have hy1 := hy_kkt ⟨l - 2 - s, by omega⟩; have hy2 := hy_kkt ⟨l - 1 - s, by omega⟩
    have hsub : (∑ t : Fin l, if l - 1 - (l - 1 - s) ≤ t.val then x t else 0) -
        (∑ t : Fin l, if l - 1 - (l - 2 - s) ≤ t.val then x t else 0) = x ⟨s, by omega⟩ := by
      rw [← Finset.sum_sub_distrib]
      have hpt : ∀ t : Fin l, (if l - 1 - (l - 1 - s) ≤ t.val then x t else 0) -
          (if l - 1 - (l - 2 - s) ≤ t.val then x t else 0) =
          if t = ⟨s, by omega⟩ then x ⟨s, by omega⟩ else 0 := fun t => by
        by_cases ht : t = ⟨s, by omega⟩
        · subst ht; have h1 : l - 1 - (l - 1 - s) ≤ s := by omega
          have h2 : ¬ (l - 1 - (l - 2 - s) ≤ s) := by omega
          simp [h1, h2]
        · have hne : t.val ≠ s := fun h => ht (Fin.ext h)
          by_cases h1 : l - 1 - (l - 2 - s) ≤ t.val
          · have h2 : l - 1 - (l - 1 - s) ≤ t.val := by omega
            simp [h1, h2, ht]
          · have h2 : ¬ (l - 1 - (l - 1 - s) ≤ t.val) := by omega
            simp [h1, h2, ht]
      simp_rw [hpt]; simp [Finset.sum_ite_eq']
    linear_combination hy1 - hy2 + α * hsub
  have hx0_eq : ∀ hl : 0 < l, x ⟨0, hl⟩ = P - α * y ⟨l - 1, by omega⟩ := fun hl => by
    rw [hx_kkt ⟨0, hl⟩]
    have h1 : (∑ t : Fin l, if l - 1 - 0 ≤ t.val then y t else 0) = y ⟨l - 1, by omega⟩ := by
      have hpt : ∀ t : Fin l, (if l - 1 - 0 ≤ t.val then y t else 0) =
          if t = ⟨l - 1, by omega⟩ then y ⟨l - 1, by omega⟩ else 0 := fun t => by
        by_cases ht : t = ⟨l - 1, by omega⟩
        · subst ht; simp
        · have hne : t.val ≠ l - 1 := fun h => ht (Fin.ext h)
          have hlt : ¬ (l - 1 ≤ t.val) := by have := t.isLt; omega
          simp only [Nat.sub_zero, hlt, ht, ↓reduceIte]
      simp_rw [hpt]; simp [Finset.sum_ite_eq']
    rw [h1]
  -- Step 6: Short-tail bounds (`l ≤ 2` when `φ_inv ≤ α`, and `l ≤ 3` when `β_3 ≤ α`)!
  have hl_le2_of_phi : φ_inv ≤ α → l ≤ 2 := fun hphi => by
    by_contra hgt; push Not at hgt
    have hx0 := hx0_eq (by omega)
    have hy1 := hy_step 0 (by omega)
    have hx1 := hx_step 0 (by omega)
    have hy2 := hy_step 1 (by omega)
    have hx2 := hx_step 1 (by omega)
    have hyl_pos : 0 < y ⟨l - 1, by omega⟩ := hy_pos _
    have hx2_pos : 0 < x ⟨2, by omega⟩ := hx_pos _
    -- Eliminate `x 0, y (l-2), x 1, y (l-3)` to express `x 2` in terms of `P` and `y (l-1)`!
    have hx2_form : x ⟨2, by omega⟩ =
        (1 - 3 * α ^ 2 + α ^ 4) * P - α * (3 - 4 * α ^ 2 + α ^ 4) * y ⟨l - 1, by omega⟩ := by
      have hidx1 : (⟨l - 1 - 0, by omega⟩ : Fin l) = ⟨l - 1, by omega⟩ := Fin.ext (Nat.sub_zero _)
      have hidx2 : (⟨l - 1 - 1, by omega⟩ : Fin l) = ⟨l - 2 - 0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1] at hy1; rw [hidx2] at hy2
      change x ⟨2, by omega⟩ = x ⟨1, by omega⟩ - α * y ⟨l - 2 - 1, by omega⟩ at hx2
      change x ⟨1, by omega⟩ = x ⟨0, by omega⟩ - α * y ⟨l - 2 - 0, by omega⟩ at hx1
      linear_combination hx2 + (1 - α ^ 2) * hx1 + (1 - 3 * α ^ 2 + α ^ 4) * hx0 - α * hy2 - α * (2 - α ^ 2) * hy1
    have hcoeffP : 1 - 3 * α ^ 2 + α ^ 4 ≤ 0 := by
      have hfac : 1 - 3 * α ^ 2 + α ^ 4 = (α ^ 2 - α - 1) * (α ^ 2 + α - 1) := by ring
      rw [hfac]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hq_of_ge_phi hphi)
    have hcoeffY : 0 < α * (3 - 4 * α ^ 2 + α ^ 4) := by
      have hfac : 3 - 4 * α ^ 2 + α ^ 4 = (1 - α ^ 2) * (3 - α ^ 2) := by ring
      rw [hfac]; exact mul_pos hα_pos (mul_pos (by linarith) (by linarith))
    have ht1 : (1 - 3 * α ^ 2 + α ^ 4) * P ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcoeffP hP_pos.le
    have ht2 : 0 < α * (3 - 4 * α ^ 2 + α ^ 4) * y ⟨l - 1, by omega⟩ := mul_pos hcoeffY hyl_pos
    linarith
  have hl_le3 : l ≤ 3 := by
    by_cases hphi : φ_inv ≤ α
    · exact le_trans (hl_le2_of_phi hphi) (by omega)
    · push Not at hphi
      by_contra hgt; push Not at hgt
      have hx0 := hx0_eq (by omega)
      have hy1 := hy_step 0 (by omega)
      have hx1 := hx_step 0 (by omega)
      have hy2 := hy_step 1 (by omega)
      have hx2 := hx_step 1 (by omega)
      have hy3 := hy_step 2 (by omega)
      have hx3 := hx_step 2 (by omega)
      have hyl_pos : 0 < y ⟨l - 1, by omega⟩ := hy_pos _
      have hx3_pos : 0 < x ⟨3, by omega⟩ := hx_pos _
      have hx3_form : x ⟨3, by omega⟩ =
          (1 - 6 * α ^ 2 + 5 * α ^ 4 - α ^ 6) * P -
          α * (4 - 10 * α ^ 2 + 6 * α ^ 4 - α ^ 6) * y ⟨l - 1, by omega⟩ := by
        have hidx1 : (⟨l - 1 - 0, by omega⟩ : Fin l) = ⟨l - 1, by omega⟩ := Fin.ext (Nat.sub_zero _)
        have hidx2 : (⟨l - 1 - 1, by omega⟩ : Fin l) = ⟨l - 2 - 0, by omega⟩ := Fin.ext (by dsimp; omega)
        have hidx3 : (⟨l - 1 - 2, by omega⟩ : Fin l) = ⟨l - 2 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx1] at hy1; rw [hidx2] at hy2; rw [hidx3] at hy3
        change x ⟨3, by omega⟩ = x ⟨2, by omega⟩ - α * y ⟨l - 2 - 2, by omega⟩ at hx3
        change x ⟨2, by omega⟩ = x ⟨1, by omega⟩ - α * y ⟨l - 2 - 1, by omega⟩ at hx2
        change x ⟨1, by omega⟩ = x ⟨0, by omega⟩ - α * y ⟨l - 2 - 0, by omega⟩ at hx1
        linear_combination hx3 + (1 - α ^ 2) * hx2 + (1 - 3 * α ^ 2 + α ^ 4) * hx1 +
          (1 - 6 * α ^ 2 + 5 * α ^ 4 - α ^ 6) * hx0 - α * hy3 - α * (2 - α ^ 2) * hy2 -
          α * (3 - 4 * α ^ 2 + α ^ 4) * hy1
      have hcoeffP : 1 - 6 * α ^ 2 + 5 * α ^ 4 - α ^ 6 ≤ 0 := by
        have hfac : 1 - 6 * α ^ 2 + 5 * α ^ 4 - α ^ 6 =
            (α ^ 3 - α ^ 2 - 2 * α + 1) * (1 + 2 * α - α ^ 2 - α ^ 3) := by ring
        rw [hfac]
        exact mul_nonpos_of_nonpos_of_nonneg (hept_cubic_nonpos_on_beta3_to_phi_inv α hα_lo hphi) hden3p_top.le
      have hcoeffY : 0 < α * (4 - 10 * α ^ 2 + 6 * α ^ 4 - α ^ 6) := by
        have hfac : 4 - 10 * α ^ 2 + 6 * α ^ 4 - α ^ 6 = (2 - α ^ 2) * (α ^ 4 - 4 * α ^ 2 + 2) := by ring
        rw [hfac]
        have hα2_half : α ^ 2 < 1 / 2 := by
          have h1 := hq_of_lt_phi hphi; have h2 : α ^ 2 < φ_inv ^ 2 := sq_lt_sq' (by linarith) hphi
          have hsq := φ_inv_sq; linarith
        have h2ma2 : 0 < 2 - α ^ 2 := by linarith
        have hquart : 0 < α ^ 4 - 4 * α ^ 2 + 2 := by
          have hsq0 : 0 ≤ (α ^ 2) ^ 2 := sq_nonneg (α ^ 2)
          have hpow : α ^ 4 = (α ^ 2) ^ 2 := by ring
          linarith
        exact mul_pos hα_pos (mul_pos h2ma2 hquart)
      have ht1 : (1 - 6 * α ^ 2 + 5 * α ^ 4 - α ^ 6) * P ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcoeffP hP_pos.le
      have ht2 : 0 < α * (4 - 10 * α ^ 2 + 6 * α ^ 4 - α ^ 6) * y ⟨l - 1, by omega⟩ := mul_pos hcoeffY hyl_pos
      linarith
  -- Step 7: Common mass equations using `H = (h + g)/2` and `δ = ((h : ℝ) - (g : ℝ)) / 2`!
  -- Notice `h + g = N + 2 - l`!
  set H : ℝ := ((h : ℝ) + (g : ℝ)) / 2
  set δ : ℝ := ((h : ℝ) - (g : ℝ)) / 2
  have hHG : (h : ℝ) + (g : ℝ) = ((N + 2 - l : ℕ) : ℝ) := by
    have : h + g = N + 2 - l := by omega
    exact_mod_cast this
  have hH_pos : 0 < H := by dsimp [H]; positivity
  -- Mass sum and mass difference identities:
  have hMass1 : H * X + δ * Y + (∑ s : Fin l, x s + ∑ s : Fin l, y s) = 1 := by
    have h1 : (h : ℝ) * P + (g : ℝ) * Q = H * X + δ * Y := by dsimp [H, δ, X, Y]; ring
    linarith [hsum, hsum_p, hsum_q]
  have hMass2 : (H + 1 / α) * Y + δ * X + (∑ s : Fin l, x s - ∑ s : Fin l, y s) = 0 := by
    have h1 : (h : ℝ) * P - (g : ℝ) * Q = H * Y + δ * X := by dsimp [H, δ, X, Y]; ring
    have h2 : ∑ i : Fin (N + 1), p i - ∑ j : Fin (N + 1), q j = -(1 / α) * Y := by
      field_simp [hα_pos.ne'] at hY_eq ⊢; linarith
    linarith [hsum_p, hsum_q]
  -- Key helper: for each `l ∈ {0, 1, 2, 3}`, compute upper bound on `1 / X`!
  -- (Equivalently, `V = 1 + (α - X) / 2 ≤ 1 + (α - 1 / U) / 2` iff `1 / X ≤ U`!)
  have hinvX_bound :
      (l = 0 → 1 / X ≤ H - δ ^ 2 / (H + 1 / α)) ∧
      (l = 1 → 1 / X ≤ H + 1 / (1 + α) - δ ^ 2 / (H + 1 / α + 1 / (1 - α))) ∧
      (l = 2 → (φ_inv ≤ α → 1 / X ≤ H + (2 - α) / (1 + α - α ^ 2) ∧ (|δ| ≥ 1 / 2 → 1 / X ≤ H + (2 - α) / (1 + α - α ^ 2))) ∧
               (α < φ_inv → 1 / X ≤ H + (2 - α) / (1 + α - α ^ 2))) ∧
      (l = 3 → α < φ_inv → 1 / 2 ≤ |δ| → 1 / X ≤ H + (3 - α ^ 2) / (1 + 2 * α - α ^ 2 - α ^ 3)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Case `l = 0`:
      intro hl0
      have hsx : ∑ s : Fin l, x s = 0 := Finset.sum_eq_zero fun s _ => absurd s.isLt (by omega)
      have hsy : ∑ s : Fin l, y s = 0 := Finset.sum_eq_zero fun s _ => absurd s.isLt (by omega)
      rw [hsx, hsy, add_zero] at hMass1
      rw [hsx, hsy, sub_zero, add_zero] at hMass2
      set B := H + 1 / α
      have hB_pos : 0 < B := by positivity
      have hY : Y = -δ * X / B := by
        rw [eq_div_iff hB_pos.ne']; linarith
      have hX_eq : (H - δ ^ 2 / B) * X = 1 := by
        rw [hY] at hMass1; field_simp [hB_pos.ne'] at hMass1 ⊢; linarith
      rw [div_le_iff₀ hX_pos]; linarith
    · -- Case `l = 1`:
      intro hl1
      let i0 : Fin l := ⟨0, by omega⟩
      have hx0 := hx_kkt i0
      have hy0 := hy_kkt i0
      have hsum_single : ∀ f : Fin l → ℝ, (∑ t : Fin l, if l - 1 - i0.val ≤ t.val then f t else 0) = f i0 := fun f => by
        have hpt : ∀ t : Fin l, (if l - 1 - i0.val ≤ t.val then f t else 0) = f t := fun t => by
          have : t = i0 := Fin.ext (by have := t.isLt; dsimp [i0]; omega)
          subst this; simp [i0, hl1]
        simp_rw [hpt]
        have : (Finset.univ : Finset (Fin l)) = {i0} := by
          ext t; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Fin.ext (by have := t.isLt; dsimp [i0]; omega)
        rw [this, Finset.sum_singleton]
      have hsum_univ : ∀ f : Fin l → ℝ, ∑ t : Fin l, f t = f i0 := fun f => by
        have : (Finset.univ : Finset (Fin l)) = {i0} := by
          ext t; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Fin.ext (by have := t.isLt; dsimp [i0]; omega)
        rw [this, Finset.sum_singleton]
      rw [hsum_single] at hx0 hy0
      rw [hsum_univ x, hsum_univ y] at hMass1 hMass2
      have hsum_xy : x i0 + y i0 = X / (1 + α) := by
        rw [eq_div_iff h1pa_pos.ne']; dsimp [X]; linarith
      have hdiff_xy : x i0 - y i0 = Y / (1 - α) := by
        rw [eq_div_iff h1ma_pos.ne']; dsimp [Y]; linarith
      rw [hsum_xy] at hMass1
      rw [hdiff_xy] at hMass2
      set B := H + 1 / α + 1 / (1 - α)
      have hB_pos : 0 < B := by positivity
      have hY : Y = -δ * X / B := by
        rw [eq_div_iff hB_pos.ne']; dsimp [B]; field_simp [hα_pos.ne', h1ma_pos.ne'] at hMass2 ⊢; linarith
      have hX_eq : (H + 1 / (1 + α) - δ ^ 2 / B) * X = 1 := by
        rw [hY] at hMass1; field_simp [hB_pos.ne', h1pa_pos.ne'] at hMass1 ⊢; linarith
      rw [div_le_iff₀ hX_pos]; linarith
    · -- Case `l = 2`:
      intro hl2
      let i0 : Fin l := ⟨0, by omega⟩
      let i1 : Fin l := ⟨1, by omega⟩
      have huniv2 : (Finset.univ : Finset (Fin l)) = {i0, i1} := by
        ext t; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have := t.isLt; rcases Nat.eq_zero_or_pos t.val with h0 | hp0
        · left; exact Fin.ext h0
        · right; exact Fin.ext (by dsimp [i1]; omega)
      have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
      have hsum2 : ∀ f : Fin l → ℝ, ∑ t : Fin l, f t = f i0 + f i1 := fun f => by
        rw [huniv2, Finset.sum_pair hi01]
      have hx0 := hx_kkt i0; have hx1 := hx_kkt i1
      have hy0 := hy_kkt i0; have hy1 := hy_kkt i1
      simp_rw [hsum2] at hx0 hx1 hy0 hy1 hMass1 hMass2
      have hite0 : ¬ (l - 1 - i0.val ≤ i0.val) ∧ (l - 1 - i0.val ≤ i1.val) := by dsimp [i0, i1]; omega
      have hite1 : (l - 1 - i1.val ≤ i0.val) ∧ (l - 1 - i1.val ≤ i1.val) := by dsimp [i0, i1]; omega
      simp only [hite0.1, hite0.2, hite1.1, hite1.2, ↓reduceIte, zero_add] at hx0 hx1 hy0 hy1
      -- Exact sum formulas: `z0 = x i0 + y i0`, `z1 = x i1 + y i1`
      set z0 := x i0 + y i0; set z1 := x i1 + y i1
      set d0 := x i0 - y i0; set d1 := x i1 - y i1
      have hz_eqs : z0 = X - α * z1 ∧ z1 = X - α * (z0 + z1) := ⟨by dsimp [z0, z1, X]; linarith, by dsimp [z0, z1, X]; linarith⟩
      have hz1_val : z1 = (1 - α) * X / (1 + α - α ^ 2) := by
        rw [eq_div_iff h1pama2_pos.ne']; linear_combination hz_eqs.2 - α * hz_eqs.1
      have hz_sum : z0 + z1 = (2 - α) * X / (1 + α - α ^ 2) := by
        rw [eq_div_iff h1pama2_pos.ne']; linear_combination hz_eqs.1 + (1 - α) * hz_eqs.2
      -- Exact difference formulas: `d0 = Y + α * d1`, `d1 = Y + α * (d0 + d1)`
      have hd_eqs : d0 = Y + α * d1 ∧ d1 = Y + α * (d0 + d1) := ⟨by dsimp [d0, d1, Y]; linarith, by dsimp [d0, d1, Y]; linarith⟩
      have hd1_rel : (1 - α - α ^ 2) * d1 = (1 + α) * Y := by linear_combination hd_eqs.2 + α * hd_eqs.1
      have hd_sum_rel : (1 - α - α ^ 2) * (d0 + d1) = (2 + α) * Y := by linear_combination hd_eqs.1 + (1 + α) * hd_eqs.2
      have hd1_lt_z1 : |d1| < z1 := by
        dsimp [d1, z1]; rw [abs_lt]; constructor <;> linarith [hx_pos i1, hy_pos i1]
      -- Rewrite `hMass1` using `z0 + z1`
      have hM1 : (H + (2 - α) / (1 + α - α ^ 2)) * X + δ * Y = 1 := by
        have : x i0 + x i1 + (y i0 + y i1) = z0 + z1 := by dsimp [z0, z1]; ring
        rw [this, hz_sum] at hMass1; field_simp [h1pama2_pos.ne'] at hMass1 ⊢; linarith
      have hM2_raw : (H + 1 / α) * Y + δ * X + (d0 + d1) = 0 := by
        have : x i0 + x i1 - (y i0 + y i1) = d0 + d1 := by dsimp [d0, d1]; ring
        linarith
      -- Notice `R2 = (2 + α)(1 - α) / ((1 + α)(1 + α - α^2)) ≤ 1 / 2` whenever `α ≥ φ_inv`!
      have hR2_le : φ_inv ≤ α → (2 + α) * (1 - α) / ((1 + α) * (1 + α - α ^ 2)) ≤ 1 / 2 := fun hphi => by
        have hden : 0 < (1 + α) * (1 + α - α ^ 2) := mul_pos h1pa_pos h1pama2_pos
        rw [div_le_iff₀ hden]
        have hfac : (1 / 2) * ((1 + α) * (1 + α - α ^ 2)) - (2 + α) * (1 - α) =
            (3 - α) * (α ^ 2 + α - 1) / 2 := by ring
        have hnn : 0 ≤ (3 - α) * (α ^ 2 + α - 1) / 2 := div_nonneg (mul_nonneg (by linarith) (hq_of_ge_phi hphi)) (by norm_num)
        linarith
      -- Core bound for `l = 2`:
      have hmain2 : 1 / X ≤ H + (2 - α) / (1 + α - α ^ 2) := by
        by_cases hsing : 1 - α - α ^ 2 = 0
        · -- Singularity `α = φ_inv`: `Y = 0`!
          have hY0 : Y = 0 := by
            rw [hsing, zero_mul] at hd1_rel
            exact (mul_eq_zero.mp hd1_rel.symm).resolve_left h1pa_pos.ne'
          rw [hY0, mul_zero, add_zero] at hM1
          rw [div_le_iff₀ hX_pos]; linarith
        · -- Non-singular: `d0 + d1 = (2 + α) * Y / (1 - α - α^2)`
          have hds : d0 + d1 = (2 + α) * Y / (1 - α - α ^ 2) := by
            rw [eq_div_iff hsing]; linarith
          set B := H + 1 / α + (2 + α) / (1 - α - α ^ 2)
          have hM2 : B * Y + δ * X = 0 := by
            rw [hds] at hM2_raw; dsimp [B]
            field_simp [hα_pos.ne', hsing] at hM2_raw ⊢; linarith
          rcases lt_trichotomy B 0 with hB_neg | hB_zero | hB_pos
          · -- `B < 0` forces `1 - α - α^2 < 0` (so `φ_inv < α`), and `|δ| < R_2 ≤ 1/2`, so `δ = 0` (if `2δ` even) or contradiction!
            have hneg_den : 1 - α - α ^ 2 < 0 := by
              by_contra hge; push Not at hge
              have hpos_den : 0 < 1 - α - α ^ 2 := lt_of_le_of_ne hge (Ne.symm hsing)
              have : 0 < (2 + α) / (1 - α - α ^ 2) := div_pos (by linarith) hpos_den
              dsimp [B] at hB_neg; linarith [show (0 : ℝ) < H + 1 / α by positivity]
            have hphi_lt : φ_inv ≤ α := hge_phi_of_q hneg_den
            by_cases hY0 : Y = 0
            · rw [hY0, mul_zero, add_zero] at hM1; rw [div_le_iff₀ hX_pos]; linarith
            · -- `|δ| = (-B) * |Y| / X < (2+α)/|1-α-α^2| * |Y| / X < R_2 ≤ 1/2`!
              have hnegB_lt : -B < (2 + α) / (α ^ 2 + α - 1) := by
                have hpos_d : 0 < α ^ 2 + α - 1 := by linarith
                have hfrac : -((2 + α) / (1 - α - α ^ 2)) = (2 + α) / (α ^ 2 + α - 1) := by
                  rw [← div_neg]; congr 1; ring
                have h1 : -B = -(H + 1 / α) + (2 + α) / (α ^ 2 + α - 1) := by dsimp [B]; linarith
                linarith [show (0 : ℝ) < H + 1 / α by positivity]
              have hY_abs : |Y| = (α ^ 2 + α - 1) * |d1| / (1 + α) := by
                have hpos_d : 0 < α ^ 2 + α - 1 := by linarith
                have h1 : (α ^ 2 + α - 1) * (-d1) = (1 + α) * Y := by linear_combination hd1_rel
                have h2 := congrArg abs h1
                rw [abs_mul, abs_mul, abs_of_pos hpos_d, abs_neg, abs_of_pos h1pa_pos] at h2
                rw [eq_div_iff h1pa_pos.ne']; linarith
              have hδ_eq : |δ| = (-B) * |Y| / X := by
                have h1 : (-B) * Y = δ * X := by linarith
                have h2 := congrArg abs h1
                rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < -B), abs_of_pos hX_pos] at h2
                rw [eq_div_iff hX_pos.ne']; linarith
              have hδ_lt_R2 : |δ| < (2 + α) * (1 - α) / ((1 + α) * (1 + α - α ^ 2)) := by
                rw [hδ_eq]
                have hpos_d : 0 < α ^ 2 + α - 1 := by linarith
                have hY_pos : 0 < |Y| := abs_pos.mpr hY0
                have hstep1 : (-B) * |Y| / X < ((2 + α) / (α ^ 2 + α - 1)) * |Y| / X :=
                  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hnegB_lt hY_pos) hX_pos
                have hstep2 : ((2 + α) / (α ^ 2 + α - 1)) * |Y| / X =
                    (2 + α) * |d1| / ((1 + α) * X) := by
                  have hc : ((2 + α) / (α ^ 2 + α - 1)) * ((α ^ 2 + α - 1) * |d1| / (1 + α)) =
                      (2 + α) * |d1| / (1 + α) := by
                    rw [mul_div_assoc', ← mul_assoc, div_mul_cancel₀ _ hpos_d.ne']
                  rw [hY_abs, hc, div_div]
                have hstep3 : (2 + α) * |d1| / ((1 + α) * X) < (2 + α) * z1 / ((1 + α) * X) :=
                  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hd1_lt_z1 (by linarith)) (mul_pos h1pa_pos hX_pos)
                have hstep4 : (2 + α) * z1 / ((1 + α) * X) =
                    (2 + α) * (1 - α) / ((1 + α) * (1 + α - α ^ 2)) := by
                  rw [hz1_val]; field_simp [h1pa_pos.ne', h1pama2_pos.ne', hX_pos.ne']
                linarith
              have hδ_lt_half : |δ| < 1 / 2 := lt_of_lt_of_le hδ_lt_R2 (hR2_le hphi_lt)
              -- Since `2 * δ = (h : ℤ) - (g : ℤ)` is an integer and `|2 * δ| < 1`, we MUST have `δ = 0`!
              have hδ0 : δ = 0 := by
                have h2δ : (2 : ℝ) * δ = (((h : ℤ) - (g : ℤ) : ℤ) : ℝ) := by
                  dsimp [δ]; push_cast; ring
                have habs_lt1 : |(((h : ℤ) - (g : ℤ) : ℤ) : ℝ)| < 1 := by
                  rw [← h2δ, abs_mul, abs_of_pos two_pos]; linarith
                have hint : |(h : ℤ) - (g : ℤ)| < 1 := by exact_mod_cast habs_lt1
                rw [abs_lt] at hint
                have hhg : (h : ℤ) - (g : ℤ) = 0 := by omega
                rw [hhg] at h2δ; simp at h2δ; linarith
              rw [hδ0, zero_mul, add_zero] at hM1; rw [div_le_iff₀ hX_pos]; linarith
          · -- `B = 0` forces `δ = 0`
            rw [hB_zero, zero_mul, zero_add] at hM2
            have hδ0 : δ = 0 := (mul_eq_zero.mp hM2).resolve_right hX_pos.ne'
            rw [hδ0, zero_mul, add_zero] at hM1; rw [div_le_iff₀ hX_pos]; linarith
          · -- `B > 0`: `1/X = H + C_2(α) - δ^2 / B ≤ H + C_2(α)`!
            have hY : Y = -δ * X / B := by rw [eq_div_iff hB_pos.ne']; linarith
            have hX_eq : (H + (2 - α) / (1 + α - α ^ 2) - δ ^ 2 / B) * X = 1 := by
              rw [hY] at hM1; field_simp [hB_pos.ne', h1pama2_pos.ne'] at hM1 ⊢; linarith
            have hnn : 0 ≤ (δ ^ 2 / B) * X := mul_nonneg (div_nonneg (sq_nonneg δ) hB_pos.le) hX_pos.le
            have hX_le : 1 ≤ (H + (2 - α) / (1 + α - α ^ 2)) * X := by
              have : (H + (2 - α) / (1 + α - α ^ 2)) * X = 1 + (δ ^ 2 / B) * X := by linear_combination hX_eq
              linarith
            rw [div_le_iff₀ hX_pos]; exact hX_le
      exact ⟨fun _ => ⟨hmain2, fun _ => hmain2⟩, fun _ => hmain2⟩
    · -- Case `l = 3`, `α < φ_inv`, `|δ| ≥ 1/2`:
      intro hl3 hphi hδ_ge
      let i0 : Fin l := ⟨0, by omega⟩
      let i1 : Fin l := ⟨1, by omega⟩
      let i2 : Fin l := ⟨2, by omega⟩
      have huniv3 : (Finset.univ : Finset (Fin l)) = {i0, i1, i2} := by
        ext t; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have := t.isLt
        by_cases h0 : t.val = 0
        · left; exact Fin.ext h0
        · by_cases h1 : t.val = 1
          · right; left; exact Fin.ext h1
          · right; right; exact Fin.ext (by dsimp [i2]; omega)
      have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
      have hi02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
      have hi12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
      have hsum3 : ∀ f : Fin l → ℝ, ∑ t : Fin l, f t = f i0 + f i1 + f i2 := fun f => by
        rw [huniv3, Finset.sum_insert (by simp [hi01, hi02]), Finset.sum_pair hi12]; ring
      have hx0 := hx_kkt i0; have hx1 := hx_kkt i1; have hx2 := hx_kkt i2
      have hy0 := hy_kkt i0; have hy1 := hy_kkt i1; have hy2 := hy_kkt i2
      simp_rw [hsum3] at hx0 hx1 hx2 hy0 hy1 hy2 hMass1 hMass2
      have h00 : ¬ (l - 1 - i0.val ≤ i0.val) := by dsimp [i0]; omega
      have h01 : ¬ (l - 1 - i0.val ≤ i1.val) := by dsimp [i0, i1]; omega
      have h02 : (l - 1 - i0.val ≤ i2.val) := by dsimp [i0, i2]; omega
      have h10 : ¬ (l - 1 - i1.val ≤ i0.val) := by dsimp [i0, i1]; omega
      have h11 : (l - 1 - i1.val ≤ i1.val) := by dsimp [i1]; omega
      have h12 : (l - 1 - i1.val ≤ i2.val) := by dsimp [i1, i2]; omega
      have h20 : (l - 1 - i2.val ≤ i0.val) := by dsimp [i0, i2]; omega
      have h21 : (l - 1 - i2.val ≤ i1.val) := by dsimp [i1, i2]; omega
      have h22 : (l - 1 - i2.val ≤ i2.val) := by dsimp [i2]; omega
      simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22, ↓reduceIte, zero_add] at hx0 hx1 hx2 hy0 hy1 hy2
      set z0 := x i0 + y i0; set z1 := x i1 + y i1; set z2 := x i2 + y i2
      set d0 := x i0 - y i0; set d1 := x i1 - y i1; set d2 := x i2 - y i2
      have hz_eqs : z0 = X - α * z2 ∧ z1 = X - α * (z1 + z2) ∧ z2 = X - α * (z0 + z1 + z2) :=
        ⟨by dsimp [z0, z2, X]; linarith, by dsimp [z1, z2, X]; linarith, by dsimp [z0, z1, z2, X]; linarith⟩
      have hd_eqs : d0 = Y + α * d2 ∧ d1 = Y + α * (d1 + d2) ∧ d2 = Y + α * (d0 + d1 + d2) :=
        ⟨by dsimp [d0, d2, Y]; linarith, by dsimp [d1, d2, Y]; linarith, by dsimp [d0, d1, d2, Y]; linarith⟩
      -- Positivity of denominators on `[β_3, φ_inv)`!
      have hden3p : 0 < 1 + 2 * α - α ^ 2 - α ^ 3 := hden3p_top
      have h1ma2_pos : 0 < 1 - α - α ^ 2 := hq_of_lt_phi hphi
      -- Solve `z2` and `z0 + z1 + z2` in terms of `X`:
      have hz2_val : z2 = (1 - α - α ^ 2) * X / (1 + 2 * α - α ^ 2 - α ^ 3) := by
        rw [eq_div_iff hden3p.ne']
        linear_combination (1 + α) * hz_eqs.2.2 - α * (1 + α) * hz_eqs.1 - α * hz_eqs.2.1
      have hz_sum : z0 + z1 + z2 = (3 - α ^ 2) * X / (1 + 2 * α - α ^ 2 - α ^ 3) := by
        rw [eq_div_iff hden3p.ne']
        linear_combination (1 + α) * hz_eqs.1 + hz_eqs.2.1 + (1 - α - α ^ 2) * hz_eqs.2.2
      -- Solve difference relations: `(1 - 2α - α^2 + α^3) d2 = (1 + α - α^2) Y` and `(1 - 2α - α^2 + α^3)(d0+d1+d2) = (3 - α^2) Y`!
      set Q3 := 1 - 2 * α - α ^ 2 + α ^ 3
      have hQ3_nonpos : Q3 ≤ 0 := by
        dsimp [Q3]; linarith [hept_cubic_nonpos_on_beta3_to_phi_inv α hα_lo hphi]
      have hd2_rel : Q3 * d2 = (1 + α - α ^ 2) * Y := by
        dsimp [Q3]
        linear_combination (1 - α) * hd_eqs.2.2 + α * (1 - α) * hd_eqs.1 + α * hd_eqs.2.1
      have hd_sum_rel : Q3 * (d0 + d1 + d2) = (3 - α ^ 2) * Y := by
        dsimp [Q3]
        linear_combination (1 - α) * hd_eqs.1 + hd_eqs.2.1 + (1 + α - α ^ 2) * hd_eqs.2.2
      have hα_sq_lt1 : α ^ 2 < 1 := hα2_lt1
      have hd2_lt_z2 : |d2| < z2 := by
        dsimp [d2, z2]; rw [abs_lt]; constructor <;> linarith [hx_pos i2, hy_pos i2]
      have hM1 : (H + (3 - α ^ 2) / (1 + 2 * α - α ^ 2 - α ^ 3)) * X + δ * Y = 1 := by
        have : x i0 + x i1 + x i2 + (y i0 + y i1 + y i2) = z0 + z1 + z2 := by dsimp [z0, z1, z2]; ring
        rw [this, hz_sum] at hMass1; linear_combination hMass1
      have hM2_raw : (H + 1 / α) * Y + δ * X + (d0 + d1 + d2) = 0 := by
        have : x i0 + x i1 + x i2 - (y i0 + y i1 + y i2) = d0 + d1 + d2 := by dsimp [d0, d1, d2]; ring
        linarith
      -- `R_3 = (3 - α^2)(1 - α - α^2) / ((1 + α - α^2)(1 + 2α - α^2 - α^3)) ≤ 1 / 2`!
      have hR3_le : (3 - α ^ 2) * (1 - α - α ^ 2) / ((1 + α - α ^ 2) * (1 + 2 * α - α ^ 2 - α ^ 3)) ≤ 1 / 2 := by
        have hden : 0 < (1 + α - α ^ 2) * (1 + 2 * α - α ^ 2 - α ^ 3) := mul_pos h1pama2_pos hden3p
        rw [div_le_iff₀ hden]
        have hfac : (1 / 2) * ((1 + α - α ^ 2) * (1 + 2 * α - α ^ 2 - α ^ 3)) - (3 - α ^ 2) * (1 - α - α ^ 2) =
            -(5 + α - α ^ 2) * Q3 / 2 := by dsimp [Q3]; ring
        have h5 : 0 < 5 + α - α ^ 2 := by linarith
        have hnn : 0 ≤ -(5 + α - α ^ 2) * Q3 / 2 :=
          div_nonneg (by have := mul_nonpos_of_nonneg_of_nonpos h5.le hQ3_nonpos; linarith) (by norm_num)
        linarith
      by_cases hQ3_zero : Q3 = 0
      · -- Singularity `α = β_3`: `Y = 0` and `|δ| < R_3 = 1/2`, contradicting `|δ| ≥ 1/2`!
        have hY0 : Y = 0 := by
          rw [hQ3_zero, zero_mul] at hd2_rel
          exact (mul_eq_zero.mp hd2_rel.symm).resolve_left h1pama2_pos.ne'
        rw [hY0, mul_zero, zero_add] at hM2_raw
        have hd_sum_eq : (1 + α - α ^ 2) * (d0 + d1 + d2) = (3 - α ^ 2) * d2 := by
          have h1 : (1 - α) * ((1 + α - α ^ 2) * (d0 + d1 + d2) - (3 - α ^ 2) * d2) = 0 := by
            have hq : 1 - 2 * α - α ^ 2 + α ^ 3 = 0 := hQ3_zero
            linear_combination (1 - α) * (1 + α - α ^ 2) * hd_eqs.1 + (1 + α - α ^ 2) * hd_eqs.2.1 +
              (α - 2) * d2 * hq + (2 - α) * (1 + α - α ^ 2) * hY0
          linarith [(mul_eq_zero.mp h1).resolve_left h1ma_pos.ne']
        have hδ_eq : |δ| = (3 - α ^ 2) * |d2| / ((1 + α - α ^ 2) * X) := by
          have h1 : (1 + α - α ^ 2) * (δ * X) = -((3 - α ^ 2) * d2) := by
            linear_combination (1 + α - α ^ 2) * hM2_raw - hd_sum_eq
          have h2 := congrArg abs h1
          rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos h1pama2_pos, abs_of_pos hX_pos,
              abs_of_pos (by linarith : 0 < 3 - α ^ 2)] at h2
          rw [eq_div_iff (mul_pos h1pama2_pos hX_pos).ne']; linarith
        have hδ_lt : |δ| < (3 - α ^ 2) * (1 - α - α ^ 2) / ((1 + α - α ^ 2) * (1 + 2 * α - α ^ 2 - α ^ 3)) := by
          rw [hδ_eq]
          have hstep1 : (3 - α ^ 2) * |d2| / ((1 + α - α ^ 2) * X) < (3 - α ^ 2) * z2 / ((1 + α - α ^ 2) * X) :=
            div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hd2_lt_z2 (by linarith)) (mul_pos h1pama2_pos hX_pos)
          have hstep2 : (3 - α ^ 2) * z2 / ((1 + α - α ^ 2) * X) =
              (3 - α ^ 2) * (1 - α - α ^ 2) / ((1 + α - α ^ 2) * (1 + 2 * α - α ^ 2 - α ^ 3)) := by
            rw [hz2_val]; field_simp [h1pama2_pos.ne', hden3p.ne', hX_pos.ne']
          linarith
        linarith
      · -- `Q3 < 0`!
        have hQ3_neg : Q3 < 0 := lt_of_le_of_ne hQ3_nonpos hQ3_zero
        have hds : d0 + d1 + d2 = (3 - α ^ 2) * Y / Q3 := by
          rw [eq_div_iff hQ3_zero]; linarith
        set B := H + 1 / α + (3 - α ^ 2) / Q3
        have hM2 : B * Y + δ * X = 0 := by
          rw [hds] at hM2_raw; dsimp [B]; field_simp [hα_pos.ne', hQ3_zero] at hM2_raw ⊢; linarith
        rcases lt_trichotomy B 0 with hB_neg | hB_zero | hB_pos
        · -- `B < 0` forces `|δ| < R_3 ≤ 1/2`, contradicting `|δ| ≥ 1/2`!
          have hY0_contra : Y ≠ 0 := by
            intro hY0; rw [hY0, mul_zero, zero_add] at hM2
            have hδ0 : δ = 0 := (mul_eq_zero.mp hM2).resolve_right hX_pos.ne'
            rw [hδ0, abs_zero] at hδ_ge; linarith
          have hnegB_lt : -B < (3 - α ^ 2) / (-Q3) := by
            have h1 : -B = -(H + 1 / α) + (3 - α ^ 2) / (-Q3) := by
              dsimp [B]; field_simp [hα_pos.ne', hQ3_zero, (show -Q3 ≠ 0 by linarith)]; ring
            linarith [show (0 : ℝ) < H + 1 / α by positivity]
          have hY_abs : |Y| = (-Q3) * |d2| / (1 + α - α ^ 2) := by
            have h1 : (-Q3) * (-d2) = (1 + α - α ^ 2) * Y := by linarith
            have h2 := congrArg abs h1
            rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < -Q3), abs_neg, abs_of_pos h1pama2_pos] at h2
            rw [eq_div_iff h1pama2_pos.ne']; linarith
          have hδ_eq : |δ| = (-B) * |Y| / X := by
            have h1 : (-B) * Y = δ * X := by linarith
            have h2 := congrArg abs h1
            rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < -B), abs_of_pos hX_pos] at h2
            rw [eq_div_iff hX_pos.ne']; linarith
          have hδ_lt : |δ| < (3 - α ^ 2) * (1 - α - α ^ 2) / ((1 + α - α ^ 2) * (1 + 2 * α - α ^ 2 - α ^ 3)) := by
            rw [hδ_eq]
            have hY_pos : 0 < |Y| := abs_pos.mpr hY0_contra
            have hstep1 : (-B) * |Y| / X < ((3 - α ^ 2) / (-Q3)) * |Y| / X :=
              div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hnegB_lt hY_pos) hX_pos
            have hstep2 : ((3 - α ^ 2) / (-Q3)) * |Y| / X = (3 - α ^ 2) * |d2| / ((1 + α - α ^ 2) * X) := by
              rw [hY_abs]; field_simp [h1pama2_pos.ne', hX_pos.ne', (show -Q3 ≠ 0 by linarith)]
            have hstep3 : (3 - α ^ 2) * |d2| / ((1 + α - α ^ 2) * X) < (3 - α ^ 2) * z2 / ((1 + α - α ^ 2) * X) :=
              div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hd2_lt_z2 (by linarith)) (mul_pos h1pama2_pos hX_pos)
            have hstep4 : (3 - α ^ 2) * z2 / ((1 + α - α ^ 2) * X) =
                (3 - α ^ 2) * (1 - α - α ^ 2) / ((1 + α - α ^ 2) * (1 + 2 * α - α ^ 2 - α ^ 3)) := by
              rw [hz2_val]; field_simp [h1pama2_pos.ne', hden3p.ne', hX_pos.ne']
            linarith
          linarith
        · -- `B = 0` contradicts `|δ| ≥ 1/2`
          rw [hB_zero, zero_mul, zero_add] at hM2
          have hδ0 : δ = 0 := (mul_eq_zero.mp hM2).resolve_right hX_pos.ne'
          rw [hδ0, abs_zero] at hδ_ge; linarith
        · -- `B > 0`: `1/X = H + C_3(α) - δ^2 / B ≤ H + C_3(α)`!
          have hY : Y = -δ * X / B := by rw [eq_div_iff hB_pos.ne']; linarith
          have hX_eq : (H + (3 - α ^ 2) / (1 + 2 * α - α ^ 2 - α ^ 3) - δ ^ 2 / B) * X = 1 := by
            rw [hY] at hM1; field_simp [hB_pos.ne', hden3p.ne'] at hM1 ⊢; linarith
          have hnn : 0 ≤ (δ ^ 2 / B) * X := mul_nonneg (div_nonneg (sq_nonneg δ) hB_pos.le) hX_pos.le
          have hX_le : 1 ≤ (H + (3 - α ^ 2) / (1 + 2 * α - α ^ 2 - α ^ 3)) * X := by
            have : (H + (3 - α ^ 2) / (1 + 2 * α - α ^ 2 - α ^ 3)) * X = 1 + (δ ^ 2 / B) * X := by linear_combination hX_eq
            linarith
          rw [div_le_iff₀ hX_pos]; exact hX_le
  -- Step 8: Helper to turn `1 / X ≤ U` (with `U > 0`) into `V ≤ 1 + (α - 1 / U) / 2`!
  have hV_of_invX : ∀ U : ℝ, 0 < U → 1 / X ≤ U → V ≤ 1 + (α - 1 / U) / 2 := fun U hU hle => by
    have hX_ge : 1 / U ≤ X := by
      rw [div_le_iff₀ hU]; have h1 := (div_le_iff₀ hX_pos).mp hle; linarith
    linarith [hV_eq]
  -- Helper: when `h + g` is odd, `|δ| ≥ 1/2`!
  have habs_δ_ge_half_of_odd : Odd (h + g) → 1 / 2 ≤ |δ| := fun hodd => by
    have hne : (h : ℤ) ≠ (g : ℤ) := by
      obtain ⟨t, ht⟩ := hodd; omega
    have hge1 : (1 : ℤ) ≤ |(h : ℤ) - (g : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne)
    have hge1r : (1 : ℝ) ≤ |((h : ℤ) - (g : ℤ) : ℝ)| := by exact_mod_cast hge1
    have h2δ : (2 : ℝ) * δ = ((h : ℤ) - (g : ℤ) : ℝ) := by dsimp [δ]; push_cast; ring
    rw [← h2δ, abs_mul, abs_of_pos two_pos] at hge1r
    linarith
  -- Step 9: Assemble BOTH the Even (`N = 2r ≥ 2`) and Odd (`N = 2k - 1 ≥ 1`) conclusions!
  constructor
  · -- EVEN `N = 2r`, `r ≥ 1`, `m = r + 1`:
    intro r hr hN_eq
    set m : ℕ := r + 1
    have hm2 : 2 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    -- Algebraic bridge: `1 + (α - 1/U_sym)/2 = V_even_sym_ext m α` and `1 + (α - 1/U_asym)/2 = V_even_asym_ext m α`!
    set Usym := ((m : ℝ) - 1) + (2 - α) / (1 + α - α ^ 2)
    have hUsym_pos : 0 < Usym := by
      dsimp [Usym]; have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have : 0 < (2 - α) / (1 + α - α ^ 2) := div_pos (by linarith) h1pama2_pos
      linarith
    have hVsym_eq : 1 + (α - 1 / Usym) / 2 = V_even_sym_ext m α :=
      V_even_sym_ext_of_Usym m hm2 α hα_pos hα_lt1
    set B1 := ((m : ℝ) - 1 / 2) + 1 / α + 1 / (1 - α)
    have hB1_pos : 0 < B1 := by
      dsimp [B1]; have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have h1 : 0 < 1 / α := by positivity
      have h2 : 0 < 1 / (1 - α) := by positivity
      linarith
    set Uasym := ((m : ℝ) - 1 / 2) + 1 / (1 + α) - (1 / 4) / B1
    have hUasym_pos : 0 < Uasym := by
      have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have hB1_gt1 : 1 < B1 := by
        dsimp [B1]
        have h1 : 0 < 1 / α := by positivity
        have h2 : 0 < 1 / (1 - α) := by positivity
        linarith
      have hq4 : (1 / 4) / B1 < 1 / 4 := by rw [div_lt_iff₀ hB1_pos]; linarith
      dsimp [Uasym]
      have h3 : 0 < 1 / (1 + α) := by positivity
      linarith
    have hVasym_eq : 1 + (α - 1 / Uasym) / 2 = V_even_asym_ext m α :=
      V_even_asym_ext_of_Uasym m hm2 α hα_pos hα_lt1
    -- Case split on `l ∈ {0, 1, 2, 3}` (since `hl_le3 : l ≤ 3`)!
    have hl_cases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hl_cases with hl | hl | hl | hl
    · -- `l = 0`: `H = m`, `1/X ≤ m ≤ Usym` -> `V ≤ V_even_sym_ext`!
      have hH_eq : H = (m : ℝ) := by
        dsimp [H]; rw [hHG, hl, hN_eq]
        have : 2 * r + 2 - 0 = 2 * r + 2 := by omega
        rw [this]; push_cast [m]; ring
      have h1 := hinvX_bound.1 hl
      have hnn : 0 ≤ δ ^ 2 / (H + 1 / α) := div_nonneg (sq_nonneg δ) (by positivity)
      have hUle : H - δ ^ 2 / (H + 1 / α) ≤ Usym := by
        rw [hH_eq] at hnn ⊢; dsimp [Usym]
        have : (1 - α) ^ 2 / (1 + α - α ^ 2) = (2 - α) / (1 + α - α ^ 2) - 1 := by
          field_simp [h1pama2_pos.ne']; ring
        have hpos : 0 ≤ (1 - α) ^ 2 / (1 + α - α ^ 2) := div_nonneg (sq_nonneg _) h1pama2_pos.le
        linarith
      have hVle := hV_of_invX Usym hUsym_pos (le_trans h1 hUle)
      rw [hVsym_eq] at hVle; exact le_trans hVle (le_max_left _ _)
    · -- `l = 1`: `H = m - 1/2`, `h + g = 2r + 1` odd -> `|δ| ≥ 1/2` -> `1/X ≤ Uasym` -> `V ≤ V_even_asym_ext`!
      have hH_eq : H = (m : ℝ) - 1 / 2 := by
        dsimp [H]; rw [hHG, hl, hN_eq]
        have : 2 * r + 2 - 1 = 2 * r + 1 := by omega
        rw [this]; push_cast [m]; ring
      have hodd : Odd (h + g) := ⟨r, by omega⟩
      have hδ_ge := habs_δ_ge_half_of_odd hodd
      have hδ2_ge : (1 / 4 : ℝ) ≤ δ ^ 2 := by
        have hsq : ((1 / 2 : ℝ)) ^ 2 ≤ δ ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; exact hδ_ge)
        norm_num at hsq; exact hsq
      have h1 := hinvX_bound.2.1 hl
      rw [hH_eq] at h1
      have hUle : (m : ℝ) - 1 / 2 + 1 / (1 + α) - δ ^ 2 / B1 ≤ Uasym := by
        dsimp [Uasym]; linarith [div_le_div_of_nonneg_right hδ2_ge hB1_pos.le]
      have hVle := hV_of_invX Uasym hUasym_pos (le_trans h1 hUle)
      rw [hVasym_eq] at hVle; exact le_trans hVle (le_max_right _ _)
    · -- `l = 2`: `H = m - 1`, `1/X ≤ Usym` -> `V ≤ V_even_sym_ext`!
      have hH_eq : H = (m : ℝ) - 1 := by
        dsimp [H]; rw [hHG, hl, hN_eq]
        have : 2 * r + 2 - 2 = 2 * r := by omega
        rw [this]; push_cast [m]; ring
      have h1 : 1 / X ≤ Usym := by
        by_cases hphi : φ_inv ≤ α
        · have := (hinvX_bound.2.2.1 hl).1 hphi; rw [hH_eq] at this; exact this.1
        · have := (hinvX_bound.2.2.1 hl).2 (not_le.mp hphi); rw [hH_eq] at this; exact this
      have hVle := hV_of_invX Usym hUsym_pos h1
      rw [hVsym_eq] at hVle; exact le_trans hVle (le_max_left _ _)
    · -- `l = 3`: must have `α < φ_inv` (by `hl_le2_of_phi`), `h + g = 2r - 1` odd -> `|δ| ≥ 1/2`, `C_3 - 1/2 ≤ C_2`!
      have hphi : α < φ_inv := by
        by_contra hge; push Not at hge; have := hl_le2_of_phi hge; omega
      have hodd : Odd (h + g) := ⟨r - 1, by omega⟩
      have hδ_ge := habs_δ_ge_half_of_odd hodd
      have hH_eq : H = (m : ℝ) - 3 / 2 := by
        dsimp [H]; rw [hHG, hl, hN_eq]
        have : 2 * r + 2 - 3 = 2 * r - 1 := by omega
        rw [this, Nat.cast_sub (by omega : 1 ≤ 2 * r)]; push_cast [m]; ring
      have h1 := hinvX_bound.2.2.2 hl hphi hδ_ge
      rw [hH_eq] at h1
      have hC3_le : (3 - α ^ 2) / (1 + 2 * α - α ^ 2 - α ^ 3) - 1 / 2 ≤ (2 - α) / (1 + α - α ^ 2) := by
        have hden3p : 0 < 1 + 2 * α - α ^ 2 - α ^ 3 := hden3p_top
        have hdiff : (2 - α) / (1 + α - α ^ 2) - ((3 - α ^ 2) / (1 + 2 * α - α ^ 2 - α ^ 3) - 1 / 2) =
            (1 - α - α ^ 2) * (-(α ^ 3 - α ^ 2 - 2 * α + 1)) /
              (2 * (1 + α - α ^ 2) * (1 + 2 * α - α ^ 2 - α ^ 3)) := by
          field_simp [h1pama2_pos.ne', hden3p.ne']; ring
        have hnum1 : 0 < 1 - α - α ^ 2 := hq_of_lt_phi hphi
        have hnum2 : 0 ≤ -(α ^ 3 - α ^ 2 - 2 * α + 1) := by
          linarith [hept_cubic_nonpos_on_beta3_to_phi_inv α hα_lo hphi]
        have hnn : 0 ≤ (1 - α - α ^ 2) * (-(α ^ 3 - α ^ 2 - 2 * α + 1)) /
            (2 * (1 + α - α ^ 2) * (1 + 2 * α - α ^ 2 - α ^ 3)) := by positivity
        linarith
      have hVle := hV_of_invX Usym hUsym_pos (by dsimp [Usym]; linarith)
      rw [hVsym_eq] at hVle; exact le_trans hVle (le_max_left _ _)
  · -- ODD `N = 2k - 1`, `k ≥ 1`, `φ_inv ≤ α < 1`:
    intro k hk hN_eq hphi
    have hl2_le := hl_le2_of_phi hphi
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    set Uodd := (k : ℝ) + 1 / (1 + α)
    have hUodd_pos : 0 < Uodd := by dsimp [Uodd]; positivity
    have hVodd_eq : 1 + (α - 1 / Uodd) / 2 = V_sym k α := V_sym_of_Uodd k hk α hα_pos
    have hl_cases : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases hl_cases with hl | hl | hl
    · -- `l = 0`: `H = k + 1/2`, `h + g = 2k + 1` odd -> `|δ| ≥ 1/2` -> `1/X ≤ Uodd`!
      have hH_eq : H = (k : ℝ) + 1 / 2 := by
        dsimp [H]; rw [hHG, hl, hN_eq]
        have : 2 * k - 1 + 2 - 0 = 2 * k + 1 := by omega
        rw [this]; push_cast; ring
      have hodd : Odd (h + g) := ⟨k, by omega⟩
      have hδ_ge := habs_δ_ge_half_of_odd hodd
      have hδ2_ge : (1 / 4 : ℝ) ≤ δ ^ 2 := by
        have hsq : ((1 / 2 : ℝ)) ^ 2 ≤ δ ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; exact hδ_ge)
        norm_num at hsq; exact hsq
      have h1 := hinvX_bound.1 hl
      rw [hH_eq] at h1
      set B0 := (k : ℝ) + 1 / 2 + 1 / α
      have hB0_pos : 0 < B0 := by positivity
      have hle1 : 1 / X ≤ (k : ℝ) + 1 / 2 - (1 / 4) / B0 := by
        linarith [div_le_div_of_nonneg_right hδ2_ge hB0_pos.le]
      have hle2 : (k : ℝ) + 1 / 2 - (1 / 4) / B0 ≤ Uodd := by
        dsimp [Uodd, B0]
        have hdiff : ((k : ℝ) + 1 / (1 + α)) - ((k : ℝ) + 1 / 2 - (1 / 4) / ((k : ℝ) + 1 / 2 + 1 / α)) =
            (1 + (k : ℝ) * α * (1 - α)) / ((1 + α) * (2 * (k : ℝ) * α + α + 2)) := by
          field_simp [h1pa_pos.ne', hα_pos.ne', (show (0 : ℝ) < (k : ℝ) + 1 / 2 + 1 / α by positivity).ne',
            (show (0 : ℝ) < 2 * (k : ℝ) * α + α + 2 by positivity).ne']
          ring
        have hnn : 0 ≤ (1 + (k : ℝ) * α * (1 - α)) / ((1 + α) * (2 * (k : ℝ) * α + α + 2)) := by positivity
        linarith
      have hVle := hV_of_invX Uodd hUodd_pos (le_trans hle1 hle2)
      rwa [hVodd_eq] at hVle
    · -- `l = 1`: `H = k`, `1/X ≤ k + 1/(1+α) = Uodd`!
      have hH_eq : H = (k : ℝ) := by
        dsimp [H]; rw [hHG, hl, hN_eq]
        have : 2 * k - 1 + 2 - 1 = 2 * k := by omega
        rw [this]; push_cast; ring
      have h1 := hinvX_bound.2.1 hl
      rw [hH_eq] at h1
      have hnn : 0 ≤ δ ^ 2 / ((k : ℝ) + 1 / α + 1 / (1 - α)) := div_nonneg (sq_nonneg δ) (by positivity)
      have hVle := hV_of_invX Uodd hUodd_pos (by dsimp [Uodd]; linarith)
      rwa [hVodd_eq] at hVle
    · -- `l = 2`: `H = k - 1/2`, `1/X ≤ (k - 1/2) + C_2(α) ≤ k + C_1(α) = Uodd`!
      have hH_eq : H = (k : ℝ) - 1 / 2 := by
        dsimp [H]; rw [hHG, hl, hN_eq]
        have : 2 * k - 1 + 2 - 2 = 2 * k - 1 := by omega
        rw [this, Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; ring
      have h1 := ((hinvX_bound.2.2.1 hl).1 hphi).1
      rw [hH_eq] at h1
      have hC2_le : (2 - α) / (1 + α - α ^ 2) - 1 / 2 ≤ 1 / (1 + α) := by
        have hdiff : 1 / (1 + α) - ((2 - α) / (1 + α - α ^ 2) - 1 / 2) =
            (1 - α) * (α ^ 2 + α - 1) / (2 * (1 + α) * (1 + α - α ^ 2)) := by
          field_simp [h1pa_pos.ne', h1pama2_pos.ne']; ring
        have hq : 0 ≤ α ^ 2 + α - 1 := hq_of_ge_phi hphi
        have hnn : 0 ≤ (1 - α) * (α ^ 2 + α - 1) / (2 * (1 + α) * (1 + α - α ^ 2)) := by positivity
        linarith
      have hVle := hV_of_invX Uodd hUodd_pos (by dsimp [Uodd]; linarith)
      rwa [hVodd_eq] at hVle

/-! =========================================================================
    PART 3: UNRESTRICTED GLOBAL THEOREMS ON `G_N(α)` AND CONTINUOUS `[0, 1]`
    ========================================================================= -/

/-- **Theorem T01-K1 (Complete Unrestricted Even Global Upper Bound on `[β_3, 1)`)**:
    For EVERY even `N = 2r` (`r ≥ 1`, `m = r + 1 ≥ 2`), EVERY `α ∈ [chebyshevAlpha 3, 1)`,
    and EVERY nonnegative `(p, q) ∈ Δ_{4r+2}` (NO symmetry and NO support restriction!),
      `Q_tri (2r) α p q ≤ max (V_even_sym_ext (r + 1) α) (V_even_asym_ext (r + 1) α)`! -/
theorem Q_tri_even_global_le_on_beta3_to_one (r : ℕ) (hr : 1 ≤ r) (α : ℝ)
    (hlo : chebyshevAlpha 3 ≤ α) (hhi : α < 1)
    (p q : Fin (2 * r + 1) → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hsum : ∑ i, p i + ∑ j, q j = 1) :
    Q_tri (2 * r) α p q ≤ max (V_even_sym_ext (r + 1) α) (V_even_asym_ext (r + 1) α) := by
  obtain ⟨pm, qm, hpm, hqm, hsm, hmax⟩ := Q_tri_exists_simplex_maximizer (2 * r) α
  have hα_ge_wl : chebyshevAlpha (2 * r + 1) ≤ α := by
    by_cases hr1 : r = 1
    · subst hr1; exact hlo
    · exact le_trans (chebyshevAlpha_strictAnti (by omega : 3 < 2 * r + 1)).le hlo
  obtain ⟨pw, qw, hpw, hqw, hsw, hQw1⟩ := exists_Q_tri_ge_one_of_ge_waterline (2 * r) α hα_ge_wl
  have hV1 : 1 ≤ Q_tri (2 * r) α pm qm := le_trans hQw1 (hmax pw qw hpw hqw hsw)
  have hbd := (prefix_kkt_energy_bound (2 * r) α hlo hhi pm qm hpm hqm hsm hV1 hmax).1 r hr rfl
  exact le_trans (hmax p q hp hq hsum) hbd

/-- **Theorem T01-K2 (Complete Unrestricted Odd Global Upper Bound on `[φ_inv, 1)`)**:
    For EVERY odd `N = 2k - 1` (`k ≥ 1`), EVERY `α ∈ [φ_inv, 1)`, and EVERY nonnegative
    `(p, q) ∈ Δ_{4k}` (NO symmetry and NO support restriction!),
      `Q_tri (2k - 1) α p q ≤ V_sym k α`! -/
theorem Q_tri_odd_global_le_on_beta2_to_one (k : ℕ) (hk : 1 ≤ k) (α : ℝ)
    (hlo : φ_inv ≤ α) (hhi : α < 1)
    (p q : Fin (2 * k - 1 + 1) → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hsum : ∑ i, p i + ∑ j, q j = 1) :
    Q_tri (2 * k - 1) α p q ≤ V_sym k α := by
  have hb3_lt_phi : chebyshevAlpha 3 < φ_inv := by
    rw [← chebyshevAlpha_two]; exact chebyshevAlpha_strictAnti (by omega)
  obtain ⟨pm, qm, hpm, hqm, hsm, hmax⟩ := Q_tri_exists_simplex_maximizer (2 * k - 1) α
  have hα_ge_wl : chebyshevAlpha (2 * k - 1 + 1) ≤ α := by
    by_cases hk1 : k = 1
    · subst hk1; rwa [chebyshevAlpha_two]
    · have : chebyshevAlpha (2 * k - 1 + 1) < chebyshevAlpha 2 := chebyshevAlpha_strictAnti (by omega)
      rw [chebyshevAlpha_two] at this; linarith
  obtain ⟨pw, qw, hpw, hqw, hsw, hQw1⟩ := exists_Q_tri_ge_one_of_ge_waterline (2 * k - 1) α hα_ge_wl
  have hV1 : 1 ≤ Q_tri (2 * k - 1) α pm qm := le_trans hQw1 (hmax pw qw hpw hqw hsw)
  have hbd := (prefix_kkt_energy_bound (2 * k - 1) α (le_trans hb3_lt_phi.le hlo) hhi
      pm qm hpm hqm hsm hV1 hmax).2 k hk rfl hlo
  exact le_trans (hmax p q hp hq hsum) hbd

/-- **Theorem T01-K3 (Unrestricted Continuous Global Supremum on `[0, 1]` for Even `N = 2r ≥ 2`, `α ∈ [β_3, 1)`)**:
    For EVERY even `N = 2r ≥ 2` (`m = r + 1 ≥ 2`), EVERY valid bipartite `(s, t)`, and EVERY
    `α ∈ [chebyshevAlpha 3, 1)`:
    (1) EVERY Borel probability measure `μ ∈ P([0, 1])` (NO symmetry or support restriction!) satisfies
        `twoThresholdEnergy s t α μ ≤ max (V_even_sym_ext m α) (V_even_asym_ext m α)`;
    (2) Both `V_even_sym_ext m α` (via a reflection-symmetric atomic measure) and `V_even_asym_ext m α`
        (via an atomic measure) are attained on `[0, 1]`, so the global maximum on `[β_3, 1)` is EXACT. -/
theorem continuous_even_global_max_on_beta3_to_one (r : ℕ) (hr : 1 ≤ r) (s t α : ℝ)
    (hs : 0 < s) (ht1 : t ≤ 1) (h2t : s ≤ 2 * t - 1)
    (hNs : ((2 * r : ℕ) : ℝ) * s ≤ 1 - t) (hNs_lt : 1 - t < ((2 * r + 1 : ℕ) : ℝ) * s)
    (hlo : chebyshevAlpha 3 ≤ α) (hhi : α < 1) :
    let m : ℕ := r + 1
    (∀ μ : Measure ℝ, IsUnitIntervalProb μ →
      twoThresholdEnergy s t α μ ≤ max (V_even_sym_ext m α) (V_even_asym_ext m α)) ∧
    (∃ μ_sym : Measure ℝ, IsUnitIntervalProb μ_sym ∧ IsReflectionSymmetric μ_sym ∧
      twoThresholdEnergy s t α μ_sym = V_even_sym_ext m α) ∧
    (∃ μ_asym : Measure ℝ, IsUnitIntervalProb μ_asym ∧
      twoThresholdEnergy s t α μ_asym = V_even_asym_ext m α) := by
  intro m
  have hα_pos : 0 < α := lt_of_lt_of_le (chebyshevAlpha_pos 3) hlo
  have hm2 : 2 ≤ m := by omega
  have hD1 := D1_neg m hm2 α hα_pos hhi
  have hD2 := D2_neg m hm2 α hα_pos hhi
  have hV_ge1 : 1 ≤ max (V_even_sym_ext m α) (V_even_asym_ext m α) := by
    have hα_ge_wl : chebyshevAlpha (2 * r + 1) ≤ α := by
      by_cases hr1 : r = 1
      · subst hr1; exact hlo
      · exact le_trans (chebyshevAlpha_strictAnti (by omega : 3 < 2 * r + 1)).le hlo
    obtain ⟨pw, qw, hpw, hqw, hsw, hQw1⟩ := exists_Q_tri_ge_one_of_ge_waterline (2 * r) α hα_ge_wl
    exact le_trans hQw1 (Q_tri_even_global_le_on_beta3_to_one r hr α hlo hhi pw qw hpw hqw hsw)
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Unrestricted Borel upper bound via `continuous_collapse_to_Q_tri`!
    intro μ hμ
    have hcoll := continuous_collapse_to_Q_tri (2 * r) s t α hs ht1 h2t hα_pos.le hNs_lt μ hμ
    dsimp only at hcoll
    set p : Fin (2 * r + 1) → ℝ := fun i => (μ (leftBin s t i.val)).toReal
    set q : Fin (2 * r + 1) → ℝ := fun j => (μ (rightBin s t j.val)).toReal
    have ⟨hp, hq, hS0, hS1, hfold, _⟩ := hcoll
    set S := ∑ i, p i + ∑ j, q j
    by_cases hSz : S = 0
    · have hp0 : ∀ i, p i = 0 := fun i => le_antisymm
        (by linarith [Finset.single_le_sum (fun i' _ => hp i') (Finset.mem_univ i),
          Finset.sum_nonneg (s := Finset.univ) fun j _ => hq j]) (hp i)
      have hq0 : ∀ j, q j = 0 := fun j => le_antisymm
        (by linarith [Finset.single_le_sum (fun j' _ => hq j') (Finset.mem_univ j),
          Finset.sum_nonneg (s := Finset.univ) fun i _ => hp i]) (hq j)
      have hQ0 : Q_tri (2 * r) α p q = 0 := by
        unfold Q_tri; simp [hp0, hq0]
      rw [hQ0, hSz] at hfold; linarith
    · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hSz)
      let pn : Fin (2 * r + 1) → ℝ := fun i => p i / S
      let qn : Fin (2 * r + 1) → ℝ := fun j => q j / S
      have hpn : ∀ i, 0 ≤ pn i := fun i => div_nonneg (hp i) hSpos.le
      have hqn : ∀ j, 0 ≤ qn j := fun j => div_nonneg (hq j) hSpos.le
      have hsn : ∑ i, pn i + ∑ j, qn j = 1 := by
        dsimp [pn, qn]; rw [← Finset.sum_div, ← Finset.sum_div, ← add_div, div_self hSpos.ne']
      have hhom : Q_tri (2 * r) α p q = S ^ 2 * Q_tri (2 * r) α pn qn := by
        unfold Q_tri; dsimp [pn, qn]
        have h1 : ∑ i, p i / S + ∑ j, q j / S = (∑ i, p i + ∑ j, q j) / S := by
          rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
        have h2 : ∑ i, (p i / S) ^ 2 = (∑ i, (p i) ^ 2) / S ^ 2 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by rw [div_pow]
        have h3 : ∑ j, (q j / S) ^ 2 = (∑ j, (q j) ^ 2) / S ^ 2 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by rw [div_pow]
        have h4 : ∑ i, ∑ j, (if i.val + j.val ≤ 2 * r then (p i / S) * (q j / S) else 0) =
            (∑ i, ∑ j, if i.val + j.val ≤ 2 * r then p i * q j else 0) / S ^ 2 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by
            split_ifs
            · ring
            · simp
        rw [h1, h2, h3, h4]; field_simp [hSpos.ne']
      have hbd := Q_tri_even_global_le_on_beta3_to_one r hr α hlo hhi pn qn hpn hqn hsn
      have hS2_le1 : S ^ 2 ≤ 1 := by nlinarith
      nlinarith
  · -- (2) Explicit symmetric `(m+1, m+1)` atomic realization of `V_even_sym_ext m α`!
    set D := ((m : ℝ) - 1) * α ^ 2 - ((m : ℝ) - 2) * α - ((m : ℝ) + 1)
    let p : Fin (2 * r + 1) → ℝ := fun i =>
      if i.val < r then (α ^ 2 - α - 1) / (2 * D)
      else if i.val = r then (-1) / (2 * D)
      else if i.val = r + 1 then (α - 1) / (2 * D)
      else 0
    have hp_nn : ∀ i, 0 ≤ p i := fun i => by
      dsimp [p]; split_ifs
      · exact div_nonneg_of_nonpos (by nlinarith) (by linarith [hD1])
      · exact div_nonneg_of_nonpos (by norm_num) (by linarith [hD1])
      · exact div_nonneg_of_nonpos (by linarith) (by linarith [hD1])
      · exact le_refl 0
    have hsum_p : ∑ i : Fin (2 * r + 1), p i = 1 / 2 := by
      have hsplit : ∑ i : Fin (2 * r + 1), p i =
          (r : ℝ) * ((α ^ 2 - α - 1) / (2 * D)) + (-1) / (2 * D) + (α - 1) / (2 * D) := by
        have hdecomp : ∀ i : Fin (2 * r + 1), p i =
            (if i.val < r then (α ^ 2 - α - 1) / (2 * D) else 0) +
            (if i = ⟨r, by omega⟩ then (-1) / (2 * D) else 0) +
            (if i = ⟨r + 1, by omega⟩ then (α - 1) / (2 * D) else 0) := fun i => by
          dsimp [p]
          by_cases h1 : i.val < r
          · have h2 : i ≠ ⟨r, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            have h3 : i ≠ ⟨r + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp [h1, h2, h3]
          · by_cases h2 : i.val = r
            · have heq : i = ⟨r, by omega⟩ := Fin.ext h2
              simp [heq]
            · by_cases h3 : i.val = r + 1
              · have heq : i = ⟨r + 1, by omega⟩ := Fin.ext h3
                simp [heq]
              · have h2' : i ≠ ⟨r, by omega⟩ := fun h => h2 (congrArg Fin.val h)
                have h3' : i ≠ ⟨r + 1, by omega⟩ := fun h => h3 (congrArg Fin.val h)
                simp [h1, h2, h3, h2', h3']
        simp_rw [hdecomp, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        simp only [Finset.mem_univ, ↓reduceIte]
        have hcard : (Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r)).card = r := by
          have := Finset.card_bij (s := Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r))
            (t := Finset.range r) (fun i _ => i.val)
            (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun a _ b _ h => Fin.ext h)
            (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
          rwa [Finset.card_range] at this
        rw [hcard]
      have hDn : D ≠ 0 := hD1.ne
      rw [hsplit]; field_simp [hDn]; dsimp [D, m]; push_cast; ring
    have hQ_val : Q_tri (2 * r) α p p = V_even_sym_ext m α := by
      have hsupp : ∀ i : Fin (2 * r + 1), r + 1 < i.val → p i = 0 := fun i hi => by
        dsimp [p]; split_ifs <;> first | rfl | omega
      have hsq : ∑ i : Fin (2 * r + 1), (p i) ^ 2 =
          (r : ℝ) * ((α ^ 2 - α - 1) / (2 * D)) ^ 2 + ((-1) / (2 * D)) ^ 2 + ((α - 1) / (2 * D)) ^ 2 := by
        have hdecomp : ∀ i : Fin (2 * r + 1), (p i) ^ 2 =
            (if i.val < r then ((α ^ 2 - α - 1) / (2 * D)) ^ 2 else 0) +
            (if i = ⟨r, by omega⟩ then ((-1) / (2 * D)) ^ 2 else 0) +
            (if i = ⟨r + 1, by omega⟩ then ((α - 1) / (2 * D)) ^ 2 else 0) := fun i => by
          dsimp [p]
          by_cases h1 : i.val < r
          · have h2 : i ≠ ⟨r, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            have h3 : i ≠ ⟨r + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp [h1, h2, h3]
          · by_cases h2 : i.val = r
            · have heq : i = ⟨r, by omega⟩ := Fin.ext h2
              simp [heq]
            · by_cases h3 : i.val = r + 1
              · have heq : i = ⟨r + 1, by omega⟩ := Fin.ext h3
                simp [heq]
              · have h2' : i ≠ ⟨r, by omega⟩ := fun h => h2 (congrArg Fin.val h)
                have h3' : i ≠ ⟨r + 1, by omega⟩ := fun h => h3 (congrArg Fin.val h)
                simp [h1, h2, h3, h2', h3']
        simp_rw [hdecomp, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        simp only [Finset.mem_univ, ↓reduceIte]
        have hcard : (Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r)).card = r := by
          have := Finset.card_bij (s := Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r))
            (t := Finset.range r) (fun i _ => i.val)
            (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun a _ b _ h => Fin.ext h)
            (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
          rwa [Finset.card_range] at this
        rw [hcard]
      -- Missing pairs in `{0..r+1}^2` are strictly `(r, r+1), (r+1, r), (r+1, r+1)`!
      have hcr : ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
          (if i.val + j.val ≤ 2 * r then p i * p j else 0) =
          (1 / 2) ^ 2 - (2 * ((-1) / (2 * D)) * ((α - 1) / (2 * D)) + ((α - 1) / (2 * D)) ^ 2) := by
        have hfull : ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), p i * p j = (1 / 2) ^ 2 := by
          rw [← Finset.sum_mul_sum, hsum_p, sq]
        have hmiss : ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
            (if ¬ (i.val + j.val ≤ 2 * r) then p i * p j else 0) =
            2 * ((-1) / (2 * D)) * ((α - 1) / (2 * D)) + ((α - 1) / (2 * D)) ^ 2 := by
          let iR : Fin (2 * r + 1) := ⟨r, by omega⟩
          let iR1 : Fin (2 * r + 1) := ⟨r + 1, by omega⟩
          have hpt : ∀ i j : Fin (2 * r + 1),
              (if ¬ (i.val + j.val ≤ 2 * r) then p i * p j else 0) =
              (if i = iR ∧ j = iR1 then p iR * p iR1 else 0) +
              (if i = iR1 ∧ j = iR then p iR1 * p iR else 0) +
              (if i = iR1 ∧ j = iR1 then p iR1 * p iR1 else 0) := fun i j => by
            by_cases hi : r + 1 < i.val
            · have h1 : i ≠ iR := fun h => by have := congrArg Fin.val h; dsimp [iR] at this; omega
              have h2 : i ≠ iR1 := fun h => by have := congrArg Fin.val h; dsimp [iR1] at this; omega
              rw [hsupp i hi, zero_mul]; simp [h1, h2]
            · by_cases hj : r + 1 < j.val
              · have h1 : j ≠ iR := fun h => by have := congrArg Fin.val h; dsimp [iR] at this; omega
                have h2 : j ≠ iR1 := fun h => by have := congrArg Fin.val h; dsimp [iR1] at this; omega
                rw [hsupp j hj, mul_zero]; simp [h1, h2]
              · by_cases hle : i.val + j.val ≤ 2 * r
                · have h1 : ¬ (i = iR ∧ j = iR1) := fun ⟨a, b⟩ => by
                    have := congrArg Fin.val a; have := congrArg Fin.val b; dsimp [iR, iR1] at *; omega
                  have h2 : ¬ (i = iR1 ∧ j = iR) := fun ⟨a, b⟩ => by
                    have := congrArg Fin.val a; have := congrArg Fin.val b; dsimp [iR, iR1] at *; omega
                  have h3 : ¬ (i = iR1 ∧ j = iR1) := fun ⟨a, b⟩ => by
                    have := congrArg Fin.val a; have := congrArg Fin.val b; dsimp [iR, iR1] at *; omega
                  simp [hle, h1, h2, h3]
                · have hcases : (i = iR ∧ j = iR1) ∨ (i = iR1 ∧ j = iR) ∨ (i = iR1 ∧ j = iR1) := by
                    have h1 : i.val = r ∧ j.val = r + 1 ∨ i.val = r + 1 ∧ j.val = r ∨ i.val = r + 1 ∧ j.val = r + 1 := by omega
                    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
                    · exact Or.inl ⟨Fin.ext a, Fin.ext b⟩
                    · exact Or.inr (Or.inl ⟨Fin.ext a, Fin.ext b⟩)
                    · exact Or.inr (Or.inr ⟨Fin.ext a, Fin.ext b⟩)
                  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · have hne : iR ≠ iR1 := fun h => by have := congrArg Fin.val h; dsimp [iR, iR1] at this; omega
                    simp [hle, hne, hne.symm]
                  · have hne : iR ≠ iR1 := fun h => by have := congrArg Fin.val h; dsimp [iR, iR1] at this; omega
                    simp [hle, hne, hne.symm]
                  · have hne : iR ≠ iR1 := fun h => by have := congrArg Fin.val h; dsimp [iR, iR1] at this; omega
                    simp [hle, hne.symm]
          simp_rw [hpt, Finset.sum_add_distrib]
          have hpair : ∀ (a b : Fin (2 * r + 1)) (v : ℝ),
              (∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), if i = a ∧ j = b then v else 0) = v := fun a b v => by
            have : ∀ i, (∑ j : Fin (2 * r + 1), if i = a ∧ j = b then v else 0) = if i = a then v else 0 := fun i => by
              by_cases hi : i = a <;> simp [hi]
            simp_rw [this, Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
          rw [hpair, hpair, hpair]
          have hpR : p iR = (-1) / (2 * D) := by dsimp [p, iR]; simp
          have hpR1 : p iR1 = (α - 1) / (2 * D) := by
            dsimp [p, iR1]; split_ifs <;> first | rfl | omega
          rw [hpR, hpR1]; ring
        have htot : (∑ i, ∑ j, if i.val + j.val ≤ 2 * r then p i * p j else 0) +
            (∑ i, ∑ j, if ¬ (i.val + j.val ≤ 2 * r) then p i * p j else 0) =
            ∑ i, ∑ j, p i * p j := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        linarith
      unfold Q_tri V_even_sym_ext
      rw [hsum_p, hsq, hcr]
      have hDn : D ≠ 0 := hD1.ne
      change _ = _ / (2 * D)
      field_simp [hDn]; dsimp [D, m]; push_cast; ring
    obtain ⟨hprob, hE⟩ :=
      twoSidedAtomic_realization (2 * r) s t α hs ht1 h2t hNs hNs_lt p p hp_nn hp_nn (by linarith)
    exact ⟨twoSidedAtomic (2 * r) s p p, hprob, twoSidedAtomic_reflectionSymmetric (2 * r) s p, by rw [hE, hQ_val]⟩
  · -- (3) Explicit asymmetric `(m+1, m)` atomic realization of `V_even_asym_ext m α`!
    set D := 2 * (m : ℝ) * ((m : ℝ) - 1) * α ^ 3 + (2 * (m : ℝ) - 1) * α ^ 2
        - 2 * ((m : ℝ) ^ 2 + (m : ℝ) - 1) * α - (2 * (m : ℝ) + 1)
    have hD_neg : D < 0 := hD2
    let p0 : ℝ := (1 + α) * (((m : ℝ) - 1) * (α ^ 2 - α) - 1) / D
    let p1 : ℝ := (α - 1) * ((m : ℝ) * α + 1) / D
    let q0 : ℝ := (1 + α) * ((m : ℝ) * (α ^ 2 - α) - 1) / D
    let q1 : ℝ := (((m : ℝ) - 1) * α ^ 2 - (m : ℝ) * α - 1) / D
    have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hα2a_neg : α ^ 2 - α < 0 := by nlinarith
    have hp0_nn : 0 ≤ p0 := div_nonneg_of_nonpos (by nlinarith) hD_neg.le
    have hp1_nn : 0 ≤ p1 := div_nonneg_of_nonpos (by nlinarith [show (0 : ℝ) < (m : ℝ) * α + 1 by positivity]) hD_neg.le
    have hq0_nn : 0 ≤ q0 := div_nonneg_of_nonpos (by nlinarith [show (0 : ℝ) < (m : ℝ) by positivity]) hD_neg.le
    have hq1_nn : 0 ≤ q1 := div_nonneg_of_nonpos (by
      have : ((m : ℝ) - 1) * α ^ 2 - (m : ℝ) * α - 1 = ((m : ℝ) - 1) * (α ^ 2 - α) - α - 1 := by ring
      nlinarith) hD_neg.le
    let p : Fin (2 * r + 1) → ℝ := fun i =>
      if i.val < m then p0 else if i.val = m then p1 else 0
    let q : Fin (2 * r + 1) → ℝ := fun j =>
      if j.val < r then q0 else if j.val = r then q1 else 0
    have hp_nn : ∀ i, 0 ≤ p i := fun i => by dsimp [p]; split_ifs <;> first | assumption | exact le_refl 0
    have hq_nn : ∀ j, 0 ≤ q j := fun j => by dsimp [q]; split_ifs <;> first | assumption | exact le_refl 0
    have hsum_p : ∑ i : Fin (2 * r + 1), p i = (m : ℝ) * p0 + p1 := by
      have hdecomp : ∀ i : Fin (2 * r + 1), p i =
          (if i.val < m then p0 else 0) + (if i = ⟨m, by omega⟩ then p1 else 0) := fun i => by
        dsimp [p]
        by_cases h1 : i.val < m
        · have h2 : i ≠ ⟨m, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [h1, h2]
        · by_cases h2 : i.val = m
          · have heq : i = ⟨m, by omega⟩ := Fin.ext h2; simp [heq]
          · have h2' : i ≠ ⟨m, by omega⟩ := fun h => h2 (congrArg Fin.val h); simp [h1, h2, h2']
      simp_rw [hdecomp, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hcard : (Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < m)).card = m := by
        have := Finset.card_bij (s := Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < m))
          (t := Finset.range m) (fun i _ => i.val)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun a _ b _ h => Fin.ext h)
          (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
        rwa [Finset.card_range] at this
      rw [hcard]
    have hsum_q : ∑ j : Fin (2 * r + 1), q j = (r : ℝ) * q0 + q1 := by
      have hdecomp : ∀ j : Fin (2 * r + 1), q j =
          (if j.val < r then q0 else 0) + (if j = ⟨r, by omega⟩ then q1 else 0) := fun j => by
        dsimp [q]
        by_cases h1 : j.val < r
        · have h2 : j ≠ ⟨r, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [h1, h2]
        · by_cases h2 : j.val = r
          · have heq : j = ⟨r, by omega⟩ := Fin.ext h2; simp [heq]
          · have h2' : j ≠ ⟨r, by omega⟩ := fun h => h2 (congrArg Fin.val h); simp [h1, h2, h2']
      simp_rw [hdecomp, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hcard : (Finset.univ.filter (fun j : Fin (2 * r + 1) => j.val < r)).card = r := by
        have := Finset.card_bij (s := Finset.univ.filter (fun j : Fin (2 * r + 1) => j.val < r))
          (t := Finset.range r) (fun j _ => j.val)
          (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun a _ b _ h => Fin.ext h)
          (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
        rwa [Finset.card_range] at this
      rw [hcard]
    have hsum_pq : ∑ i, p i + ∑ j, q j = 1 := by
      have hDn : D ≠ 0 := hD_neg.ne
      rw [hsum_p, hsum_q]; dsimp [p0, p1, q0, q1]; field_simp [hDn]; dsimp [D, m]; push_cast; ring
    have hsq_p : ∑ i : Fin (2 * r + 1), (p i) ^ 2 = (m : ℝ) * p0 ^ 2 + p1 ^ 2 := by
      have hdecomp : ∀ i : Fin (2 * r + 1), (p i) ^ 2 =
          (if i.val < m then p0 ^ 2 else 0) + (if i = ⟨m, by omega⟩ then p1 ^ 2 else 0) := fun i => by
        dsimp [p]
        by_cases h1 : i.val < m
        · have h2 : i ≠ ⟨m, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [h1, h2]
        · by_cases h2 : i.val = m
          · have heq : i = ⟨m, by omega⟩ := Fin.ext h2; simp [heq]
          · have h2' : i ≠ ⟨m, by omega⟩ := fun h => h2 (congrArg Fin.val h); simp [h1, h2, h2']
      simp_rw [hdecomp, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hcard : (Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < m)).card = m := by
        have := Finset.card_bij (s := Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < m))
          (t := Finset.range m) (fun i _ => i.val)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun a _ b _ h => Fin.ext h)
          (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
        rwa [Finset.card_range] at this
      rw [hcard]
    have hsq_q : ∑ j : Fin (2 * r + 1), (q j) ^ 2 = (r : ℝ) * q0 ^ 2 + q1 ^ 2 := by
      have hdecomp : ∀ j : Fin (2 * r + 1), (q j) ^ 2 =
          (if j.val < r then q0 ^ 2 else 0) + (if j = ⟨r, by omega⟩ then q1 ^ 2 else 0) := fun j => by
        dsimp [q]
        by_cases h1 : j.val < r
        · have h2 : j ≠ ⟨r, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [h1, h2]
        · by_cases h2 : j.val = r
          · have heq : j = ⟨r, by omega⟩ := Fin.ext h2; simp [heq]
          · have h2' : j ≠ ⟨r, by omega⟩ := fun h => h2 (congrArg Fin.val h); simp [h1, h2, h2']
      simp_rw [hdecomp, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hcard : (Finset.univ.filter (fun j : Fin (2 * r + 1) => j.val < r)).card = r := by
        have := Finset.card_bij (s := Finset.univ.filter (fun j : Fin (2 * r + 1) => j.val < r))
          (t := Finset.range r) (fun j _ => j.val)
          (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun a _ b _ h => Fin.ext h)
          (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
        rwa [Finset.card_range] at this
      rw [hcard]
    -- The ONLY missing active pair is `(i = m, j = r)` since `m + r = 2r + 1 > 2r`!
    have hcr : ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
        (if i.val + j.val ≤ 2 * r then p i * q j else 0) =
        ((m : ℝ) * p0 + p1) * ((r : ℝ) * q0 + q1) - p1 * q1 := by
      have hfull : ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), p i * q j =
          ((m : ℝ) * p0 + p1) * ((r : ℝ) * q0 + q1) := by
        rw [← Finset.sum_mul_sum, hsum_p, hsum_q]
      have hmiss : ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
          (if ¬ (i.val + j.val ≤ 2 * r) then p i * q j else 0) = p1 * q1 := by
        let iM : Fin (2 * r + 1) := ⟨m, by omega⟩
        let jR : Fin (2 * r + 1) := ⟨r, by omega⟩
        have hpt : ∀ i j : Fin (2 * r + 1),
            (if ¬ (i.val + j.val ≤ 2 * r) then p i * q j else 0) =
            if i = iM ∧ j = jR then p1 * q1 else 0 := fun i j => by
          by_cases hi : m < i.val
          · have hp0' : p i = 0 := by dsimp [p]; split_ifs <;> first | rfl | omega
            have hne : i ≠ iM := fun h => by have := congrArg Fin.val h; dsimp [iM] at this; omega
            rw [hp0', zero_mul]; simp [hne]
          · by_cases hj : r < j.val
            · have hq0' : q j = 0 := by dsimp [q]; split_ifs <;> first | rfl | omega
              have hne : j ≠ jR := fun h => by have := congrArg Fin.val h; dsimp [jR] at this; omega
              rw [hq0', mul_zero]; simp [hne]
            · by_cases hle : i.val + j.val ≤ 2 * r
              · have hne : ¬ (i = iM ∧ j = jR) := fun ⟨a, b⟩ => by
                  have := congrArg Fin.val a; have := congrArg Fin.val b; dsimp [iM, jR, m] at *; omega
                simp [hle, hne]
              · have heqI : i = iM := Fin.ext (by dsimp [iM, m]; omega)
                have heqJ : j = jR := Fin.ext (by dsimp [jR, m]; omega)
                subst heqI; subst heqJ
                have hpM : p iM = p1 := by dsimp [p, iM]; simp
                have hqR : q jR = q1 := by dsimp [q, jR]; simp
                simp [hle, hpM, hqR]
        simp_rw [hpt]
        have : ∀ i, (∑ j : Fin (2 * r + 1), if i = iM ∧ j = jR then p1 * q1 else 0) =
            if i = iM then p1 * q1 else 0 := fun i => by by_cases hi : i = iM <;> simp [hi]
        simp_rw [this, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      have htot : (∑ i, ∑ j, if i.val + j.val ≤ 2 * r then p i * q j else 0) +
          (∑ i, ∑ j, if ¬ (i.val + j.val ≤ 2 * r) then p i * q j else 0) =
          ∑ i, ∑ j, p i * q j := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      linarith
    have hQ_val : Q_tri (2 * r) α p q = V_even_asym_ext m α := by
      have hDn : D ≠ 0 := hD_neg.ne
      unfold Q_tri V_even_asym_ext
      rw [hsum_pq, hsq_p, hsq_q, hcr]
      dsimp [p0, p1, q0, q1]
      change _ = _ / D
      field_simp [hDn]; dsimp [D, m]; push_cast; ring
    obtain ⟨hprob, hE⟩ :=
      twoSidedAtomic_realization (2 * r) s t α hs ht1 h2t hNs hNs_lt p q hp_nn hq_nn hsum_pq
    exact ⟨twoSidedAtomic (2 * r) s p q, hprob, by rw [hE, hQ_val]⟩

/-- **Theorem T01-K4 (Unrestricted Continuous Global Supremum on `[0, 1]` for Odd `N = 2k - 1 ≥ 1`, `α ∈ [φ_inv, 1)`)**:
    For EVERY odd `N = 2k - 1 ≥ 1` (`k ≥ 1`), EVERY valid bipartite `(s, t)`, and EVERY
    `α ∈ [φ_inv, 1)`:
    (1) EVERY Borel probability measure `μ ∈ P([0, 1])` satisfies `twoThresholdEnergy s t α μ ≤ V_sym k α`;
    (2) `V_sym k α` is attained by an explicit reflection-symmetric `(2k + 2)`-atom Borel probability measure! -/
theorem continuous_odd_global_max_on_beta2_to_one (k : ℕ) (hk : 1 ≤ k) (s t α : ℝ)
    (hs : 0 < s) (ht1 : t ≤ 1) (h2t : s ≤ 2 * t - 1)
    (hNs : ((2 * k - 1 : ℕ) : ℝ) * s ≤ 1 - t) (hNs_lt : 1 - t < ((2 * k - 1 + 1 : ℕ) : ℝ) * s)
    (hlo : φ_inv ≤ α) (hhi : α < 1) :
    (∀ μ : Measure ℝ, IsUnitIntervalProb μ → twoThresholdEnergy s t α μ ≤ V_sym k α) ∧
    (∃ μ_sym : Measure ℝ, IsUnitIntervalProb μ_sym ∧ IsReflectionSymmetric μ_sym ∧
      twoThresholdEnergy s t α μ_sym = V_sym k α) := by
  have hα_pos : 0 < α := lt_of_lt_of_le φ_inv_pos hlo
  have hDs : (0 : ℝ) < (k : ℝ) * α + (k : ℝ) + 1 := by positivity
  have hV_ge1 : 1 ≤ V_sym k α := by
    unfold V_sym; rw [le_div_iff₀ (by linarith)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hq : 0 ≤ α ^ 2 + α - 1 := by nlinarith [φ_inv_sq, φ_inv_pos]
    nlinarith
  refine ⟨?_, ?_⟩
  · intro μ hμ
    have hcoll := continuous_collapse_to_Q_tri (2 * k - 1) s t α hs ht1 h2t hα_pos.le hNs_lt μ hμ
    dsimp only at hcoll
    set p : Fin (2 * k - 1 + 1) → ℝ := fun i => (μ (leftBin s t i.val)).toReal
    set q : Fin (2 * k - 1 + 1) → ℝ := fun j => (μ (rightBin s t j.val)).toReal
    have ⟨hp, hq, hS0, hS1, hfold, _⟩ := hcoll
    set S := ∑ i, p i + ∑ j, q j
    by_cases hSz : S = 0
    · have hp0 : ∀ i, p i = 0 := fun i => le_antisymm
        (by linarith [Finset.single_le_sum (fun i' _ => hp i') (Finset.mem_univ i),
          Finset.sum_nonneg (s := Finset.univ) fun j _ => hq j]) (hp i)
      have hq0 : ∀ j, q j = 0 := fun j => le_antisymm
        (by linarith [Finset.single_le_sum (fun j' _ => hq j') (Finset.mem_univ j),
          Finset.sum_nonneg (s := Finset.univ) fun i _ => hp i]) (hq j)
      have hQ0 : Q_tri (2 * k - 1) α p q = 0 := by unfold Q_tri; simp [hp0, hq0]
      rw [hQ0, hSz] at hfold; linarith
    · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hSz)
      let pn : Fin (2 * k - 1 + 1) → ℝ := fun i => p i / S
      let qn : Fin (2 * k - 1 + 1) → ℝ := fun j => q j / S
      have hpn : ∀ i, 0 ≤ pn i := fun i => div_nonneg (hp i) hSpos.le
      have hqn : ∀ j, 0 ≤ qn j := fun j => div_nonneg (hq j) hSpos.le
      have hsn : ∑ i, pn i + ∑ j, qn j = 1 := by
        dsimp [pn, qn]; rw [← Finset.sum_div, ← Finset.sum_div, ← add_div, div_self hSpos.ne']
      have hhom : Q_tri (2 * k - 1) α p q = S ^ 2 * Q_tri (2 * k - 1) α pn qn := by
        unfold Q_tri; dsimp [pn, qn]
        have h1 : ∑ i, p i / S + ∑ j, q j / S = (∑ i, p i + ∑ j, q j) / S := by
          rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
        have h2 : ∑ i, (p i / S) ^ 2 = (∑ i, (p i) ^ 2) / S ^ 2 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by rw [div_pow]
        have h3 : ∑ j, (q j / S) ^ 2 = (∑ j, (q j) ^ 2) / S ^ 2 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by rw [div_pow]
        have h4 : ∑ i, ∑ j, (if i.val + j.val ≤ 2 * k - 1 then (p i / S) * (q j / S) else 0) =
            (∑ i, ∑ j, if i.val + j.val ≤ 2 * k - 1 then p i * q j else 0) / S ^ 2 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by
            split_ifs
            · ring
            · simp
        rw [h1, h2, h3, h4]; field_simp [hSpos.ne']
      have hbd := Q_tri_odd_global_le_on_beta2_to_one k hk α hlo hhi pn qn hpn hqn hsn
      have hS2_le1 : S ^ 2 ≤ 1 := by nlinarith
      nlinarith
  · -- Explicit symmetric `(k + 1, k + 1)` atomic realization of `V_sym k α`!
    set D := 2 * ((k : ℝ) * α + (k : ℝ) + 1)
    have hD_pos : 0 < D := by dsimp [D]; linarith
    let p : Fin (2 * k - 1 + 1) → ℝ := fun i =>
      if i.val < k then (α + 1) / D else if i.val = k then 1 / D else 0
    have hp_nn : ∀ i, 0 ≤ p i := fun i => by dsimp [p]; split_ifs <;> positivity
    have hsum_p : ∑ i : Fin (2 * k - 1 + 1), p i = 1 / 2 := by
      have hdecomp : ∀ i : Fin (2 * k - 1 + 1), p i =
          (if i.val < k then (α + 1) / D else 0) + (if i = ⟨k, by omega⟩ then 1 / D else 0) := fun i => by
        dsimp [p]
        by_cases h1 : i.val < k
        · have h2 : i ≠ ⟨k, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [h1, h2]
        · by_cases h2 : i.val = k
          · have heq : i = ⟨k, by omega⟩ := Fin.ext h2; simp [heq]
          · have h2' : i ≠ ⟨k, by omega⟩ := fun h => h2 (congrArg Fin.val h); simp [h1, h2, h2']
      simp_rw [hdecomp, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hcard : (Finset.univ.filter (fun i : Fin (2 * k - 1 + 1) => i.val < k)).card = k := by
        have := Finset.card_bij (s := Finset.univ.filter (fun i : Fin (2 * k - 1 + 1) => i.val < k))
          (t := Finset.range k) (fun i _ => i.val)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun a _ b _ h => Fin.ext h)
          (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
        rwa [Finset.card_range] at this
      rw [hcard]; have hDn : D ≠ 0 := hD_pos.ne'; field_simp [hDn]; dsimp [D]; ring
    have hsq_p : ∑ i : Fin (2 * k - 1 + 1), (p i) ^ 2 = (k : ℝ) * ((α + 1) / D) ^ 2 + (1 / D) ^ 2 := by
      have hdecomp : ∀ i : Fin (2 * k - 1 + 1), (p i) ^ 2 =
          (if i.val < k then ((α + 1) / D) ^ 2 else 0) + (if i = ⟨k, by omega⟩ then (1 / D) ^ 2 else 0) := fun i => by
        dsimp [p]
        by_cases h1 : i.val < k
        · have h2 : i ≠ ⟨k, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [h1, h2]
        · by_cases h2 : i.val = k
          · have heq : i = ⟨k, by omega⟩ := Fin.ext h2; simp [heq]
          · have h2' : i ≠ ⟨k, by omega⟩ := fun h => h2 (congrArg Fin.val h); simp [h1, h2, h2']
      simp_rw [hdecomp, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hcard : (Finset.univ.filter (fun i : Fin (2 * k - 1 + 1) => i.val < k)).card = k := by
        have := Finset.card_bij (s := Finset.univ.filter (fun i : Fin (2 * k - 1 + 1) => i.val < k))
          (t := Finset.range k) (fun i _ => i.val)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun a _ b _ h => Fin.ext h)
          (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
        rwa [Finset.card_range] at this
      rw [hcard]
    -- The ONLY missing active pair in `{0..k}^2` is `(k, k)` since `2k > 2k - 1`!
    have hcr : ∑ i : Fin (2 * k - 1 + 1), ∑ j : Fin (2 * k - 1 + 1),
        (if i.val + j.val ≤ 2 * k - 1 then p i * p j else 0) = (1 / 2) ^ 2 - (1 / D) ^ 2 := by
      have hfull : ∑ i : Fin (2 * k - 1 + 1), ∑ j : Fin (2 * k - 1 + 1), p i * p j = (1 / 2) ^ 2 := by
        rw [← Finset.sum_mul_sum, hsum_p, sq]
      have hmiss : ∑ i : Fin (2 * k - 1 + 1), ∑ j : Fin (2 * k - 1 + 1),
          (if ¬ (i.val + j.val ≤ 2 * k - 1) then p i * p j else 0) = (1 / D) ^ 2 := by
        let iK : Fin (2 * k - 1 + 1) := ⟨k, by omega⟩
        have hpt : ∀ i j : Fin (2 * k - 1 + 1),
            (if ¬ (i.val + j.val ≤ 2 * k - 1) then p i * p j else 0) =
            if i = iK ∧ j = iK then (1 / D) ^ 2 else 0 := fun i j => by
          by_cases hi : k < i.val
          · have hp0' : p i = 0 := by dsimp [p]; split_ifs <;> first | rfl | omega
            have hne : i ≠ iK := fun h => by have := congrArg Fin.val h; dsimp [iK] at this; omega
            rw [hp0', zero_mul]; simp [hne]
          · by_cases hj : k < j.val
            · have hp0' : p j = 0 := by dsimp [p]; split_ifs <;> first | rfl | omega
              have hne : j ≠ iK := fun h => by have := congrArg Fin.val h; dsimp [iK] at this; omega
              rw [hp0', mul_zero]; simp [hne]
            · by_cases hle : i.val + j.val ≤ 2 * k - 1
              · have hne : ¬ (i = iK ∧ j = iK) := fun ⟨a, b⟩ => by
                  have := congrArg Fin.val a; have := congrArg Fin.val b; dsimp [iK] at *; omega
                simp [hle, hne]
              · have heqI : i = iK := Fin.ext (by dsimp [iK]; omega)
                have heqJ : j = iK := Fin.ext (by dsimp [iK]; omega)
                subst heqI; subst heqJ
                have hpK : p iK = 1 / D := by dsimp [p, iK]; simp
                simp [hle, hpK, sq]
        simp_rw [hpt]
        have : ∀ i, (∑ j : Fin (2 * k - 1 + 1), if i = iK ∧ j = iK then (1 / D) ^ 2 else 0) =
            if i = iK then (1 / D) ^ 2 else 0 := fun i => by by_cases hi : i = iK <;> simp [hi]
        simp_rw [this, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      have htot : (∑ i, ∑ j, if i.val + j.val ≤ 2 * k - 1 then p i * p j else 0) +
          (∑ i, ∑ j, if ¬ (i.val + j.val ≤ 2 * k - 1) then p i * p j else 0) =
          ∑ i, ∑ j, p i * p j := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      linarith
    have hQ_val : Q_tri (2 * k - 1) α p p = V_sym k α := by
      have hDn : D ≠ 0 := hD_pos.ne'
      unfold Q_tri V_sym; rw [hsum_p, hsq_p, hcr]
      change _ = _ / (2 * ((k : ℝ) * α + (k : ℝ) + 1))
      field_simp [hDn, hDs.ne']; dsimp [D]; ring
    obtain ⟨hprob, hE⟩ :=
      twoSidedAtomic_realization (2 * k - 1) s t α hs ht1 h2t hNs hNs_lt p p hp_nn hp_nn (by linarith)
    exact ⟨twoSidedAtomic (2 * k - 1) s p p, hprob, twoSidedAtomic_reflectionSymmetric (2 * k - 1) s p, by rw [hE, hQ_val]⟩

/-! =========================================================================
    PART 4: EXPLICIT RATIONAL SKEWED KKT COUNTEREXAMPLE (`r = 29, α = 4/5`)
    ========================================================================= -/

/-- **Proposition T01-K5 (Strictly Suboptimal Skewed Full-Graph KKT Point at `r = 29, α = 4/5`)**:
    On `G_58(4/5)` (`r = 29`, `m = 30`, inside the re-entrant bubble since `reentrantCubic 30 (4/5) = 1051/125 > 0`),
    the skewed profile `(p, q)` with `p_0 = ... = p_30 = 1233/77201`, `p_31 = 445/77201` (`p_{31} > 0`),
    `q_0 = ... = q_27 = 1341/77201`, `q_28 = 985/77201` (`q_{30} = 0`) satisfies EVERY full-graph
    simplex KKT condition (all active equalities and all inactive inequalities!), yet achieves
      `Q_tri 58 (4/5) p q = 533972 / 386005 < 106996 / 77345 = V_even_asym_ext 30 (4/5)`. -/
theorem skewed_kkt_counterexample_r29 :
    let α : ℝ := 4 / 5
    let p : Fin 59 → ℝ := fun i =>
      if i.val < 31 then 1233 / 77201 else if i.val = 31 then 445 / 77201 else 0
    let q : Fin 59 → ℝ := fun j =>
      if j.val < 28 then 1341 / 77201 else if j.val = 28 then 985 / 77201 else 0
    let c : ℝ := 1 - 533972 / 386005
    (0 < reentrantCubic 30 α) ∧
    (∀ i, 0 ≤ p i) ∧ (∀ j, 0 ≤ q j) ∧
    (∑ i : Fin 59, p i + ∑ j : Fin 59, q j = 1) ∧
    (0 < p ⟨31, by omega⟩ ∧ q ⟨30, by omega⟩ = 0) ∧
    (∀ i : Fin 59, 0 < p i → p i = c + α * (∑ j : Fin 59, if i.val + j.val ≤ 58 then q j else 0)) ∧
    (∀ i : Fin 59, p i = 0 → c + α * (∑ j : Fin 59, if i.val + j.val ≤ 58 then q j else 0) ≤ 0) ∧
    (∀ j : Fin 59, 0 < q j → q j = c + α * (∑ i : Fin 59, if i.val + j.val ≤ 58 then p i else 0)) ∧
    (∀ j : Fin 59, q j = 0 → c + α * (∑ i : Fin 59, if i.val + j.val ≤ 58 then p i else 0) ≤ 0) ∧
    Q_tri 58 α p q = 533972 / 386005 ∧
    V_even_asym_ext 30 α = 106996 / 77345 ∧
    Q_tri 58 α p q < V_even_asym_ext 30 α := by
  intro α p q c
  have hre : 0 < reentrantCubic 30 α := by unfold reentrantCubic; dsimp [α]; norm_num
  have hp_nn : ∀ i : Fin 59, 0 ≤ p i := fun i => by dsimp [p]; split_ifs <;> norm_num
  have hq_nn : ∀ j : Fin 59, 0 ≤ q j := fun j => by dsimp [q]; split_ifs <;> norm_num
  -- Exact closed-form prefix sums `∑_{j ≤ K} q j` and `∑_{i ≤ K} p i` (avoiding 59-way case splits!)
  have hcard_lt : ∀ K : ℕ, K ≤ 59 → (Finset.univ.filter (fun i : Fin 59 => i.val < K)).card = K := fun K hK => by
    have := Finset.card_bij (s := Finset.univ.filter (fun i : Fin 59 => i.val < K))
      (t := Finset.range K) (fun i _ => i.val)
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun a _ b _ h => Fin.ext h)
      (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
    rwa [Finset.card_range] at this
  have hsum_q_le : ∀ K : ℕ,
      (∑ j : Fin 59, if j.val ≤ K then q j else 0) =
      if 28 ≤ K then 28 * (1341 / 77201 : ℝ) + 985 / 77201
      else ((K + 1 : ℕ) : ℝ) * (1341 / 77201 : ℝ) := fun K => by
    by_cases h28 : 28 ≤ K
    · simp only [h28, ↓reduceIte]
      have hdecomp : ∀ j : Fin 59, (if j.val ≤ K then q j else 0) =
          (if j.val < 28 then (1341 / 77201 : ℝ) else 0) +
          (if j = (28 : Fin 59) then (985 / 77201 : ℝ) else 0) := fun j => by
        dsimp [q]
        by_cases h1 : j.val < 28
        · have hle : j.val ≤ K := by omega
          have hne : j ≠ (28 : Fin 59) := fun h => by have := congrArg Fin.val h; omega
          simp only [hle, h1, hne, ↓reduceIte, add_zero]
        · by_cases h2 : j.val = 28
          · have heq : j = (28 : Fin 59) := Fin.ext h2
            subst heq
            have hval28 : ((28 : Fin 59).val : ℕ) = 28 := rfl
            simp only [hval28, h28, ↓reduceIte]; norm_num
          · have hne : j ≠ (28 : Fin 59) := fun h => h2 (congrArg Fin.val h)
            simp only [h1, h2, hne, ↓reduceIte, ite_self, add_zero]
      simp_rw [hdecomp, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_lt 28 (by omega)]
      simp only [Finset.mem_univ, ↓reduceIte]; norm_num
    · simp only [h28, ↓reduceIte]
      have hdecomp : ∀ j : Fin 59, (if j.val ≤ K then q j else 0) =
          if j.val < K + 1 then (1341 / 77201 : ℝ) else 0 := fun j => by
        dsimp [q]
        by_cases h1 : j.val < K + 1
        · have hle : j.val ≤ K := by omega
          have h28' : j.val < 28 := by omega
          simp only [hle, h28', h1, ↓reduceIte]
        · have hle : ¬ (j.val ≤ K) := by omega
          simp only [hle, h1, ↓reduceIte]
      simp_rw [hdecomp, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_lt (K + 1) (by omega)]
  have hsum_p_le : ∀ K : ℕ,
      (∑ i : Fin 59, if i.val ≤ K then p i else 0) =
      if 31 ≤ K then 31 * (1233 / 77201 : ℝ) + 445 / 77201
      else ((K + 1 : ℕ) : ℝ) * (1233 / 77201 : ℝ) := fun K => by
    by_cases h31 : 31 ≤ K
    · simp only [h31, ↓reduceIte]
      have hdecomp : ∀ i : Fin 59, (if i.val ≤ K then p i else 0) =
          (if i.val < 31 then (1233 / 77201 : ℝ) else 0) +
          (if i = (31 : Fin 59) then (445 / 77201 : ℝ) else 0) := fun i => by
        dsimp [p]
        by_cases h1 : i.val < 31
        · have hle : i.val ≤ K := by omega
          have hne : i ≠ (31 : Fin 59) := fun h => by have := congrArg Fin.val h; omega
          simp only [hle, h1, hne, ↓reduceIte, add_zero]
        · by_cases h2 : i.val = 31
          · have heq : i = (31 : Fin 59) := Fin.ext h2
            subst heq
            have hval31 : ((31 : Fin 59).val : ℕ) = 31 := rfl
            simp only [hval31, h31, ↓reduceIte]; norm_num
          · have hne : i ≠ (31 : Fin 59) := fun h => h2 (congrArg Fin.val h)
            simp only [h1, h2, hne, ↓reduceIte, ite_self, add_zero]
      simp_rw [hdecomp, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_lt 31 (by omega)]
      simp only [Finset.mem_univ, ↓reduceIte]; norm_num
    · simp only [h31, ↓reduceIte]
      have hdecomp : ∀ i : Fin 59, (if i.val ≤ K then p i else 0) =
          if i.val < K + 1 then (1233 / 77201 : ℝ) else 0 := fun i => by
        dsimp [p]
        by_cases h1 : i.val < K + 1
        · have hle : i.val ≤ K := by omega
          have h31' : i.val < 31 := by omega
          simp only [hle, h31', h1, ↓reduceIte]
        · have hle : ¬ (i.val ≤ K) := by omega
          simp only [hle, h1, ↓reduceIte]
      simp_rw [hdecomp, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_lt (K + 1) (by omega)]
  have hsum_p : ∑ i : Fin 59, p i = 31 * (1233 / 77201 : ℝ) + 445 / 77201 := by
    have h := hsum_p_le 58; simp only [show (31 : ℕ) ≤ 58 by omega, ↓reduceIte] at h
    rw [← h]; refine Finset.sum_congr rfl fun i _ => by simp [Nat.le_of_lt_succ i.isLt]
  have hsum_q : ∑ j : Fin 59, q j = 28 * (1341 / 77201 : ℝ) + 985 / 77201 := by
    have h := hsum_q_le 58; simp only [show (28 : ℕ) ≤ 58 by omega, ↓reduceIte] at h
    rw [← h]; refine Finset.sum_congr rfl fun j _ => by simp [Nat.le_of_lt_succ j.isLt]
  have hsum1 : ∑ i : Fin 59, p i + ∑ j : Fin 59, q j = 1 := by rw [hsum_p, hsum_q]; norm_num
  have hskew : 0 < p ⟨31, by omega⟩ ∧ q ⟨30, by omega⟩ = 0 := by dsimp [p, q]; norm_num
  have hkkt_p1 : ∀ i : Fin 59, 0 < p i → p i = c + α * (∑ j : Fin 59, if i.val + j.val ≤ 58 then q j else 0) := fun i hi => by
    have heq_sum : (∑ j : Fin 59, if i.val + j.val ≤ 58 then q j else 0) =
        ∑ j : Fin 59, if j.val ≤ 58 - i.val then q j else 0 :=
      Finset.sum_congr rfl fun j _ => by congr 1; exact propext (by omega)
    rw [heq_sum, hsum_q_le (58 - i.val)]
    by_cases h1 : i.val < 31
    · have h28 : 28 ≤ 58 - i.val := by omega
      dsimp [p, c, α]; simp only [h1, h28, ↓reduceIte]; norm_num
    · have h31 : i.val = 31 := by dsimp [p] at hi; split_ifs at hi <;> first | omega | linarith
      dsimp [p, c, α]; rw [h31]; norm_num
  have hkkt_p0 : ∀ i : Fin 59, p i = 0 → c + α * (∑ j : Fin 59, if i.val + j.val ≤ 58 then q j else 0) ≤ 0 := fun i hi => by
    have hi32 : 32 ≤ i.val := by dsimp [p] at hi; split_ifs at hi <;> first | omega | linarith
    have heq_sum : (∑ j : Fin 59, if i.val + j.val ≤ 58 then q j else 0) =
        ∑ j : Fin 59, if j.val ≤ 58 - i.val then q j else 0 :=
      Finset.sum_congr rfl fun j _ => by congr 1; exact propext (by omega)
    rw [heq_sum, hsum_q_le (58 - i.val)]
    have h28 : ¬ (28 ≤ 58 - i.val) := by omega
    simp only [h28, ↓reduceIte]
    have hK_le : ((58 - i.val + 1 : ℕ) : ℝ) ≤ 27 := by exact_mod_cast (show 58 - i.val + 1 ≤ 27 by omega)
    dsimp [c, α]; nlinarith
  have hkkt_q1 : ∀ j : Fin 59, 0 < q j → q j = c + α * (∑ i : Fin 59, if i.val + j.val ≤ 58 then p i else 0) := fun j hj => by
    have heq_sum : (∑ i : Fin 59, if i.val + j.val ≤ 58 then p i else 0) =
        ∑ i : Fin 59, if i.val ≤ 58 - j.val then p i else 0 :=
      Finset.sum_congr rfl fun i _ => by congr 1; exact propext (by omega)
    rw [heq_sum, hsum_p_le (58 - j.val)]
    by_cases h1 : j.val < 28
    · have h31 : 31 ≤ 58 - j.val := by omega
      dsimp [q, c, α]; simp only [h1, h31, ↓reduceIte]; norm_num
    · have h28 : j.val = 28 := by dsimp [q] at hj; split_ifs at hj <;> first | omega | linarith
      dsimp [q, c, α]; rw [h28]; norm_num
  have hkkt_q0 : ∀ j : Fin 59, q j = 0 → c + α * (∑ i : Fin 59, if i.val + j.val ≤ 58 then p i else 0) ≤ 0 := fun j hj => by
    have hj29 : 29 ≤ j.val := by dsimp [q] at hj; split_ifs at hj <;> first | omega | linarith
    have heq_sum : (∑ i : Fin 59, if i.val + j.val ≤ 58 then p i else 0) =
        ∑ i : Fin 59, if i.val ≤ 58 - j.val then p i else 0 :=
      Finset.sum_congr rfl fun i _ => by congr 1; exact propext (by omega)
    rw [heq_sum, hsum_p_le (58 - j.val)]
    have h31 : ¬ (31 ≤ 58 - j.val) := by omega
    simp only [h31, ↓reduceIte]
    have hK_le : ((58 - j.val + 1 : ℕ) : ℝ) ≤ 30 := by exact_mod_cast (show 58 - j.val + 1 ≤ 30 by omega)
    dsimp [c, α]; nlinarith
  -- Compute `Q_tri 58 α p q = 1 - c = 533972 / 386005` via Euler identity!
  have hQ_eq : Q_tri 58 α p q = 533972 / 386005 := by
    have heuler : ∑ i : Fin 59, p i * (p i - α * ∑ j : Fin 59, if i.val + j.val ≤ 58 then q j else 0) +
        ∑ j : Fin 59, q j * (q j - α * ∑ i : Fin 59, if i.val + j.val ≤ 58 then p i else 0) = c := by
      have hp_t : ∀ i : Fin 59, p i * (p i - α * ∑ j : Fin 59, if i.val + j.val ≤ 58 then q j else 0) = p i * c := fun i => by
        rcases eq_or_lt_of_le (hp_nn i) with h0 | hpos
        · rw [← h0]; ring
        · have := hkkt_p1 i hpos; rw [this]; ring
      have hq_t : ∀ j : Fin 59, q j * (q j - α * ∑ i : Fin 59, if i.val + j.val ≤ 58 then p i else 0) = q j * c := fun j => by
        rcases eq_or_lt_of_le (hq_nn j) with h0 | hpos
        · rw [← h0]; ring
        · have := hkkt_q1 j hpos; rw [this]; ring
      simp_rw [hp_t, hq_t]
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, hsum1, one_mul]
    have hexpand : ∑ i : Fin 59, p i * (p i - α * ∑ j : Fin 59, if i.val + j.val ≤ 58 then q j else 0) +
        ∑ j : Fin 59, q j * (q j - α * ∑ i : Fin 59, if i.val + j.val ≤ 58 then p i else 0) =
        1 - Q_tri 58 α p q := by
      have hP : ∑ i : Fin 59, p i * (p i - α * ∑ j : Fin 59, if i.val + j.val ≤ 58 then q j else 0) =
          ∑ i : Fin 59, (p i) ^ 2 - α * ∑ i : Fin 59, ∑ j : Fin 59, if i.val + j.val ≤ 58 then p i * q j else 0 := by
        have hpt : ∀ i, p i * (p i - α * ∑ j : Fin 59, if i.val + j.val ≤ 58 then q j else 0) =
            (p i) ^ 2 - α * ∑ j : Fin 59, if i.val + j.val ≤ 58 then p i * q j else 0 := fun i => by
          rw [mul_sub, ← sq, show p i * (α * ∑ j : Fin 59, if i.val + j.val ≤ 58 then q j else 0) =
              α * ∑ j : Fin 59, if i.val + j.val ≤ 58 then p i * q j else 0 by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring]
        simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hQ : ∑ j : Fin 59, q j * (q j - α * ∑ i : Fin 59, if i.val + j.val ≤ 58 then p i else 0) =
          ∑ j : Fin 59, (q j) ^ 2 - α * ∑ i : Fin 59, ∑ j : Fin 59, if i.val + j.val ≤ 58 then p i * q j else 0 := by
        have hpt : ∀ j, q j * (q j - α * ∑ i : Fin 59, if i.val + j.val ≤ 58 then p i else 0) =
            (q j) ^ 2 - α * ∑ i : Fin 59, if i.val + j.val ≤ 58 then p i * q j else 0 := fun j => by
          rw [mul_sub, ← sq, show q j * (α * ∑ i : Fin 59, if i.val + j.val ≤ 58 then p i else 0) =
              α * ∑ i : Fin 59, if i.val + j.val ≤ 58 then p i * q j else 0 by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring]
        simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [Finset.sum_comm]
      unfold Q_tri; rw [hsum1]; linarith
    dsimp [c] at heuler; linarith
  have hVasym_eq : V_even_asym_ext 30 α = 106996 / 77345 := by
    unfold V_even_asym_ext; dsimp [α]; norm_num
  refine ⟨hre, hp_nn, hq_nn, hsum1, hskew, hkkt_p1, hkkt_p0, hkkt_q1, hkkt_q0, hQ_eq, hVasym_eq, ?_⟩
  rw [hQ_eq, hVasym_eq]; norm_num

end TheoremataNoctis.T01
