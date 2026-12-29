import TheoremataNoctis.T02_ChebyshevCascade

/-!
# Theoremata Noctis — T02 Module 3: Flat Coexistence Manifolds, Exact Latent Heats, & Even-`m` Structural Contrasts
## Zero-Matrix-Spectrum Proof Covering:
1. Exact 2D regular `m`-gon coexistence polygon at `α = α_ssb m` (`w_j = 1/m + c1 cos(2πj/m) + c2 sin(2πj/m) ≥ 0`),
   including explicit edge-midpoint (`P_{m-1}`) and vertex (`P_{m-2}`) hits;
2. Exact 1D chiral-sliding coexistence segment at `α = α_path r` (`4 ≤ r ≤ m - 2`), exact half-width
   `|t| ≤ tan(π/(r+1)) / (r+1)`, and exact endpoint hits onto `P_{r-1}`;
3. Exact first-order latent-heat algebraic slope jumps `ΔE` (the `α`-slopes of `F_path` / `F_cycle`,
   equal to the one-sided optimal-value derivative jumps `ΔV'` by Danskin's envelope theorem):
   `ΔE(α_r) = cos(2π/(r+1)) tan^2(π/(r+1)) / (r+1) > 0`
   and `ΔE_SSB(m) = cos(2π/m) / (m cos^2(π/m)) = (1 - tan^2(π/m)) / m > 0`;
4. Even-`m` graph-level sharp contrasts:
   - `k K_2` perfect matching (`F_matching`, modeling `m = 2k, s = 1/(2k), t = 1/2`): instant 1-step collapse at `α = 1`, `ΔE(1) = (k-1)/(2k)`;
   - `m = 6` Triangular Prism `K_3 □ K_2`: exact all-`α` SOS identity, `1D` segment at `α = 1`, two `K_3` triangles for `α > 1`, `ΔE(1) = 1/6`;
   - `m = 8` Möbius Ladder `M_8`: exact rational 5-square SOS `w^T M_1 w ≥ 0` + 5-line weighted Mantel `w^T A_{M_8} w ≤ 1/2`,
     `2D` coexistence square `[0, 1/4]^2` at `α = 1`, unique `C_4` up to symmetry (4 copies in `M_8`) for `α > 1`, `ΔE(1) = 1/8`!

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, standard axioms only.
-/

namespace TheoremataNoctis.T02

open scoped BigOperators Classical

/-! =========================================================================
    PART 1: DISCRETE FOURIER HELPERS & 2D REGULAR `m`-GON COEXISTENCE POLYGON
    ========================================================================= -/

/-- Exact discrete sine sum on `Fin m`: `∑_{q=0}^{m-1} sin(2π q d / m) = 0` for EVERY `d : ℤ`. -/
lemma sum_sin_two_pi_div (m : ℕ) (hm : 1 ≤ m) (d : ℤ) :
    ∑ q : Fin m, Real.sin (2 * Real.pi * (q.val : ℝ) * (d : ℝ) / (m : ℝ)) = 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrev : ∑ q : Fin m, Real.sin (2 * Real.pi * (((m - q.val) % m : ℕ) : ℝ) * (d : ℝ) / (m : ℝ)) =
      ∑ q : Fin m, Real.sin (2 * Real.pi * (q.val : ℝ) * (d : ℝ) / (m : ℝ)) := by
    refine Finset.sum_bij (fun q _ => ⟨(m - q.val) % m, Nat.mod_lt _ hm⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ heq => Fin.ext (by
        have hv := congrArg Fin.val heq; dsimp at hv
        have ha := a.isLt; have hb := b.isLt
        by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
        · omega
        · rw [ha0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega : m - b.val < m)] at hv; omega
        · rw [hb0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega : m - a.val < m)] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega : m - a.val < m), Nat.mod_eq_of_lt (by omega : m - b.val < m)] at hv; omega))
      (fun j _ => ⟨⟨(m - j.val) % m, Nat.mod_lt _ hm⟩, Finset.mem_univ _, Fin.ext (by
        dsimp; have hj := j.isLt
        by_cases hj0 : j.val = 0
        · rw [hj0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega : m - j.val < m), show m - (m - j.val) = j.val by omega, Nat.mod_eq_of_lt hj])⟩)
      (fun _ _ => rfl)
  have hneg : ∀ q : Fin m,
      Real.sin (2 * Real.pi * (((m - q.val) % m : ℕ) : ℝ) * (d : ℝ) / (m : ℝ)) =
      -Real.sin (2 * Real.pi * (q.val : ℝ) * (d : ℝ) / (m : ℝ)) := by
    intro q
    by_cases hq0 : q.val = 0
    · rw [hq0, Nat.sub_zero, Nat.mod_self]; simp
    · rw [Nat.mod_eq_of_lt (by omega : m - q.val < m), Nat.cast_sub (by have := q.isLt; omega)]
      have : 2 * Real.pi * ((m : ℝ) - (q.val : ℝ)) * (d : ℝ) / (m : ℝ) =
          -(2 * Real.pi * (q.val : ℝ) * (d : ℝ) / (m : ℝ)) + (d : ℝ) * (2 * Real.pi) := by
        field_simp [hm_pos.ne']; ring
      rw [this, Real.sin_add_int_mul_two_pi, Real.sin_neg]
  simp_rw [hneg, Finset.sum_neg_distrib] at hrev
  linarith

/-- **Theorem T02-C1 (Exact 2D Regular `m`-gon Coexistence Polygon at `α = α_ssb m` + `P_{m-1}` Midpoint & `P_{m-2}` Vertex)**:
    For every `m ≥ 5`:
    (1) On the affine hyperplane `∑ j, w j = 1` (intersecting `w ≥ 0` yields the 2D regular `m`-gon
        in `Δ_m`, as assembled in Module 4 `circle_odd_O2_chebyshev_cascade_master`), a vector `w`
        attains the triple-point maximum `1 + (2 α_ssb m - 1) / m` **if and only if**
        `∃ c1 c2 : ℝ, ∀ j : Fin m, w j = 1/m + c1 cos(2πj/m) + c2 sin(2πj/m)`;
    (2) Edge midpoint `(c1, c2) = (-1/m, 0)` agrees with `w_path_trig (m - 1) (2π/m)` on `1..m-1`
        (and since `sin 0 = 0`, `w_0 = 0` holds for every `(-1/m, c2)`, verified below at the vertex);
    (3) Polygon vertex `(c1, c2) = (-1/m, -tan(π/m)/m)` gives `w_0 = w_1 = 0` and agrees with `w_path_trig (m - 2) (2π/m)` on `2..m-1`! -/
theorem cycle_ssb_coexistence_polygon (m : ℕ) (hm : 5 ≤ m) :
    (∀ w : Fin m → ℝ, ∑ j : Fin m, w j = 1 →
      (F_cycle m (α_ssb m) w = 1 + (2 * α_ssb m - 1) / (m : ℝ) ↔
        ∃ c1 c2 : ℝ, ∀ j : Fin m,
          w j = 1 / (m : ℝ) + c1 * Real.cos (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) +
            c2 * Real.sin (2 * Real.pi * (j.val : ℝ) / (m : ℝ)))) ∧
    (let θ : ℝ := 2 * Real.pi / (m : ℝ)
     (∀ j : Fin (m - 1),
       1 / (m : ℝ) + (-(1 / (m : ℝ))) * Real.cos (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / (m : ℝ)) +
         0 * Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / (m : ℝ)) = w_path_trig (m - 1) θ j) ∧
     (∀ j : Fin (m - 2),
       1 / (m : ℝ) + (-(1 / (m : ℝ))) * Real.cos (2 * Real.pi * ((j.val + 2 : ℕ) : ℝ) / (m : ℝ)) +
         (-(Real.tan (Real.pi / (m : ℝ)) / (m : ℝ))) * Real.sin (2 * Real.pi * ((j.val + 2 : ℕ) : ℝ) / (m : ℝ)) =
         w_path_trig (m - 2) θ j) ∧
     (1 / (m : ℝ) + (-(1 / (m : ℝ))) * Real.cos (2 * Real.pi * ((0 : ℕ) : ℝ) / (m : ℝ)) +
       (-(Real.tan (Real.pi / (m : ℝ)) / (m : ℝ))) * Real.sin (2 * Real.pi * ((0 : ℕ) : ℝ) / (m : ℝ)) = 0) ∧
     (1 / (m : ℝ) + (-(1 / (m : ℝ))) * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / (m : ℝ)) +
       (-(Real.tan (Real.pi / (m : ℝ)) / (m : ℝ))) * Real.sin (2 * Real.pi * ((1 : ℕ) : ℝ) / (m : ℝ)) = 0)) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have hcos_pos : 0 < Real.cos (2 * Real.pi / (m : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [show (0 : ℝ) < 2 * Real.pi / (m : ℝ) by positivity],
      by rw [div_lt_div_iff₀ hm_pos two_pos]; nlinarith⟩
  have hcos_half_pos : 0 < Real.cos (Real.pi / (m : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [show (0 : ℝ) < Real.pi / (m : ℝ) by positivity],
      by rw [div_lt_div_iff₀ hm_pos two_pos]; nlinarith⟩
  -- Helper: orthogonality of fundamental cos/sin modes on `Fin m` (`m ≥ 5`).
  have hndvd_small : ∀ d : ℤ, d ≠ 0 → |d| < (m : ℤ) → ¬ ((m : ℤ) ∣ d) := by
    intro d hd0 hlt ⟨k, hk⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · simp at hk; exact hd0 hk
    · have hk1 : 1 ≤ |k| := Int.one_le_abs hk0
      have : (m : ℤ) ≤ |(m : ℤ) * k| := by
        rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ m)]; nlinarith
      rw [← hk] at this; omega
  have hcos_orth : ∀ q : Fin m,
      ∑ j : Fin m, Real.cos (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) *
        Real.cos (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ)) =
      if q.val = 1 ∨ q.val = m - 1 then (m : ℝ) / 2 else 0 := by
    intro q
    have h2 : 2 * ∑ j : Fin m, Real.cos (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) *
        Real.cos (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ)) =
        (∑ j : Fin m, Real.cos (2 * Real.pi * (j.val : ℝ) * (((q.val : ℤ) + 1 : ℤ) : ℝ) / (m : ℝ))) +
        (∑ j : Fin m, Real.cos (2 * Real.pi * (j.val : ℝ) * (((q.val : ℤ) - 1 : ℤ) : ℝ) / (m : ℝ))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      rw [show 2 * Real.pi * (j.val : ℝ) * ((q.val : ℝ) + 1) / (m : ℝ) =
            2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ) + 2 * Real.pi * (j.val : ℝ) / (m : ℝ) by ring,
          show 2 * Real.pi * (j.val : ℝ) * ((q.val : ℝ) - 1) / (m : ℝ) =
            2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ) - 2 * Real.pi * (j.val : ℝ) / (m : ℝ) by ring,
          Real.cos_add, Real.cos_sub]; ring
    rw [sum_cos_two_pi_div m hm1, sum_cos_two_pi_div m hm1] at h2
    have hq_lt := q.isLt
    have hd1 : ((m : ℤ) ∣ ((q.val : ℤ) + 1)) ↔ q.val = m - 1 := by
      constructor
      · intro ⟨k, hk⟩
        have h1 : (1 : ℤ) ≤ (q.val : ℤ) + 1 := by omega
        have h2' : (q.val : ℤ) + 1 ≤ (m : ℤ) := by omega
        have hk1 : k = 1 := by nlinarith
        subst hk1; omega
      · intro h; refine ⟨1, ?_⟩; omega
    have hd2 : ((m : ℤ) ∣ ((q.val : ℤ) - 1)) ↔ q.val = 1 := by
      constructor
      · intro ⟨k, hk⟩
        have hk0 : k = 0 := by nlinarith
        subst hk0; omega
      · intro h; rw [h]; simp
    simp only [hd1, hd2] at h2
    have h1ne : (1 : ℕ) ≠ m - 1 := by omega
    have h1ne' : m - 1 ≠ 1 := by omega
    by_cases h1 : q.val = 1
    · simp only [h1, h1ne, true_or, ↓reduceIte] at h2 ⊢; linarith
    · by_cases h2' : q.val = m - 1
      · simp only [h2', h1ne', or_true, ↓reduceIte] at h2 ⊢; linarith
      · simp only [h1, h2', or_self, ↓reduceIte] at h2 ⊢; linarith
  have hsin_orth : ∀ q : Fin m,
      ∑ j : Fin m, Real.sin (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) *
        Real.sin (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ)) =
      if q.val = 1 then (m : ℝ) / 2 else if q.val = m - 1 then -((m : ℝ) / 2) else 0 := by
    intro q
    have h2 : 2 * ∑ j : Fin m, Real.sin (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) *
        Real.sin (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ)) =
        (∑ j : Fin m, Real.cos (2 * Real.pi * (j.val : ℝ) * (((q.val : ℤ) - 1 : ℤ) : ℝ) / (m : ℝ))) -
        (∑ j : Fin m, Real.cos (2 * Real.pi * (j.val : ℝ) * (((q.val : ℤ) + 1 : ℤ) : ℝ) / (m : ℝ))) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      rw [show 2 * Real.pi * (j.val : ℝ) * ((q.val : ℝ) + 1) / (m : ℝ) =
            2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ) + 2 * Real.pi * (j.val : ℝ) / (m : ℝ) by ring,
          show 2 * Real.pi * (j.val : ℝ) * ((q.val : ℝ) - 1) / (m : ℝ) =
            2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ) - 2 * Real.pi * (j.val : ℝ) / (m : ℝ) by ring,
          Real.cos_add, Real.cos_sub]; ring
    rw [sum_cos_two_pi_div m hm1, sum_cos_two_pi_div m hm1] at h2
    have hq_lt := q.isLt
    have hd1 : ((m : ℤ) ∣ ((q.val : ℤ) + 1)) ↔ q.val = m - 1 := by
      constructor
      · intro ⟨k, hk⟩; have hk1 : k = 1 := by nlinarith
        subst hk1; omega
      · intro h; refine ⟨1, ?_⟩; omega
    have hd2 : ((m : ℤ) ∣ ((q.val : ℤ) - 1)) ↔ q.val = 1 := by
      constructor
      · intro ⟨k, hk⟩; have hk0 : k = 0 := by nlinarith
        subst hk0; omega
      · intro h; rw [h]; simp
    simp only [hd1, hd2] at h2
    have h1ne : (1 : ℕ) ≠ m - 1 := by omega
    have h1ne' : m - 1 ≠ 1 := by omega
    by_cases h1 : q.val = 1
    · simp only [h1, h1ne, ↓reduceIte] at h2 ⊢; linarith
    · by_cases h2' : q.val = m - 1
      · simp only [h2', h1ne', ↓reduceIte] at h2 ⊢; linarith
      · simp only [h1, h2', ↓reduceIte] at h2 ⊢; linarith
  have hcs_zero : ∀ q : Fin m,
      ∑ j : Fin m, Real.sin (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) *
        Real.cos (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ)) = 0 := by
    intro q
    have h2 : 2 * ∑ j : Fin m, Real.sin (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) *
        Real.cos (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ)) =
        (∑ j : Fin m, Real.sin (2 * Real.pi * (j.val : ℝ) * (((q.val : ℤ) + 1 : ℤ) : ℝ) / (m : ℝ))) -
        (∑ j : Fin m, Real.sin (2 * Real.pi * (j.val : ℝ) * (((q.val : ℤ) - 1 : ℤ) : ℝ) / (m : ℝ))) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      rw [show 2 * Real.pi * (j.val : ℝ) * ((q.val : ℝ) + 1) / (m : ℝ) =
            2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ) + 2 * Real.pi * (j.val : ℝ) / (m : ℝ) by ring,
          show 2 * Real.pi * (j.val : ℝ) * ((q.val : ℝ) - 1) / (m : ℝ) =
            2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ) - 2 * Real.pi * (j.val : ℝ) / (m : ℝ) by ring,
          Real.sin_add, Real.sin_sub]; ring
    rw [sum_sin_two_pi_div m hm1, sum_sin_two_pi_div m hm1] at h2; linarith
  have hsc_zero : ∀ q : Fin m,
      ∑ j : Fin m, Real.cos (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) *
        Real.sin (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ)) = 0 := by
    intro q
    have h2 : 2 * ∑ j : Fin m, Real.cos (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) *
        Real.sin (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ)) =
        (∑ j : Fin m, Real.sin (2 * Real.pi * (j.val : ℝ) * (((q.val : ℤ) + 1 : ℤ) : ℝ) / (m : ℝ))) +
        (∑ j : Fin m, Real.sin (2 * Real.pi * (j.val : ℝ) * (((q.val : ℤ) - 1 : ℤ) : ℝ) / (m : ℝ))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      rw [show 2 * Real.pi * (j.val : ℝ) * ((q.val : ℝ) + 1) / (m : ℝ) =
            2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ) + 2 * Real.pi * (j.val : ℝ) / (m : ℝ) by ring,
          show 2 * Real.pi * (j.val : ℝ) * ((q.val : ℝ) - 1) / (m : ℝ) =
            2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ) - 2 * Real.pi * (j.val : ℝ) / (m : ℝ) by ring,
          Real.sin_add, Real.sin_sub]; ring
    rw [sum_sin_two_pi_div m hm1, sum_sin_two_pi_div m hm1] at h2; linarith
  constructor
  · intro w hw1
    have hα_nn : 0 ≤ α_ssb m := by
      rw [α_ssb_eq_α_path_pred m hm1]; linarith [α_path_pos (m - 1) (by omega)]
    let h : Fin m → ℝ := fun j => w j - 1 / (m : ℝ)
    have hsum0 : ∑ j : Fin m, h j = 0 := by
      dsimp [h]; rw [Finset.sum_sub_distrib, hw1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne']; ring
    have hw_eq : (fun j => 1 / (m : ℝ) + h j) = w := by ext j; dsimp [h]; ring
    constructor
    · intro heq
      rw [← F_cycle_uniform m hm1 (α_ssb m)] at heq
      have hmodes := (cycle_uniform_max_le_ssb m hm (α_ssb m) hα_nn (le_refl _) w hw1).2.2 heq
      dsimp only at hmodes
      let C1 : ℝ := ∑ j : Fin m, h j * Real.cos (2 * Real.pi * (1 : ℝ) * (j.val : ℝ) / (m : ℝ))
      let S1 : ℝ := ∑ j : Fin m, h j * Real.sin (2 * Real.pi * (1 : ℝ) * (j.val : ℝ) / (m : ℝ))
      let c1 : ℝ := 2 * C1 / (m : ℝ)
      let c2 : ℝ := 2 * S1 / (m : ℝ)
      let r : Fin m → ℝ := fun j => h j - c1 * Real.cos (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) -
        c2 * Real.sin (2 * Real.pi * (j.val : ℝ) / (m : ℝ))
      have h0ne1 : (0 : ℕ) ≠ 1 := by omega
      have h0nem : (0 : ℕ) ≠ m - 1 := by omega
      have hmne1 : m - 1 ≠ 1 := by omega
      have hr_sum0 : ∑ j : Fin m, r j = 0 := by
        dsimp [r]; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum0]
        have hc0 : ∑ j : Fin m, Real.cos (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) = 0 := by
          have := sum_cos_two_pi_div m hm1 1
          have hnd := hndvd_small 1 (by norm_num) (by norm_num; exact_mod_cast (by omega : 1 < m))
          simp only [hnd, ↓reduceIte, Int.cast_one, mul_one] at this; exact this
        have hs0 : ∑ j : Fin m, Real.sin (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) = 0 := by
          have := sum_sin_two_pi_div m hm1 1; simp only [Int.cast_one, mul_one] at this; exact this
        rw [hc0, hs0]; ring
      -- Every Fourier coefficient of `r` vanishes!
      have hCr : ∀ q : Fin m, ∑ j : Fin m, r j * Real.cos (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ)) = 0 := by
        intro q
        have hlin : ∑ j : Fin m, r j * Real.cos (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ)) =
            (∑ j : Fin m, h j * Real.cos (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ))) -
            c1 * (∑ j : Fin m, Real.cos (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) * Real.cos (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ))) -
            c2 * (∑ j : Fin m, Real.sin (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) * Real.cos (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ))) := by
          dsimp [r]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hlin, hcos_orth q, hcs_zero q]
        by_cases hq0 : q.val = 0
        · simp only [hq0, Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one, hsum0,
            h0ne1, h0nem, or_self, ↓reduceIte]; ring
        · by_cases hq1 : q.val = 1
          · simp only [hq1, Nat.cast_one, true_or, ↓reduceIte]
            dsimp [c1, C1]; field_simp [hm_pos.ne']; ring
          · by_cases hqm : q.val = m - 1
            · have hcos_sym : ∑ j : Fin m, h j * Real.cos (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ)) = C1 := by
                dsimp [C1]; refine Finset.sum_congr rfl fun j _ => ?_
                rw [hqm, Nat.cast_sub hm1, Nat.cast_one]
                have : 2 * Real.pi * ((m : ℝ) - 1) * (j.val : ℝ) / (m : ℝ) =
                    -(2 * Real.pi * 1 * (j.val : ℝ) / (m : ℝ)) + ((j.val : ℤ) : ℝ) * (2 * Real.pi) := by
                  push_cast; field_simp [hm_pos.ne']; ring
                rw [this, Real.cos_add_int_mul_two_pi, Real.cos_neg]
              rw [hcos_sym]; simp only [hqm, or_true, ↓reduceIte]
              dsimp [c1, C1]; field_simp [hm_pos.ne']; ring
            · have hhm : ∑ j : Fin m, h j * Real.cos (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ)) = 0 :=
                (hmodes q hq0 hq1 hqm).1
              rw [hhm]; simp only [hq1, hqm, or_self, ↓reduceIte]; ring
      have hSr : ∀ q : Fin m, ∑ j : Fin m, r j * Real.sin (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ)) = 0 := by
        intro q
        have hlin : ∑ j : Fin m, r j * Real.sin (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ)) =
            (∑ j : Fin m, h j * Real.sin (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ))) -
            c1 * (∑ j : Fin m, Real.cos (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) * Real.sin (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ))) -
            c2 * (∑ j : Fin m, Real.sin (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) * Real.sin (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ))) := by
          dsimp [r]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hlin, hsc_zero q, hsin_orth q]
        by_cases hq0 : q.val = 0
        · simp only [hq0, Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.sin_zero, mul_zero,
            Finset.sum_const_zero, h0ne1, h0nem, ↓reduceIte]; ring
        · by_cases hq1 : q.val = 1
          · simp only [hq1, Nat.cast_one, ↓reduceIte]
            dsimp [c2, S1]; field_simp [hm_pos.ne']; ring
          · by_cases hqm : q.val = m - 1
            · have hsin_sym : ∑ j : Fin m, h j * Real.sin (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ)) = -S1 := by
                dsimp [S1]; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
                rw [hqm, Nat.cast_sub hm1, Nat.cast_one]
                have : 2 * Real.pi * ((m : ℝ) - 1) * (j.val : ℝ) / (m : ℝ) =
                    -(2 * Real.pi * 1 * (j.val : ℝ) / (m : ℝ)) + ((j.val : ℤ) : ℝ) * (2 * Real.pi) := by
                  push_cast; field_simp [hm_pos.ne']; ring
                rw [this, Real.sin_add_int_mul_two_pi, Real.sin_neg]; ring
              rw [hsin_sym]; simp only [hqm, hmne1, ↓reduceIte]
              dsimp [c2, S1]; field_simp [hm_pos.ne']; ring
            · have hhm : ∑ j : Fin m, h j * Real.sin (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ)) = 0 :=
                (hmodes q hq0 hq1 hqm).2
              rw [hhm]; simp only [hq1, hqm, ↓reduceIte]; ring
      -- Parseval at `α = 0` gives `r = 0`!
      have hP0 := cycle_fourier_quad_form m (by omega) 0 r hr_sum0
      dsimp only at hP0
      have hsum_zero : ∑ q : Fin m, (1 - 2 * (0 : ℝ) * Real.cos (2 * Real.pi * (q.val : ℝ) / (m : ℝ))) *
          ((∑ j : Fin m, r j * Real.cos (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ))) ^ 2 +
           (∑ j : Fin m, r j * Real.sin (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ))) ^ 2) = 0 :=
        Finset.sum_eq_zero fun q _ => by rw [hCr q, hSr q]; ring
      rw [hsum_zero] at hP0
      have hF0 : F_cycle m 0 (fun _ => 1 / (m : ℝ)) - F_cycle m 0 (fun j => 1 / (m : ℝ) + r j) = ∑ j : Fin m, (r j) ^ 2 := by
        unfold F_cycle
        have : ∑ j : Fin m, (1 / (m : ℝ) + r j) ^ 2 =
            ∑ j : Fin m, (1 / (m : ℝ)) ^ 2 + 2 * (1 / (m : ℝ)) * (∑ j : Fin m, r j) + ∑ j : Fin m, (r j) ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, hr_sum0]; ring
      rw [hF0] at hP0
      have hsq0 : ∑ j : Fin m, (r j) ^ 2 = 0 := (mul_eq_zero.mp hP0).resolve_left hm_pos.ne'
      refine ⟨c1, c2, fun j => ?_⟩
      have hrj : r j = 0 := sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (r i))).mp hsq0 j (Finset.mem_univ _))
      dsimp [r, h] at hrj; linarith
    · rintro ⟨c1, c2, hwc⟩
      have hheq : ∀ j : Fin m, h j = c1 * Real.cos (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) +
          c2 * Real.sin (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) := fun j => by dsimp [h]; linarith [hwc j]
      have hF := cycle_fourier_quad_form m (by omega) (α_ssb m) h hsum0
      dsimp only at hF; rw [hw_eq] at hF
      have hsum_zero : ∑ q : Fin m, (1 - 2 * α_ssb m * Real.cos (2 * Real.pi * (q.val : ℝ) / (m : ℝ))) *
          ((∑ j : Fin m, h j * Real.cos (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ))) ^ 2 +
           (∑ j : Fin m, h j * Real.sin (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ))) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun q _ => ?_
        by_cases hq1 : q.val = 1
        · have hlam0 : 1 - 2 * α_ssb m * Real.cos (2 * Real.pi * (q.val : ℝ) / (m : ℝ)) = 0 := by
            unfold α_ssb; rw [hq1, Nat.cast_one, mul_one]; field_simp [hcos_pos.ne']; ring
          rw [hlam0, zero_mul]
        · by_cases hqm : q.val = m - 1
          · have hcos_sym : Real.cos (2 * Real.pi * (q.val : ℝ) / (m : ℝ)) = Real.cos (2 * Real.pi / (m : ℝ)) := by
              rw [hqm, Nat.cast_sub hm1, Nat.cast_one]
              have : 2 * Real.pi * ((m : ℝ) - 1) / (m : ℝ) = -(2 * Real.pi / (m : ℝ)) + 2 * Real.pi := by
                field_simp [hm_pos.ne']; ring
              rw [this, Real.cos_add_two_pi, Real.cos_neg]
            have hlam0 : 1 - 2 * α_ssb m * Real.cos (2 * Real.pi * (q.val : ℝ) / (m : ℝ)) = 0 := by
              unfold α_ssb; rw [hcos_sym]; field_simp [hcos_pos.ne']; ring
            rw [hlam0, zero_mul]
          · have hCq : ∑ j : Fin m, h j * Real.cos (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ)) = 0 := by
              have hlin : ∑ j : Fin m, h j * Real.cos (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ)) =
                  c1 * (∑ j : Fin m, Real.cos (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) * Real.cos (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ))) +
                  c2 * (∑ j : Fin m, Real.sin (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) * Real.cos (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ))) := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => by rw [hheq j]; ring
              rw [hlin, hcos_orth q, hcs_zero q]; have hnot : ¬ (q.val = 1 ∨ q.val = m - 1) := by omega
              simp only [hnot, ↓reduceIte]; ring
            have hSq : ∑ j : Fin m, h j * Real.sin (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ)) = 0 := by
              have hlin : ∑ j : Fin m, h j * Real.sin (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ)) =
                  c1 * (∑ j : Fin m, Real.cos (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) * Real.sin (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ))) +
                  c2 * (∑ j : Fin m, Real.sin (2 * Real.pi * (j.val : ℝ) / (m : ℝ)) * Real.sin (2 * Real.pi * (q.val : ℝ) * (j.val : ℝ) / (m : ℝ))) := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => by rw [hheq j]; ring
              rw [hlin, hsc_zero q, hsin_orth q]; simp only [hq1, hqm, ↓reduceIte]; ring
            rw [hCq, hSq]; ring
      rw [hsum_zero] at hF
      have hdiff0 : F_cycle m (α_ssb m) (fun _ => 1 / (m : ℝ)) - F_cycle m (α_ssb m) w = 0 :=
        (mul_eq_zero.mp hF).resolve_left hm_pos.ne'
      rw [F_cycle_uniform m hm1] at hdiff0; linarith
  · -- Part (2): Explicit midpoint `P_{m-1}` and vertex `P_{m-2}` formulas!
    intro θ
    have hT := cycle_triple_point_skip_Pm1 m hm
    dsimp only at hT
    have h2a_gt1 : 0 < 2 * α_ssb m - 1 := by
      rw [α_ssb_eq_α_path_pred m hm1]; linarith [α_path_pos (m - 1) (by omega)]
    have hden_eq : 1 - 1 / Real.cos θ = -(2 * α_ssb m - 1) := by
      unfold α_ssb; dsimp [θ]; field_simp [hcos_pos.ne']; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      unfold w_path_trig u_path_trig
      rw [hT.1, hden_eq]
      have hm1_eq : m - 1 + 1 = m := by omega
      have hB : ((m - 1 + 1 : ℕ) : ℝ) * θ / 2 = Real.pi := by rw [hm1_eq]; dsimp [θ]; field_simp [hm_pos.ne']
      have hA : (((j.val + 1 : ℕ) : ℝ) - ((m - 1 + 1 : ℕ) : ℝ) / 2) * θ =
          2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / (m : ℝ) - Real.pi := by
        rw [hm1_eq]; dsimp [θ]; field_simp [hm_pos.ne']
      rw [hB, hA, Real.cos_pi, Real.cos_sub_pi]
      field_simp [hm_pos.ne', h2a_gt1.ne']; ring
    · intro j
      unfold w_path_trig u_path_trig
      rw [hT.2.1, hden_eq, Real.tan_eq_sin_div_cos]
      have hm2_eq : m - 2 + 1 = m - 1 := by omega
      have hB : ((m - 2 + 1 : ℕ) : ℝ) * θ / 2 = Real.pi - Real.pi / (m : ℝ) := by
        rw [hm2_eq, Nat.cast_sub hm1, Nat.cast_one]; dsimp [θ]; field_simp [hm_pos.ne']
      have hA : (((j.val + 1 : ℕ) : ℝ) - ((m - 2 + 1 : ℕ) : ℝ) / 2) * θ =
          (2 * Real.pi * ((j.val + 2 : ℕ) : ℝ) / (m : ℝ) - Real.pi / (m : ℝ)) - Real.pi := by
        rw [hm2_eq, Nat.cast_sub hm1, Nat.cast_one]; push_cast; dsimp [θ]; field_simp [hm_pos.ne']; ring
      rw [hB, hA, Real.cos_pi_sub, Real.cos_sub_pi, Real.cos_sub]
      field_simp [hm_pos.ne', h2a_gt1.ne', hcos_half_pos.ne']; ring
    · simp
    · rw [Real.tan_eq_sin_div_cos]
      have h1 : 2 * Real.pi * ((1 : ℕ) : ℝ) / (m : ℝ) = 2 * (Real.pi / (m : ℝ)) := by simp; ring
      rw [h1, Real.cos_two_mul, Real.sin_two_mul]
      field_simp [hm_pos.ne', hcos_half_pos.ne']
      linarith [Real.sin_sq_add_cos_sq (Real.pi / (m : ℝ))]

/-! =========================================================================
    PART 2: 1D CHIRAL-SLIDING COEXISTENCE SEGMENT BOUNDS & EXACT LATENT HEATS
    ========================================================================= -/

/-- Exact path edge-sum `α`-slope `E_path r w = 2 ∑_{j<r-1} w_j w_{j+1}` (exact coefficient of `α` in `F_path r α w`). -/
noncomputable def E_path (r : ℕ) (w : Fin r → ℝ) : ℝ :=
  2 * ∑ j : Fin r, if h : j.val + 1 < r then w j * w ⟨j.val + 1, h⟩ else 0

/-- Exact affine decomposition `F_path r α w = (1 - ∑ w^2) + α * E_path r w`, proving that `E_path r w`
    is the exact linear `α`-slope `∂_α F_path r α w` for every `w` (linking to `V'(α)` by Danskin's envelope theorem). -/
lemma F_path_eq_add_mul_E_path (r : ℕ) (α : ℝ) (w : Fin r → ℝ) :
    F_path r α w = (1 - ∑ i : Fin r, (w i) ^ 2) + α * E_path r w := by
  unfold F_path E_path; ring

/-- **Theorem T02-C2 (Exact 1D Chiral-Sliding Coexistence Segment Bounds & `P_{r-1}` Endpoints at `α = α_path r`)**:
    For ALL `r ≥ 4`, setting `θ_r := 2π / (r + 1)` and `t_max := tan(π / (r + 1)) / (r + 1)`:
    (1) `w_path_trig r θ_r j = (1 - cos(2π(j+1)/(r+1))) / (r + 1)`;
    (2) `(∀ j : Fin r, 0 ≤ w_path_trig r θ_r j + t * sin(2π(j+1)/(r+1))) ↔ |t| ≤ t_max`;
    (3) At `t = +t_max`, the right endpoint vanishes (`w(t_max) (r - 1) = 0`) and agrees with `w_path_trig (r - 1) θ_r` on `0..r-2`!
    (4) At `t = -t_max`, the left endpoint vanishes (`w(-t_max) 0 = 0`) and agrees with `w_path_trig (r - 1) θ_r` on `1..r-1`! -/
theorem path_crit_coexistence_segment_bounds (r : ℕ) (hr : 4 ≤ r) :
    let θr : ℝ := 2 * Real.pi / ((r + 1 : ℕ) : ℝ)
    let tmax : ℝ := Real.tan (Real.pi / ((r + 1 : ℕ) : ℝ)) / ((r + 1 : ℕ) : ℝ)
    (∀ j : Fin r, w_path_trig r θr j = (1 - Real.cos (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ))) / ((r + 1 : ℕ) : ℝ)) ∧
    (∀ t : ℝ, (∀ j : Fin r, 0 ≤ w_path_trig r θr j + t * Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ))) ↔
      |t| ≤ tmax) ∧
    (w_path_trig r θr ⟨r - 1, by omega⟩ + tmax * Real.sin (2 * Real.pi * ((r - 1 + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) = 0 ∧
      ∀ j : Fin (r - 1), w_path_trig r θr ⟨j.val, by omega⟩ +
        tmax * Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) = w_path_trig (r - 1) θr j) ∧
    (w_path_trig r θr ⟨0, by omega⟩ + (-tmax) * Real.sin (2 * Real.pi * ((0 + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) = 0 ∧
      ∀ j : Fin (r - 1), w_path_trig r θr ⟨j.val + 1, by omega⟩ +
        (-tmax) * Real.sin (2 * Real.pi * ((j.val + 2 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) = w_path_trig (r - 1) θr j) := by
  intro θr tmax
  have hpi := Real.pi_pos
  have hN_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h5 : (5 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ r + 1)
  have hθ0 : 0 < θr := by dsimp [θr]; positivity
  have hθ1 : θr < Real.pi / 2 := by dsimp [θr]; rw [div_lt_div_iff₀ hN_pos two_pos]; nlinarith
  have hcos_pos : 0 < Real.cos θr := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hcos_half_pos : 0 < Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [show (0 : ℝ) < Real.pi / ((r + 1 : ℕ) : ℝ) by positivity],
      by rw [div_lt_div_iff₀ hN_pos two_pos]; nlinarith⟩
  have hT := cycle_triple_point_skip_Pm1 (r + 1) (by omega)
  dsimp only at hT
  have hSr : S_path_trig r θr = -((r + 1 : ℕ) : ℝ) / (2 * α_ssb (r + 1) - 1) := by
    have := hT.1; simpa only [Nat.add_sub_cancel] using this
  have hSrm1 : S_path_trig (r - 1) θr = -((r + 1 : ℕ) : ℝ) / (2 * α_ssb (r + 1) - 1) := by
    have := hT.2.1; rw [show r + 1 - 2 = r - 1 by omega] at this; exact this
  have h2a_gt1 : 0 < 2 * α_ssb (r + 1) - 1 := by
    rw [α_ssb_eq_α_path_pred (r + 1) (by omega), Nat.add_sub_cancel]; linarith [α_path_pos r hr]
  have hden_eq : 1 - 1 / Real.cos θr = -(2 * α_ssb (r + 1) - 1) := by
    unfold α_ssb; dsimp [θr]; field_simp [hcos_pos.ne']; ring
  -- Part 1: Explicit `w_path_trig r θr j` formula!
  have hw_r : ∀ j : Fin r, w_path_trig r θr j =
      (1 - Real.cos (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ))) / ((r + 1 : ℕ) : ℝ) := by
    intro j
    unfold w_path_trig u_path_trig
    rw [hSr, hden_eq]
    have hB : ((r + 1 : ℕ) : ℝ) * θr / 2 = Real.pi := by dsimp [θr]; field_simp [hN_pos.ne']
    have hA : (((j.val + 1 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ) / 2) * θr =
        2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) - Real.pi := by
      dsimp [θr]; field_simp [hN_pos.ne']
    rw [hB, hA, Real.cos_pi, Real.cos_sub_pi]
    field_simp [hN_pos.ne', h2a_gt1.ne']
  -- Also explicit `w_path_trig (r - 1) θr j` formula!
  have hw_rm1 : ∀ j : Fin (r - 1), w_path_trig (r - 1) θr j =
      (1 - Real.cos (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) + Real.pi / ((r + 1 : ℕ) : ℝ)) /
        Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ))) / ((r + 1 : ℕ) : ℝ) := by
    intro j
    unfold w_path_trig u_path_trig
    rw [hSrm1, hden_eq]
    have hrm1 : r - 1 + 1 = r := by omega
    have hB : ((r - 1 + 1 : ℕ) : ℝ) * θr / 2 = Real.pi - Real.pi / ((r + 1 : ℕ) : ℝ) := by
      rw [hrm1]; dsimp [θr]; have : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
      field_simp [hN_pos.ne']; linarith
    have hA : (((j.val + 1 : ℕ) : ℝ) - ((r - 1 + 1 : ℕ) : ℝ) / 2) * θr =
        (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) + Real.pi / ((r + 1 : ℕ) : ℝ)) - Real.pi := by
      rw [hrm1]; dsimp [θr]; have : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
      field_simp [hN_pos.ne']; nlinarith
    rw [hB, hA, Real.cos_pi_sub, Real.cos_sub_pi]
    field_simp [hN_pos.ne', h2a_gt1.ne', hcos_half_pos.ne']
  -- Helper factorization at `ψ_j = π(j+1)/(r+1)`:
  have hfac : ∀ (t : ℝ) (j : Fin r),
      let ψ : ℝ := Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)
      w_path_trig r θr j + t * Real.sin (2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) =
      2 * Real.sin ψ * (Real.sin ψ / ((r + 1 : ℕ) : ℝ) + t * Real.cos ψ) := by
    intro t j ψ
    rw [hw_r j]
    have h2ψ : 2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) = 2 * ψ := by dsimp [ψ]; ring
    rw [h2ψ, Real.cos_two_mul, Real.sin_two_mul]
    have hsq := Real.sin_sq_add_cos_sq ψ
    field_simp [hN_pos.ne']; nlinarith [hsq]
  refine ⟨hw_r, ?_, ?_, ?_⟩
  · intro t
    constructor
    · intro hnn
      rw [abs_le]
      -- Lower bound from `j = 0` (`ψ_0 = π/(r+1)`)
      have h0 := hnn ⟨0, by omega⟩
      rw [hfac t ⟨0, by omega⟩] at h0
      have hψ0 : Real.pi * ((0 + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) = Real.pi / ((r + 1 : ℕ) : ℝ) := by simp
      dsimp only at h0; rw [hψ0] at h0
      have hsin0_pos : 0 < Real.sin (Real.pi / ((r + 1 : ℕ) : ℝ)) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ hN_pos]; nlinarith)
      have hlow_raw : 0 ≤ Real.sin (Real.pi / ((r + 1 : ℕ) : ℝ)) / ((r + 1 : ℕ) : ℝ) + t * Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ)) :=
        nonneg_of_mul_nonneg_right h0 (by positivity)
      have hlow : -tmax ≤ t := by
        dsimp [tmax]; rw [Real.tan_eq_sin_div_cos]
        have : -(Real.sin (Real.pi / ((r + 1 : ℕ) : ℝ)) / ((r + 1 : ℕ) : ℝ)) ≤ t * Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ)) := by linarith
        have := (div_le_iff₀ hcos_half_pos).mpr this
        linarith [show -(Real.sin (Real.pi / ((r + 1 : ℕ) : ℝ)) / ((r + 1 : ℕ) : ℝ)) / Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ)) =
          -(Real.sin (Real.pi / ((r + 1 : ℕ) : ℝ)) / Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ)) / ((r + 1 : ℕ) : ℝ)) by ring]
      -- Upper bound from `j = r - 1` (`ψ_{r-1} = π - π/(r+1)`)
      have hlast := hnn ⟨r - 1, by omega⟩
      rw [hfac t ⟨r - 1, by omega⟩] at hlast
      dsimp only at hlast
      have hψlast : Real.pi * ((r - 1 + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) = Real.pi - Real.pi / ((r + 1 : ℕ) : ℝ) := by
        rw [show r - 1 + 1 = r by omega]; have : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
        field_simp [hN_pos.ne']; linarith
      rw [hψlast, Real.sin_pi_sub, Real.cos_pi_sub] at hlast
      have hhi_raw : 0 ≤ Real.sin (Real.pi / ((r + 1 : ℕ) : ℝ)) / ((r + 1 : ℕ) : ℝ) + t * -Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ)) :=
        nonneg_of_mul_nonneg_right hlast (by positivity)
      have hhi : t ≤ tmax := by
        dsimp [tmax]; rw [Real.tan_eq_sin_div_cos]
        have : t * Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ)) ≤ Real.sin (Real.pi / ((r + 1 : ℕ) : ℝ)) / ((r + 1 : ℕ) : ℝ) := by linarith
        have := (le_div_iff₀ hcos_half_pos).mpr this
        linarith [show Real.sin (Real.pi / ((r + 1 : ℕ) : ℝ)) / ((r + 1 : ℕ) : ℝ) / Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ)) =
          Real.sin (Real.pi / ((r + 1 : ℕ) : ℝ)) / Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ)) / ((r + 1 : ℕ) : ℝ) by ring]
      exact ⟨hlow, hhi⟩
    · intro htabs j
      rw [abs_le] at htabs
      rw [hfac t j]
      set ψ : ℝ := Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)
      have hψ_lo : Real.pi / ((r + 1 : ℕ) : ℝ) ≤ ψ := by
        dsimp [ψ]; have : (1 : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j.val + 1)
        exact div_le_div_of_nonneg_right (by nlinarith) hN_pos.le
      have hψ_hi : ψ ≤ Real.pi - Real.pi / ((r + 1 : ℕ) : ℝ) := by
        dsimp [ψ]
        have hjs : ((j.val + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by have := j.isLt; omega : j.val + 1 ≤ r)
        have hNs : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
        rw [show Real.pi - Real.pi / ((r + 1 : ℕ) : ℝ) = Real.pi * (r : ℝ) / ((r + 1 : ℕ) : ℝ) by
          field_simp [hN_pos.ne']; linarith]
        exact div_le_div_of_nonneg_right (by nlinarith) hN_pos.le
      have hsin_pos : 0 < Real.sin ψ :=
        Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le (by positivity) hψ_lo) (by linarith [show (0 : ℝ) < Real.pi / ((r + 1 : ℕ) : ℝ) by positivity])
      refine mul_nonneg (by positivity) ?_
      -- Use `|cos ψ| / sin ψ ≤ cos(π/(r+1)) / sin(π/(r+1))` (equivalent to `sin(ψ ± π/(r+1)) ≥ 0`!)
      have hsin_m : 0 ≤ Real.sin (ψ - Real.pi / ((r + 1 : ℕ) : ℝ)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [show (0 : ℝ) < Real.pi / ((r + 1 : ℕ) : ℝ) by positivity])
      have hsin_p : 0 ≤ Real.sin (ψ + Real.pi / ((r + 1 : ℕ) : ℝ)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [show (0 : ℝ) < Real.pi / ((r + 1 : ℕ) : ℝ) by positivity]) (by linarith)
      rw [Real.sin_sub] at hsin_m
      rw [Real.sin_add] at hsin_p
      -- Now multiply by `(r + 1) * cos(π/(r+1)) > 0`!
      have hprod_pos : 0 < ((r + 1 : ℕ) : ℝ) * Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ)) := by positivity
      suffices hscaled : 0 ≤ (((r + 1 : ℕ) : ℝ) * Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ))) *
          (Real.sin ψ / ((r + 1 : ℕ) : ℝ) + t * Real.cos ψ) from nonneg_of_mul_nonneg_right hscaled hprod_pos
      have hrew : (((r + 1 : ℕ) : ℝ) * Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ))) *
          (Real.sin ψ / ((r + 1 : ℕ) : ℝ) + t * Real.cos ψ) =
          Real.sin ψ * Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ)) +
          (((r + 1 : ℕ) : ℝ) * Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ)) * t) * Real.cos ψ := by
        field_simp [hN_pos.ne']
      rw [hrew]
      have hnt_lo : -Real.sin (Real.pi / ((r + 1 : ℕ) : ℝ)) ≤ ((r + 1 : ℕ) : ℝ) * Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ)) * t := by
        have h1 := htabs.1; dsimp [tmax] at h1; rw [Real.tan_eq_sin_div_cos] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hprod_pos.le
        have h3 : ((r + 1 : ℕ) : ℝ) * Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ)) *
            -(Real.sin (Real.pi / ((r + 1 : ℕ) : ℝ)) / Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ)) / ((r + 1 : ℕ) : ℝ)) =
            -Real.sin (Real.pi / ((r + 1 : ℕ) : ℝ)) := by field_simp [hN_pos.ne', hcos_half_pos.ne']
        linarith
      have hnt_hi : ((r + 1 : ℕ) : ℝ) * Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ)) * t ≤ Real.sin (Real.pi / ((r + 1 : ℕ) : ℝ)) := by
        have h1 := htabs.2; dsimp [tmax] at h1; rw [Real.tan_eq_sin_div_cos] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hprod_pos.le
        have h3 : ((r + 1 : ℕ) : ℝ) * Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ)) *
            (Real.sin (Real.pi / ((r + 1 : ℕ) : ℝ)) / Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ)) / ((r + 1 : ℕ) : ℝ)) =
            Real.sin (Real.pi / ((r + 1 : ℕ) : ℝ)) := by field_simp [hN_pos.ne', hcos_half_pos.ne']
        linarith
      rcases le_or_gt 0 (Real.cos ψ) with hc | hc <;> nlinarith
  · -- Part 3: Right endpoint `t = +tmax`!
    constructor
    · rw [hfac tmax ⟨r - 1, by omega⟩]; dsimp only
      have hψlast : Real.pi * ((r - 1 + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) = Real.pi - Real.pi / ((r + 1 : ℕ) : ℝ) := by
        rw [show r - 1 + 1 = r by omega]; have : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
        field_simp [hN_pos.ne']; linarith
      rw [hψlast, Real.sin_pi_sub, Real.cos_pi_sub]; dsimp [tmax]; rw [Real.tan_eq_sin_div_cos]
      field_simp [hN_pos.ne', hcos_half_pos.ne']; ring
    · intro j
      rw [hw_r ⟨j.val, by omega⟩, hw_rm1 j]; dsimp only [tmax]; rw [Real.tan_eq_sin_div_cos, Real.cos_add]
      field_simp [hN_pos.ne', hcos_half_pos.ne']; ring
  · -- Part 4: Left endpoint `t = -tmax`!
    constructor
    · rw [hfac (-tmax) ⟨0, by omega⟩]; dsimp only
      have hψ0 : Real.pi * ((0 + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) = Real.pi / ((r + 1 : ℕ) : ℝ) := by simp
      rw [hψ0]; dsimp [tmax]; rw [Real.tan_eq_sin_div_cos]
      field_simp [hN_pos.ne', hcos_half_pos.ne']; ring
    · intro j
      rw [hw_r ⟨j.val + 1, by omega⟩, hw_rm1 j]; dsimp only [tmax]
      rw [Real.tan_eq_sin_div_cos]
      have harg : 2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) + Real.pi / ((r + 1 : ℕ) : ℝ) =
          2 * Real.pi * ((j.val + 2 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) - Real.pi / ((r + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hN_pos.ne']; ring
      rw [harg, Real.cos_sub]
      field_simp [hN_pos.ne', hcos_half_pos.ne']; ring

private lemma periodic_cos_prod_sum (N : ℕ) (hN5 : 5 ≤ N) (A φ : ℝ) :
    let θ : ℝ := 2 * Real.pi / (N : ℝ)
    ∑ j : Fin N, (1 - A * Real.cos ((j.val : ℝ) * θ + φ)) *
      (1 - A * Real.cos (((j.val : ℝ) + 1) * θ + φ)) =
    (N : ℝ) * (1 + A ^ 2 * Real.cos θ / 2) := by
  intro θ
  have hN1 : 1 ≤ N := by omega
  have hndvd : ∀ d : ℤ, d = 1 ∨ d = 2 → ¬ ((N : ℤ) ∣ d) := by
    intro d hd ⟨k, hk⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · rcases hd with rfl | rfl <;> simp at hk
    · have hk1 : 1 ≤ |k| := Int.one_le_abs hk0
      have : (5 : ℤ) ≤ |(N : ℤ) * k| := by
        rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ N)]; nlinarith
      rw [← hk] at this; rcases hd with rfl | rfl <;> norm_num at this
  have hcos_shift : ∀ (d : ℤ) (ψ : ℝ), (d = 1 ∨ d = 2) →
      ∑ j : Fin N, Real.cos ((j.val : ℝ) * (d : ℝ) * θ + ψ) = 0 := by
    intro d ψ hd
    have hexp : ∀ j : Fin N, Real.cos ((j.val : ℝ) * (d : ℝ) * θ + ψ) =
        Real.cos ψ * Real.cos (2 * Real.pi * (j.val : ℝ) * (d : ℝ) / (N : ℝ)) -
        Real.sin ψ * Real.sin (2 * Real.pi * (j.val : ℝ) * (d : ℝ) / (N : ℝ)) := by
      intro j
      have harg : (j.val : ℝ) * (d : ℝ) * θ = 2 * Real.pi * (j.val : ℝ) * (d : ℝ) / (N : ℝ) := by dsimp [θ]; ring
      rw [harg, Real.cos_add]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_cos_two_pi_div N hN1 d, sum_sin_two_pi_div N hN1 d]
    have hnd := hndvd d hd
    simp only [hnd, ↓reduceIte]; ring
  have hexp_term : ∀ j : Fin N,
      (1 - A * Real.cos ((j.val : ℝ) * θ + φ)) * (1 - A * Real.cos (((j.val : ℝ) + 1) * θ + φ)) =
      (1 + A ^ 2 * Real.cos θ / 2) - A * Real.cos ((j.val : ℝ) * ((1 : ℤ) : ℝ) * θ + φ) -
      A * Real.cos ((j.val : ℝ) * ((1 : ℤ) : ℝ) * θ + (φ + θ)) +
      (A ^ 2 / 2) * Real.cos ((j.val : ℝ) * ((2 : ℤ) : ℝ) * θ + (2 * φ + θ)) := by
    intro j
    have h1 : (j.val : ℝ) * ((1 : ℤ) : ℝ) * θ + φ = (j.val : ℝ) * θ + φ := by simp
    have h2 : (j.val : ℝ) * ((1 : ℤ) : ℝ) * θ + (φ + θ) = ((j.val : ℝ) + 1) * θ + φ := by simp; ring
    have hprod : 2 * (Real.cos ((j.val : ℝ) * θ + φ) * Real.cos (((j.val : ℝ) + 1) * θ + φ)) =
        Real.cos ((j.val : ℝ) * ((2 : ℤ) : ℝ) * θ + (2 * φ + θ)) + Real.cos θ := by
      have hA : (((j.val : ℝ) + 1) * θ + φ) + ((j.val : ℝ) * θ + φ) =
          (j.val : ℝ) * ((2 : ℤ) : ℝ) * θ + (2 * φ + θ) := by push_cast; ring
      have hB : (((j.val : ℝ) + 1) * θ + φ) - ((j.val : ℝ) * θ + φ) = θ := by ring
      have hca := Real.cos_add (((j.val : ℝ) + 1) * θ + φ) ((j.val : ℝ) * θ + φ)
      have hcs := Real.cos_sub (((j.val : ℝ) + 1) * θ + φ) ((j.val : ℝ) * θ + φ)
      rw [hA] at hca; rw [hB] at hcs; linarith
    rw [h1, h2]
    linear_combination (A ^ 2 / 2) * hprod
  simp_rw [hexp_term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hcos_shift 1 _ (Or.inl rfl), hcos_shift 2 _ (Or.inr rfl)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Theorem T02-C3 (Exact First-Order Latent-Heat Algebraic Slope Jump at Every Cascade Point `α_path r`)**:
    For ALL `r ≥ 4`, setting `θ_r := 2π / (r + 1)` (where `E_path r w` is the exact `α`-slope of
    `F_path r α w` by `F_path_eq_add_mul_E_path`, equal to the one-sided derivative of `V(α)` by
    Danskin's envelope theorem):
    (1) Left limiting `α`-slope (`P_r`): `E_path r (w_path_trig r θ_r) = (2 + cos(2π/(r+1))) / (r + 1)`;
    (2) Right limiting `α`-slope (`P_{r-1}`): `E_path (r - 1) (w_path_trig (r - 1) θ_r) = (2 + cos(2π/(r+1)) / cos^2(π/(r+1))) / (r + 1)`;
    (3) Exact strictly positive first-order slope jump:
        `E_path (r - 1) (w_path_trig (r - 1) θ_r) - E_path r (w_path_trig r θ_r) = cos(2π/(r+1)) * tan^2(π/(r+1)) / (r + 1) > 0`! -/
theorem latent_heat_path_cascade (r : ℕ) (hr : 4 ≤ r) :
    let θr : ℝ := 2 * Real.pi / ((r + 1 : ℕ) : ℝ)
    E_path r (w_path_trig r θr) = (2 + Real.cos θr) / ((r + 1 : ℕ) : ℝ) ∧
    E_path (r - 1) (w_path_trig (r - 1) θr) =
      (2 + Real.cos θr / (Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ))) ^ 2) / ((r + 1 : ℕ) : ℝ) ∧
    E_path (r - 1) (w_path_trig (r - 1) θr) - E_path r (w_path_trig r θr) =
      Real.cos θr * (Real.tan (Real.pi / ((r + 1 : ℕ) : ℝ))) ^ 2 / ((r + 1 : ℕ) : ℝ) ∧
    0 < E_path (r - 1) (w_path_trig (r - 1) θr) - E_path r (w_path_trig r θr) := by
  intro θr
  have hN5 : 5 ≤ r + 1 := by omega
  have hN_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h5R : (5 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast hN5
  have hpi := Real.pi_pos
  have hcos_pos : 0 < Real.cos θr :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [show (0 : ℝ) < θr by dsimp [θr]; positivity],
      by dsimp [θr]; rw [div_lt_div_iff₀ hN_pos two_pos]; nlinarith⟩
  have hcos_half_pos : 0 < Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [show (0 : ℝ) < Real.pi / ((r + 1 : ℕ) : ℝ) by positivity],
      by rw [div_lt_div_iff₀ hN_pos two_pos]; nlinarith⟩
  have hsin_half_pos : 0 < Real.sin (Real.pi / ((r + 1 : ℕ) : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ hN_pos]; nlinarith)
  have hseg := path_crit_coexistence_segment_bounds r hr
  dsimp only at hseg
  -- (1) Left slope `E_path r (w_path_trig r θr)`: extend from `j : Fin r` (`j < r - 1`) to full `Fin (r + 1)`!
  have hL : E_path r (w_path_trig r θr) = (2 + Real.cos θr) / ((r + 1 : ℕ) : ℝ) := by
    unfold E_path
    let f : ℕ → ℝ := fun n => (1 - Real.cos ((n : ℝ) * θr)) / ((r + 1 : ℕ) : ℝ)
    have hf0 : f 0 = 0 := by dsimp [f]; simp
    have hfN : f (r + 1) = 0 := by
      dsimp [f]; rw [show ((r + 1 : ℕ) : ℝ) * θr = 2 * Real.pi by dsimp [θr]; field_simp [hN_pos.ne'], Real.cos_two_pi]; simp
    have hsum_eq : ∑ j : Fin r, (if h : j.val + 1 < r then w_path_trig r θr j * w_path_trig r θr ⟨j.val + 1, h⟩ else 0) =
        ∑ j : Fin (r + 1), f j.val * f (j.val + 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r => j.val + 1 < r),
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (r + 1) => 1 ≤ j.val ∧ j.val < r)]
      have hz1 : ∑ j ∈ Finset.univ.filter (fun j : Fin r => ¬ j.val + 1 < r),
          (if h : j.val + 1 < r then w_path_trig r θr j * w_path_trig r θr ⟨j.val + 1, h⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
      have hz2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => ¬ (1 ≤ j.val ∧ j.val < r)), f j.val * f (j.val + 1) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hnot := (Finset.mem_filter.mp hj).2
          have hcase : j.val = 0 ∨ j.val = r := by have := j.isLt; omega
          rcases hcase with h0 | hrr
          · rw [h0, hf0, zero_mul]
          · rw [hrr, hfN, mul_zero]
      rw [hz1, hz2, add_zero, add_zero]
      refine Finset.sum_bij (fun j hj => ⟨j.val + 1, by have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; dsimp; omega⟩)
        (fun a _ b _ heq => Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
        (fun j hj => ⟨⟨j.val - 1, by have := (Finset.mem_filter.mp hj).2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; dsimp; omega⟩,
          Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
        (fun j hj => by
          have hj' := (Finset.mem_filter.mp hj).2
          simp only [hj', ↓reduceDIte]
          dsimp only [θr, f]
          rw [hseg.1 j, hseg.1 ⟨j.val + 1, hj'⟩]
          have h1 : 2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) =
              ((j.val + 1 : ℕ) : ℝ) * (2 * Real.pi / ((r + 1 : ℕ) : ℝ)) := by ring
          have h2 : 2 * Real.pi * ((j.val + 1 + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) =
              ((j.val + 1 + 1 : ℕ) : ℝ) * (2 * Real.pi / ((r + 1 : ℕ) : ℝ)) := by ring
          rw [h1, h2])
    rw [hsum_eq]
    have hf_rew : ∑ j : Fin (r + 1), f j.val * f (j.val + 1) =
        (∑ j : Fin (r + 1), (1 - 1 * Real.cos ((j.val : ℝ) * θr + 0)) *
          (1 - 1 * Real.cos (((j.val : ℝ) + 1) * θr + 0))) / ((r + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [f]
      rw [show ((j.val + 1 : ℕ) : ℝ) = (j.val : ℝ) + 1 by push_cast; ring, one_mul, one_mul, add_zero, add_zero]
      ring
    rw [hf_rew, periodic_cos_prod_sum (r + 1) hN5 1 0]
    field_simp [hN_pos.ne']; ring
  -- (2) Right slope `E_path (r - 1) (w_path_trig (r - 1) θr)`: extend from `j : Fin (r - 1)` to full `Fin (r + 1)`!
  have hR : E_path (r - 1) (w_path_trig (r - 1) θr) =
      (2 + Real.cos θr / (Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ))) ^ 2) / ((r + 1 : ℕ) : ℝ) := by
    unfold E_path
    let A : ℝ := 1 / Real.cos (Real.pi / ((r + 1 : ℕ) : ℝ))
    let φ : ℝ := Real.pi / ((r + 1 : ℕ) : ℝ)
    let g : ℕ → ℝ := fun n => (1 - A * Real.cos ((n : ℝ) * θr + φ)) / ((r + 1 : ℕ) : ℝ)
    have hg0 : g 0 = 0 := by
      dsimp only [g, A, φ]
      rw [Nat.cast_zero, zero_mul, zero_add, one_div_mul_cancel hcos_half_pos.ne', sub_self, zero_div]
    have hgr : g r = 0 := by
      dsimp [g, A, φ]
      have harg : (r : ℝ) * θr + Real.pi / ((r + 1 : ℕ) : ℝ) = 2 * Real.pi - Real.pi / ((r + 1 : ℕ) : ℝ) := by
        dsimp [θr]; have : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
        field_simp [hN_pos.ne']; linarith
      rw [harg, show 2 * Real.pi - Real.pi / ((r + 1 : ℕ) : ℝ) = -(Real.pi / ((r + 1 : ℕ) : ℝ)) + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.cos_neg]
      field_simp [hN_pos.ne', hcos_half_pos.ne']; ring
    have hw_rm1_eq : ∀ j : Fin (r - 1), w_path_trig (r - 1) θr j = g (j.val + 1) := by
      intro j
      have hpt := (hseg.2.2.1.2 j).symm
      rw [hpt, hseg.1]
      dsimp [g, A, φ]; rw [Real.tan_eq_sin_div_cos, Real.cos_add]
      have : ((j.val + 1 : ℕ) : ℝ) * θr = 2 * Real.pi * ((j.val + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) := by dsimp [θr]; ring
      rw [this]; field_simp [hN_pos.ne', hcos_half_pos.ne']; ring
    have hsum_eq : ∑ j : Fin (r - 1), (if h : j.val + 1 < r - 1 then
          w_path_trig (r - 1) θr j * w_path_trig (r - 1) θr ⟨j.val + 1, h⟩ else 0) =
        ∑ j : Fin (r + 1), g j.val * g (j.val + 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (r - 1) => j.val + 1 < r - 1),
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (r + 1) => 1 ≤ j.val ∧ j.val < r - 1)]
      have hz1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (r - 1) => ¬ j.val + 1 < r - 1),
          (if h : j.val + 1 < r - 1 then w_path_trig (r - 1) θr j * w_path_trig (r - 1) θr ⟨j.val + 1, h⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
      have hz2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => ¬ (1 ≤ j.val ∧ j.val < r - 1)), g j.val * g (j.val + 1) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hnot := (Finset.mem_filter.mp hj).2
          have hcase : j.val = 0 ∨ j.val = r - 1 ∨ j.val = r := by have := j.isLt; omega
          rcases hcase with h0 | h1 | h2
          · rw [h0, hg0, zero_mul]
          · rw [h1, show r - 1 + 1 = r by omega, hgr, mul_zero]
          · rw [h2, hgr, zero_mul]
      rw [hz1, hz2, add_zero, add_zero]
      refine Finset.sum_bij (fun j hj => ⟨j.val + 1, by have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; dsimp; omega⟩)
        (fun a _ b _ heq => Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
        (fun j hj => ⟨⟨j.val - 1, by have := (Finset.mem_filter.mp hj).2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; dsimp; omega⟩,
          Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
        (fun j hj => by
          have hj' := (Finset.mem_filter.mp hj).2
          simp only [hj', ↓reduceDIte, hw_rm1_eq])
    rw [hsum_eq]
    have hg_rew : ∑ j : Fin (r + 1), g j.val * g (j.val + 1) =
        (∑ j : Fin (r + 1), (1 - A * Real.cos ((j.val : ℝ) * θr + φ)) *
          (1 - A * Real.cos (((j.val : ℝ) + 1) * θr + φ))) / ((r + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [g]
      rw [show ((j.val + 1 : ℕ) : ℝ) = (j.val : ℝ) + 1 by push_cast; ring]
      ring
    rw [hg_rew, periodic_cos_prod_sum (r + 1) hN5 A φ]
    dsimp [A]; field_simp [hN_pos.ne', hcos_half_pos.ne']; ring
  have hjump : E_path (r - 1) (w_path_trig (r - 1) θr) - E_path r (w_path_trig r θr) =
      Real.cos θr * (Real.tan (Real.pi / ((r + 1 : ℕ) : ℝ))) ^ 2 / ((r + 1 : ℕ) : ℝ) := by
    rw [hR, hL, Real.tan_eq_sin_div_cos]
    have hsq := Real.sin_sq_add_cos_sq (Real.pi / ((r + 1 : ℕ) : ℝ))
    field_simp [hN_pos.ne', hcos_half_pos.ne']
    nlinarith [hsq]
  refine ⟨hL, hR, hjump, ?_⟩
  rw [hjump, Real.tan_eq_sin_div_cos]
  positivity

/-- **Theorem T02-C4 (Exact First-Order SSB Latent-Heat Algebraic Slope Jump Across Skipped `P_{m-1}`: `C_m → P_{m-2}`)**:
    For ALL `m ≥ 5`, setting `θ_m := 2π / m` (comparing the right `P_{m-2}` `α`-slope `E_path`
    against the left uniform `C_m` `α`-slope `2 / m` from `F_cycle_uniform`):
      `E_path (m - 2) (w_path_trig (m - 2) θ_m) - 2 / m = cos(2π/m) / (m cos^2(π/m)) = (1 - tan^2(π/m)) / m > 0`! -/
theorem latent_heat_ssb_jump (m : ℕ) (hm : 5 ≤ m) :
    let θm : ℝ := 2 * Real.pi / (m : ℝ)
    E_path (m - 2) (w_path_trig (m - 2) θm) - 2 / (m : ℝ) =
      Real.cos θm / ((m : ℝ) * (Real.cos (Real.pi / (m : ℝ))) ^ 2) ∧
    Real.cos θm / ((m : ℝ) * (Real.cos (Real.pi / (m : ℝ))) ^ 2) =
      (1 - (Real.tan (Real.pi / (m : ℝ))) ^ 2) / (m : ℝ) ∧
    0 < E_path (m - 2) (w_path_trig (m - 2) θm) - 2 / (m : ℝ) := by
  intro θm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have hcos_pos : 0 < Real.cos θm :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [show (0 : ℝ) < θm by dsimp [θm]; positivity],
      by dsimp [θm]; rw [div_lt_div_iff₀ hm_pos two_pos]; nlinarith⟩
  have hcos_half_pos : 0 < Real.cos (Real.pi / (m : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [show (0 : ℝ) < Real.pi / (m : ℝ) by positivity],
      by rw [div_lt_div_iff₀ hm_pos two_pos]; nlinarith⟩
  have hC := (latent_heat_path_cascade (m - 1) (by omega)).2.1
  rw [show m - 1 + 1 = m by omega, show m - 1 - 1 = m - 2 by omega] at hC
  have h1 : E_path (m - 2) (w_path_trig (m - 2) θm) - 2 / (m : ℝ) =
      Real.cos θm / ((m : ℝ) * (Real.cos (Real.pi / (m : ℝ))) ^ 2) := by
    rw [hC]; field_simp [hm_pos.ne', hcos_half_pos.ne']; ring
  have h2 : Real.cos θm / ((m : ℝ) * (Real.cos (Real.pi / (m : ℝ))) ^ 2) =
      (1 - (Real.tan (Real.pi / (m : ℝ))) ^ 2) / (m : ℝ) := by
    rw [show θm = 2 * (Real.pi / (m : ℝ)) by dsimp [θm]; ring, Real.cos_two_mul, Real.tan_eq_sin_div_cos]
    have hsq := Real.sin_sq_add_cos_sq (Real.pi / (m : ℝ))
    field_simp [hm_pos.ne', hcos_half_pos.ne']
    nlinarith [hsq]
  refine ⟨h1, h2, ?_⟩
  rw [h1]; positivity

/-! =========================================================================
    PART 3: EVEN-DENOMINATOR CONTRASTS (`k K_2`, `m = 6` PRISM, `m = 8` MÖBIUS LADDER)
    ========================================================================= -/

/-- Even-denominator antipodal matching graph `k K_2` energy (`2k` vertices, edges `(i, i + k)`). -/
noncomputable def F_matching (k : ℕ) (α : ℝ) (w : Fin (2 * k) → ℝ) : ℝ :=
  1 - ∑ j : Fin (2 * k), (w j) ^ 2 +
    2 * α * ∑ i : Fin k, w ⟨i.val, by omega⟩ * w ⟨i.val + k, by omega⟩

/-- **Theorem T02-C5 (Exact `k K_2` Instant 1-Step Collapse at `α = 1` & Latent Heat `(k-1)/(2k)`)**:
    For ALL `k ≥ 2`, `α > 0`, and `w ∈ Δ_{2k}`:
    (1) Exact pairing identity `F_matching k α w = 1 - ((1-α)/2) ∑ p_i^2 - ((1+α)/2) ∑ q_i^2`;
    (2) `0 < α < 1`: unique global maximizer `w = 1/(2k)`, value `1 + (α - 1) / (2k)`;
    (3) `α = 1`: global maximum `1`, attained iff `∀ i : Fin k, w i = w (i + k)`;
    (4) `α > 1`: global maximum `(1 + α) / 2`, attained iff `∃ i0 : Fin k, w i0 = 1/2 ∧ w (i0+k) = 1/2 ∧ (all other w_j = 0)`;
    (5) Exact latent-heat slope jump at `α = 1`: `1/2 - 1/(2k) = (k - 1) / (2k) > 0`! -/
theorem even_matching_exact_phase_diagram (k : ℕ) (hk : 2 ≤ k) :
    (∀ α : ℝ, ∀ w : Fin (2 * k) → ℝ,
      F_matching k α w =
        1 - ((1 - α) / 2) * ∑ i : Fin k, (w ⟨i.val, by omega⟩ + w ⟨i.val + k, by omega⟩) ^ 2 -
          ((1 + α) / 2) * ∑ i : Fin k, (w ⟨i.val, by omega⟩ - w ⟨i.val + k, by omega⟩) ^ 2) ∧
    (∀ α : ℝ, 0 < α → α < 1 → ∀ w : Fin (2 * k) → ℝ, ∑ j, w j = 1 →
      F_matching k α w ≤ 1 + (α - 1) / ((2 * k : ℕ) : ℝ) ∧
      (F_matching k α w = 1 + (α - 1) / ((2 * k : ℕ) : ℝ) ↔ w = fun _ => 1 / ((2 * k : ℕ) : ℝ))) ∧
    (∀ w : Fin (2 * k) → ℝ,
      F_matching k 1 w ≤ 1 ∧ (F_matching k 1 w = 1 ↔ ∀ i : Fin k, w ⟨i.val, by omega⟩ = w ⟨i.val + k, by omega⟩)) ∧
    (∀ α : ℝ, 1 < α → ∀ w : Fin (2 * k) → ℝ, (∀ j, 0 ≤ w j) → ∑ j, w j = 1 →
      F_matching k α w ≤ (1 + α) / 2 ∧
      (F_matching k α w = (1 + α) / 2 ↔
        ∃ i0 : Fin k, w ⟨i0.val, by omega⟩ = 1 / 2 ∧ w ⟨i0.val + k, by omega⟩ = 1 / 2 ∧
          ∀ i : Fin k, i ≠ i0 → w ⟨i.val, by omega⟩ = 0 ∧ w ⟨i.val + k, by omega⟩ = 0)) ∧
    ((1 : ℝ) / 2 - 1 / ((2 * k : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) ∧
      0 < ((k - 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsplit_2k : ∀ f : Fin (2 * k) → ℝ,
      ∑ j : Fin (2 * k), f j = ∑ i : Fin k, (f ⟨i.val, by omega⟩ + f ⟨i.val + k, by omega⟩) := by
    intro f
    rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 * k) => j.val < k)]
    congr 1
    · refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => Fin.ext (by have := congrArg Fin.val heq; exact this))
        (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    · refine Finset.sum_bij (fun j hj => ⟨j.val - k, by have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb heq => Fin.ext (by
          have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
          have hv := congrArg Fin.val heq; dsimp at hv; omega))
        (fun i _ => ⟨⟨i.val + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun j hj => by
          have hj' := (Finset.mem_filter.mp hj).2
          congr 1; exact Fin.ext (by dsimp; omega))
  have hid : ∀ α : ℝ, ∀ w : Fin (2 * k) → ℝ,
      F_matching k α w =
        1 - ((1 - α) / 2) * ∑ i : Fin k, (w ⟨i.val, by omega⟩ + w ⟨i.val + k, by omega⟩) ^ 2 -
          ((1 + α) / 2) * ∑ i : Fin k, (w ⟨i.val, by omega⟩ - w ⟨i.val + k, by omega⟩) ^ 2 := by
    intro α w; unfold F_matching
    rw [hsplit_2k (fun j => (w j) ^ 2), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have hcomb : ∑ i : Fin k, ((w ⟨i.val, by omega⟩) ^ 2 + (w ⟨i.val + k, by omega⟩) ^ 2) -
        ∑ i : Fin k, 2 * α * (w ⟨i.val, by omega⟩ * w ⟨i.val + k, by omega⟩) =
        ∑ i : Fin k, ((1 - α) / 2) * (w ⟨i.val, by omega⟩ + w ⟨i.val + k, by omega⟩) ^ 2 +
        ∑ i : Fin k, ((1 + α) / 2) * (w ⟨i.val, by omega⟩ - w ⟨i.val + k, by omega⟩) ^ 2 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  refine ⟨hid, ?_, ?_, ?_, ?_⟩
  · -- `0 < α < 1`:
    intro α hα0 hα1 w hw1
    let p : Fin k → ℝ := fun i => w ⟨i.val, by omega⟩ + w ⟨i.val + k, by omega⟩
    let q : Fin k → ℝ := fun i => w ⟨i.val, by omega⟩ - w ⟨i.val + k, by omega⟩
    have hp_sum : ∑ i : Fin k, p i = 1 := by rw [← hsplit_2k w]; exact hw1
    have hp_sq : ∑ i : Fin k, (p i) ^ 2 = 1 / (k : ℝ) + ∑ i : Fin k, (p i - 1 / (k : ℝ)) ^ 2 := by
      have hexp : ∑ i : Fin k, (p i - 1 / (k : ℝ)) ^ 2 =
          (∑ i : Fin k, (p i) ^ 2) - 2 * (1 / (k : ℝ)) * (∑ i : Fin k, p i) + ∑ i : Fin k, (1 / (k : ℝ)) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, hp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hk_pos.ne']; ring
    have hF_rew : 1 + (α - 1) / ((2 * k : ℕ) : ℝ) - F_matching k α w =
        ((1 - α) / 2) * (∑ i : Fin k, (p i - 1 / (k : ℝ)) ^ 2) + ((1 + α) / 2) * (∑ i : Fin k, (q i) ^ 2) := by
      rw [hid α w]; change 1 + (α - 1) / ((2 * k : ℕ) : ℝ) -
        (1 - ((1 - α) / 2) * (∑ i : Fin k, (p i) ^ 2) - ((1 + α) / 2) * (∑ i : Fin k, (q i) ^ 2)) = _
      rw [hp_sq]; push_cast; field_simp [hk_pos.ne']; ring
    have hnn1 : 0 ≤ ∑ i : Fin k, (p i - 1 / (k : ℝ)) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hnn2 : 0 ≤ ∑ i : Fin k, (q i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    refine ⟨by nlinarith [hF_rew, hnn1, hnn2, hα0, hα1], ⟨fun heq => ?_, fun h => by
      rw [h, hid α]; simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, mul_zero, sub_zero]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp [hk_pos.ne']; ring⟩⟩
    have hz : ((1 - α) / 2) * (∑ i : Fin k, (p i - 1 / (k : ℝ)) ^ 2) + ((1 + α) / 2) * (∑ i : Fin k, (q i) ^ 2) = 0 := by linarith
    have hp0 : ∑ i : Fin k, (p i - 1 / (k : ℝ)) ^ 2 = 0 := by nlinarith
    have hq0 : ∑ i : Fin k, (q i) ^ 2 = 0 := by nlinarith
    ext j
    have hhalf : (1 : ℝ) / (2 * (k : ℝ)) = (1 / (k : ℝ)) / 2 := by ring
    by_cases hlt : j.val < k
    · have hpj : p ⟨j.val, hlt⟩ = 1 / (k : ℝ) := by
        have := sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hp0 ⟨j.val, hlt⟩ (Finset.mem_univ _))
        linarith
      have hqj : q ⟨j.val, hlt⟩ = 0 :=
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hq0 ⟨j.val, hlt⟩ (Finset.mem_univ _))
      dsimp [p, q] at hpj hqj; push_cast; linarith
    · have hlt2 : j.val - k < k := by have := j.isLt; omega
      have hpj : p ⟨j.val - k, hlt2⟩ = 1 / (k : ℝ) := by
        have := sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hp0 ⟨j.val - k, hlt2⟩ (Finset.mem_univ _))
        linarith
      have hqj : q ⟨j.val - k, hlt2⟩ = 0 :=
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hq0 ⟨j.val - k, hlt2⟩ (Finset.mem_univ _))
      dsimp [p, q] at hpj hqj
      have hjeq : (⟨j.val - k + k, by omega⟩ : Fin (2 * k)) = j := Fin.ext (by dsimp; omega)
      rw [hjeq] at hpj hqj; push_cast; linarith
  · -- `α = 1`:
    intro w
    have h1 := hid 1 w
    have hnn : 0 ≤ ∑ i : Fin k, (w ⟨i.val, by omega⟩ - w ⟨i.val + k, by omega⟩) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    refine ⟨by linarith, ⟨fun heq i => ?_, fun hall => ?_⟩⟩
    · have hz : ∑ i : Fin k, (w ⟨i.val, by omega⟩ - w ⟨i.val + k, by omega⟩) ^ 2 = 0 := by linarith
      have hi := sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hz i (Finset.mem_univ _))
      linarith
    · rw [h1]
      have hz : ∑ i : Fin k, (w ⟨i.val, by omega⟩ - w ⟨i.val + k, by omega⟩) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hall i]; ring
      rw [hz]; ring
  · -- `α > 1`:
    intro α hα1 w hnn hw1
    let p : Fin k → ℝ := fun i => w ⟨i.val, by omega⟩ + w ⟨i.val + k, by omega⟩
    let q : Fin k → ℝ := fun i => w ⟨i.val, by omega⟩ - w ⟨i.val + k, by omega⟩
    have hp_nn : ∀ i : Fin k, 0 ≤ p i := fun i => add_nonneg (hnn _) (hnn _)
    have hp_sum : ∑ i : Fin k, p i = 1 := by rw [← hsplit_2k w]; exact hw1
    have hp_le1 : ∀ i : Fin k, p i ≤ 1 := fun i => by
      have := Finset.single_le_sum (fun j _ => hp_nn j) (Finset.mem_univ i); linarith
    have hp_sq_le : ∑ i : Fin k, (p i) ^ 2 ≤ 1 := by
      calc ∑ i : Fin k, (p i) ^ 2 ≤ ∑ i : Fin k, p i :=
            Finset.sum_le_sum fun i _ => by nlinarith [hp_nn i, hp_le1 i]
        _ = 1 := hp_sum
    have hq_nn : 0 ≤ ∑ i : Fin k, (q i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hF_rew : (1 + α) / 2 - F_matching k α w =
        ((α - 1) / 2) * (1 - ∑ i : Fin k, (p i) ^ 2) + ((1 + α) / 2) * (∑ i : Fin k, (q i) ^ 2) := by
      rw [hid α w]; change (1 + α) / 2 -
        (1 - ((1 - α) / 2) * (∑ i : Fin k, (p i) ^ 2) - ((1 + α) / 2) * (∑ i : Fin k, (q i) ^ 2)) = _
      ring
    refine ⟨by nlinarith [hF_rew, hp_sq_le, hq_nn, hα1], ⟨fun heq => ?_, ?_⟩⟩
    · have hz : ((α - 1) / 2) * (1 - ∑ i : Fin k, (p i) ^ 2) + ((1 + α) / 2) * (∑ i : Fin k, (q i) ^ 2) = 0 := by linarith
      have hp_eq1 : ∑ i : Fin k, (p i) ^ 2 = 1 := by nlinarith
      have hq0 : ∑ i : Fin k, (q i) ^ 2 = 0 := by nlinarith
      have hq_all : ∀ i : Fin k, q i = 0 := fun i =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hq0 i (Finset.mem_univ _))
      have hp_01 : ∀ i : Fin k, p i * (1 - p i) = 0 := by
        have hsum0 : ∑ i : Fin k, p i * (1 - p i) = 0 := by
          have : ∑ i : Fin k, p i * (1 - p i) = (∑ i : Fin k, p i) - ∑ i : Fin k, (p i) ^ 2 := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
          linarith
        exact fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hp_nn j) (by linarith [hp_le1 j]))).mp hsum0 i (Finset.mem_univ _)
      have hex_pos : ∃ i0 : Fin k, p i0 ≠ 0 := by
        by_contra hall; push Not at hall
        have : ∑ i : Fin k, p i = 0 := Finset.sum_eq_zero fun i _ => hall i
        linarith
      obtain ⟨i0, hi0_ne⟩ := hex_pos
      have hi0_1 : p i0 = 1 := by rcases mul_eq_zero.mp (hp_01 i0) with h0 | h1; exact absurd h0 hi0_ne; linarith
      have hrest0 : ∀ i : Fin k, i ≠ i0 → p i = 0 := by
        intro i hne
        have hsum_rest : ∑ j ∈ Finset.univ.erase i0, p j = 0 := by
          have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i0); linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp_nn j)).mp hsum_rest i (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
      refine ⟨i0, ?_, ?_, fun i hne => ?_⟩
      · have hq := hq_all i0; dsimp [p, q] at hi0_1 hq; linarith
      · have hq := hq_all i0; dsimp [p, q] at hi0_1 hq; linarith
      · have hp := hrest0 i hne; have hq := hq_all i; dsimp [p, q] at hp hq; exact ⟨by linarith, by linarith⟩
    · rintro ⟨i0, h1, h2, hrest⟩
      rw [hid α w]
      have hpsq : ∑ i : Fin k, (w ⟨i.val, by omega⟩ + w ⟨i.val + k, by omega⟩) ^ 2 = 1 := by
        rw [Finset.sum_eq_single i0]
        · rw [h1, h2]; norm_num
        · intro i _ hne; rw [(hrest i hne).1, (hrest i hne).2]; norm_num
        · intro h; exact absurd (Finset.mem_univ _) h
      have hqsq : ∑ i : Fin k, (w ⟨i.val, by omega⟩ - w ⟨i.val + k, by omega⟩) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => by
          by_cases heq : i = i0
          · subst heq; rw [h1, h2]; norm_num
          · rw [(hrest i heq).1, (hrest i heq).2]; norm_num
      rw [hpsq, hqsq]; ring
  · rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    push_cast
    refine ⟨by field_simp [hk_pos.ne'], ?_⟩
    have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    exact div_pos (by linarith) (by positivity)

/-- `m = 6` Triangular Prism `K_3 □ K_2` quadratic energy (`3`-regular circulant `Cay(Z/6Z, {2, 3, 4})`). -/
noncomputable def F_prism6 (α : ℝ) (w : Fin 6 → ℝ) : ℝ :=
  1 - (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 + w 4 ^ 2 + w 5 ^ 2) +
    2 * α * (w 0 * w 2 + w 2 * w 4 + w 4 * w 0 +
             w 3 * w 5 + w 5 * w 1 + w 1 * w 3 +
             w 0 * w 3 + w 2 * w 5 + w 4 * w 1)

private lemma prism_m6_sos (α : ℝ) (w : Fin 6 → ℝ) (h1 : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 1) :
    let A := w 0 + w 2 + w 4
    let B := w 3 + w 5 + w 1
    let a0 := w 0 - A / 3; let a1 := w 2 - A / 3; let a2 := w 4 - A / 3
    let b0 := w 3 - B / 3; let b1 := w 5 - B / 3; let b2 := w 1 - B / 3
    F_prism6 α w = 2 * (1 + α) / 3 + 2 * (1 - α) / 3 * (A * B) -
      ((a0 ^ 2 + a1 ^ 2 + a2 ^ 2) + (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) +
        α * ((a0 - b0) ^ 2 + (a1 - b1) ^ 2 + (a2 - b2) ^ 2)) := by
  unfold F_prism6
  have hAB : (w 0 + w 2 + w 4) + (w 3 + w 5 + w 1) = 1 := by linarith
  have hsq1 : ((w 0 + w 2 + w 4) + (w 3 + w 5 + w 1)) ^ 2 = 1 := by rw [hAB]; norm_num
  linear_combination ((1 - 2 * α) / 3) * hsq1.symm

private lemma prism_m6_lt1 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (w : Fin 6 → ℝ)
    (h1 : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 1) :
    F_prism6 α w ≤ (5 + 3 * α) / 6 ∧
    (F_prism6 α w = (5 + 3 * α) / 6 ↔ w = fun _ => 1 / 6) := by
  have hid := prism_m6_sos α w h1; dsimp only at hid
  set A := w 0 + w 2 + w 4; set B := w 3 + w 5 + w 1
  have hAB : A + B = 1 := by dsimp [A, B]; linarith
  have hAB_le : A * B = 1 / 4 - (A - 1 / 2) ^ 2 := by
    have hB_eq : B = 1 - A := by linarith
    rw [hB_eq]; ring
  rw [hAB_le] at hid
  have hgap : (5 + 3 * α) / 6 - F_prism6 α w =
      (2 * (1 - α) / 3) * (A - 1 / 2) ^ 2 +
      ((w 0 - A / 3) ^ 2 + (w 2 - A / 3) ^ 2 + (w 4 - A / 3) ^ 2) +
      ((w 3 - B / 3) ^ 2 + (w 5 - B / 3) ^ 2 + (w 1 - B / 3) ^ 2) +
      α * (((w 0 - A / 3) - (w 3 - B / 3)) ^ 2 + ((w 2 - A / 3) - (w 5 - B / 3)) ^ 2 + ((w 4 - A / 3) - (w 1 - B / 3)) ^ 2) := by
    linarith
  have hnn : 0 ≤ (5 + 3 * α) / 6 - F_prism6 α w := by rw [hgap]; positivity
  refine ⟨by linarith, ⟨fun heq => ?_, fun h => by rw [h]; unfold F_prism6; ring⟩⟩
  have hz : (2 * (1 - α) / 3) * (A - 1 / 2) ^ 2 +
      ((w 0 - A / 3) ^ 2 + (w 2 - A / 3) ^ 2 + (w 4 - A / 3) ^ 2) +
      ((w 3 - B / 3) ^ 2 + (w 5 - B / 3) ^ 2 + (w 1 - B / 3) ^ 2) +
      α * (((w 0 - A / 3) - (w 3 - B / 3)) ^ 2 + ((w 2 - A / 3) - (w 5 - B / 3)) ^ 2 + ((w 4 - A / 3) - (w 1 - B / 3)) ^ 2) = 0 := by linarith
  have hsA_mul : 0 ≤ (2 * (1 - α) / 3) * (A - 1 / 2) ^ 2 := by positivity
  have hs0 : 0 ≤ (w 0 - A / 3) ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ (w 2 - A / 3) ^ 2 := sq_nonneg _
  have hs4 : 0 ≤ (w 4 - A / 3) ^ 2 := sq_nonneg _
  have hs3 : 0 ≤ (w 3 - B / 3) ^ 2 := sq_nonneg _
  have hs5 : 0 ≤ (w 5 - B / 3) ^ 2 := sq_nonneg _
  have hs1 : 0 ≤ (w 1 - B / 3) ^ 2 := sq_nonneg _
  have hsc : 0 ≤ α * (((w 0 - A / 3) - (w 3 - B / 3)) ^ 2 + ((w 2 - A / 3) - (w 5 - B / 3)) ^ 2 + ((w 4 - A / 3) - (w 1 - B / 3)) ^ 2) := by positivity
  have hA : A = 1 / 2 := by
    have hmul0 : (2 * (1 - α) / 3) * (A - 1 / 2) ^ 2 = 0 := by linarith
    have hsq0 : (A - 1 / 2) ^ 2 = 0 := (mul_eq_zero.mp hmul0).resolve_left (by linarith)
    linarith [sq_eq_zero_iff.mp hsq0]
  have hB : B = 1 / 2 := by linarith
  have h0 : w 0 = 1 / 6 := by
    have : (w 0 - A / 3) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp this]
  have h2 : w 2 = 1 / 6 := by
    have : (w 2 - A / 3) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp this]
  have h4 : w 4 = 1 / 6 := by dsimp [A] at hA; linarith
  have h3 : w 3 = 1 / 6 := by
    have : (w 3 - B / 3) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp this]
  have h5 : w 5 = 1 / 6 := by
    have : (w 5 - B / 3) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp this]
  have h1' : w 1 = 1 / 6 := by dsimp [B] at hB; linarith
  ext j; fin_cases j <;> simp [h0, h1', h2, h3, h4, h5]

private lemma prism_m6_eq1 (w : Fin 6 → ℝ) (hnn : ∀ j, 0 ≤ w j)
    (h1 : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 1) :
    F_prism6 1 w ≤ 4 / 3 ∧
    (F_prism6 1 w = 4 / 3 ↔
      ∃ A : ℝ, 0 ≤ A ∧ A ≤ 1 ∧ w = ![A / 3, (1 - A) / 3, A / 3, (1 - A) / 3, A / 3, (1 - A) / 3]) := by
  have hid := prism_m6_sos 1 w h1; dsimp only at hid
  set A := w 0 + w 2 + w 4; set B := w 3 + w 5 + w 1
  have hAB : A + B = 1 := by dsimp [A, B]; linarith
  have hA0 : 0 ≤ A := by dsimp [A]; linarith [hnn 0, hnn 2, hnn 4]
  have hB0 : 0 ≤ B := by dsimp [B]; linarith [hnn 3, hnn 5, hnn 1]
  have hgap : 4 / 3 - F_prism6 1 w =
      ((w 0 - A / 3) ^ 2 + (w 2 - A / 3) ^ 2 + (w 4 - A / 3) ^ 2) +
      ((w 3 - B / 3) ^ 2 + (w 5 - B / 3) ^ 2 + (w 1 - B / 3) ^ 2) +
      (((w 0 - A / 3) - (w 3 - B / 3)) ^ 2 + ((w 2 - A / 3) - (w 5 - B / 3)) ^ 2 + ((w 4 - A / 3) - (w 1 - B / 3)) ^ 2) := by
    linarith
  refine ⟨by linarith [show 0 ≤ 4 / 3 - F_prism6 1 w by rw [hgap]; positivity], ⟨fun heq => ?_, ?_⟩⟩
  · have hz : ((w 0 - A / 3) ^ 2 + (w 2 - A / 3) ^ 2 + (w 4 - A / 3) ^ 2) +
        ((w 3 - B / 3) ^ 2 + (w 5 - B / 3) ^ 2 + (w 1 - B / 3) ^ 2) +
        (((w 0 - A / 3) - (w 3 - B / 3)) ^ 2 + ((w 2 - A / 3) - (w 5 - B / 3)) ^ 2 + ((w 4 - A / 3) - (w 1 - B / 3)) ^ 2) = 0 := by linarith
    have hs0 : 0 ≤ (w 0 - A / 3) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ (w 2 - A / 3) ^ 2 := sq_nonneg _
    have hs4 : 0 ≤ (w 4 - A / 3) ^ 2 := sq_nonneg _
    have hs3 : 0 ≤ (w 3 - B / 3) ^ 2 := sq_nonneg _
    have hs5 : 0 ≤ (w 5 - B / 3) ^ 2 := sq_nonneg _
    have hs1 : 0 ≤ (w 1 - B / 3) ^ 2 := sq_nonneg _
    have hsc : 0 ≤ ((w 0 - A / 3) - (w 3 - B / 3)) ^ 2 + ((w 2 - A / 3) - (w 5 - B / 3)) ^ 2 + ((w 4 - A / 3) - (w 1 - B / 3)) ^ 2 := by positivity
    have h0 : w 0 = A / 3 := by
      have : (w 0 - A / 3) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp this]
    have h2 : w 2 = A / 3 := by
      have : (w 2 - A / 3) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp this]
    have h4 : w 4 = A / 3 := by dsimp [A] at *; linarith
    have h3 : w 3 = (1 - A) / 3 := by
      have : (w 3 - B / 3) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp this]
    have h5 : w 5 = (1 - A) / 3 := by
      have : (w 5 - B / 3) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp this]
    have h1' : w 1 = (1 - A) / 3 := by dsimp [B] at *; linarith
    refine ⟨A, hA0, by linarith, ?_⟩
    ext j; fin_cases j <;> simp [h0, h1', h2, h3, h4, h5]
  · rintro ⟨A, _, _, rfl⟩; unfold F_prism6; simp; ring

private lemma prism_m6_gt1 (α : ℝ) (hα1 : 1 < α) (w : Fin 6 → ℝ) (hnn : ∀ j, 0 ≤ w j)
    (h1 : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 1) :
    F_prism6 α w ≤ 2 * (1 + α) / 3 ∧
    (F_prism6 α w = 2 * (1 + α) / 3 ↔
      w = ![1 / 3, 0, 1 / 3, 0, 1 / 3, 0] ∨ w = ![0, 1 / 3, 0, 1 / 3, 0, 1 / 3]) := by
  have hid := prism_m6_sos α w h1; dsimp only at hid
  set A := w 0 + w 2 + w 4; set B := w 3 + w 5 + w 1
  have hAB : A + B = 1 := by dsimp [A, B]; linarith
  have hA0 : 0 ≤ A := by dsimp [A]; linarith [hnn 0, hnn 2, hnn 4]
  have hB0 : 0 ≤ B := by dsimp [B]; linarith [hnn 3, hnn 5, hnn 1]
  have hgap : 2 * (1 + α) / 3 - F_prism6 α w =
      (2 * (α - 1) / 3) * (A * B) +
      ((w 0 - A / 3) ^ 2 + (w 2 - A / 3) ^ 2 + (w 4 - A / 3) ^ 2) +
      ((w 3 - B / 3) ^ 2 + (w 5 - B / 3) ^ 2 + (w 1 - B / 3) ^ 2) +
      α * (((w 0 - A / 3) - (w 3 - B / 3)) ^ 2 + ((w 2 - A / 3) - (w 5 - B / 3)) ^ 2 + ((w 4 - A / 3) - (w 1 - B / 3)) ^ 2) := by
    linarith
  have hα_pos : 0 ≤ α := by linarith
  have hnn_gap : 0 ≤ 2 * (1 + α) / 3 - F_prism6 α w := by
    rw [hgap]; have : 0 ≤ 2 * (α - 1) / 3 * (A * B) := by positivity
    positivity
  refine ⟨by linarith, ⟨fun heq => ?_, ?_⟩⟩
  · have hz : (2 * (α - 1) / 3) * (A * B) +
        ((w 0 - A / 3) ^ 2 + (w 2 - A / 3) ^ 2 + (w 4 - A / 3) ^ 2) +
        ((w 3 - B / 3) ^ 2 + (w 5 - B / 3) ^ 2 + (w 1 - B / 3) ^ 2) +
        α * (((w 0 - A / 3) - (w 3 - B / 3)) ^ 2 + ((w 2 - A / 3) - (w 5 - B / 3)) ^ 2 + ((w 4 - A / 3) - (w 1 - B / 3)) ^ 2) = 0 := by linarith
    have hsAB_mul : 0 ≤ (2 * (α - 1) / 3) * (A * B) := by
      have : 0 ≤ A * B := mul_nonneg hA0 hB0
      positivity
    have hs0 : 0 ≤ (w 0 - A / 3) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ (w 2 - A / 3) ^ 2 := sq_nonneg _
    have hs4 : 0 ≤ (w 4 - A / 3) ^ 2 := sq_nonneg _
    have hs3 : 0 ≤ (w 3 - B / 3) ^ 2 := sq_nonneg _
    have hs5 : 0 ≤ (w 5 - B / 3) ^ 2 := sq_nonneg _
    have hs1 : 0 ≤ (w 1 - B / 3) ^ 2 := sq_nonneg _
    have hsc : 0 ≤ α * (((w 0 - A / 3) - (w 3 - B / 3)) ^ 2 + ((w 2 - A / 3) - (w 5 - B / 3)) ^ 2 + ((w 4 - A / 3) - (w 1 - B / 3)) ^ 2) := by positivity
    have hAB0 : A * B = 0 := by
      have hmul0 : (2 * (α - 1) / 3) * (A * B) = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_left (by linarith)
    have h0 : w 0 = A / 3 := by
      have : (w 0 - A / 3) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp this]
    have h2 : w 2 = A / 3 := by
      have : (w 2 - A / 3) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp this]
    have h4 : w 4 = A / 3 := by dsimp [A] at *; linarith
    have h3 : w 3 = B / 3 := by
      have : (w 3 - B / 3) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp this]
    have h5 : w 5 = B / 3 := by
      have : (w 5 - B / 3) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp this]
    have h1' : w 1 = B / 3 := by dsimp [B] at *; linarith
    rcases mul_eq_zero.mp hAB0 with hAz | hBz
    · right; have hB1 : B = 1 := by linarith
      ext j; fin_cases j <;> simp [h0, h1', h2, h3, h4, h5, hAz, hB1]
    · left; have hA1 : A = 1 := by linarith
      ext j; fin_cases j <;> simp [h0, h1', h2, h3, h4, h5, hBz, hA1]
  · rintro (rfl | rfl) <;> (unfold F_prism6; simp; ring)

/-- **Theorem T02-C6 (Exact All-`α` Phase Diagram of the `m = 6` Triangular Prism `K_3 □ K_2`)**:
    (1) Exact all-`α` SOS identity:
        `F_prism6 α w = 2(1+α)/3 + 2(1-α)/3 * A B - (‖ã‖^2 + ‖b̃‖^2 + α ‖ã - b̃‖^2)`;
    (2) `0 < α < 1`: unique global max `1/6` (regular hexagon), value `(5 + 3α) / 6`;
    (3) `α = 1`: exact 1D coexistence segment `w = ![A/3, (1-A)/3, A/3, (1-A)/3, A/3, (1-A)/3]` (`A ∈ [0, 1]`), value `4/3`;
    (4) `α > 1`: global max `2(1+α)/3`, attained iff `w` is one of the two uniform triangles `K_3`;
    (5) Exact latent-heat slope jump at `α = 1`: `2/3 - 1/2 = 1/6`! -/
theorem prism_m6_exact_phase_diagram :
    (∀ α : ℝ, ∀ w : Fin 6 → ℝ, w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 1 →
      let A := w 0 + w 2 + w 4
      let B := w 3 + w 5 + w 1
      let a0 := w 0 - A / 3; let a1 := w 2 - A / 3; let a2 := w 4 - A / 3
      let b0 := w 3 - B / 3; let b1 := w 5 - B / 3; let b2 := w 1 - B / 3
      F_prism6 α w = 2 * (1 + α) / 3 + 2 * (1 - α) / 3 * (A * B) -
        ((a0 ^ 2 + a1 ^ 2 + a2 ^ 2) + (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) +
          α * ((a0 - b0) ^ 2 + (a1 - b1) ^ 2 + (a2 - b2) ^ 2))) ∧
    (∀ α : ℝ, 0 < α → α < 1 → ∀ w : Fin 6 → ℝ, w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 1 →
      F_prism6 α w ≤ (5 + 3 * α) / 6 ∧
      (F_prism6 α w = (5 + 3 * α) / 6 ↔ w = fun _ => 1 / 6)) ∧
    (∀ w : Fin 6 → ℝ, (∀ j, 0 ≤ w j) → w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 1 →
      F_prism6 1 w ≤ 4 / 3 ∧
      (F_prism6 1 w = 4 / 3 ↔
        ∃ A : ℝ, 0 ≤ A ∧ A ≤ 1 ∧ w = ![A / 3, (1 - A) / 3, A / 3, (1 - A) / 3, A / 3, (1 - A) / 3])) ∧
    (∀ α : ℝ, 1 < α → ∀ w : Fin 6 → ℝ, (∀ j, 0 ≤ w j) → w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 1 →
      F_prism6 α w ≤ 2 * (1 + α) / 3 ∧
      (F_prism6 α w = 2 * (1 + α) / 3 ↔
        w = ![1 / 3, 0, 1 / 3, 0, 1 / 3, 0] ∨ w = ![0, 1 / 3, 0, 1 / 3, 0, 1 / 3])) ∧
    ((F_prism6 2 ![1 / 3, 0, 1 / 3, 0, 1 / 3, 0] - F_prism6 1 ![1 / 3, 0, 1 / 3, 0, 1 / 3, 0]) -
      (F_prism6 2 (fun _ => 1 / 6) - F_prism6 1 (fun _ => 1 / 6)) = 1 / 6) :=
  ⟨prism_m6_sos, prism_m6_lt1, prism_m6_eq1, prism_m6_gt1, by
    unfold F_prism6
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring⟩

/-- Adjacency quadratic form `A_mobius8 w = w^T A_{M_8} w` for the `m = 8` Möbius Ladder `M_8 = Cay(Z/8Z, {3, 4, 5})`. -/
noncomputable def A_mobius8 (w : Fin 8 → ℝ) : ℝ :=
  2 * (w 0 * w 4 + w 1 * w 5 + w 2 * w 6 + w 3 * w 7 +
       w 0 * w 3 + w 4 * w 7 + w 0 * w 5 + w 4 * w 1 +
       w 1 * w 6 + w 5 * w 2 + w 2 * w 7 + w 6 * w 3)

/-- `m = 8` Möbius Ladder (Wagner graph `M_8`) quadratic energy `F_mobius8 α w = 1 - ∑ w^2 + α A_mobius8 w`. -/
noncomputable def F_mobius8 (α : ℝ) (w : Fin 8 → ℝ) : ℝ :=
  1 - (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 + w 4 ^ 2 + w 5 ^ 2 + w 6 ^ 2 + w 7 ^ 2) +
    α * A_mobius8 w

private lemma mobius_m8_sos (w : Fin 8 → ℝ) (hw1 : ∑ j : Fin 8, w j = 1) :
    let p0 := w 0 + w 4; let p1 := w 1 + w 5; let p2 := w 2 + w 6; let p3 := w 3 + w 7
    let d0 := w 0 - w 4; let d1 := w 1 - w 5; let d2 := w 2 - w 6; let d3 := w 3 - w 7
    5 / 4 - F_mobius8 1 w =
      (1 / 4) * (p0 - p1 + p2 - p3) ^ 2 +
      (1 / 2) * (d0 + d1) ^ 2 + (1 / 2) * (d1 + d2) ^ 2 +
      (1 / 2) * (d2 + d3) ^ 2 + (1 / 2) * (d3 - d0) ^ 2 := by
  rw [Fin.sum_univ_eight] at hw1
  unfold F_mobius8 A_mobius8
  have hsq1 : (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7) ^ 2 = 1 := by rw [hw1]; norm_num
  linear_combination -(1 / 4 : ℝ) * hsq1

private lemma mobius_m8_mantel (w : Fin 8 → ℝ) (hnn : ∀ j, 0 ≤ w j) (hw1 : ∑ j : Fin 8, w j = 1) :
    A_mobius8 w ≤ 1 / 2 := by
  rw [Fin.sum_univ_eight] at hw1
  let deg : Fin 8 → ℝ := ![w 3 + w 4 + w 5, w 4 + w 5 + w 6, w 5 + w 6 + w 7, w 6 + w 7 + w 0,
                           w 7 + w 0 + w 1, w 0 + w 1 + w 2, w 1 + w 2 + w 3, w 2 + w 3 + w 4]
  have hE : A_mobius8 w = ∑ j : Fin 8, w j * deg j := by
    unfold A_mobius8; rw [Fin.sum_univ_eight]; dsimp [deg]; ring
  have h2sq : 2 * ∑ j : Fin 8, w j * (deg j) ^ 2 ≤ A_mobius8 w := by
    have hid : A_mobius8 w - 2 * ∑ j : Fin 8, w j * (deg j) ^ 2 =
        2 * (w 0 * w 4 * (1 - deg 0 - deg 4) + w 1 * w 5 * (1 - deg 1 - deg 5) +
             w 2 * w 6 * (1 - deg 2 - deg 6) + w 3 * w 7 * (1 - deg 3 - deg 7) +
             w 0 * w 3 * (1 - deg 0 - deg 3) + w 4 * w 7 * (1 - deg 4 - deg 7) +
             w 0 * w 5 * (1 - deg 0 - deg 5) + w 4 * w 1 * (1 - deg 4 - deg 1) +
             w 1 * w 6 * (1 - deg 1 - deg 6) + w 5 * w 2 * (1 - deg 5 - deg 2) +
             w 2 * w 7 * (1 - deg 2 - deg 7) + w 6 * w 3 * (1 - deg 6 - deg 3)) := by
      unfold A_mobius8; rw [Fin.sum_univ_eight]; dsimp [deg]; ring
    have he04 : 0 ≤ 1 - deg 0 - deg 4 := by dsimp [deg]; linarith [hnn 2, hnn 6]
    have he15 : 0 ≤ 1 - deg 1 - deg 5 := by dsimp [deg]; linarith [hnn 3, hnn 7]
    have he26 : 0 ≤ 1 - deg 2 - deg 6 := by dsimp [deg]; linarith [hnn 0, hnn 4]
    have he37 : 0 ≤ 1 - deg 3 - deg 7 := by dsimp [deg]; linarith [hnn 1, hnn 5]
    have he03 : 0 ≤ 1 - deg 0 - deg 3 := by dsimp [deg]; linarith [hnn 1, hnn 2]
    have he47 : 0 ≤ 1 - deg 4 - deg 7 := by dsimp [deg]; linarith [hnn 5, hnn 6]
    have he05 : 0 ≤ 1 - deg 0 - deg 5 := by dsimp [deg]; linarith [hnn 6, hnn 7]
    have he41 : 0 ≤ 1 - deg 4 - deg 1 := by dsimp [deg]; linarith [hnn 2, hnn 3]
    have he16 : 0 ≤ 1 - deg 1 - deg 6 := by dsimp [deg]; linarith [hnn 0, hnn 7]
    have he52 : 0 ≤ 1 - deg 5 - deg 2 := by dsimp [deg]; linarith [hnn 3, hnn 4]
    have he27 : 0 ≤ 1 - deg 2 - deg 7 := by dsimp [deg]; linarith [hnn 0, hnn 1]
    have he63 : 0 ≤ 1 - deg 6 - deg 3 := by dsimp [deg]; linarith [hnn 4, hnn 5]
    have hnn_sum : 0 ≤ A_mobius8 w - 2 * ∑ j : Fin 8, w j * (deg j) ^ 2 := by
      rw [hid]
      have := hnn 0; have := hnn 1; have := hnn 2; have := hnn 3
      have := hnn 4; have := hnn 5; have := hnn 6; have := hnn 7
      positivity
    linarith
  have hCS : (A_mobius8 w) ^ 2 ≤ (∑ j : Fin 8, w j) * (∑ j : Fin 8, w j * (deg j) ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : Fin 8 => Real.sqrt (w j)) (fun j : Fin 8 => Real.sqrt (w j) * deg j)
    have hL : ∑ j : Fin 8, Real.sqrt (w j) * (Real.sqrt (w j) * deg j) = A_mobius8 w := by
      rw [hE]; refine Finset.sum_congr rfl fun j _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (hnn j)]
    have hR1 : ∑ j : Fin 8, (Real.sqrt (w j)) ^ 2 = ∑ j : Fin 8, w j :=
      Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hnn j)
    have hR2 : ∑ j : Fin 8, (Real.sqrt (w j) * deg j) ^ 2 = ∑ j : Fin 8, w j * (deg j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hnn j)]
    rwa [hL, hR1, hR2] at h1
  have hE_nn : 0 ≤ A_mobius8 w := by
    unfold A_mobius8
    have := hnn 0; have := hnn 1; have := hnn 2; have := hnn 3
    have := hnn 4; have := hnn 5; have := hnn 6; have := hnn 7
    positivity
  rw [Fin.sum_univ_eight, hw1, one_mul] at hCS
  nlinarith

private lemma mobius_m8_ker (w : Fin 8 → ℝ) (hw1 : ∑ j : Fin 8, w j = 1) :
    5 / 4 - F_mobius8 1 w ≥ 0 ∧
    (F_mobius8 1 w = 5 / 4 ↔
      ∃ a b : ℝ, w = ![a, b, 1 / 4 - a, 1 / 4 - b, a, b, 1 / 4 - a, 1 / 4 - b]) := by
  have hid := mobius_m8_sos w hw1; dsimp only at hid
  have hnn_sos : 0 ≤ 5 / 4 - F_mobius8 1 w := by rw [hid]; positivity
  refine ⟨hnn_sos, ⟨fun heq => ?_, ?_⟩⟩
  · have hz : (1 / 4) * ((w 0 + w 4) - (w 1 + w 5) + (w 2 + w 6) - (w 3 + w 7)) ^ 2 +
        (1 / 2) * ((w 0 - w 4) + (w 1 - w 5)) ^ 2 + (1 / 2) * ((w 1 - w 5) + (w 2 - w 6)) ^ 2 +
        (1 / 2) * ((w 2 - w 6) + (w 3 - w 7)) ^ 2 + (1 / 2) * ((w 3 - w 7) - (w 0 - w 4)) ^ 2 = 0 := by linarith
    have hs0 : 0 ≤ ((w 0 + w 4) - (w 1 + w 5) + (w 2 + w 6) - (w 3 + w 7)) ^ 2 := sq_nonneg _
    have hs1 : 0 ≤ ((w 0 - w 4) + (w 1 - w 5)) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ ((w 1 - w 5) + (w 2 - w 6)) ^ 2 := sq_nonneg _
    have hs3 : 0 ≤ ((w 2 - w 6) + (w 3 - w 7)) ^ 2 := sq_nonneg _
    have hs4 : 0 ≤ ((w 3 - w 7) - (w 0 - w 4)) ^ 2 := sq_nonneg _
    have hp0 : (w 0 + w 4) - (w 1 + w 5) + (w 2 + w 6) - (w 3 + w 7) = 0 :=
      sq_eq_zero_iff.mp (by linarith)
    have hd01 : (w 0 - w 4) + (w 1 - w 5) = 0 := sq_eq_zero_iff.mp (by linarith)
    have hd12 : (w 1 - w 5) + (w 2 - w 6) = 0 := sq_eq_zero_iff.mp (by linarith)
    have hd23 : (w 2 - w 6) + (w 3 - w 7) = 0 := sq_eq_zero_iff.mp (by linarith)
    have hd30 : (w 3 - w 7) - (w 0 - w 4) = 0 := sq_eq_zero_iff.mp (by linarith)
    rw [Fin.sum_univ_eight] at hw1
    refine ⟨w 0, w 1, ?_⟩
    ext j; fin_cases j <;> simp <;> linarith
  · rintro ⟨a, b, rfl⟩
    unfold F_mobius8 A_mobius8
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

private lemma mobius_m8_gt1 (α : ℝ) (hα1 : 1 < α) (w : Fin 8 → ℝ)
    (hnn : ∀ j, 0 ≤ w j) (hw1 : ∑ j : Fin 8, w j = 1) :
    F_mobius8 α w ≤ (3 + 2 * α) / 4 ∧
    (F_mobius8 α w = (3 + 2 * α) / 4 ↔
      w = ![1 / 4, 1 / 4, 0, 0, 1 / 4, 1 / 4, 0, 0] ∨
      w = ![1 / 4, 0, 0, 1 / 4, 1 / 4, 0, 0, 1 / 4] ∨
      w = ![0, 1 / 4, 1 / 4, 0, 0, 1 / 4, 1 / 4, 0] ∨
      w = ![0, 0, 1 / 4, 1 / 4, 0, 0, 1 / 4, 1 / 4]) := by
  have hM1 := (mobius_m8_ker w hw1).1
  have hA := mobius_m8_mantel w hnn hw1
  have hdecomp : (3 + 2 * α) / 4 - F_mobius8 α w =
      (5 / 4 - F_mobius8 1 w) + (α - 1) * (1 / 2 - A_mobius8 w) := by
    unfold F_mobius8; ring
  have hterm2_nn : 0 ≤ (α - 1) * (1 / 2 - A_mobius8 w) := mul_nonneg (by linarith) (by linarith)
  refine ⟨by linarith, ⟨fun heq => ?_, ?_⟩⟩
  · have hF1 : F_mobius8 1 w = 5 / 4 := by linarith
    have hterm2_0 : (α - 1) * (1 / 2 - A_mobius8 w) = 0 := by linarith
    have hA_eq : A_mobius8 w = 1 / 2 := by
      have := (mul_eq_zero.mp hterm2_0).resolve_left (by linarith)
      linarith
    obtain ⟨a, b, rfl⟩ := (mobius_m8_ker w hw1).2.mp hF1
    have ha0 : 0 ≤ a := by have := hnn 0; simpa using this
    have ha4 : a ≤ 1 / 4 := by have := hnn 2; simp at this; linarith
    have hb0 : 0 ≤ b := by have := hnn 1; simpa using this
    have hb4 : b ≤ 1 / 4 := by have := hnn 3; simp at this; linarith
    have hA_id : 1 / 2 - A_mobius8 ![a, b, 1 / 4 - a, 1 / 4 - b, a, b, 1 / 4 - a, 1 / 4 - b] =
        4 * (a * (1 / 4 - a) + b * (1 / 4 - b)) := by
      unfold A_mobius8; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hab0 : a * (1 / 4 - a) + b * (1 / 4 - b) = 0 := by linarith
    have hpa : 0 ≤ a * (1 / 4 - a) := mul_nonneg ha0 (by linarith)
    have hpb : 0 ≤ b * (1 / 4 - b) := mul_nonneg hb0 (by linarith)
    have ha_prod : a * (1 / 4 - a) = 0 := by linarith
    have hb_prod : b * (1 / 4 - b) = 0 := by linarith
    rcases mul_eq_zero.mp ha_prod with rfl | ha1 <;> rcases mul_eq_zero.mp hb_prod with rfl | hb1
    · right; right; right; ext j; fin_cases j <;> norm_num
    · right; right; left
      have hb : b = 1 / 4 := by linarith
      subst hb; ext j; fin_cases j <;> norm_num
    · right; left
      have ha : a = 1 / 4 := by linarith
      subst ha; ext j; fin_cases j <;> norm_num
    · left
      have ha : a = 1 / 4 := by linarith
      have hb : b = 1 / 4 := by linarith
      subst ha; subst hb; ext j; fin_cases j <;> norm_num
  · rintro (rfl | rfl | rfl | rfl) <;>
      (unfold F_mobius8 A_mobius8; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)

/-- **Theorem T02-C7 (Exact All-`α` Phase Diagram of the `m = 8` Möbius Ladder `M_8` via 5-Square Rational SOS + 5-Line Weighted Mantel)**:
    (1) Exact rational 5-square SOS certificate `5/4 - F_mobius8 1 w ≥ 0` (ZERO `√2`, ZERO `Matrix.Spectrum`!);
    (2) Exact triangle-free weighted Mantel bound `A_mobius8 w ≤ 1/2` for all `w ∈ Δ_8`;
    (3) `0 < α < 1`: unique global max `1/8` (regular octagon), value `(7 + 3α) / 8`;
    (4) `α = 1`: exact 2D coexistence square `{(a, b, 1/4-a, 1/4-b, a, b, 1/4-a, 1/4-b) : a, b ∈ [0, 1/4]}`, value `5/4`;
    (5) `α > 1`: global max `(3 + 2α) / 4`, attained iff `w` is one of the 4 uniform 4-cycles `C_4 ⊂ M_8`;
    (6) Exact latent-heat slope jump at `α = 1`: `1/2 - 3/8 = 1/8`! -/
theorem mobius_m8_exact_phase_diagram :
    (∀ w : Fin 8 → ℝ, ∑ j : Fin 8, w j = 1 →
      let p0 := w 0 + w 4; let p1 := w 1 + w 5; let p2 := w 2 + w 6; let p3 := w 3 + w 7
      let d0 := w 0 - w 4; let d1 := w 1 - w 5; let d2 := w 2 - w 6; let d3 := w 3 - w 7
      5 / 4 - F_mobius8 1 w =
        (1 / 4) * (p0 - p1 + p2 - p3) ^ 2 +
        (1 / 2) * (d0 + d1) ^ 2 + (1 / 2) * (d1 + d2) ^ 2 +
        (1 / 2) * (d2 + d3) ^ 2 + (1 / 2) * (d3 - d0) ^ 2) ∧
    (∀ w : Fin 8 → ℝ, (∀ j, 0 ≤ w j) → ∑ j : Fin 8, w j = 1 → A_mobius8 w ≤ 1 / 2) ∧
    (∀ α : ℝ, 0 < α → α < 1 → ∀ w : Fin 8 → ℝ, ∑ j : Fin 8, w j = 1 →
      F_mobius8 α w ≤ (7 + 3 * α) / 8 ∧
      (F_mobius8 α w = (7 + 3 * α) / 8 ↔ w = fun _ => 1 / 8)) ∧
    (∀ w : Fin 8 → ℝ, (∀ j, 0 ≤ w j) → ∑ j : Fin 8, w j = 1 →
      F_mobius8 1 w ≤ 5 / 4 ∧
      (F_mobius8 1 w = 5 / 4 ↔
        ∃ a b : ℝ, 0 ≤ a ∧ a ≤ 1 / 4 ∧ 0 ≤ b ∧ b ≤ 1 / 4 ∧
          w = ![a, b, 1 / 4 - a, 1 / 4 - b, a, b, 1 / 4 - a, 1 / 4 - b])) ∧
    (∀ α : ℝ, 1 < α → ∀ w : Fin 8 → ℝ, (∀ j, 0 ≤ w j) → ∑ j : Fin 8, w j = 1 →
      F_mobius8 α w ≤ (3 + 2 * α) / 4 ∧
      (F_mobius8 α w = (3 + 2 * α) / 4 ↔
        w = ![1 / 4, 1 / 4, 0, 0, 1 / 4, 1 / 4, 0, 0] ∨
        w = ![1 / 4, 0, 0, 1 / 4, 1 / 4, 0, 0, 1 / 4] ∨
        w = ![0, 1 / 4, 1 / 4, 0, 0, 1 / 4, 1 / 4, 0] ∨
        w = ![0, 0, 1 / 4, 1 / 4, 0, 0, 1 / 4, 1 / 4])) ∧
    (A_mobius8 ![1 / 4, 1 / 4, 0, 0, 1 / 4, 1 / 4, 0, 0] - A_mobius8 (fun _ => 1 / 8) = 1 / 8) := by
  refine ⟨mobius_m8_sos, mobius_m8_mantel, ?_, ?_, mobius_m8_gt1, ?_⟩
  · -- (3) `0 < α < 1`: exact affine interpolation `(1 - α) ∑(w_j - 1/8)^2 + α (5/4 - F_mobius8 1 w)`!
    intro α hα0 hα1 w hw1
    have haff : (7 + 3 * α) / 8 - F_mobius8 α w =
        (1 - α) * (∑ j : Fin 8, (w j - 1 / 8) ^ 2) + α * (5 / 4 - F_mobius8 1 w) := by
      unfold F_mobius8 A_mobius8
      rw [Fin.sum_univ_eight]
      rw [Fin.sum_univ_eight] at hw1
      linear_combination (1 - α) * (1 / 4 : ℝ) * hw1
    have h1 := (mobius_m8_ker w hw1).1
    have hsq_nn : 0 ≤ ∑ j : Fin 8, (w j - 1 / 8) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hterm1_nn : 0 ≤ (1 - α) * (∑ j : Fin 8, (w j - 1 / 8) ^ 2) := mul_nonneg (by linarith) hsq_nn
    have hterm2_nn : 0 ≤ α * (5 / 4 - F_mobius8 1 w) := mul_nonneg (by linarith) h1
    refine ⟨by linarith, ⟨fun heq => ?_, fun h => by
      rw [h]; unfold F_mobius8 A_mobius8; ring⟩⟩
    have hmul0 : (1 - α) * (∑ j : Fin 8, (w j - 1 / 8) ^ 2) = 0 := by linarith
    have hsq0 : ∑ j : Fin 8, (w j - 1 / 8) ^ 2 = 0 := (mul_eq_zero.mp hmul0).resolve_left (by linarith)
    ext j
    have hj := sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsq0 j (Finset.mem_univ _))
    linarith
  · -- (4) `α = 1`: exact 2D coexistence square!
    intro w hnn hw1
    have hk := mobius_m8_ker w hw1
    refine ⟨by linarith [hk.1], ⟨fun heq => ?_, fun ⟨a, b, _, _, _, _, hw⟩ => hk.2.mpr ⟨a, b, hw⟩⟩⟩
    obtain ⟨a, b, rfl⟩ := hk.2.mp heq
    have h0 := hnn 0; simp at h0
    have h1 := hnn 1; simp at h1
    have h2 := hnn 2; simp at h2
    have h3 := hnn 3; simp at h3
    exact ⟨a, b, h0, by linarith, h1, by linarith, rfl⟩
  · unfold A_mobius8
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

end TheoremataNoctis.T02
