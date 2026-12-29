import Mathlib.Topology.Order.IntermediateValue
import TheoremataNoctis.T01_TwoThresholdSSB

/-!
# Theoremata Noctis — T01 Complete Extension (`T01_CompleteExt`)
## Closing BOTH Open Analytic Extensions of `T01` with `0 sorry`

This module upgrades `T01` to complete publication-grade closure across ALL `N ∈ ℕ`:

### Part A — Full General Odd `N = 2k - 1` (`∀ k ≥ 1`, `∀ α ≥ 1`) on `P([0, 1])`
1. **`Q_tri_odd_le_Q_red6`**: Exact mirror-pairing reduction collapsing `4k` variables on `G_{2k-1}(α)`
   (all `2(k-1)` tail vertices included!) into a universal `6`-variable quadratic form
   `Q_red6 k α A0 B0 a b TL TR` for ALL `k ≥ 1`, `α ≥ 1`, `p, q ≥ 0`.
2. **`Q_red6_sym_identity` / `Q_red6_asym_identity`**: Exact `0`-residual even/odd block-diagonal
   SOS + nonnegative monomial identities proving:
   - `Q_tri (2r + 1) α p q ≤ V_sym (r + 1) α * S^2` for `1 ≤ α ≤ α_crit (r + 1)`;
   - `Q_tri (2r + 1) α p q ≤ V_asym (r + 1) α * S^2` for `α ≥ α_crit (r + 1)`;
   - `Q_tri (2r + 1) α p p ≤ V_sym (r + 1) α * (2 ∑ p)^2` for ALL `α ≥ 1` (strict SSB!).
3. **`continuous_odd_metallic_ratio_ssb`**: Complete continuous Borel probability measure phase
   diagram & strict spontaneous symmetry breaking at `α_crit (r + 1) = (1 + √(1 + 4/(r+1))) / 2`
   for EVERY odd `N = 2r + 1` (`r ≥ 0`) and EVERY `α ≥ 1`!

### Part B — Full Even `N = 2r` Global Reflection-Symmetric Supremum Down to `1/φ` & Exact Re-Entrant SSB
4. **`φ_inv` & `Q_tri_even_sym_all_le`**: Via the exact `θ = α` tail-splitting map, for EVERY `r ≥ 1`,
   EVERY `α ∈ [1/φ, 1)` (where `1/φ = (√5 - 1)/2`), and EVERY nonnegative `p : Fin (2r + 1) → ℝ`
   (NO support restriction whatsoever!), `Q_tri (2r) α p p ≤ V_even_sym_ext (r + 1) α * (2 ∑ p)^2`!
5. **`continuous_even_full_symmetric_sup`**: For EVERY even `N = 2r` (`r ≥ 1`) and EVERY `α ∈ [1/φ, 1)`,
   the exact supremum of `twoThresholdEnergy s t α μ` over ALL reflection-symmetric Borel probability
   measures `μ ∈ P([0, 1])` equals `V_even_sym_ext (r + 1) α`!
6. **`reentrant_exact_root_exists_unique` & `continuous_even_exact_reentrant_ssb`**: For EVERY `r ≥ 3`
   (`m = r + 1 ≥ 4`, `N = 2r ≥ 6`), `reentrantCubic m` has a UNIQUE root `α_re ∈ (1/φ, 1)` (satisfying
   `1/φ < α_re < 1 - 1/(6m)` and `α_re < 1/φ + 2/(m - 2)` for `m ≥ 8`, so `α_re(m) → 1/φ`), and:
   - For EVERY `α ∈ (α_re, 1)`: EVERY reflection-symmetric Borel probability measure on `[0, 1]`
     satisfies `I_{s,t,α}(μ) ≤ V_even_sym_ext m α < V_even_asym_ext m α = I_{s,t,α}(μ_asym)`!
   - For EVERY `α ∈ [1/φ, α_re]`: `V_even_asym_ext m α ≤ V_even_sym_ext m α = sup_{sym} I_{s,t,α}(μ)`.
-/

namespace TheoremataNoctis.T01

open MeasureTheory
open scoped BigOperators ENNReal Classical

/-! =========================================================================
    PART A: FULL GENERAL ODD `N = 2r + 1` (`k = r + 1 ≥ 1`, `α ≥ 1`)
    ========================================================================= -/

/-- Universal 6-variable reduced quadratic form `Q_red6(k, α; A0, B0, a, b, TL, TR)` obtained by
    pairing tail vertices `(p_{k+s}, q_{k-s})` and `(q_{k+s}, p_{k-s})` while keeping `2α L R`
    and `2α (a + TL)(b + TR)` exact. -/
noncomputable def Q_red6 (k : ℕ) (α A0 B0 a b TL TR : ℝ) : ℝ :=
  (A0 + B0 + a + b + TL + TR) ^ 2
    - ((A0 + TR) ^ 2 + (B0 + TL) ^ 2) / (k : ℝ)
    - a ^ 2 - b ^ 2
    + 2 * α * (A0 * B0 + A0 * (b + TR) + B0 * (a + TL))

/-- **Exact 6-Variable Identity for Odd Phase 1 (`1 ≤ α ≤ α_crit k`, ALL `k ≥ 1`)**:
    Completely block-diagonal in even `(u, v, w)` and odd `(du, dv, dw)` coordinates! -/
theorem Q_red6_sym_identity (k : ℕ) (hk : 1 ≤ k) (α : ℝ) (hα : 0 ≤ α)
    (A0 B0 a b TL TR : ℝ) :
    let u := A0 + B0; let v := a + b; let w := TL + TR
    let du := A0 - B0; let dv := a - b; let dw := TL - TR
    let Ds := (k : ℝ) * α + (k : ℝ) + 1
    2 * (k : ℝ) * ((k : ℝ) * α + 1) * Ds *
        (V_sym k α * (u + v + w) ^ 2 - Q_red6 k α A0 B0 a b TL TR) =
      ((k : ℝ) * α + 1) * (u + w - (k : ℝ) * (α + 1) * v) ^ 2 +
      Ds * (((k : ℝ) * α + 1) * du + (k : ℝ) * α * dv + ((k : ℝ) * α - 1) * dw) ^ 2 +
      (k : ℝ) * (1 + (k : ℝ) * α - (k : ℝ) * α ^ 2) * Ds * dv ^ 2 +
      4 * (k : ℝ) * α * Ds * dw ^ 2 +
      4 * (k : ℝ) * α * ((k : ℝ) * α + 1) * Ds * (TL * TR) +
      4 * (k : ℝ) * α * ((k : ℝ) * α - 1) * Ds * (a * TR + b * TL) +
      4 * (k : ℝ) * α * Ds * (v * w) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hDs : (0 : ℝ) < (k : ℝ) * α + (k : ℝ) + 1 := by positivity
  dsimp only
  unfold V_sym Q_red6
  field_simp [hkpos.ne', hDs.ne']
  ring

/-- **Exact 6-Variable Identity for Odd Phase 2 (`α ≥ α_crit k`, ALL `k ≥ 1`)**:
    Completely block-diagonal in even `(u, v, w)` and odd `(du, dv, dw)` coordinates! -/
theorem Q_red6_asym_identity (k : ℕ) (hk : 1 ≤ k) (α : ℝ) (hα : 0 ≤ α)
    (A0 B0 a b TL TR : ℝ) :
    let u := A0 + B0; let v := a + b; let w := TL + TR
    let du := A0 - B0; let dv := a - b; let dw := TL - TR
    let Da := 2 * (k : ℝ) * ((k : ℝ) + 1) * α + 2 * (k : ℝ) + 1
    2 * (k : ℝ) * ((k : ℝ) * α + 1) * Da *
        (V_asym k α * (u + v + w) ^ 2 - Q_red6 k α A0 B0 a b TL TR) =
      (((k : ℝ) * α + 1) * (u + w) - (k : ℝ) * (2 * (k : ℝ) * α + α + 2) * v) ^ 2 +
      Da * (((k : ℝ) * α + 1) * du + (k : ℝ) * α * dv + ((k : ℝ) * α - 1) * dw) ^ 2 +
      4 * (k : ℝ) * ((k : ℝ) * α ^ 2 - (k : ℝ) * α - 1) * Da * (a * b) +
      4 * (k : ℝ) * α * Da * dw ^ 2 +
      4 * (k : ℝ) * α * ((k : ℝ) * α + 1) * Da * (TL * TR) +
      4 * (k : ℝ) * α * ((k : ℝ) * α - 1) * Da * (a * TR + b * TL) +
      4 * (k : ℝ) * α * Da * (v * w) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hDa : (0 : ℝ) < 2 * (k : ℝ) * ((k : ℝ) + 1) * α + 2 * (k : ℝ) + 1 := by positivity
  dsimp only
  unfold V_asym Q_red6
  field_simp [hkpos.ne', hDa.ne']
  ring

/-- Upper bound for `Q_red6` in Odd Phase 1 (`1 ≤ α ≤ α_crit k`, ALL `k ≥ 1`, nonnegative inputs). -/
theorem Q_red6_sym_le (k : ℕ) (hk : 1 ≤ k) (α : ℝ) (hα1 : 1 ≤ α) (hαc : α ≤ α_crit k)
    (A0 B0 a b TL TR : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hTL : 0 ≤ TL) (hTR : 0 ≤ TR) :
    Q_red6 k α A0 B0 a b TL TR ≤ V_sym k α * (A0 + B0 + a + b + TL + TR) ^ 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hα0 : 0 ≤ α := by linarith
  have hka1 : 0 ≤ (k : ℝ) * α - 1 := by nlinarith
  have hq : 0 ≤ 1 + (k : ℝ) * α - (k : ℝ) * α ^ 2 := by
    linarith [(quad_sign_iff_α_crit k hk α hα0).1.mpr hαc]
  have hid := Q_red6_sym_identity k hk α hα0 A0 B0 a b TL TR
  dsimp only at hid
  have hDs : 0 < (k : ℝ) * α + (k : ℝ) + 1 := by positivity
  have hpref : 0 < 2 * (k : ℝ) * ((k : ℝ) * α + 1) * ((k : ℝ) * α + (k : ℝ) + 1) := by positivity
  have hS_eq : A0 + B0 + (a + b) + (TL + TR) = A0 + B0 + a + b + TL + TR := by ring
  have hprod : 0 ≤ 2 * (k : ℝ) * ((k : ℝ) * α + 1) * ((k : ℝ) * α + (k : ℝ) + 1) *
      (V_sym k α * (A0 + B0 + a + b + TL + TR) ^ 2 - Q_red6 k α A0 B0 a b TL TR) := by
    rw [← hS_eq, hid]
    positivity
  have hsub := nonneg_of_mul_nonneg_right hprod hpref
  linarith

/-- Upper bound for `Q_red6` in Odd Phase 2 (`α ≥ α_crit k`, ALL `k ≥ 1`, nonnegative inputs). -/
theorem Q_red6_asym_le (k : ℕ) (hk : 1 ≤ k) (α : ℝ) (hαc : α_crit k ≤ α)
    (A0 B0 a b TL TR : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hTL : 0 ≤ TL) (hTR : 0 ≤ TR) :
    Q_red6 k α A0 B0 a b TL TR ≤ V_asym k α * (A0 + B0 + a + b + TL + TR) ^ 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hα1 : 1 < α := lt_of_lt_of_le (α_crit_gt_one k hk) hαc
  have hα0 : 0 ≤ α := by linarith
  have hka1 : 0 ≤ (k : ℝ) * α - 1 := by nlinarith
  have hq : 0 ≤ (k : ℝ) * α ^ 2 - (k : ℝ) * α - 1 := (quad_sign_iff_α_crit k hk α hα0).2.mpr hαc
  have hid := Q_red6_asym_identity k hk α hα0 A0 B0 a b TL TR
  dsimp only at hid
  have hDa : 0 < 2 * (k : ℝ) * ((k : ℝ) + 1) * α + 2 * (k : ℝ) + 1 := by positivity
  have hpref : 0 < 2 * (k : ℝ) * ((k : ℝ) * α + 1) * (2 * (k : ℝ) * ((k : ℝ) + 1) * α + 2 * (k : ℝ) + 1) := by
    positivity
  have hS_eq : A0 + B0 + (a + b) + (TL + TR) = A0 + B0 + a + b + TL + TR := by ring
  have hprod : 0 ≤ 2 * (k : ℝ) * ((k : ℝ) * α + 1) * (2 * (k : ℝ) * ((k : ℝ) + 1) * α + 2 * (k : ℝ) + 1) *
      (V_asym k α * (A0 + B0 + a + b + TL + TR) ^ 2 - Q_red6 k α A0 B0 a b TL TR) := by
    rw [← hS_eq, hid]
    positivity
  have hsub := nonneg_of_mul_nonneg_right hprod hpref
  linarith

/-- Symmetric upper bound for `Q_red6` at ALL `α ≥ 1` (even when `α > α_crit k`!):
    setting `A0 = B0, a = b, TL = TR` kills `dv = 0`, proving `Q_red6 ≤ V_sym k α * S^2` universally! -/
theorem Q_red6_symmetric_le (k : ℕ) (hk : 1 ≤ k) (α : ℝ) (hα1 : 1 ≤ α)
    (A0 a TL : ℝ) (ha : 0 ≤ a) (hTL : 0 ≤ TL) :
    Q_red6 k α A0 A0 a a TL TL ≤ V_sym k α * (2 * (A0 + a + TL)) ^ 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hα0 : 0 ≤ α := by linarith
  have hka1 : 0 ≤ (k : ℝ) * α - 1 := by nlinarith
  have hid := Q_red6_sym_identity k hk α hα0 A0 A0 a a TL TL
  dsimp only at hid
  have hS_eq : A0 + A0 + (a + a) + (TL + TL) = 2 * (A0 + a + TL) := by ring
  have hDs : 0 < (k : ℝ) * α + (k : ℝ) + 1 := by positivity
  have hpref : 0 < 2 * (k : ℝ) * ((k : ℝ) * α + 1) * ((k : ℝ) * α + (k : ℝ) + 1) := by positivity
  have hprod : 0 ≤ 2 * (k : ℝ) * ((k : ℝ) * α + 1) * ((k : ℝ) * α + (k : ℝ) + 1) *
      (V_sym k α * (2 * (A0 + a + TL)) ^ 2 - Q_red6 k α A0 A0 a a TL TL) := by
    rw [← hS_eq, hid, sub_self, sub_self, sub_self]
    simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
    positivity
  have hsub := nonneg_of_mul_nonneg_right hprod hpref
  linarith

/-- **Master Mirror-Pairing Collapse for General Odd `N = 2r + 1` (`k = r + 1 ≥ 1`, `α ≥ 1`)**:
    Eliminates ALL `2r` tail vertices simultaneously by pairing `(p_i, q_{2r+2-i})` and
    `(q_j, p_{2r+2-j})` for `1 ≤ i, j ≤ r`, yielding `Q_tri (2r + 1) α p q ≤ Q_red6 (r + 1) α ...`! -/
theorem Q_tri_odd_le_Q_red6 (r : ℕ) (α : ℝ) (hα : 1 ≤ α)
    (p q : Fin (2 * r + 2) → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) :
    let A0 : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1), p i
    let B0 : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 2) => j.val < r + 1), q j
    let av : ℝ := p ⟨r + 1, by omega⟩
    let bv : ℝ := q ⟨r + 1, by omega⟩
    let TL : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => r + 1 < i.val), p i
    let TR : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 2) => r + 1 < j.val), q j
    (A0 + av + TL = ∑ i : Fin (2 * r + 2), p i) ∧
    (B0 + bv + TR = ∑ j : Fin (2 * r + 2), q j) ∧
    (0 ≤ A0) ∧ (0 ≤ B0) ∧ (0 ≤ av) ∧ (0 ≤ bv) ∧ (0 ≤ TL) ∧ (0 ≤ TR) ∧
    Q_tri (2 * r + 1) α p q ≤ Q_red6 (r + 1) α A0 B0 av bv TL TR := by
  intro A0 B0 av bv TL TR
  have hk_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
  let idxK : Fin (2 * r + 2) := ⟨r + 1, by omega⟩
  -- Helper: split any sum over `Fin (2r + 2)` into `{< r+1}`, `{r+1}`, `{> r+1}`:
  have hsplit3 : ∀ g : Fin (2 * r + 2) → ℝ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1), g i) +
      g idxK +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => r + 1 < i.val), g i) =
      ∑ i : Fin (2 * r + 2), g i := by
    intro g
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * r + 2) => i.val < r + 1) g]
    have hrest :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => ¬ i.val < r + 1), g i =
        g idxK + ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => r + 1 < i.val), g i := by
      have hmem : idxK ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => ¬ i.val < r + 1) := by
        simp [idxK]
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hne, hge⟩
        have hne' : i.val ≠ r + 1 := fun h => hne (Fin.ext h)
        omega
      · intro hgt
        exact ⟨fun h => by have := congrArg Fin.val h; dsimp [idxK] at this; omega, by omega⟩
    linarith
  have hL_eq : A0 + av + TL = ∑ i : Fin (2 * r + 2), p i := hsplit3 p
  have hR_eq : B0 + bv + TR = ∑ j : Fin (2 * r + 2), q j := hsplit3 q
  have hA0 : 0 ≤ A0 := Finset.sum_nonneg fun i _ => hp i
  have hB0 : 0 ≤ B0 := Finset.sum_nonneg fun j _ => hq j
  have hav : 0 ≤ av := hp idxK
  have hbv : 0 ≤ bv := hq idxK
  have hTL : 0 ≤ TL := Finset.sum_nonneg fun i _ => hp i
  have hTR : 0 ≤ TR := Finset.sum_nonneg fun j _ => hq j
  refine ⟨hL_eq, hR_eq, hA0, hB0, hav, hbv, hTL, hTR, ?_⟩
  -- Construct `f, g : Fin (r + 1) → ℝ` with `∑ f = A0 + TR` and `∑ g = B0 + TL`:
  let f : Fin (r + 1) → ℝ := fun idx =>
    if h0 : idx.val = 0 then p ⟨0, by omega⟩
    else p ⟨idx.val, by omega⟩ + q ⟨2 * r + 2 - idx.val, by omega⟩
  let g : Fin (r + 1) → ℝ := fun idx =>
    if h0 : idx.val = 0 then q ⟨0, by omega⟩
    else q ⟨idx.val, by omega⟩ + p ⟨2 * r + 2 - idx.val, by omega⟩
  -- Helper bijection for `{1, ..., r}` ↔ `{r + 2, ..., 2r + 1}` via `idx ↦ 2r + 2 - idx`:
  have htail_bij : ∀ u : Fin (2 * r + 2) → ℝ,
      ∑ idx : Fin (r + 1), (if h0 : idx.val = 0 then (0 : ℝ) else u ⟨2 * r + 2 - idx.val, by omega⟩) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 2) => r + 1 < j.val), u j := by
    intro u
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun idx : Fin (r + 1) => idx.val = 0)]
    have h0_sum : ∑ idx ∈ Finset.univ.filter (fun idx : Fin (r + 1) => idx.val = 0),
        (if h0 : idx.val = 0 then (0 : ℝ) else u ⟨2 * r + 2 - idx.val, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun idx hi => by simp [(Finset.mem_filter.mp hi).2]
    rw [h0_sum, zero_add]
    refine Finset.sum_bij
      (fun idx hidx => (⟨2 * r + 2 - idx.val, by have := (Finset.mem_filter.mp hidx).2; omega⟩ : Fin (2 * r + 2)))
      ?_ ?_ ?_ ?_
    · intro idx hidx
      have hne : idx.val ≠ 0 := (Finset.mem_filter.mp hidx).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro idx₁ h₁ idx₂ h₂ heq
      have h1 : idx₁.val ≠ 0 := (Finset.mem_filter.mp h₁).2
      have h2 : idx₂.val ≠ 0 := (Finset.mem_filter.mp h₂).2
      have hv : 2 * r + 2 - idx₁.val = 2 * r + 2 - idx₂.val := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro j hj
      have hjgt : r + 1 < j.val := (Finset.mem_filter.mp hj).2
      refine ⟨⟨2 * r + 2 - j.val, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · ext; dsimp; omega
    · intro idx hidx
      have hne : idx.val ≠ 0 := (Finset.mem_filter.mp hidx).2
      simp [hne]
  -- Helper bijection for core `{0, ..., r}`:
  have hcore_bij : ∀ u : Fin (2 * r + 2) → ℝ,
      ∑ idx : Fin (r + 1), u ⟨idx.val, by omega⟩ =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1), u i := by
    intro u
    refine Finset.sum_bij (fun idx _ => (⟨idx.val, by omega⟩ : Fin (2 * r + 2))) ?_ ?_ ?_ ?_
    · intro idx _; simp; omega
    · intro idx₁ _ idx₂ _ heq; exact Fin.ext (congrArg (fun x : Fin (2 * r + 2) => x.val) heq)
    · intro i hi; exact ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro _ _; rfl
  have hsum_f : ∑ idx : Fin (r + 1), f idx = A0 + TR := by
    have hsplit_f : ∀ idx : Fin (r + 1),
        f idx = p ⟨idx.val, by omega⟩ +
                (if h0 : idx.val = 0 then (0 : ℝ) else q ⟨2 * r + 2 - idx.val, by omega⟩) := by
      intro idx; dsimp [f]
      by_cases h0 : idx.val = 0
      · simp [h0]
      · simp [h0]
    simp_rw [hsplit_f, Finset.sum_add_distrib]
    rw [hcore_bij p, htail_bij q]
  have hsum_g : ∑ idx : Fin (r + 1), g idx = B0 + TL := by
    have hsplit_g : ∀ idx : Fin (r + 1),
        g idx = q ⟨idx.val, by omega⟩ +
                (if h0 : idx.val = 0 then (0 : ℝ) else p ⟨2 * r + 2 - idx.val, by omega⟩) := by
      intro idx; dsimp [g]
      by_cases h0 : idx.val = 0
      · simp [h0]
      · simp [h0]
    simp_rw [hsplit_g, Finset.sum_add_distrib]
    rw [hcore_bij q, htail_bij p]
  have hsq_f : ∑ idx : Fin (r + 1), (f idx) ^ 2 =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1), (p i) ^ 2) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 2) => r + 1 < j.val), (q j) ^ 2) +
      2 * ∑ idx : Fin (r + 1),
        (if h0 : idx.val = 0 then (0 : ℝ) else p ⟨idx.val, by omega⟩ * q ⟨2 * r + 2 - idx.val, by omega⟩) := by
    have hsplit_sq : ∀ idx : Fin (r + 1),
        (f idx) ^ 2 = (p ⟨idx.val, by omega⟩) ^ 2 +
          (if h0 : idx.val = 0 then (0 : ℝ) else (q ⟨2 * r + 2 - idx.val, by omega⟩) ^ 2) +
          2 * (if h0 : idx.val = 0 then (0 : ℝ) else p ⟨idx.val, by omega⟩ * q ⟨2 * r + 2 - idx.val, by omega⟩) := by
      intro idx; dsimp [f]
      by_cases h0 : idx.val = 0
      · simp [h0]
      · simp only [h0, ↓reduceDIte]; ring
    simp_rw [hsplit_sq, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hcore_bij (fun i => (p i) ^ 2), htail_bij (fun j => (q j) ^ 2)]
  have hsq_g : ∑ idx : Fin (r + 1), (g idx) ^ 2 =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 2) => j.val < r + 1), (q j) ^ 2) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => r + 1 < i.val), (p i) ^ 2) +
      2 * ∑ idx : Fin (r + 1),
        (if h0 : idx.val = 0 then (0 : ℝ) else q ⟨idx.val, by omega⟩ * p ⟨2 * r + 2 - idx.val, by omega⟩) := by
    have hsplit_sq : ∀ idx : Fin (r + 1),
        (g idx) ^ 2 = (q ⟨idx.val, by omega⟩) ^ 2 +
          (if h0 : idx.val = 0 then (0 : ℝ) else (p ⟨2 * r + 2 - idx.val, by omega⟩) ^ 2) +
          2 * (if h0 : idx.val = 0 then (0 : ℝ) else q ⟨idx.val, by omega⟩ * p ⟨2 * r + 2 - idx.val, by omega⟩) := by
      intro idx; dsimp [g]
      by_cases h0 : idx.val = 0
      · simp [h0]
      · simp only [h0, ↓reduceDIte]; ring
    simp_rw [hsplit_sq, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hcore_bij (fun j => (q j) ^ 2), htail_bij (fun i => (p i) ^ 2)]
  -- Bound the missing `α`-edges `M_miss := ∑_{i+j > 2r+1} p_i q_j` from below by 3 disjoint sets:
  let M_miss : ℝ := ∑ i : Fin (2 * r + 2), ∑ j : Fin (2 * r + 2),
    if 2 * r + 1 < i.val + j.val then p i * q j else 0
  have hM_split :
      (∑ i : Fin (2 * r + 2), ∑ j : Fin (2 * r + 2), if i.val + j.val ≤ 2 * r + 1 then p i * q j else 0) +
      M_miss = (∑ i : Fin (2 * r + 2), p i) * (∑ j : Fin (2 * r + 2), q j) := by
    dsimp [M_miss]
    rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i.val + j.val ≤ 2 * r + 1
    · have hnot : ¬ (2 * r + 1 < i.val + j.val) := by omega
      simp [h, hnot]
    · have hgt : 2 * r + 1 < i.val + j.val := by omega
      simp [h, hgt]
  -- Lower bound `2 * α * M_miss` using 3 pairwise disjoint sub-sums of `Fin (2r+2) × Fin (2r+2)`:
  have hM_lb :
      2 * (∑ idx : Fin (r + 1),
            if h0 : idx.val = 0 then (0 : ℝ) else p ⟨idx.val, by omega⟩ * q ⟨2 * r + 2 - idx.val, by omega⟩) +
      2 * (∑ idx : Fin (r + 1),
            if h0 : idx.val = 0 then (0 : ℝ) else q ⟨idx.val, by omega⟩ * p ⟨2 * r + 2 - idx.val, by omega⟩) +
      2 * α * ((av + TL) * (bv + TR)) ≤ 2 * α * M_miss := by
    -- Express `2*α*M_miss` as a sum over `i, j` and bound each `(i, j)` term pointwise!
    -- Split `M_miss` into 3 region pieces: (i < r+1, j > r+1), (i > r+1, j < r+1), (i ≥ r+1, j ≥ r+1):
    have hite_t : ∀ {P : Prop} [Decidable P] (x : ℝ), P → (if P then x else 0) = x := fun x h => by simp [h]
    have hite_f : ∀ {P : Prop} [Decidable P] (x : ℝ), ¬ P → (if P then x else 0) = 0 := fun x h => by simp [h]
    have hpt : ∀ i j : Fin (2 * r + 2),
        (if (1 ≤ i.val ∧ i.val < r + 1 ∧ j.val = 2 * r + 2 - i.val) then p i * q j else 0) +
        (if (1 ≤ j.val ∧ j.val < r + 1 ∧ i.val = 2 * r + 2 - j.val) then p i * q j else 0) +
        (if (r + 1 ≤ i.val ∧ r + 1 ≤ j.val) then α * (p i * q j) else 0) ≤
        (if 2 * r + 1 < i.val + j.val then α * (p i * q j) else 0) := by
      intro i j
      have hpq : 0 ≤ p i * q j := mul_nonneg (hp i) (hq j)
      by_cases h1 : 1 ≤ i.val ∧ i.val < r + 1 ∧ j.val = 2 * r + 2 - i.val
      · have h2 : ¬ (1 ≤ j.val ∧ j.val < r + 1 ∧ i.val = 2 * r + 2 - j.val) := by omega
        have h3 : ¬ (r + 1 ≤ i.val ∧ r + 1 ≤ j.val) := by omega
        have hgt : 2 * r + 1 < i.val + j.val := by omega
        rw [hite_t _ h1, hite_f _ h2, hite_f _ h3, hite_t _ hgt]
        nlinarith
      · by_cases h2 : 1 ≤ j.val ∧ j.val < r + 1 ∧ i.val = 2 * r + 2 - j.val
        · have h3 : ¬ (r + 1 ≤ i.val ∧ r + 1 ≤ j.val) := by omega
          have hgt : 2 * r + 1 < i.val + j.val := by omega
          rw [hite_f _ h1, hite_t _ h2, hite_f _ h3, hite_t _ hgt]
          nlinarith
        · by_cases h3 : r + 1 ≤ i.val ∧ r + 1 ≤ j.val
          · have hgt : 2 * r + 1 < i.val + j.val := by omega
            rw [hite_f _ h1, hite_f _ h2, hite_t _ h3, hite_t _ hgt]
            linarith
          · rw [hite_f _ h1, hite_f _ h2, hite_f _ h3, add_zero, add_zero]
            split_ifs <;> positivity
    have hsum_le :
        (∑ i : Fin (2 * r + 2), ∑ j : Fin (2 * r + 2),
          if (1 ≤ i.val ∧ i.val < r + 1 ∧ j.val = 2 * r + 2 - i.val) then p i * q j else 0) +
        (∑ i : Fin (2 * r + 2), ∑ j : Fin (2 * r + 2),
          if (1 ≤ j.val ∧ j.val < r + 1 ∧ i.val = 2 * r + 2 - j.val) then p i * q j else 0) +
        (∑ i : Fin (2 * r + 2), ∑ j : Fin (2 * r + 2),
          if (r + 1 ≤ i.val ∧ r + 1 ≤ j.val) then α * (p i * q j) else 0) ≤
        α * M_miss := by
      have hαM : α * M_miss = ∑ i : Fin (2 * r + 2), ∑ j : Fin (2 * r + 2),
          if 2 * r + 1 < i.val + j.val then α * (p i * q j) else 0 := by
        dsimp [M_miss]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      rw [hαM, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => hpt i j
    -- Identify the 3 sub-sums explicitly!
    have hS1 :
        ∑ i : Fin (2 * r + 2), ∑ j : Fin (2 * r + 2),
          (if (1 ≤ i.val ∧ i.val < r + 1 ∧ j.val = 2 * r + 2 - i.val) then p i * q j else 0) =
        ∑ idx : Fin (r + 1),
          if h0 : idx.val = 0 then (0 : ℝ) else p ⟨idx.val, by omega⟩ * q ⟨2 * r + 2 - idx.val, by omega⟩ := by
      have hrow : ∀ i : Fin (2 * r + 2),
          (∑ j : Fin (2 * r + 2), if (1 ≤ i.val ∧ i.val < r + 1 ∧ j.val = 2 * r + 2 - i.val) then p i * q j else 0) =
          if h : 1 ≤ i.val ∧ i.val < r + 1 then p i * q ⟨2 * r + 2 - i.val, by omega⟩ else 0 := by
        intro i
        by_cases hi : 1 ≤ i.val ∧ i.val < r + 1
        · simp only [hi, true_and, ↓reduceDIte]
          rw [Finset.sum_eq_single (⟨2 * r + 2 - i.val, by omega⟩ : Fin (2 * r + 2))]
          · simp
          · intro j _ hne
            have : j.val ≠ 2 * r + 2 - i.val := fun h => hne (Fin.ext h)
            simp [this]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · rw [dite_eq_right_of_eq_false (eq_false hi)]
          refine Finset.sum_eq_zero fun j _ => hite_f (p i * q j) (fun h => hi ⟨h.1, h.2.1⟩)
      simp_rw [hrow]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * r + 2) => i.val < r + 1)]
      have hhi0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => ¬ i.val < r + 1),
          (if h : 1 ≤ i.val ∧ i.val < r + 1 then p i * q ⟨2 * r + 2 - i.val, by omega⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hnot : ¬ (1 ≤ i.val ∧ i.val < r + 1) := by have := (Finset.mem_filter.mp hi).2; omega
          rw [dite_eq_right_of_eq_false (eq_false hnot)]
      rw [hhi0, add_zero, ← hcore_bij (fun i => if h : 1 ≤ i.val ∧ i.val < r + 1 then p i * q ⟨2 * r + 2 - i.val, by omega⟩ else 0)]
      refine Finset.sum_congr rfl fun idx _ => ?_
      by_cases h0 : idx.val = 0
      · have hnot : ¬ (1 ≤ idx.val ∧ idx.val < r + 1) := by omega
        rw [dite_eq_right_of_eq_false (eq_false hnot), dite_eq_left_of_eq_true (eq_true h0)]
      · have hok : 1 ≤ idx.val ∧ idx.val < r + 1 := ⟨by omega, idx.isLt⟩
        rw [dite_eq_left_of_eq_true (eq_true hok), dite_eq_right_of_eq_false (eq_false h0)]
    have hS2 :
        ∑ i : Fin (2 * r + 2), ∑ j : Fin (2 * r + 2),
          (if (1 ≤ j.val ∧ j.val < r + 1 ∧ i.val = 2 * r + 2 - j.val) then p i * q j else 0) =
        ∑ idx : Fin (r + 1),
          if h0 : idx.val = 0 then (0 : ℝ) else q ⟨idx.val, by omega⟩ * p ⟨2 * r + 2 - idx.val, by omega⟩ := by
      rw [Finset.sum_comm]
      have hrow : ∀ j : Fin (2 * r + 2),
          (∑ i : Fin (2 * r + 2), if (1 ≤ j.val ∧ j.val < r + 1 ∧ i.val = 2 * r + 2 - j.val) then p i * q j else 0) =
          if h : 1 ≤ j.val ∧ j.val < r + 1 then q j * p ⟨2 * r + 2 - j.val, by omega⟩ else 0 := by
        intro j
        by_cases hj : 1 ≤ j.val ∧ j.val < r + 1
        · simp only [hj, true_and, ↓reduceDIte]
          rw [Finset.sum_eq_single (⟨2 * r + 2 - j.val, by omega⟩ : Fin (2 * r + 2))]
          · simp [mul_comm]
          · intro i _ hne
            have : i.val ≠ 2 * r + 2 - j.val := fun h => hne (Fin.ext h)
            simp [this]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · rw [dite_eq_right_of_eq_false (eq_false hj)]
          refine Finset.sum_eq_zero fun i _ => hite_f (p i * q j) (fun h => hj ⟨h.1, h.2.1⟩)
      simp_rw [hrow]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 * r + 2) => j.val < r + 1)]
      have hhi0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 2) => ¬ j.val < r + 1),
          (if h : 1 ≤ j.val ∧ j.val < r + 1 then q j * p ⟨2 * r + 2 - j.val, by omega⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hnot : ¬ (1 ≤ j.val ∧ j.val < r + 1) := by have := (Finset.mem_filter.mp hj).2; omega
          rw [dite_eq_right_of_eq_false (eq_false hnot)]
      rw [hhi0, add_zero, ← hcore_bij (fun j => if h : 1 ≤ j.val ∧ j.val < r + 1 then q j * p ⟨2 * r + 2 - j.val, by omega⟩ else 0)]
      refine Finset.sum_congr rfl fun idx _ => ?_
      by_cases h0 : idx.val = 0
      · have hnot : ¬ (1 ≤ idx.val ∧ idx.val < r + 1) := by omega
        rw [dite_eq_right_of_eq_false (eq_false hnot), dite_eq_left_of_eq_true (eq_true h0)]
      · have hok : 1 ≤ idx.val ∧ idx.val < r + 1 := ⟨by omega, idx.isLt⟩
        rw [dite_eq_left_of_eq_true (eq_true hok), dite_eq_right_of_eq_false (eq_false h0)]
    have hS3 :
        ∑ i : Fin (2 * r + 2), ∑ j : Fin (2 * r + 2),
          (if (r + 1 ≤ i.val ∧ r + 1 ≤ j.val) then α * (p i * q j) else 0) =
        α * ((av + TL) * (bv + TR)) := by
      have hfactor : ∀ i j : Fin (2 * r + 2),
          (if (r + 1 ≤ i.val ∧ r + 1 ≤ j.val) then α * (p i * q j) else 0) =
          α * ((if r + 1 ≤ i.val then p i else 0) * (if r + 1 ≤ j.val then q j else 0)) := by
        intro i j
        by_cases hi : r + 1 ≤ i.val <;> by_cases hj : r + 1 ≤ j.val
        · rw [hite_t _ ⟨hi, hj⟩, hite_t _ hi, hite_t _ hj]
        · rw [hite_f _ (fun h => hj h.2), hite_f _ hj, mul_zero, mul_zero]
        · rw [hite_f _ (fun h => hi h.1), hite_f _ hi, zero_mul, mul_zero]
        · rw [hite_f _ (fun h => hi h.1), hite_f _ hi, zero_mul, mul_zero]
      simp_rw [hfactor, ← Finset.mul_sum]
      rw [← Finset.sum_mul]
      have hgeL : (∑ i : Fin (2 * r + 2), if r + 1 ≤ i.val then p i else 0) = av + TL := by
        rw [← Finset.sum_filter, show Finset.univ.filter (fun i : Fin (2 * r + 2) => r + 1 ≤ i.val) =
              Finset.univ.filter (fun i : Fin (2 * r + 2) => ¬ i.val < r + 1) by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega]
        have htot := hsplit3 p
        have hcomp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * r + 2) => i.val < r + 1) p
        linarith
      have hgeR : (∑ j : Fin (2 * r + 2), if r + 1 ≤ j.val then q j else 0) = bv + TR := by
        rw [← Finset.sum_filter, show Finset.univ.filter (fun j : Fin (2 * r + 2) => r + 1 ≤ j.val) =
              Finset.univ.filter (fun j : Fin (2 * r + 2) => ¬ j.val < r + 1) by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega]
        have htot := hsplit3 q
        have hcomp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 * r + 2) => j.val < r + 1) q
        linarith
      rw [hgeL, hgeR]
    linarith [hsum_le, hS1, hS2, hS3]
  -- Apply Cauchy–Schwarz to `f` and `g` (each on `Fin (r + 1)`):
  have hCS_f : (A0 + TR) ^ 2 / ((r + 1 : ℕ) : ℝ) ≤ ∑ idx : Fin (r + 1), (f idx) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (r + 1)))) (f := f)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    rw [hsum_f] at h
    exact (div_le_iff₀ hk_pos).mpr (by linarith)
  have hCS_g : (B0 + TL) ^ 2 / ((r + 1 : ℕ) : ℝ) ≤ ∑ idx : Fin (r + 1), (g idx) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (r + 1)))) (f := g)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    rw [hsum_g] at h
    exact (div_le_iff₀ hk_pos).mpr (by linarith)
  have hsq_p := hsplit3 (fun i => (p i) ^ 2)
  have hsq_q := hsplit3 (fun j => (q j) ^ 2)
  -- Final 1-line assembly of `Q_tri (2r + 1) α p q ≤ Q_red6 (r + 1) α A0 B0 av bv TL TR`!
  have hQ_eq : Q_tri (2 * r + 1) α p q =
      (A0 + B0 + av + bv + TL + TR) ^ 2 - (∑ i : Fin (2 * r + 2), (p i) ^ 2) - (∑ j : Fin (2 * r + 2), (q j) ^ 2) +
      2 * α * ((A0 + av + TL) * (B0 + bv + TR) - M_miss) := by
    unfold Q_tri
    have hS : (∑ i : Fin (2 * r + 2), p i) + (∑ j : Fin (2 * r + 2), q j) = A0 + B0 + av + bv + TL + TR := by
      linarith [hL_eq, hR_eq]
    have hcr : (∑ i : Fin (2 * r + 2), ∑ j : Fin (2 * r + 2),
        if i.val + j.val ≤ 2 * r + 1 then p i * q j else 0) =
        (A0 + av + TL) * (B0 + bv + TR) - M_miss := by
      rw [hL_eq, hR_eq]; linarith [hM_split]
    rw [hS, hcr]
  unfold Q_red6
  have hcomb : ((A0 + TR) ^ 2 + (B0 + TL) ^ 2) / ((r + 1 : ℕ) : ℝ) =
      (A0 + TR) ^ 2 / ((r + 1 : ℕ) : ℝ) + (B0 + TL) ^ 2 / ((r + 1 : ℕ) : ℝ) := by ring
  have hcross_id :
      2 * α * ((A0 + av + TL) * (B0 + bv + TR)) - 2 * α * ((av + TL) * (bv + TR)) =
      2 * α * (A0 * B0 + A0 * (bv + TR) + B0 * (av + TL)) := by ring
  linarith [hQ_eq, hcomb, hcross_id, hCS_f, hCS_g, hsq_f, hsq_g, hsq_p, hsq_q, hM_lb]

/-- **Universal Odd `N = 2r + 1` Finite-Graph Global Bounds (ALL `r ≥ 0`, ALL `α ≥ 1`)**:
    Completely eliminates all `2r` tail vertices on `G_{2r + 1}(α)`! -/
theorem Q_tri_odd_complete (r : ℕ) (α : ℝ) (hα : 1 ≤ α)
    (p q : Fin (2 * r + 2) → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) :
    let S : ℝ := ∑ i : Fin (2 * r + 2), p i + ∑ j : Fin (2 * r + 2), q j
    (α ≤ α_crit (r + 1) → Q_tri (2 * r + 1) α p q ≤ V_sym (r + 1) α * S ^ 2) ∧
    (α_crit (r + 1) ≤ α → Q_tri (2 * r + 1) α p q ≤ V_asym (r + 1) α * S ^ 2) ∧
    (p = q → Q_tri (2 * r + 1) α p q ≤ V_sym (r + 1) α * S ^ 2) := by
  intro S
  obtain ⟨hL, hR, hA0, hB0, hav, hbv, hTL, hTR, hred⟩ := Q_tri_odd_le_Q_red6 r α hα p q hp hq
  set A0 : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1), p i
  set B0 : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 2) => j.val < r + 1), q j
  set av : ℝ := p ⟨r + 1, by omega⟩
  set bv : ℝ := q ⟨r + 1, by omega⟩
  set TL : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => r + 1 < i.val), p i
  set TR : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 2) => r + 1 < j.val), q j
  have hS : A0 + B0 + av + bv + TL + TR = S := by dsimp [S]; linarith [hL, hR]
  refine ⟨?_, ?_, ?_⟩
  · intro hle
    have h6 := Q_red6_sym_le (r + 1) (Nat.succ_pos r) α hα hle A0 B0 av bv TL TR hav hbv hTL hTR
    rw [hS] at h6; linarith
  · intro hge
    have h6 := Q_red6_asym_le (r + 1) (Nat.succ_pos r) α hge A0 B0 av bv TL TR hav hbv hTL hTR
    rw [hS] at h6; linarith
  · intro hpq
    subst hpq
    have h6 := Q_red6_symmetric_le (r + 1) (Nat.succ_pos r) α hα A0 av TL hav hTL
    have hS2 : 2 * (A0 + av + TL) = S := by dsimp [S]; linarith [hL]
    rw [hS2] at h6
    have hB0_eq : B0 = A0 := rfl
    have hbv_eq : bv = av := rfl
    have hTR_eq : TR = TL := rfl
    linarith

/-- Helper: exact evaluation of `Q_tri (2r + 1) α p q` when `p, q` are constant on `{0..r}` and `0` on `{r+2..2r+1}`. -/
private lemma Q_tri_odd_core_eval (r : ℕ) (α u v w z : ℝ) :
    let p : Fin (2 * r + 2) → ℝ := fun i => if i.val < r + 1 then u else if i.val = r + 1 then v else 0
    let q : Fin (2 * r + 2) → ℝ := fun j => if j.val < r + 1 then w else if j.val = r + 1 then z else 0
    (∑ i : Fin (2 * r + 2), p i = ((r + 1 : ℕ) : ℝ) * u + v) ∧
    (∑ j : Fin (2 * r + 2), q j = ((r + 1 : ℕ) : ℝ) * w + z) ∧
    Q_tri (2 * r + 1) α p q =
      Q_core (r + 1) α (((r + 1 : ℕ) : ℝ) * u) (((r + 1 : ℕ) : ℝ) * w) v z := by
  intro p q
  have hk_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
  let idxK : Fin (2 * r + 2) := ⟨r + 1, by omega⟩
  have hsum_tpl : ∀ a b : ℝ,
      ∑ i : Fin (2 * r + 2), (if i.val < r + 1 then a else if i.val = r + 1 then b else 0) =
      ((r + 1 : ℕ) : ℝ) * a + b := by
    intro a b
    let g : Fin (2 * r + 2) → ℝ := fun i => if i.val < r + 1 then a else if i.val = r + 1 then b else 0
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * r + 2) => i.val < r + 1) g]
    have hlo : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1), g i = ((r + 1 : ℕ) : ℝ) * a := by
      have heq : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1), g i = a := fun i hi => by
        dsimp [g]; simp [(Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : (Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1)).card = r + 1 := by
        have hbij : (Finset.univ.filter (fun i : Fin (2 * r + 2) => i.val < r + 1)).card =
            (Finset.univ : Finset (Fin (r + 1))).card := by
          refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (r + 1))) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (fun x : Fin (r + 1) => x.val) h)
          · intro k _; exact ⟨⟨k.val, by omega⟩, by simp; omega, by ext; rfl⟩
        simpa using hbij
      exact_mod_cast hcard
    have hhi : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 2) => ¬ i.val < r + 1), g i = b := by
      rw [Finset.sum_eq_single idxK]
      · dsimp [g, idxK]; simp
      · intro i hi hne
        have hge : r + 1 ≤ i.val := by have := (Finset.mem_filter.mp hi).2; omega
        have hne' : i.val ≠ r + 1 := fun h => hne (Fin.ext h)
        dsimp [g]; simp [show ¬ i.val < r + 1 by omega, hne']
      · intro hnot; exact absurd (by simp [idxK]) hnot
    linarith
  have hSp : ∑ i : Fin (2 * r + 2), p i = ((r + 1 : ℕ) : ℝ) * u + v := hsum_tpl u v
  have hSq : ∑ j : Fin (2 * r + 2), q j = ((r + 1 : ℕ) : ℝ) * w + z := hsum_tpl w z
  have hp2 : ∑ i : Fin (2 * r + 2), (p i) ^ 2 = ((r + 1 : ℕ) : ℝ) * u ^ 2 + v ^ 2 := by
    have heq : ∀ i : Fin (2 * r + 2), (p i) ^ 2 = if i.val < r + 1 then u ^ 2 else if i.val = r + 1 then v ^ 2 else 0 := by
      intro i; dsimp [p]; split_ifs <;> ring
    simp_rw [heq]; exact hsum_tpl (u ^ 2) (v ^ 2)
  have hq2 : ∑ j : Fin (2 * r + 2), (q j) ^ 2 = ((r + 1 : ℕ) : ℝ) * w ^ 2 + z ^ 2 := by
    have heq : ∀ j : Fin (2 * r + 2), (q j) ^ 2 = if j.val < r + 1 then w ^ 2 else if j.val = r + 1 then z ^ 2 else 0 := by
      intro j; dsimp [q]; split_ifs <;> ring
    simp_rw [heq]; exact hsum_tpl (w ^ 2) (z ^ 2)
  have hcross : ∑ i : Fin (2 * r + 2), ∑ j : Fin (2 * r + 2),
      (if i.val + j.val ≤ 2 * r + 1 then p i * q j else 0) =
      (((r + 1 : ℕ) : ℝ) * u) * (((r + 1 : ℕ) : ℝ) * w) +
      (((r + 1 : ℕ) : ℝ) * u) * z + v * (((r + 1 : ℕ) : ℝ) * w) := by
    have hsplit :
        (∑ i : Fin (2 * r + 2), ∑ j : Fin (2 * r + 2), if i.val + j.val ≤ 2 * r + 1 then p i * q j else 0) +
        (∑ i : Fin (2 * r + 2), ∑ j : Fin (2 * r + 2), if 2 * r + 1 < i.val + j.val then p i * q j else 0) =
        (∑ i : Fin (2 * r + 2), p i) * (∑ j : Fin (2 * r + 2), q j) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i.val + j.val ≤ 2 * r + 1
      · simp [h, show ¬ (2 * r + 1 < i.val + j.val) by omega]
      · simp [h, show 2 * r + 1 < i.val + j.val by omega]
    have hmiss : ∑ i : Fin (2 * r + 2), ∑ j : Fin (2 * r + 2),
        (if 2 * r + 1 < i.val + j.val then p i * q j else 0) = v * z := by
      rw [Finset.sum_eq_single idxK]
      · rw [Finset.sum_eq_single idxK]
        · dsimp [p, q, idxK]; simp [show 2 * r + 1 < r + 1 + (r + 1) by omega]
        · intro j _ hne
          by_cases hlt : j.val < r + 1
          · have : ¬ (2 * r + 1 < idxK.val + j.val) := by dsimp [idxK]; omega
            simp [this]
          · have hgt : r + 1 < j.val := by
              have : j.val ≠ r + 1 := fun h => hne (Fin.ext h)
              omega
            have hq0 : q j = 0 := by dsimp [q]; simp [show ¬ j.val < r + 1 by omega, show j.val ≠ r + 1 by omega]
            rw [hq0, mul_zero, ite_self]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · intro i _ hne
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hlt : i.val < r + 1
        · by_cases hj : j.val ≤ r + 1
          · have : ¬ (2 * r + 1 < i.val + j.val) := by omega
            simp [this]
          · have hq0 : q j = 0 := by dsimp [q]; simp [show ¬ j.val < r + 1 by omega, show j.val ≠ r + 1 by omega]
            rw [hq0, mul_zero, ite_self]
        · have hp0 : p i = 0 := by
            have : i.val ≠ r + 1 := fun h => hne (Fin.ext h)
            dsimp [p]; simp [hlt, this]
          rw [hp0, zero_mul, ite_self]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hSp, hSq] at hsplit
    linarith
  refine ⟨hSp, hSq, ?_⟩
  unfold Q_tri Q_core
  rw [hSp, hSq, hp2, hq2, hcross]
  field_simp [hk_pos.ne']
  ring

private lemma twoSidedAtomic_not_reflectionSymmetric (N : ℕ) (s t : ℝ)
    (hs : 0 < s) (h2t : s ≤ 2 * t - 1) (hNs : (N : ℝ) * s ≤ 1 - t)
    (p q : Fin (N + 1) → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hLR_ne : ∑ i : Fin (N + 1), p i ≠ ∑ j : Fin (N + 1), q j) :
    ¬ IsReflectionSymmetric (twoSidedAtomic N s p q) := by
  intro hrefl
  have hIccL : twoSidedAtomic N s p q (Set.Icc (0 : ℝ) (1 - t)) =
      ENNReal.ofReal (∑ i : Fin (N + 1), p i) := by
    unfold twoSidedAtomic
    rw [atomicMeasure_apply _ _ measurableSet_Icc, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hL : ∀ i : Fin (N + 1),
        (Set.Icc (0 : ℝ) (1 - t)).indicator (1 : ℝ → ℝ≥0∞) ((i.val : ℝ) * s) = 1 := by
      intro i
      have hiN : (i.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      have hmem' : (i.val : ℝ) * s ∈ Set.Icc (0 : ℝ) (1 - t) := ⟨by positivity, by nlinarith⟩
      rw [Set.indicator_of_mem hmem']; rfl
    have hR : ∀ j : Fin (N + 1),
        (Set.Icc (0 : ℝ) (1 - t)).indicator (1 : ℝ → ℝ≥0∞) (1 - (j.val : ℝ) * s) = 0 := by
      intro j
      have hjN : (j.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      have hgt : 1 - t < 1 - (j.val : ℝ) * s := by nlinarith
      have hnot : (1 - (j.val : ℝ) * s) ∉ Set.Icc (0 : ℝ) (1 - t) := fun hm' => not_le_of_gt hgt hm'.2
      rw [Set.indicator_of_notMem hnot]
    simp_rw [hL, hR, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i)]
  have hIccR : twoSidedAtomic N s p q (Set.Icc t (1 : ℝ)) =
      ENNReal.ofReal (∑ j : Fin (N + 1), q j) := by
    unfold twoSidedAtomic
    rw [atomicMeasure_apply _ _ measurableSet_Icc, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hL : ∀ i : Fin (N + 1),
        (Set.Icc t (1 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) ((i.val : ℝ) * s) = 0 := by
      intro i
      have hiN : (i.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      have hlt : (i.val : ℝ) * s < t := by nlinarith
      have hnot : (i.val : ℝ) * s ∉ Set.Icc t (1 : ℝ) := fun hm' => not_le_of_gt hlt hm'.1
      rw [Set.indicator_of_notMem hnot]
    have hR : ∀ j : Fin (N + 1),
        (Set.Icc t (1 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) (1 - (j.val : ℝ) * s) = 1 := by
      intro j
      have hjN : (j.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      have hmem' : (1 - (j.val : ℝ) * s) ∈ Set.Icc t (1 : ℝ) := ⟨by nlinarith, by nlinarith⟩
      rw [Set.indicator_of_mem hmem']; rfl
    simp_rw [hL, hR, mul_one, mul_zero, Finset.sum_const_zero, zero_add]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hq j)]
  have hpre : (fun x : ℝ => 1 - x) ⁻¹' Set.Icc (0 : ℝ) (1 - t) = Set.Icc t (1 : ℝ) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have heq_m : twoSidedAtomic N s p q (Set.Icc (0 : ℝ) (1 - t)) =
      twoSidedAtomic N s p q (Set.Icc t (1 : ℝ)) := by
    rw [← hpre, ← Measure.map_apply measurable_reflect measurableSet_Icc, hrefl]
  rw [hIccL, hIccR] at heq_m
  have hLR_eq : ∑ i : Fin (N + 1), p i = ∑ j : Fin (N + 1), q j := by
    have h1 := congrArg ENNReal.toReal heq_m
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hp i),
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ => hq j)] at h1
    exact h1
  exact hLR_ne hLR_eq

/-- **Theorem T01-E (Complete General Odd `N = 2r + 1` Continuous Borel Measure Phase Diagram & Metallic-Ratio SSB)**:
    For EVERY `r : ℕ` (`k = r + 1 ≥ 1`, `N = 2r + 1`), EVERY `0 < s, t ≤ 1, 2t - 1 ≥ s` with
    `(2r + 1) * s ≤ 1 - t < (2r + 2) * s`, and EVERY `α ≥ 1`:
    1. **Symmetric Phase (`1 ≤ α ≤ α_crit (r + 1)`)**: Every Borel probability measure `μ ∈ P([0, 1])`
       satisfies `I_{s,t,α}(μ) ≤ V_sym (r + 1) α`, attained by an explicit reflection-symmetric
       `(2r + 4)`-atom Borel probability measure;
    2. **Symmetry-Broken Phase (`α ≥ α_crit (r + 1)`)**: Every Borel probability measure `μ ∈ P([0, 1])`
       satisfies `I_{s,t,α}(μ) ≤ V_asym (r + 1) α`, attained by an explicit asymmetric `(2r + 3)`-atom
       Borel probability measure;
    3. **Strict Spontaneous Symmetry Breaking (`α > α_crit (r + 1)`)**: EVERY reflection-symmetric
       Borel probability measure `μ ∈ P([0, 1])` satisfies
       `I_{s,t,α}(μ) ≤ V_sym (r + 1) α < V_asym (r + 1) α`! -/
theorem continuous_odd_metallic_ratio_ssb (r : ℕ) (s t α : ℝ)
    (hs : 0 < s) (ht1 : t ≤ 1) (h2t : s ≤ 2 * t - 1) (hα : 1 ≤ α)
    (hNs : ((2 * r + 1 : ℕ) : ℝ) * s ≤ 1 - t) (hNs_lt : 1 - t < ((2 * r + 2 : ℕ) : ℝ) * s) :
    let k := r + 1
    (α ≤ α_crit k →
      (∀ μ : Measure ℝ, IsUnitIntervalProb μ → twoThresholdEnergy s t α μ ≤ V_sym k α) ∧
      (∃ μ : Measure ℝ, IsUnitIntervalProb μ ∧ IsReflectionSymmetric μ ∧
        twoThresholdEnergy s t α μ = V_sym k α)) ∧
    (α_crit k ≤ α →
      (∀ μ : Measure ℝ, IsUnitIntervalProb μ → twoThresholdEnergy s t α μ ≤ V_asym k α) ∧
      (∃ μ : Measure ℝ, IsUnitIntervalProb μ ∧ ¬ IsReflectionSymmetric μ ∧
        twoThresholdEnergy s t α μ = V_asym k α)) ∧
    (α_crit k < α →
      ∀ μ : Measure ℝ, IsUnitIntervalProb μ → IsReflectionSymmetric μ →
        twoThresholdEnergy s t α μ ≤ V_sym k α ∧ V_sym k α < V_asym k α) := by
  intro k
  have hk : 1 ≤ k := Nat.succ_pos r
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hVsym_ge1 : 1 ≤ V_sym k α := by
    unfold V_sym
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((k : ℝ) * α + (k : ℝ) + 1))]
    nlinarith
  have hVasym_ge1 : 1 ≤ V_asym k α := by
    unfold V_asym
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ) * ((k : ℝ) + 1) * α + 2 * (k : ℝ) + 1)]
    have hα2 : 1 ≤ α ^ 2 := by nlinarith
    have hk2 : (2 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `1 ≤ α ≤ α_crit k`
    intro hle
    constructor
    · intro μ hμ
      obtain ⟨hp, hq, hS0, hS1, hcol, _⟩ :=
        continuous_collapse_to_Q_tri (2 * r + 1) s t α hs ht1 h2t (by linarith) hNs_lt μ hμ
      set p : Fin (2 * r + 2) → ℝ := fun i => (μ (leftBin s t i.val)).toReal
      set q : Fin (2 * r + 2) → ℝ := fun j => (μ (rightBin s t j.val)).toReal
      set S : ℝ := ∑ i : Fin (2 * r + 2), p i + ∑ j : Fin (2 * r + 2), q j
      have hQ := (Q_tri_odd_complete r α hα p q hp hq).1 hle
      have hS2 : S ^ 2 ≤ 1 := by nlinarith
      nlinarith
    · set D : ℝ := 2 * ((k : ℝ) * α + (k : ℝ) + 1)
      have hD : 0 < D := by dsimp [D]; positivity
      let u : ℝ := (α + 1) / D
      let v : ℝ := 1 / D
      let w : Fin (2 * r + 2) → ℝ := fun i => if i.val < r + 1 then u else if i.val = r + 1 then v else 0
      have hw : ∀ i, 0 ≤ w i := fun i => by dsimp [w, u, v]; split_ifs <;> positivity
      obtain ⟨hSp, _, hQeval⟩ := Q_tri_odd_core_eval r α u v u v
      have hsum : ∑ i : Fin (2 * r + 2), w i + ∑ j : Fin (2 * r + 2), w j = 1 := by
        rw [hSp]; dsimp [u, v, D, k]; field_simp [hD.ne']; ring
      have hQ : Q_tri (2 * r + 1) α w w = V_sym k α := by
        rw [hQeval]
        unfold Q_core V_sym
        dsimp [u, v, D, k]
        field_simp [hk_pos.ne', hD.ne']
        ring
      obtain ⟨hprob, hE⟩ := twoSidedAtomic_realization (2 * r + 1) s t α hs ht1 h2t hNs hNs_lt w w hw hw hsum
      exact ⟨twoSidedAtomic (2 * r + 1) s w w, hprob, twoSidedAtomic_reflectionSymmetric (2 * r + 1) s w, by rw [hE, hQ]⟩
  · -- Part 2: `α_crit k ≤ α`
    intro hge
    constructor
    · intro μ hμ
      obtain ⟨hp, hq, hS0, hS1, hcol, _⟩ :=
        continuous_collapse_to_Q_tri (2 * r + 1) s t α hs ht1 h2t (by linarith) hNs_lt μ hμ
      set p : Fin (2 * r + 2) → ℝ := fun i => (μ (leftBin s t i.val)).toReal
      set q : Fin (2 * r + 2) → ℝ := fun j => (μ (rightBin s t j.val)).toReal
      set S : ℝ := ∑ i : Fin (2 * r + 2), p i + ∑ j : Fin (2 * r + 2), q j
      have hQ := (Q_tri_odd_complete r α hα p q hp hq).2.1 hge
      have hS2 : S ^ 2 ≤ 1 := by nlinarith
      nlinarith
    · set D : ℝ := 2 * (k : ℝ) * ((k : ℝ) + 1) * α + 2 * (k : ℝ) + 1
      have hD : 0 < D := by dsimp [D]; positivity
      let u : ℝ := ((k : ℝ) * α + 1) / D
      let v : ℝ := ((k : ℝ) * α + 1) / D
      let w0 : ℝ := (((k : ℝ) + 1) * α + 1) / D
      let p : Fin (2 * r + 2) → ℝ := fun i => if i.val < r + 1 then u else if i.val = r + 1 then v else 0
      let q : Fin (2 * r + 2) → ℝ := fun j => if j.val < r + 1 then w0 else if j.val = r + 1 then 0 else 0
      have hp : ∀ i, 0 ≤ p i := fun i => by dsimp [p, u, v]; split_ifs <;> positivity
      have hq : ∀ j, 0 ≤ q j := fun j => by dsimp [q, w0]; split_ifs <;> positivity
      obtain ⟨hSp, hSq, hQeval⟩ := Q_tri_odd_core_eval r α u v w0 0
      have hsum : ∑ i : Fin (2 * r + 2), p i + ∑ j : Fin (2 * r + 2), q j = 1 := by
        rw [hSp, hSq]; dsimp [u, v, w0, D, k]; field_simp [hD.ne']; ring
      have hQ : Q_tri (2 * r + 1) α p q = V_asym k α := by
        rw [hQeval]
        unfold Q_core V_asym
        dsimp [u, v, w0, D, k]
        field_simp [hk_pos.ne', hD.ne']
        ring
      have hLR_ne : ∑ i : Fin (2 * r + 2), p i ≠ ∑ j : Fin (2 * r + 2), q j := by
        rw [hSp, hSq]
        have hdiff : ((r + 1 : ℕ) : ℝ) * u + v - (((r + 1 : ℕ) : ℝ) * w0 + 0) = 1 / D := by
          dsimp [u, v, w0, D, k]; field_simp [hD.ne']; ring
        have hpos : (0 : ℝ) < 1 / D := div_pos one_pos hD
        linarith
      obtain ⟨hprob, hE⟩ := twoSidedAtomic_realization (2 * r + 1) s t α hs ht1 h2t hNs hNs_lt p q hp hq hsum
      exact ⟨twoSidedAtomic (2 * r + 1) s p q, hprob,
        twoSidedAtomic_not_reflectionSymmetric (2 * r + 1) s t hs h2t hNs p q hp hq hLR_ne,
        by rw [hE, hQ]⟩
  · -- Part 3: Strict SSB against ALL reflection-symmetric Borel probability measures for `α > α_crit k`!
    intro hgt μ hμ hrefl
    refine ⟨?_, (Q_core_odd_ssb_crossing k hk α hgt).1⟩
    obtain ⟨hp, hq, hS0, hS1, hcol, hsym⟩ :=
      continuous_collapse_to_Q_tri (2 * r + 1) s t α hs ht1 h2t (by linarith) hNs_lt μ hμ
    set p : Fin (2 * r + 2) → ℝ := fun i => (μ (leftBin s t i.val)).toReal
    set q : Fin (2 * r + 2) → ℝ := fun j => (μ (rightBin s t j.val)).toReal
    set S : ℝ := ∑ i : Fin (2 * r + 2), p i + ∑ j : Fin (2 * r + 2), q j
    have hpq : p = q := hsym hrefl
    have hQ := (Q_tri_odd_complete r α hα p q hp hq).2.2 hpq
    have hS2 : S ^ 2 ≤ 1 := by nlinarith
    nlinarith

/-! =========================================================================
    PART B: FULL EVEN `N = 2r` GLOBAL REFLECTION-SYMMETRIC SUPREMUM DOWN TO `1/φ`
            & EXACT CRITICAL ROOT `α_re(m) ∈ (1/φ, 1)` RE-ENTRANT SSB
    ========================================================================= -/

/-- Reciprocal golden ratio `φ_inv = (√5 - 1) / 2 = 1 / φ ≈ 0.6180339887`. -/
noncomputable def φ_inv : ℝ := (Real.sqrt 5 - 1) / 2

lemma φ_inv_sq : φ_inv ^ 2 + φ_inv = 1 := by
  unfold φ_inv
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma φ_inv_pos : 0 < φ_inv := by
  unfold φ_inv
  have : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma φ_inv_lt_one : φ_inv < 1 := by
  unfold φ_inv
  have : Real.sqrt 5 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma φ_inv_mul_φ_golden : φ_inv * φ_golden = 1 := by
  unfold φ_inv φ_golden
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- **Universal Full-Support Reflection-Symmetric Bound on Even `G_{2r}(α)` for `α ∈ [1/φ, 1)`**:
    Via the exact `θ = α` tail-splitting map `p ↦ pt` (supported on `{0, ..., r + 1}`),
    for EVERY `r ≥ 1`, EVERY `α ∈ [1/φ, 1)`, and EVERY nonnegative `p : Fin (2r + 1) → ℝ`
    (NO support restriction whatsoever!), `Q_tri (2r) α p p ≤ V_even_sym_ext (r + 1) α * (2 ∑ p)^2`! -/
theorem Q_tri_even_sym_all_le (r : ℕ) (hr : 1 ≤ r) (α : ℝ) (hφ : φ_inv ≤ α) (h1 : α < 1)
    (p : Fin (2 * r + 1) → ℝ) (hp : ∀ i, 0 ≤ p i) :
    Q_tri (2 * r) α p p ≤ V_even_sym_ext (r + 1) α * (2 * ∑ i : Fin (2 * r + 1), p i) ^ 2 := by
  have hα0 : 0 < α := lt_of_lt_of_le φ_inv_pos hφ
  have hα_quad : 1 - α ^ 2 ≤ α := by
    have h1' : φ_inv ^ 2 ≤ α ^ 2 := by nlinarith [φ_inv_pos]
    nlinarith [φ_inv_sq]
  let idxR : Fin (2 * r + 1) := ⟨r, by omega⟩
  let idxR1 : Fin (2 * r + 1) := ⟨r + 1, by omega⟩
  let tailSet : Finset (Fin (2 * r + 1)) := Finset.univ.filter (fun t : Fin (2 * r + 1) => r + 1 < t.val)
  let T : ℝ := ∑ t ∈ tailSet, p t
  let T2 : ℝ := ∑ t ∈ tailSet, (p t) ^ 2
  have hT_nonneg : 0 ≤ T := Finset.sum_nonneg fun t _ => hp t
  have hT2_nonneg : 0 ≤ T2 := Finset.sum_nonneg fun t _ => sq_nonneg (p t)
  -- Construct the folded vector `pt` supported on `{0, ..., r + 1}` with `θ = α`:
  let pt : Fin (2 * r + 1) → ℝ := fun i =>
    if h0 : i.val = 0 then p ⟨0, by omega⟩
    else if hlt : i.val < r then p i + α * p ⟨2 * r + 1 - i.val, by omega⟩
    else if i.val = r then p idxR
    else if i.val = r + 1 then p idxR1 + (1 - α) * T
    else 0
  have hpt_supp : ∀ i : Fin (2 * r + 1), r + 1 < i.val → pt i = 0 := by
    intro i hi; dsimp [pt]
    simp [show i.val ≠ 0 by omega, show ¬ i.val < r by omega, show i.val ≠ r by omega, show i.val ≠ r + 1 by omega]
  -- Helper: split any sum over `Fin (2r + 1)` into `{0..r-1}`, `{r}`, `{r+1}`, `{r+2..2r}`:
  have hsplit4 : ∀ g : Fin (2 * r + 1) → ℝ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r), g i) +
      g idxR + g idxR1 + (∑ t ∈ tailSet, g t) = ∑ i : Fin (2 * r + 1), g i := by
    intro g
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * r + 1) => i.val < r) g]
    have hrest :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => ¬ i.val < r), g i =
        g idxR + g idxR1 + ∑ t ∈ tailSet, g t := by
      have hmemR : idxR ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => ¬ i.val < r) := by simp [idxR]
      rw [← Finset.add_sum_erase _ _ hmemR]
      have hmemR1 : idxR1 ∈ (Finset.univ.filter (fun i : Fin (2 * r + 1) => ¬ i.val < r)).erase idxR := by
        simp [idxR, idxR1, Fin.ext_iff]
      rw [← Finset.add_sum_erase _ _ hmemR1]
      have hset_eq : ((Finset.univ.filter (fun i : Fin (2 * r + 1) => ¬ i.val < r)).erase idxR).erase idxR1 = tailSet := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, tailSet]
        constructor
        · intro ⟨hne1, hne0, hge⟩
          have h1' : i.val ≠ r + 1 := fun h => hne1 (Fin.ext h)
          have h0' : i.val ≠ r := fun h => hne0 (Fin.ext h)
          omega
        · intro hgt
          exact ⟨fun h => by have := congrArg Fin.val h; dsimp [idxR1] at this; omega,
                 fun h => by have := congrArg Fin.val h; dsimp [idxR] at this; omega, by omega⟩
      rw [hset_eq]; ring
    linarith
  -- Bijection between `{1..r-1}` and `tailSet = {r+2..2r}` via `i ↦ 2r + 1 - i`:
  have htail_bij : ∀ u : Fin (2 * r + 1) → ℝ,
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r),
        (if h0 : i.val = 0 then (0 : ℝ) else u ⟨2 * r + 1 - i.val, by omega⟩) =
      ∑ t ∈ tailSet, u t := by
    intro u
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r))
          (fun i : Fin (2 * r + 1) => i.val = 0)]
    have h0_sum : ∑ i ∈ (Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r)).filter (fun i => i.val = 0),
        (if h0 : i.val = 0 then (0 : ℝ) else u ⟨2 * r + 1 - i.val, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_filter.mp hi).2]
    rw [h0_sum, zero_add]
    refine Finset.sum_bij
      (fun i hi => (⟨2 * r + 1 - i.val, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (2 * r + 1)))
      ?_ ?_ ?_ ?_
    · intro i hi
      have h1' := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      have h2' := (Finset.mem_filter.mp hi).2
      simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i₁ h₁ i₂ h₂ heq
      have h1' := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
      have h2' := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
      have hv : 2 * r + 1 - i₁.val = 2 * r + 1 - i₂.val := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro t ht
      have hgt : r + 1 < t.val := (Finset.mem_filter.mp ht).2
      refine ⟨⟨2 * r + 1 - t.val, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · ext; dsimp; omega
    · intro i hi
      have hne : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
      simp [hne]
  -- Step 1: Mass conservation `∑ pt = ∑ p`:
  have hpt_R : pt idxR = p idxR := by
    dsimp [pt, idxR]; simp [show r ≠ 0 by omega]
  have hpt_R1 : pt idxR1 = p idxR1 + (1 - α) * T := by
    dsimp [pt, idxR1]; simp [show ¬ (r + 1 < r) by omega]
  have hsum_pt : ∑ i : Fin (2 * r + 1), pt i = ∑ i : Fin (2 * r + 1), p i := by
    have hsp_pt := hsplit4 pt
    have hsp_p := hsplit4 p
    have htail_pt : ∑ t ∈ tailSet, pt t = 0 :=
      Finset.sum_eq_zero fun t ht => hpt_supp t (Finset.mem_filter.mp ht).2
    have hcore_pt : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r), pt i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r), p i) + α * T := by
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r),
          pt i = p i + α * (if h0 : i.val = 0 then (0 : ℝ) else p ⟨2 * r + 1 - i.val, by omega⟩) := by
        intro i hi
        have hlt : i.val < r := (Finset.mem_filter.mp hi).2
        dsimp [pt]
        by_cases h0 : i.val = 0
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
          simp [hi0]
        · rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h0)]
          simp only [hlt, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, htail_bij p]
    linarith [hsp_pt, hsp_p, htail_pt, hcore_pt, hpt_R, hpt_R1]
  -- Step 2: Compare `Q_tri (2r) α p p ≤ Q_tri (2r) α pt pt` via `F(pt) ≤ F_true(p)`:
  have hQ_le : Q_tri (2 * r) α p p ≤ Q_tri (2 * r) α pt pt := by
    let F_true : ℝ := (∑ i : Fin (2 * r + 1), (p i) ^ 2) +
      α * ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), if 2 * r < i.val + j.val then p i * p j else 0
    let F_pt : ℝ := (∑ i : Fin (2 * r + 1), (pt i) ^ 2) +
      α * ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), if 2 * r < i.val + j.val then pt i * pt j else 0
    have hQ_rel : ∀ v : Fin (2 * r + 1) → ℝ,
        Q_tri (2 * r) α v v = (4 + 2 * α) * (∑ i : Fin (2 * r + 1), v i) ^ 2 -
          2 * ((∑ i : Fin (2 * r + 1), (v i) ^ 2) +
            α * ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), if 2 * r < i.val + j.val then v i * v j else 0) := by
      intro v
      have hsplit_v :
          (∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), if i.val + j.val ≤ 2 * r then v i * v j else 0) +
          (∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), if 2 * r < i.val + j.val then v i * v j else 0) =
          (∑ i : Fin (2 * r + 1), v i) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i.val + j.val ≤ 2 * r
        · simp [h, show ¬ (2 * r < i.val + j.val) by omega]
        · simp [h, show 2 * r < i.val + j.val by omega]
      unfold Q_tri
      have hα_mul := congrArg (fun x : ℝ => 2 * α * x) hsplit_v
      have h2sum : (∑ i : Fin (2 * r + 1), v i + ∑ j : Fin (2 * r + 1), v j) ^ 2 =
          4 * (∑ i : Fin (2 * r + 1), v i) ^ 2 := by ring
      have hdist : 2 * α * ((∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
            if i.val + j.val ≤ 2 * r then v i * v j else 0) +
          (∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
            if 2 * r < i.val + j.val then v i * v j else 0)) =
          2 * α * (∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
            if i.val + j.val ≤ 2 * r then v i * v j else 0) +
          2 * α * (∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
            if 2 * r < i.val + j.val then v i * v j else 0) := by ring
      have hrhs_dist : (4 + 2 * α) * (∑ i : Fin (2 * r + 1), v i) ^ 2 -
          2 * ((∑ i : Fin (2 * r + 1), (v i) ^ 2) +
            α * ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), if 2 * r < i.val + j.val then v i * v j else 0) =
          4 * (∑ i : Fin (2 * r + 1), v i) ^ 2 + 2 * α * (∑ i : Fin (2 * r + 1), v i) ^ 2 -
          2 * (∑ i : Fin (2 * r + 1), (v i) ^ 2) -
          2 * α * ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), if 2 * r < i.val + j.val then v i * v j else 0 := by
        ring
      linarith
    have hF_le : F_pt ≤ F_true := by
      -- Expand `F_pt`:
      have hsq_pt : ∑ i : Fin (2 * r + 1), (pt i) ^ 2 =
          (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r), (p i) ^ 2) +
          2 * α * (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r),
                    if h0 : i.val = 0 then (0 : ℝ) else p i * p ⟨2 * r + 1 - i.val, by omega⟩) +
          α ^ 2 * T2 + (p idxR) ^ 2 + (p idxR1 + (1 - α) * T) ^ 2 := by
        have hsp := hsplit4 (fun i => (pt i) ^ 2)
        have htail0 : ∑ t ∈ tailSet, (pt t) ^ 2 = 0 :=
          Finset.sum_eq_zero fun t ht => by rw [hpt_supp t (Finset.mem_filter.mp ht).2]; ring
        have hcore_sq : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r), (pt i) ^ 2 =
            (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r), (p i) ^ 2) +
            2 * α * (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r),
                      if h0 : i.val = 0 then (0 : ℝ) else p i * p ⟨2 * r + 1 - i.val, by omega⟩) +
            α ^ 2 * T2 := by
          have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r),
              (pt i) ^ 2 = (p i) ^ 2 +
                2 * α * (if h0 : i.val = 0 then (0 : ℝ) else p i * p ⟨2 * r + 1 - i.val, by omega⟩) +
                α ^ 2 * (if h0 : i.val = 0 then (0 : ℝ) else (p ⟨2 * r + 1 - i.val, by omega⟩) ^ 2) := by
            intro i hi
            have hlt : i.val < r := (Finset.mem_filter.mp hi).2
            by_cases h0 : i.val = 0
            · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
              dsimp [pt]; simp [hi0]
            · have hpt_i : pt i = p i + α * p ⟨2 * r + 1 - i.val, by omega⟩ := by
                dsimp [pt]
                rw [dite_eq_right_of_eq_false (eq_false h0)]
                simp only [hlt, ↓reduceIte]
              rw [hpt_i, dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h0)]
              ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, htail_bij (fun t => (p t) ^ 2)]
        rw [hpt_R, hpt_R1, htail0, hcore_sq] at hsp
        linarith
      have hmiss_pt : ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
          (if 2 * r < i.val + j.val then pt i * pt j else 0) =
          2 * p idxR * (p idxR1 + (1 - α) * T) + (p idxR1 + (1 - α) * T) ^ 2 := by
        have hsp := hsplit4 (fun i => ∑ j : Fin (2 * r + 1), if 2 * r < i.val + j.val then pt i * pt j else 0)
        have hcore0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r),
            ∑ j : Fin (2 * r + 1), (if 2 * r < i.val + j.val then pt i * pt j else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
          have hilt : i.val < r := (Finset.mem_filter.mp hi).2
          by_cases hj : r + 1 < j.val
          · rw [hpt_supp j hj, mul_zero, ite_self]
          · have : ¬ (2 * r < i.val + j.val) := by omega
            simp [this]
        have htail0 : ∑ t ∈ tailSet, ∑ j : Fin (2 * r + 1),
            (if 2 * r < t.val + j.val then pt t * pt j else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun j _ => by
            rw [hpt_supp t (Finset.mem_filter.mp ht).2, zero_mul, ite_self]
        have hrowR : ∑ j : Fin (2 * r + 1), (if 2 * r < idxR.val + j.val then pt idxR * pt j else 0) =
            p idxR * (p idxR1 + (1 - α) * T) := by
          rw [Finset.sum_eq_single idxR1]
          · simp [idxR, idxR1, show 2 * r < r + (r + 1) by omega, hpt_R, hpt_R1]
          · intro j _ hne
            by_cases hj : r + 1 < j.val
            · rw [hpt_supp j hj, mul_zero, ite_self]
            · have : ¬ (2 * r < idxR.val + j.val) := by
                have hne' : j.val ≠ r + 1 := fun h => hne (Fin.ext h)
                dsimp [idxR]; omega
              simp [this]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have hrowR1 : ∑ j : Fin (2 * r + 1), (if 2 * r < idxR1.val + j.val then pt idxR1 * pt j else 0) =
            (p idxR1 + (1 - α) * T) * p idxR + (p idxR1 + (1 - α) * T) ^ 2 := by
          have hspj := hsplit4 (fun j => if 2 * r < idxR1.val + j.val then pt idxR1 * pt j else 0)
          have hj0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => j.val < r),
              (if 2 * r < idxR1.val + j.val then pt idxR1 * pt j else 0) = 0 :=
            Finset.sum_eq_zero fun j hj => by
              have : ¬ (2 * r < idxR1.val + j.val) := by
                have := (Finset.mem_filter.mp hj).2; dsimp [idxR1]; omega
              simp [this]
          have hjt : ∑ t ∈ tailSet, (if 2 * r < idxR1.val + t.val then pt idxR1 * pt t else 0) = 0 :=
            Finset.sum_eq_zero fun t ht => by rw [hpt_supp t (Finset.mem_filter.mp ht).2, mul_zero, ite_self]
          have hjR : (if 2 * r < idxR1.val + idxR.val then pt idxR1 * pt idxR else 0) =
              (p idxR1 + (1 - α) * T) * p idxR := by
            simp [idxR, idxR1, show 2 * r < r + 1 + r by omega, hpt_R, hpt_R1]
          have hjR1 : (if 2 * r < idxR1.val + idxR1.val then pt idxR1 * pt idxR1 else 0) =
              (p idxR1 + (1 - α) * T) ^ 2 := by
            simp [idxR1, show 2 * r < r + 1 + (r + 1) by omega, hpt_R1, sq]
          linarith
        linarith
      -- Ultra-fast 4-region row split lower bound on `∑_{i+j > 2r} p_i p_j` (zero heartbeat overhead!):
      have hmiss_p_lb :
          2 * p idxR * p idxR1 + (p idxR1) ^ 2 +
          2 * (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r),
                if h0 : i.val = 0 then (0 : ℝ) else p i * p ⟨2 * r + 1 - i.val, by omega⟩) +
          2 * p idxR * T + 2 * p idxR1 * T + T ^ 2 ≤
          ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), if 2 * r < i.val + j.val then p i * p j else 0 := by
        have hterm_nn : ∀ i j : Fin (2 * r + 1), 0 ≤ if 2 * r < i.val + j.val then p i * p j else 0 :=
          fun i j => by split_ifs <;> [exact mul_nonneg (hp i) (hp j); exact le_rfl]
        have hsp_i := hsplit4 (fun i => ∑ j : Fin (2 * r + 1), if 2 * r < i.val + j.val then p i * p j else 0)
        -- Row block 1 (`i < r`): keep single term `j = 2r + 1 - i`!
        have hrow_lo :
            (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r),
              if h0 : i.val = 0 then (0 : ℝ) else p i * p ⟨2 * r + 1 - i.val, by omega⟩) ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r),
              ∑ j : Fin (2 * r + 1), if 2 * r < i.val + j.val then p i * p j else 0 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hilt : i.val < r := (Finset.mem_filter.mp hi).2
          by_cases h0 : i.val = 0
          · rw [dite_eq_left_of_eq_true (eq_true h0)]
            exact Finset.sum_nonneg fun j _ => hterm_nn i j
          · rw [dite_eq_right_of_eq_false (eq_false h0)]
            let j0 : Fin (2 * r + 1) := ⟨2 * r + 1 - i.val, by omega⟩
            have hle := Finset.single_le_sum (fun j _ => hterm_nn i j) (Finset.mem_univ j0)
            have hgt : 2 * r < i.val + j0.val := by dsimp [j0]; omega
            simpa [hgt] using hle
        -- Row block 2 (`i = idxR`): split `j` by `hsplit4`!
        have hrow_R :
            p idxR * p idxR1 + p idxR * T ≤
            ∑ j : Fin (2 * r + 1), if 2 * r < idxR.val + j.val then p idxR * p j else 0 := by
          have hspj := hsplit4 (fun j => if 2 * r < idxR.val + j.val then p idxR * p j else 0)
          have h0_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => j.val < r),
              if 2 * r < idxR.val + j.val then p idxR * p j else 0 := Finset.sum_nonneg fun j _ => hterm_nn idxR j
          have hR_nn : 0 ≤ if 2 * r < idxR.val + idxR.val then p idxR * p idxR else 0 := hterm_nn idxR idxR
          have hR1_eq : (if 2 * r < idxR.val + idxR1.val then p idxR * p idxR1 else 0) = p idxR * p idxR1 := by
            simp [idxR, idxR1, show 2 * r < r + (r + 1) by omega]
          have ht_eq : (∑ t ∈ tailSet, if 2 * r < idxR.val + t.val then p idxR * p t else 0) = p idxR * T := by
            dsimp [T]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t ht => ?_
            have hgt : 2 * r < idxR.val + t.val := by have := (Finset.mem_filter.mp ht).2; dsimp [idxR]; omega
            simp [hgt]
          linarith
        -- Row block 3 (`i = idxR1`): split `j` by `hsplit4`!
        have hrow_R1 :
            p idxR1 * p idxR + (p idxR1) ^ 2 + p idxR1 * T ≤
            ∑ j : Fin (2 * r + 1), if 2 * r < idxR1.val + j.val then p idxR1 * p j else 0 := by
          have hspj := hsplit4 (fun j => if 2 * r < idxR1.val + j.val then p idxR1 * p j else 0)
          have h0_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => j.val < r),
              if 2 * r < idxR1.val + j.val then p idxR1 * p j else 0 := Finset.sum_nonneg fun j _ => hterm_nn idxR1 j
          have hR_eq : (if 2 * r < idxR1.val + idxR.val then p idxR1 * p idxR else 0) = p idxR1 * p idxR := by
            simp [idxR, idxR1, show 2 * r < r + 1 + r by omega]
          have hR1_eq : (if 2 * r < idxR1.val + idxR1.val then p idxR1 * p idxR1 else 0) = (p idxR1) ^ 2 := by
            simp [idxR1, show 2 * r < r + 1 + (r + 1) by omega, sq]
          have ht_eq : (∑ t ∈ tailSet, if 2 * r < idxR1.val + t.val then p idxR1 * p t else 0) = p idxR1 * T := by
            dsimp [T]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t ht => ?_
            have hgt : 2 * r < idxR1.val + t.val := by have := (Finset.mem_filter.mp ht).2; dsimp [idxR1]; omega
            simp [hgt]
          linarith
        -- Row block 4 (`i ∈ tailSet`): split `j` by `hsplit4`, keeping `j = 2r+1-i` in `< r`, `idxR`, `idxR1`, `tailSet`!
        have hrow_tail :
            (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r),
              if h0 : i.val = 0 then (0 : ℝ) else p i * p ⟨2 * r + 1 - i.val, by omega⟩) +
            T * p idxR + T * p idxR1 + T ^ 2 ≤
            ∑ t ∈ tailSet, ∑ j : Fin (2 * r + 1), if 2 * r < t.val + j.val then p t * p j else 0 := by
          have hper_t : ∀ t ∈ tailSet,
              (if ht : r + 1 < t.val then p ⟨2 * r + 1 - t.val, by omega⟩ * p t else 0) +
              p t * p idxR + p t * p idxR1 + p t * T ≤
              ∑ j : Fin (2 * r + 1), if 2 * r < t.val + j.val then p t * p j else 0 := by
            intro t ht
            have htgt : r + 1 < t.val := (Finset.mem_filter.mp ht).2
            rw [dite_eq_left_of_eq_true (eq_true htgt)]
            have hspj := hsplit4 (fun j => if 2 * r < t.val + j.val then p t * p j else 0)
            have hlo_t : p ⟨2 * r + 1 - t.val, by omega⟩ * p t ≤
                ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => j.val < r),
                  if 2 * r < t.val + j.val then p t * p j else 0 := by
              let j0 : Fin (2 * r + 1) := ⟨2 * r + 1 - t.val, by omega⟩
              have hj0_mem : j0 ∈ Finset.univ.filter (fun j : Fin (2 * r + 1) => j.val < r) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, j0]; omega
              have hle := Finset.single_le_sum (fun j _ => hterm_nn t j) hj0_mem
              have hgt : 2 * r < t.val + j0.val := by dsimp [j0]; omega
              have hval : (if 2 * r < t.val + j0.val then p t * p j0 else 0) = p j0 * p t := by
                simp only [hgt, ↓reduceIte]; ring
              linarith
            have hR_eq : (if 2 * r < t.val + idxR.val then p t * p idxR else 0) = p t * p idxR := by
              simp [idxR, show 2 * r < t.val + r by omega]
            have hR1_eq : (if 2 * r < t.val + idxR1.val then p t * p idxR1 else 0) = p t * p idxR1 := by
              simp [idxR1, show 2 * r < t.val + (r + 1) by omega]
            have htt_eq : (∑ s ∈ tailSet, if 2 * r < t.val + s.val then p t * p s else 0) = p t * T := by
              dsimp [T]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s hs => ?_
              have hgt : 2 * r < t.val + s.val := by have := (Finset.mem_filter.mp hs).2; omega
              simp [hgt]
            linarith
          have hsum_t := Finset.sum_le_sum hper_t
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum_t
          have hmir : (∑ t ∈ tailSet, if ht : r + 1 < t.val then p ⟨2 * r + 1 - t.val, by omega⟩ * p t else 0) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r),
                if h0 : i.val = 0 then (0 : ℝ) else p i * p ⟨2 * r + 1 - i.val, by omega⟩ := by
            have hbij := htail_bij (fun t => if ht : r + 1 < t.val then p ⟨2 * r + 1 - t.val, by omega⟩ * p t else 0)
            rw [← hbij]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hilt : i.val < r := (Finset.mem_filter.mp hi).2
            by_cases h0 : i.val = 0
            · rw [dite_eq_left_of_eq_true (eq_true h0), dite_eq_left_of_eq_true (eq_true h0)]
            · rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h0)]
              have ht_gt : r + 1 < (⟨2 * r + 1 - i.val, by omega⟩ : Fin (2 * r + 1)).val := by dsimp; omega
              rw [dite_eq_left_of_eq_true (eq_true ht_gt)]
              have heq : (⟨2 * r + 1 - (⟨2 * r + 1 - i.val, by omega⟩ : Fin (2 * r + 1)).val, by omega⟩ : Fin (2 * r + 1)) = i := by
                ext; dsimp; omega
              rw [heq]
          have hT_sq : T * T = T ^ 2 := by ring
          linarith [hsum_t, hmir, hT_sq]
        linarith
      -- Assemble `F_true - F_pt ≥ 0` term-by-term!
      set M_sum : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < r),
        if h0 : i.val = 0 then (0 : ℝ) else p i * p ⟨2 * r + 1 - i.val, by omega⟩
      have hsp_p2 := hsplit4 (fun i => (p i) ^ 2)
      have h1_T2 : 0 ≤ (1 - α ^ 2) * T2 := mul_nonneg (by nlinarith) hT2_nonneg
      have h2_T2 : 0 ≤ (α - (1 + α) * (1 - α) ^ 2) * T ^ 2 :=
        mul_nonneg (by nlinarith [hα_quad]) (sq_nonneg T)
      have h3_pR : 0 ≤ 2 * α ^ 2 * (p idxR * T) := by have := hp idxR; positivity
      have h4_pR1 : 0 ≤ 2 * (α ^ 2 + α - 1) * (p idxR1 * T) :=
        mul_nonneg (by linarith [hα_quad]) (mul_nonneg (hp idxR1) hT_nonneg)
      have hT2_def : ∑ t ∈ tailSet, (p t) ^ 2 = T2 := rfl
      have hα_pt := congrArg (fun x : ℝ => α * x) hmiss_pt
      have hα_mul := mul_le_mul_of_nonneg_left hmiss_p_lb hα0.le
      have halg :
          (p idxR1) ^ 2 + T2 +
          α * ((2 * p idxR * p idxR1 + (p idxR1) ^ 2 + 2 * M_sum) + 2 * p idxR * T + 2 * p idxR1 * T + T ^ 2) -
          (2 * α * M_sum + α ^ 2 * T2 + (p idxR1 + (1 - α) * T) ^ 2 +
            α * (2 * p idxR * (p idxR1 + (1 - α) * T) + (p idxR1 + (1 - α) * T) ^ 2)) =
          (1 - α ^ 2) * T2 + (α - (1 + α) * (1 - α) ^ 2) * T ^ 2 +
          2 * α ^ 2 * (p idxR * T) + 2 * (α ^ 2 + α - 1) * (p idxR1 * T) := by ring
      dsimp [F_pt, F_true]
      linarith [hsq_pt, hα_pt, hsp_p2, hT2_def, hα_mul, h1_T2, h2_T2, h3_pR, h4_pR1, halg]
    rw [hQ_rel p, hQ_rel pt, hsum_pt]
    linarith
  -- Step 3: Apply our already-proved `Q_tri_even_sym_ext_le` to `pt`!
  have hpt_le := Q_tri_even_sym_ext_le r hr α hα0 h1 pt hpt_supp
  rw [hsum_pt] at hpt_le
  linarith

/-- Helper: `1 ≤ V_even_sym_ext (r + 1) α` for all `r ≥ 1` and `α ∈ [1/φ, 1)`. -/
lemma V_even_sym_ext_ge_one (r : ℕ) (hr : 1 ≤ r) (α : ℝ) (hφ : φ_inv ≤ α) (h1 : α < 1) :
    1 ≤ V_even_sym_ext (r + 1) α := by
  have hα0 : 0 < α := lt_of_lt_of_le φ_inv_pos hφ
  obtain ⟨hw, hsum, hQ⟩ := Q_tri_even_attained r α
  let w : Fin (2 * r + 1) → ℝ := fun i => if i.val < r + 1 then 1 / (2 * ((r + 1 : ℕ) : ℝ)) else 0
  have hsupp : ∀ i : Fin (2 * r + 1), r + 1 < i.val → w i = 0 := fun i hi => by
    dsimp [w]; simp [show ¬ i.val < r + 1 by omega]
  have hle := Q_tri_even_sym_ext_le r hr α hα0 h1 w hsupp
  have h2sum : 2 * ∑ i : Fin (2 * r + 1), w i = 1 := by linarith [hsum]
  rw [h2sum, one_pow, mul_one, hQ] at hle
  have hVe_ge1 : 1 ≤ V_even (r + 1) α := by
    unfold V_even
    have hm2 : (2 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r + 1 by omega)
    have hinv : 1 / (2 * ((r + 1 : ℕ) : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hφ_gt_half : (1 / 2 : ℝ) < φ_inv := by
      unfold φ_inv
      have : (2 : ℝ) < Real.sqrt 5 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    linarith
  linarith

/-- **Theorem T01-F (Exact Global Supremum Over ALL Reflection-Symmetric Borel Measures on `[0, 1]` for Even `N = 2r`, `α ∈ [1/φ, 1)`)**:
    For EVERY `r ≥ 1` (`m = r + 1 ≥ 2`), EVERY `0 < s, t ≤ 1, 2t - 1 ≥ s` with `2r * s ≤ 1 - t < (2r + 1) * s`,
    and EVERY `α ∈ [1/φ, 1)`:
    1. EVERY reflection-symmetric Borel probability measure `μ ∈ P([0, 1])` (discrete, continuous,
       singular, or fractal!) satisfies `I_{s,t,α}(μ) ≤ V_even_sym_ext (r + 1) α`;
    2. Equality is attained by an explicit reflection-symmetric `(2r + 4)`-atom Borel probability measure. -/
theorem continuous_even_full_symmetric_sup (r : ℕ) (hr : 1 ≤ r) (s t α : ℝ)
    (hs : 0 < s) (ht1 : t ≤ 1) (h2t : s ≤ 2 * t - 1) (hφ : φ_inv ≤ α) (h1 : α < 1)
    (hNs : ((2 * r : ℕ) : ℝ) * s ≤ 1 - t) (hNs_lt : 1 - t < ((2 * r + 1 : ℕ) : ℝ) * s) :
    (∀ μ : Measure ℝ, IsUnitIntervalProb μ → IsReflectionSymmetric μ →
      twoThresholdEnergy s t α μ ≤ V_even_sym_ext (r + 1) α) ∧
    (∃ μ : Measure ℝ, IsUnitIntervalProb μ ∧ IsReflectionSymmetric μ ∧
      twoThresholdEnergy s t α μ = V_even_sym_ext (r + 1) α) := by
  have hα0 : 0 < α := lt_of_lt_of_le φ_inv_pos hφ
  constructor
  · intro μ hμ hrefl
    obtain ⟨hp, _, hS0, hS1, hcol, hsym⟩ :=
      continuous_collapse_to_Q_tri (2 * r) s t α hs ht1 h2t hα0.le hNs_lt μ hμ
    set p : Fin (2 * r + 1) → ℝ := fun i => (μ (leftBin s t i.val)).toReal
    set q : Fin (2 * r + 1) → ℝ := fun j => (μ (rightBin s t j.val)).toReal
    set S : ℝ := ∑ i : Fin (2 * r + 1), p i + ∑ j : Fin (2 * r + 1), q j
    have hpq : p = q := hsym hrefl
    have hQ := Q_tri_even_sym_all_le r hr α hφ h1 p hp
    have hS_eq : 2 * ∑ i : Fin (2 * r + 1), p i = S := by dsimp [S]; rw [← hpq]; ring
    rw [hS_eq] at hQ
    rw [← hpq] at hcol
    have hVge1 := V_even_sym_ext_ge_one r hr α hφ h1
    have hS2 : S ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · obtain ⟨ps, hps, _, hsum_s, hQs⟩ := Q_tri_even_sym_ext_attained r hr α hα0 h1
    obtain ⟨hprob_s, hEs⟩ := twoSidedAtomic_realization (2 * r) s t α hs ht1 h2t hNs hNs_lt ps ps hps hps hsum_s
    exact ⟨twoSidedAtomic (2 * r) s ps ps, hprob_s, twoSidedAtomic_reflectionSymmetric (2 * r) s ps, by rw [hEs, hQs]⟩

/-- Strict monotonicity & exact unique root `α_re(m) ∈ (1/φ, 1)` of `reentrantCubic m` for EVERY `m ≥ 4`,
    together with sharp upper bounds `α_re < 1 - 1/(6m)` and (for `m ≥ 8`) `α_re < 1/φ + 2/(m - 2)`
    establishing `α_re(m) → 1/φ` as `m → ∞`! -/
theorem reentrant_exact_root_exists_unique (m : ℕ) (hm : 4 ≤ m) :
    ∃! α_re : ℝ, α_re ∈ Set.Ioo φ_inv 1 ∧ reentrantCubic m α_re = 0 ∧
      α_re < 1 - 1 / (6 * (m : ℝ)) ∧
      (∀ α ∈ Set.Icc φ_inv 1,
        (α < α_re → reentrantCubic m α < 0) ∧
        (α_re < α → 0 < reentrantCubic m α)) ∧
      (8 ≤ m → α_re < φ_inv + 2 / ((m : ℝ) - 2)) := by
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  -- Strict monotonicity of `reentrantCubic m` on `[φ_inv, 1]`:
  have hmono : ∀ x y : ℝ, φ_inv ≤ x → x < y → y ≤ 1 → reentrantCubic m x < reentrantCubic m y := by
    intro x y hx hxy _
    have hdiff : reentrantCubic m y - reentrantCubic m x =
        (y - x) * (((m : ℝ) - 1) * (y ^ 2 + x * y + x ^ 2 + y + x) - (m : ℝ)) := by
      unfold reentrantCubic; ring
    have hx_pos : 0 < x := lt_of_lt_of_le φ_inv_pos hx
    have hy_pos : 0 < y := lt_trans hx_pos hxy
    have hsum_gt2 : 2 < y ^ 2 + x * y + x ^ 2 + y + x := by
      have hx1 : 1 ≤ x ^ 2 + x := by nlinarith [φ_inv_sq, φ_inv_pos]
      have hy1 : 1 < y ^ 2 + y := by nlinarith [φ_inv_sq, φ_inv_pos]
      have hxy_pos : 0 < x * y := mul_pos hx_pos hy_pos
      linarith
    have hslope : 0 < ((m : ℝ) - 1) * (y ^ 2 + x * y + x ^ 2 + y + x) - (m : ℝ) := by nlinarith
    have hpos : 0 < reentrantCubic m y - reentrantCubic m x := by
      rw [hdiff]; exact mul_pos (sub_pos.mpr hxy) hslope
    linarith
  -- Endpoint signs:
  have hP_lo : reentrantCubic m φ_inv < 0 := by
    unfold reentrantCubic
    have hφ3 : φ_inv ^ 3 + φ_inv ^ 2 = φ_inv := by nlinarith [φ_inv_sq]
    have hval : ((m : ℝ) - 1) * φ_inv ^ 3 + ((m : ℝ) - 1) * φ_inv ^ 2 - (m : ℝ) * φ_inv - 1 = -φ_inv - 1 := by
      nlinarith [hφ3]
    linarith [hval, φ_inv_pos]
  have hP_hi : 0 < reentrantCubic m 1 := by
    rw [reentrantCubic_at_one]; linarith
  -- Continuity & IVT on `[φ_inv, 1]`:
  have hcont : ContinuousOn (reentrantCubic m) (Set.Icc φ_inv 1) := by
    unfold reentrantCubic
    fun_prop
  have h0_mem : (0 : ℝ) ∈ Set.Icc (reentrantCubic m φ_inv) (reentrantCubic m 1) := ⟨hP_lo.le, hP_hi.le⟩
  obtain ⟨α_re, hα_mem, hα_root⟩ :=
    intermediate_value_Icc φ_inv_lt_one.le hcont h0_mem
  have hα_gt : φ_inv < α_re := lt_of_le_of_ne hα_mem.1 (fun h => by rw [← h] at hα_root; linarith)
  have hα_lt : α_re < 1 := lt_of_le_of_ne hα_mem.2 (fun h => by rw [h] at hα_root; linarith)
  -- `reentrantCubic m (1 - 1/(6m)) > 0`, hence `α_re < 1 - 1/(6m)` by strict monotonicity:
  have hP_6m : 0 < reentrantCubic m (1 - 1 / (6 * (m : ℝ))) := by
    unfold reentrantCubic
    set ε : ℝ := 1 / (6 * (m : ℝ))
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    have h6mε : 6 * (m : ℝ) * ε = 1 := by dsimp [ε]; field_simp [show (m : ℝ) ≠ 0 by linarith]
    have hexp :
        ((m : ℝ) - 1) * (1 - ε) ^ 3 + ((m : ℝ) - 1) * (1 - ε) ^ 2 - (m : ℝ) * (1 - ε) - 1 =
          ((m : ℝ) - 3) - (4 * (m : ℝ) - 5) * ε + (4 * (m : ℝ) - 4) * ε ^ 2 - ((m : ℝ) - 1) * ε ^ 3 := by
      ring
    rw [hexp]
    have hε_le4 : ε ≤ 4 := by nlinarith
    have hm1_nn : 0 ≤ (m : ℝ) - 1 := by linarith
    have h2 : ((m : ℝ) - 1) * ε ^ 3 ≤ (4 * (m : ℝ) - 4) * ε ^ 2 := by
      have hsq : 0 ≤ ((m : ℝ) - 1) * ε ^ 2 := by positivity
      nlinarith
    nlinarith
  have h6m_gt_φ : φ_inv < 1 - 1 / (6 * (m : ℝ)) := by
    have h1_24 : 1 / (6 * (m : ℝ)) ≤ 1 / 24 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hφ_lt : φ_inv < 7 / 10 := by
      unfold φ_inv
      have : Real.sqrt 5 < 24 / 10 := by
        rw [show (24 / 10 : ℝ) = Real.sqrt ((24 / 10) ^ 2) by
          rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    linarith
  have hα_lt_6m : α_re < 1 - 1 / (6 * (m : ℝ)) := by
    by_contra hge
    have hle : 1 - 1 / (6 * (m : ℝ)) ≤ α_re := not_lt.mp hge
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hP_6m; linarith
    · have := hmono (1 - 1 / (6 * (m : ℝ))) α_re h6m_gt_φ.le hlt hα_lt.le
      linarith
  -- Asymptotic bound for `m ≥ 8`: `α_re < φ_inv + 2 / (m - 2)`:
  have hasymp : 8 ≤ m → α_re < φ_inv + 2 / ((m : ℝ) - 2) := by
    intro hm8
    have hm8' : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
    set β : ℝ := φ_inv + 2 / ((m : ℝ) - 2)
    have hβ_gt : φ_inv < β := by dsimp [β]; linarith [show (0 : ℝ) < 2 / ((m : ℝ) - 2) by positivity]
    by_cases hβ_le1 : β ≤ 1
    · have hslope_lb : (m : ℝ) - 2 < ((m : ℝ) - 1) * (β ^ 2 + φ_inv * β + φ_inv ^ 2 + β + φ_inv) - (m : ℝ) := by
        have hsum_gt2 : 2 < β ^ 2 + φ_inv * β + φ_inv ^ 2 + β + φ_inv := by
          have h1' : 1 = φ_inv ^ 2 + φ_inv := φ_inv_sq.symm
          have h2' : 1 < β ^ 2 + β := by nlinarith [φ_inv_sq, φ_inv_pos]
          have h3' : 0 < φ_inv * β := mul_pos φ_inv_pos (lt_trans φ_inv_pos hβ_gt)
          linarith
        nlinarith
      have hP_β : 0 < reentrantCubic m β := by
        have hdiff : reentrantCubic m β - reentrantCubic m φ_inv =
            (β - φ_inv) * (((m : ℝ) - 1) * (β ^ 2 + φ_inv * β + φ_inv ^ 2 + β + φ_inv) - (m : ℝ)) := by
          unfold reentrantCubic; ring
        have hstep : 2 < reentrantCubic m β - reentrantCubic m φ_inv := by
          rw [hdiff]
          have hbe : β - φ_inv = 2 / ((m : ℝ) - 2) := by dsimp [β]; ring
          rw [hbe]
          have hmul : (2 / ((m : ℝ) - 2)) * ((m : ℝ) - 2) = 2 := by
            field_simp [show (m : ℝ) - 2 ≠ 0 by linarith]
          have hgt := mul_lt_mul_of_pos_left hslope_lb (show (0 : ℝ) < 2 / ((m : ℝ) - 2) by positivity)
          linarith
        have hP_lo_val : reentrantCubic m φ_inv = -φ_inv - 1 := by
          unfold reentrantCubic
          have hφ3 : φ_inv ^ 3 + φ_inv ^ 2 = φ_inv := by nlinarith [φ_inv_sq]
          nlinarith [hφ3]
        linarith [hP_lo_val, φ_inv_lt_one]
      by_contra hge
      have hle : β ≤ α_re := not_lt.mp hge
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq] at hP_β; linarith
      · have := hmono β α_re hβ_gt.le hlt hα_lt.le
        linarith
    · linarith
  refine ⟨α_re, ⟨⟨hα_gt, hα_lt⟩, hα_root, hα_lt_6m, ?_, hasymp⟩, ?_⟩
  · intro α hα
    exact ⟨fun hlt => by have := hmono α α_re hα.1 hlt hα_lt.le; linarith,
           fun hgt => by have := hmono α_re α hα_gt.le hgt hα.2; linarith⟩
  · intro y ⟨hy_mem, hy_root, _, _, _⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono y α_re hy_mem.1.le hlt hα_lt.le; linarith
    · have := hmono α_re y hα_gt.le hgt hy_mem.2.le; linarith

/-- Explicit evaluation: for EVERY `r ≥ 1` (`m = r + 1 ≥ 2`) and EVERY `α ∈ (0, 1)`,
    `V_even_asym_ext (r + 1) α` is attained on `G_{2r}(α)` by an explicit strictly nonnegative
    asymmetric `(m + 1, m)` probability distribution with `∑ p ≠ ∑ q`! -/
theorem Q_tri_even_asym_ext_attained (r : ℕ) (hr : 1 ≤ r) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    ∃ p q : Fin (2 * r + 1) → ℝ,
      (∀ i, 0 ≤ p i) ∧ (∀ j, 0 ≤ q j) ∧
      (∑ i : Fin (2 * r + 1), p i + ∑ j : Fin (2 * r + 1), q j = 1) ∧
      (∑ i : Fin (2 * r + 1), p i ≠ ∑ j : Fin (2 * r + 1), q j) ∧
      Q_tri (2 * r) α p q = V_even_asym_ext (r + 1) α := by
  set m : ℕ := r + 1
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  have hm2' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  set M : ℝ := (m : ℝ)
  set D : ℝ := 2 * M * (M - 1) * α ^ 3 + (2 * M - 1) * α ^ 2 - 2 * (M ^ 2 + M - 1) * α - (2 * M + 1)
  have hD_neg : D < 0 := D2_neg m hm2 α h0 h1
  let x : ℝ := (α + 1) * ((M - 1) * α ^ 2 - (M - 1) * α - 1) / D
  let y : ℝ := (α - 1) * (M * α + 1) / D
  let z : ℝ := (α + 1) * (M * α ^ 2 - M * α - 1) / D
  let w : ℝ := ((M - 1) * α ^ 2 - M * α - 1) / D
  have hα2 : α ^ 2 < α := by nlinarith
  have hx_nonneg : 0 ≤ x := by
    have hnum : (α + 1) * ((M - 1) * α ^ 2 - (M - 1) * α - 1) < 0 := by
      have h1' : (M - 1) * α ^ 2 - (M - 1) * α - 1 < 0 := by nlinarith
      exact mul_neg_of_pos_of_neg (by linarith) h1'
    exact (div_pos_of_neg_of_neg hnum hD_neg).le
  have hy_nonneg : 0 ≤ y := by
    have hnum : (α - 1) * (M * α + 1) < 0 := mul_neg_of_neg_of_pos (by linarith) (by positivity)
    exact (div_pos_of_neg_of_neg hnum hD_neg).le
  have hz_nonneg : 0 ≤ z := by
    have hnum : (α + 1) * (M * α ^ 2 - M * α - 1) < 0 := by
      have h1' : M * α ^ 2 - M * α - 1 < 0 := by nlinarith
      exact mul_neg_of_pos_of_neg (by linarith) h1'
    exact (div_pos_of_neg_of_neg hnum hD_neg).le
  have hw_nonneg : 0 ≤ w := by
    have hnum : (M - 1) * α ^ 2 - M * α - 1 < 0 := by nlinarith
    exact (div_pos_of_neg_of_neg hnum hD_neg).le
  let p : Fin (2 * r + 1) → ℝ := fun i => if i.val < r + 1 then x else if i.val = r + 1 then y else 0
  let q : Fin (2 * r + 1) → ℝ := fun j => if j.val < r then z else if j.val = r then w else 0
  have hp : ∀ i, 0 ≤ p i := fun i => by dsimp [p]; split_ifs <;> [exact hx_nonneg; exact hy_nonneg; exact le_rfl]
  have hq : ∀ j, 0 ≤ q j := fun j => by dsimp [q]; split_ifs <;> [exact hz_nonneg; exact hw_nonneg; exact le_rfl]
  have hcard_lt : ∀ k : ℕ, k ≤ 2 * r + 1 →
      (Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < k)).card = k := by
    intro k hk
    have hbij : (Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < k)).card =
        (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (fun x : Fin k => x.val) h)
      · intro t _; exact ⟨⟨t.val, by omega⟩, by simp [t.isLt], by ext; rfl⟩
    simpa using hbij
  have hsum_tpl : ∀ (k : ℕ) (hk : k < 2 * r + 1) (a b : ℝ),
      ∑ i : Fin (2 * r + 1), (if i.val < k then a else if i.val = k then b else 0) =
      (k : ℝ) * a + b := by
    intro k hk a b
    let g : Fin (2 * r + 1) → ℝ := fun i => if i.val < k then a else if i.val = k then b else 0
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * r + 1) => i.val < k) g]
    have hlo : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < k), g i = (k : ℝ) * a := by
      have heq : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => i.val < k), g i = a := fun i hi => by
        dsimp [g]; simp [(Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, hcard_lt k (by omega)]
    have hhi : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => ¬ i.val < k), g i = b := by
      rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin (2 * r + 1))]
      · dsimp [g]; simp
      · intro i hi hne
        have hge := (Finset.mem_filter.mp hi).2
        have hne' : i.val ≠ k := fun h => hne (Fin.ext h)
        dsimp [g]; simp [hge, hne']
      · intro hnot; exact absurd (by simp) hnot
    linarith
  have hL : ∑ i : Fin (2 * r + 1), p i = M * x + y := by
    have h := hsum_tpl (r + 1) (by omega) x y
    change ∑ i : Fin (2 * r + 1), (if i.val < r + 1 then x else if i.val = r + 1 then y else 0) = M * x + y
    rw [h]
  have hR : ∑ j : Fin (2 * r + 1), q j = (M - 1) * z + w := by
    have hrM : (r : ℝ) = M - 1 := by dsimp [M, m]; push_cast; ring
    rw [← hrM]; exact hsum_tpl r (by omega) z w
  have hp2 : ∑ i : Fin (2 * r + 1), (p i) ^ 2 = M * x ^ 2 + y ^ 2 := by
    have heq : ∀ i : Fin (2 * r + 1), (p i) ^ 2 = if i.val < r + 1 then x ^ 2 else if i.val = r + 1 then y ^ 2 else 0 := by
      intro i; dsimp [p]; split_ifs <;> ring
    simp_rw [heq]
    have h := hsum_tpl (r + 1) (by omega) (x ^ 2) (y ^ 2)
    rw [h]
  have hq2 : ∑ j : Fin (2 * r + 1), (q j) ^ 2 = (M - 1) * z ^ 2 + w ^ 2 := by
    have heq : ∀ j : Fin (2 * r + 1), (q j) ^ 2 = if j.val < r then z ^ 2 else if j.val = r then w ^ 2 else 0 := by
      intro j; dsimp [q]; split_ifs <;> ring
    have hrM : (r : ℝ) = M - 1 := by dsimp [M, m]; push_cast; ring
    simp_rw [heq]; rw [← hrM]; exact hsum_tpl r (by omega) (z ^ 2) (w ^ 2)
  have hcross : ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
      (if i.val + j.val ≤ 2 * r then p i * q j else 0) =
      (M * x + y) * ((M - 1) * z + w) - y * w := by
    have hsplit :
        (∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), if i.val + j.val ≤ 2 * r then p i * q j else 0) +
        (∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1), if 2 * r < i.val + j.val then p i * q j else 0) =
        (∑ i : Fin (2 * r + 1), p i) * (∑ j : Fin (2 * r + 1), q j) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i.val + j.val ≤ 2 * r
      · simp [h, show ¬ (2 * r < i.val + j.val) by omega]
      · simp [h, show 2 * r < i.val + j.val by omega]
    have hmiss : ∑ i : Fin (2 * r + 1), ∑ j : Fin (2 * r + 1),
        (if 2 * r < i.val + j.val then p i * q j else 0) = y * w := by
      rw [Finset.sum_eq_single (⟨r + 1, by omega⟩ : Fin (2 * r + 1))]
      · rw [Finset.sum_eq_single (⟨r, by omega⟩ : Fin (2 * r + 1))]
        · dsimp [p, q]; simp [show 2 * r < r + 1 + r by omega]
        · intro j _ hne
          by_cases hlt : j.val < r
          · simp [show ¬ (2 * r < r + 1 + j.val) by omega]
          · have hq0 : q j = 0 := by
              have : j.val ≠ r := fun h => hne (Fin.ext h)
              dsimp [q]; simp [hlt, this]
            rw [hq0, mul_zero, ite_self]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hne
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hlt : i.val < r + 1
        · by_cases hj : j.val ≤ r
          · simp [show ¬ (2 * r < i.val + j.val) by omega]
          · have hq0 : q j = 0 := by dsimp [q]; simp [show ¬ j.val < r by omega, show j.val ≠ r by omega]
            rw [hq0, mul_zero, ite_self]
        · have hp0 : p i = 0 := by
            have : i.val ≠ r + 1 := fun h => hne (Fin.ext h)
            dsimp [p]; simp [hlt, this]
          rw [hp0, zero_mul, ite_self]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR] at hsplit; linarith
  -- Direct polynomial verification of sum = 1, L ≠ R, and Q_tri = V_even_asym_ext!
  set nx : ℝ := (α + 1) * ((M - 1) * α ^ 2 - (M - 1) * α - 1)
  set ny : ℝ := (α - 1) * (M * α + 1)
  set nz : ℝ := (α + 1) * (M * α ^ 2 - M * α - 1)
  set nw : ℝ := (M - 1) * α ^ 2 - M * α - 1
  have hsum_num : M * nx + ny + ((M - 1) * nz + nw) = D := by dsimp [nx, ny, nz, nw, D]; ring
  have hsum_one : M * x + y + ((M - 1) * z + w) = 1 := by
    rw [show M * x + y + ((M - 1) * z + w) = (M * nx + ny + ((M - 1) * nz + nw)) / D by
          dsimp [x, y, z, w, nx, ny, nz, nw]; ring,
        hsum_num, div_self hD_neg.ne]
  have hLR_diff : (M * x + y) - ((M - 1) * z + w) = (α - 1) * (α + 1) / D := by
    rw [show (M * x + y) - ((M - 1) * z + w) = (M * nx + ny - ((M - 1) * nz + nw)) / D by
          dsimp [x, y, z, w, nx, ny, nz, nw]; ring]
    congr 1; dsimp [nx, ny, nz, nw]; ring
  have hLR_ne : ∑ i : Fin (2 * r + 1), p i ≠ ∑ j : Fin (2 * r + 1), q j := by
    rw [hL, hR]
    intro heq
    have h0' : (α - 1) * (α + 1) / D = 0 := by linarith [hLR_diff]
    have hne : (α - 1) * (α + 1) / D ≠ 0 := div_ne_zero (mul_ne_zero (by linarith) (by linarith)) hD_neg.ne
    exact hne h0'
  have hQ_eq : Q_tri (2 * r) α p q = V_even_asym_ext (r + 1) α := by
    have hpoly :
        (M * nx + ny + ((M - 1) * nz + nw)) ^ 2 - (M * nx ^ 2 + ny ^ 2) - ((M - 1) * nz ^ 2 + nw ^ 2) +
          2 * α * ((M * nx + ny) * ((M - 1) * nz + nw) - ny * nw) =
        D * (M * (M - 1) * α ^ 4 + 2 * M * (M - 1) * α ^ 3 - M * (M - 1) * α ^ 2
          - 2 * M * (M + 1) * α + 2 * α - 2 * M) := by
      dsimp [nx, ny, nz, nw, D]; ring
    unfold Q_tri V_even_asym_ext
    rw [hL, hR, hp2, hq2, hcross]
    have hlhs :
        (M * x + y + ((M - 1) * z + w)) ^ 2 - (M * x ^ 2 + y ^ 2) - ((M - 1) * z ^ 2 + w ^ 2) +
          2 * α * ((M * x + y) * ((M - 1) * z + w) - y * w) =
        ((M * nx + ny + ((M - 1) * nz + nw)) ^ 2 - (M * nx ^ 2 + ny ^ 2) - ((M - 1) * nz ^ 2 + nw ^ 2) +
          2 * α * ((M * nx + ny) * ((M - 1) * nz + nw) - ny * nw)) / D ^ 2 := by
      dsimp [x, y, z, w, nx, ny, nz, nw]; field_simp [hD_neg.ne]
    rw [hlhs, hpoly]
    change _ = (M * (M - 1) * α ^ 4 + 2 * M * (M - 1) * α ^ 3 - M * (M - 1) * α ^ 2
      - 2 * M * (M + 1) * α + 2 * α - 2 * M) / D
    field_simp [hD_neg.ne]
  exact ⟨p, q, hp, hq, by rw [hL, hR]; exact hsum_one, hLR_ne, hQ_eq⟩

/-- **Theorem T01-G (Exact Full-Space Continuous Borel-Measure Re-Entrant SSB on `(α_re(m), 1)`)**:
    For EVERY even `N = 2r ≥ 6` (`r ≥ 3`, `m = r + 1 ≥ 4`) and EVERY `0 < s, t ≤ 1, 2t - 1 ≥ s`
    with `2r * s ≤ 1 - t < (2r + 1) * s`, there is a UNIQUE exact critical threshold
    `α_re ∈ (1/φ, 1)` (with `α_re < 1 - 1/(6m)` and `α_re < 1/φ + 2/(m - 2)` for `m ≥ 8`) such that:
    1. **Strict Full-Space Re-Entrant SSB (`∀ α ∈ (α_re, 1)`)**:
       - There exists an explicit **non-reflection-symmetric** Borel probability measure `μ_asym ∈ P([0, 1])`
         attaining `V_even_asym_ext m α`;
       - **EVERY SINGLE reflection-symmetric Borel probability measure `μ ∈ P([0, 1])`** (discrete,
         continuous, singular, or fractal, ANY support!) satisfies
         `I_{s,t,α}(μ) ≤ V_even_sym_ext m α < V_even_asym_ext m α = I_{s,t,α}(μ_asym)`!
    2. **Sub-Critical Regime (`∀ α ∈ [1/φ, α_re]`)**:
       - `V_even_asym_ext m α ≤ V_even_sym_ext m α`, and `V_even_sym_ext m α` is the EXACT supremum
         over all reflection-symmetric Borel probability measures on `[0, 1]`! -/
theorem continuous_even_exact_reentrant_ssb (r : ℕ) (hr : 3 ≤ r) (s t : ℝ)
    (hs : 0 < s) (ht1 : t ≤ 1) (h2t : s ≤ 2 * t - 1)
    (hNs : ((2 * r : ℕ) : ℝ) * s ≤ 1 - t) (hNs_lt : 1 - t < ((2 * r + 1 : ℕ) : ℝ) * s) :
    let m := r + 1
    ∃! α_re : ℝ, α_re ∈ Set.Ioo φ_inv 1 ∧ reentrantCubic m α_re = 0 ∧
      α_re < 1 - 1 / (6 * (m : ℝ)) ∧
      (8 ≤ m → α_re < φ_inv + 2 / ((m : ℝ) - 2)) ∧
      (∀ α ∈ Set.Ioo α_re 1,
        (∃ μ_asym : Measure ℝ, IsUnitIntervalProb μ_asym ∧ ¬ IsReflectionSymmetric μ_asym ∧
          twoThresholdEnergy s t α μ_asym = V_even_asym_ext m α) ∧
        (∀ μ : Measure ℝ, IsUnitIntervalProb μ → IsReflectionSymmetric μ →
          twoThresholdEnergy s t α μ ≤ V_even_sym_ext m α ∧
          V_even_sym_ext m α < V_even_asym_ext m α)) ∧
      (∀ α ∈ Set.Icc φ_inv α_re,
        V_even_asym_ext m α ≤ V_even_sym_ext m α ∧
        (∀ μ : Measure ℝ, IsUnitIntervalProb μ → IsReflectionSymmetric μ →
          twoThresholdEnergy s t α μ ≤ V_even_sym_ext m α) ∧
        (∃ μ_sym : Measure ℝ, IsUnitIntervalProb μ_sym ∧ IsReflectionSymmetric μ_sym ∧
          twoThresholdEnergy s t α μ_sym = V_even_sym_ext m α)) := by
  intro m
  have hm4 : 4 ≤ m := by dsimp [m]; omega
  have hm2 : 2 ≤ m := by omega
  obtain ⟨α_re, ⟨hmem, hroot, hlt6, hsign, hasymp⟩, _⟩ := reentrant_exact_root_exists_unique m hm4
  refine ⟨α_re, ⟨hmem, hroot, hlt6, hasymp, ?_, ?_⟩, ?_⟩
  · -- Part 1: `α ∈ (α_re, 1)` -> Full-space strict SSB against ALL reflection-symmetric Borel measures!
    intro α ⟨hα_gt, hα_lt⟩
    have hφ_le : φ_inv ≤ α := (lt_trans hmem.1 hα_gt).le
    have hα_pos : 0 < α := lt_of_lt_of_le φ_inv_pos hφ_le
    have hP_pos : 0 < reentrantCubic m α := (hsign α ⟨hφ_le, hα_lt.le⟩).2 hα_gt
    have hD1 := D1_neg m hm2 α hα_pos hα_lt
    have hD2 := D2_neg m hm2 α hα_pos hα_lt
    have hdiff := V_even_reentrant_diff m hm2 α hα_pos hα_lt
    have hV_lt : V_even_sym_ext m α < V_even_asym_ext m α := by
      have hnum : 0 < (α - 1) ^ 2 * reentrantCubic m α := mul_pos (sq_pos_of_ne_zero (by linarith)) hP_pos
      have hden : 0 < 2 * (((m : ℝ) - 1) * α ^ 2 - ((m : ℝ) - 2) * α - ((m : ℝ) + 1)) *
          (2 * (m : ℝ) * ((m : ℝ) - 1) * α ^ 3 + (2 * (m : ℝ) - 1) * α ^ 2
            - 2 * ((m : ℝ) ^ 2 + (m : ℝ) - 1) * α - (2 * (m : ℝ) + 1)) := by nlinarith
      have hpos : 0 < V_even_asym_ext m α - V_even_sym_ext m α := by rw [hdiff]; exact div_pos hnum hden
      linarith
    constructor
    · -- Construct explicit non-reflection-symmetric Borel probability measure achieving `V_even_asym_ext m α`:
      obtain ⟨p, q, hp, hq, hsum, hLR_ne, hQ⟩ := Q_tri_even_asym_ext_attained r (by omega) α hα_pos hα_lt
      obtain ⟨hprob, hE⟩ := twoSidedAtomic_realization (2 * r) s t α hs ht1 h2t hNs hNs_lt p q hp hq hsum
      exact ⟨twoSidedAtomic (2 * r) s p q, hprob,
        twoSidedAtomic_not_reflectionSymmetric (2 * r) s t hs h2t hNs p q hp hq hLR_ne,
        by rw [hE, hQ]⟩
    · -- ALL reflection-symmetric Borel measures bounded by `V_even_sym_ext m α < V_even_asym_ext m α`!
      intro μ hμ hrefl
      exact ⟨(continuous_even_full_symmetric_sup r (by omega) s t α hs ht1 h2t hφ_le hα_lt hNs hNs_lt).1 μ hμ hrefl,
             hV_lt⟩
  · -- Part 2: `α ∈ [1/φ, α_re]` -> `V_even_asym_ext ≤ V_even_sym_ext = sup_{sym} I`!
    intro α ⟨hφ_le, hα_le⟩
    have hα_lt1 : α < 1 := lt_of_le_of_lt hα_le hmem.2
    have hα_pos : 0 < α := lt_of_lt_of_le φ_inv_pos hφ_le
    have hP_le0 : reentrantCubic m α ≤ 0 := by
      rcases eq_or_lt_of_le hα_le with rfl | hlt
      · exact hroot.le
      · exact ((hsign α ⟨hφ_le, hα_lt1.le⟩).1 hlt).le
    have hD1 := D1_neg m hm2 α hα_pos hα_lt1
    have hD2 := D2_neg m hm2 α hα_pos hα_lt1
    have hdiff := V_even_reentrant_diff m hm2 α hα_pos hα_lt1
    have hV_le : V_even_asym_ext m α ≤ V_even_sym_ext m α := by
      have hnum : (α - 1) ^ 2 * reentrantCubic m α ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hP_le0
      have hden : 0 < 2 * (((m : ℝ) - 1) * α ^ 2 - ((m : ℝ) - 2) * α - ((m : ℝ) + 1)) *
          (2 * (m : ℝ) * ((m : ℝ) - 1) * α ^ 3 + (2 * (m : ℝ) - 1) * α ^ 2
            - 2 * ((m : ℝ) ^ 2 + (m : ℝ) - 1) * α - (2 * (m : ℝ) + 1)) := by nlinarith
      have hle0 : V_even_asym_ext m α - V_even_sym_ext m α ≤ 0 := by rw [hdiff]; exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
      linarith
    have hsup := continuous_even_full_symmetric_sup r (by omega) s t α hs ht1 h2t hφ_le hα_lt1 hNs hNs_lt
    exact ⟨hV_le, hsup.1, hsup.2⟩
  · -- Uniqueness of `α_re`:
    intro y ⟨hy_mem, hy_root, _, _, _, _⟩
    by_contra hne
    have hy' := hsign y ⟨hy_mem.1.le, hy_mem.2.le⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hy'.1 hlt]
    · linarith [hy'.2 hgt]

end TheoremataNoctis.T01
