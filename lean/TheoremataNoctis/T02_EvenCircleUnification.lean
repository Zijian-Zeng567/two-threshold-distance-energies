import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TheoremataNoctis.T02_CircleBorelRigidity

/-!
# Theoremata Noctis — T02 Module 6: Complete Even-`m` (`m = 2k ≥ 6`) Unification on `UnitAddCircle = ℝ / ℤ`
## Exact Antipodal Sum/Difference Reduction to `C_k` (`0 < α < 1`), Universal `C_4` Mantel Plateau (`α ≥ 1`),
## Universal Constant Algebraic Slope Jump `ΔE(1) = 1/16` (`k ≥ 5`),
## Zero-Loss Borel Folding, and Universal 4-Edge Alternating-Chain Atomic Rigidity (`∃! u0 ∈ [0, 1)`)

For EVERY even `m = 2k ≥ 6` (`k ≥ 3`) with commensurate thresholds `s = 1 / (2k)`, `t = (k - 1) / (2k)`
and EVERY coupling `α > 0`, the folded distance graph is the cubic circulant
`G_{2k} = Cay(ℤ/(2k)ℤ, {k - 1, k, k + 1})`, which is the **`k`-gonal prism `C_k □ K_2` for odd `k ≥ 3`**
and the **Möbius ladder `M_{2k}` for even `k ≥ 4`**. This module proves with `0 sorry`, `0 admit`,
`0 axiom`, `0 native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only:

1. **`F_even_antipodal_decomp`**: Exact antipodal sum/difference SOS identity for ALL `k ≥ 3`, `α : ℝ`,
   and `w : Fin (2k) → ℝ` (`p_i = w_i + w_{i+k}`, `d_i = w_i - w_{i+k}`):
     `F_even k α w = 1 - ((1 - α)/2) ∑ p_i^2 + α ∑_{C_k} p_i p_{i+1}`
                   `- ((1 - α)/2) ∑ d_i^2 - (α/2) S_twist k d`.
2. **`even_graph_below_one_reduction`**: For EVERY `k ≥ 5` and EVERY `0 < α < 1`, `d = 0` is strictly
   forced and `F_even k α w = 1 + ((1 - α)/2) (F_cycle k (α/(1-α)) p - 1)`, transporting ALL FIVE
   regimes of `cycle_complete_chebyshev_cascade` (with rescaled critical points `α_even = β / (1 + β)`
   and terminal doubled `P_3` phase on `(φ_inv, 1)` attaining `(1 + α)/2 + 1/(3 + α)`).
3. **`even_graph_at_one_and_above`**: For EVERY `k ≥ 5`:
   - `α = 1`: `F_even k 1 w ≤ 5/4`, with equality iff `w` is antipodal-symmetric and `p` is a 3-path
     `(u, 1/2, 1/2 - u)` on `C_k` (connecting consecutive uniform `C_4` states);
   - `α > 1`: `G_{2k}` is triangle-free (`A_even k w ≤ 1/2`), giving `F_even k α w ≤ (3 + 2α)/4`
     with equality iff `w` is one of the `k` uniform `C_4` cycles (`1/4` on `{c, c+1, c+k, c+1+k}`);
   - Exact universal constant algebraic `t`-energy slope jump at `α = 1`:
     `A_even k (w_even_C4 k 0) - A_even k (w_even_seg1 k 0 (1/4)) = 1/2 - 7/16 = 1/16` for ALL `k ≥ 5`!
4. **`circle_even_borel_folding_and_attainment`**: Zero-loss Borel folding
   `twoThresholdMetricEnergy (1/(2k)) ((k-1)/(2k)) α μ ≤ F_even k α (evenWeight k μ)` for ALL `k ≥ 3`,
   `α ≥ 0`, `μ ∈ P(UnitAddCircle)`, with a.e. zero-loss conditions on `+1` and `+(k - 1)` edges and exact lattice attainment.
5. **`circle_even_O2_unification_master` & `circle_even_below_one_atomic_rigidity_unique`**:
   Universal 4-edge alternating chain (`i → i+1 → i+k → i+k+1 → i`, plus 3-edge `t`-cycle for `k = 3`
   triangles) proving that for ALL even `m = 2k ≥ 6` (`k ≥ 3`) and ALL `α > 0`, EVERY global Borel
   maximizer `μ ∈ P(UnitAddCircle)` is PURELY ATOMIC on a UNIQUE rigidly rotated regular `2k`-gon
   lattice (`∃! u0 ∈ [0, 1)`), unifying `k = 3` (`K_3 □ K_2`), `k = 4` (`M_8`), and ALL `k ≥ 5`
   (`C_k □ K_2` for odd `k`, `M_{2k}` for even `k`)!
-/

namespace TheoremataNoctis.T02

open MeasureTheory Set
open scoped BigOperators ENNReal Classical

/-- Reciprocal golden ratio `φ_inv = (√5 - 1) / 2 = 1 / φ_gold`. -/
noncomputable def φ_inv : ℝ := (Real.sqrt 5 - 1) / 2

/-! =========================================================================
    MODULAR ARITHMETIC HELPERS (SYMBOLIC `k` & `2k`)
    ========================================================================= -/

private lemma mod_add_shift {a b n : ℕ} : ((a % n) + b) % n = (a + b) % n := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma mod_add_sub_cancel {a d n : ℕ} (ha : a < n) (_hd : d ≤ n) :
    ((a + d) % n + (n - d)) % n = a := by
  rw [mod_add_shift, show a + d + (n - d) = a + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private lemma mod_add_inj {a b d n : ℕ} (ha : a < n) (hb : b < n) (hd : d ≤ n)
    (h : (a + d) % n = (b + d) % n) : a = b := by
  have := congrArg (fun x => (x + (n - d)) % n) h
  rwa [mod_add_sub_cancel ha hd, mod_add_sub_cancel hb hd] at this

private lemma mod_add_ne_of_lt {a d1 d2 n : ℕ} (hd1 : d1 < n) (hd2 : d2 < n) (hne : d1 ≠ d2) :
    (a + d1) % n ≠ (a + d2) % n := fun h => by
  have ha : a % n < n := Nat.mod_lt a (by omega)
  have h' : (d1 + a % n) % n = (d2 + a % n) % n := by
    rw [Nat.add_comm d1, Nat.add_comm d2, mod_add_shift, mod_add_shift]; exact h
  exact hne (mod_add_inj hd1 hd2 ha.le h')

private lemma mod_lt2_cases {a n : ℕ} (ha : a < 2 * n) :
    (a < n ∧ a % n = a) ∨ (n ≤ a ∧ a % n = a - n) := by
  by_cases h : a < n
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · refine Or.inr ⟨by omega, ?_⟩
    have h1 : a = (a - n) + n := by omega
    conv_lhs => rw [h1]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma mod_eq_sub_of_ge {a n : ℕ} (h1 : n ≤ a) (h2 : a < 2 * n) : a % n = a - n := by
  rcases mod_lt2_cases h2 with ⟨hlt, _⟩ | ⟨_, heq⟩
  · omega
  · exact heq

private lemma mod_step_val {a n d : ℕ} (_hd : d < n) :
    ((a % n) + d) % n = (a + d) % n := mod_add_shift

private lemma cycle_add_ne {k a d1 d2 : ℕ} (hd1 : d1 < k) (hd2 : d2 < k) (hne : d1 ≠ d2) :
    (a + d1) % k ≠ (a + d2) % k := mod_add_ne_of_lt hd1 hd2 hne

/-! =========================================================================
    PART 1: EVEN-`m` CUBIC CIRCULANT `G_{2k}` (`C_k □ K_2` / `M_{2k}`) & EXACT ANTIPODAL SOS IDENTITY
    ========================================================================= -/

/-- Adjacency predicate on `G_{2k} = Cay(ℤ / (2k)ℤ, {k - 1, k, k + 1})` (`k ≥ 3`). -/
def evenAdj (k : ℕ) (a b : Fin (2 * k)) : Prop :=
  (a.val + k - 1) % (2 * k) = b.val ∨
  (a.val + k) % (2 * k) = b.val ∨
  (a.val + k + 1) % (2 * k) = b.val

/-- Directed adjacency quadratic form `A_even k w = ∑_{a ~ b} w a * w b` on `G_{2k}`. -/
noncomputable def A_even (k : ℕ) (w : Fin (2 * k) → ℝ) : ℝ :=
  ∑ i : Fin (2 * k), ∑ j : Fin (2 * k), if evenAdj k i j then w i * w j else 0

/-- Two-threshold quadratic energy on `G_{2k}`: `F_even k α w = 1 - ∑ w_j^2 + α * A_even k w`. -/
noncomputable def F_even (k : ℕ) (α : ℝ) (w : Fin (2 * k) → ℝ) : ℝ :=
  1 - ∑ i : Fin (2 * k), (w i) ^ 2 + α * A_even k w

/-- Twisted (anti-periodic) difference energy `S_twist k d = ∑_{i < k-1} (d_i + d_{i+1})^2 + (d_{k-1} - d_0)^2`. -/
noncomputable def S_twist (k : ℕ) (d : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k,
    if h : i.val + 1 < k then (d i + d ⟨i.val + 1, h⟩) ^ 2
    else (d i - d ⟨0, by have := i.isLt; omega⟩) ^ 2

/-- Antipodal sum projection `p_i = w_i + w_{i + k}` (`i : Fin k`). -/
noncomputable def antiSum (k : ℕ) (w : Fin (2 * k) → ℝ) (i : Fin k) : ℝ :=
  w ⟨i.val, by have := i.isLt; omega⟩ + w ⟨i.val + k, by have := i.isLt; omega⟩

/-- Antipodal difference projection `d_i = w_i - w_{i + k}` (`i : Fin k`). -/
noncomputable def antiDiff (k : ℕ) (w : Fin (2 * k) → ℝ) (i : Fin k) : ℝ :=
  w ⟨i.val, by have := i.isLt; omega⟩ - w ⟨i.val + k, by have := i.isLt; omega⟩

/-- Rescaled even-`m` symmetry-breaking threshold `α_even_ssb k = α_ssb k / (1 + α_ssb k)`. -/
noncomputable def α_even_ssb (k : ℕ) : ℝ := α_ssb k / (1 + α_ssb k)

/-- Rescaled even-`m` path-cascade threshold `α_even_path r = α_path r / (1 + α_path r)`. -/
noncomputable def α_even_path (r : ℕ) : ℝ := α_path r / (1 + α_path r)

/-- Exact 3-neighbor form of `A_even k w` for all `k ≥ 3`. -/
private lemma A_even_eq_three_nbrs (k : ℕ) (hk : 3 ≤ k) (w : Fin (2 * k) → ℝ) :
    A_even k w = ∑ i : Fin (2 * k), w i *
      (w ⟨(i.val + k - 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ +
       w ⟨(i.val + k) % (2 * k), Nat.mod_lt _ (by omega)⟩ +
       w ⟨(i.val + k + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) := by
  unfold A_even
  refine Finset.sum_congr rfl fun i _ => ?_
  let j1 : Fin (2 * k) := ⟨(i.val + k - 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
  let j2 : Fin (2 * k) := ⟨(i.val + k) % (2 * k), Nat.mod_lt _ (by omega)⟩
  let j3 : Fin (2 * k) := ⟨(i.val + k + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
  have h12 : j1 ≠ j2 := fun h => by
    have hv : (i.val + (k - 1)) % (2 * k) = (i.val + k) % (2 * k) := by
      have := congrArg Fin.val h; dsimp [j1, j2] at this; rwa [show i.val + k - 1 = i.val + (k - 1) by omega] at this
    exact mod_add_ne_of_lt (by omega) (by omega) (by omega) hv
  have h13 : j1 ≠ j3 := fun h => by
    have hv : (i.val + (k - 1)) % (2 * k) = (i.val + (k + 1)) % (2 * k) := by
      have := congrArg Fin.val h; dsimp [j1, j3] at this
      rwa [show i.val + k - 1 = i.val + (k - 1) by omega, show i.val + k + 1 = i.val + (k + 1) by omega] at this
    exact mod_add_ne_of_lt (by omega) (by omega) (by omega) hv
  have h23 : j2 ≠ j3 := fun h => by
    have hv : (i.val + k) % (2 * k) = (i.val + (k + 1)) % (2 * k) := by
      have := congrArg Fin.val h; dsimp [j2, j3] at this
      rwa [show i.val + k + 1 = i.val + (k + 1) by omega] at this
    exact mod_add_ne_of_lt (by omega) (by omega) (by omega) hv
  have hpt : ∀ j : Fin (2 * k), (if evenAdj k i j then w i * w j else 0) =
      (if j = j1 then w i * w j1 else 0) +
      (if j = j2 then w i * w j2 else 0) +
      (if j = j3 then w i * w j3 else 0) := fun j => by
    by_cases h1 : j = j1
    · subst h1; have ha : evenAdj k i j1 := Or.inl rfl
      simp only [ha, h12, h13, ↓reduceIte, add_zero]
    · by_cases h2 : j = j2
      · subst h2; have ha : evenAdj k i j2 := Or.inr (Or.inl rfl)
        simp only [ha, h1, h23, ↓reduceIte, zero_add, add_zero]
      · by_cases h3 : j = j3
        · subst h3; have ha : evenAdj k i j3 := Or.inr (Or.inr rfl)
          simp only [ha, h1, h2, ↓reduceIte, zero_add]
        · have hna : ¬ evenAdj k i j := by
            rintro (e1 | e2 | e3)
            · exact h1 (Fin.ext e1.symm)
            · exact h2 (Fin.ext e2.symm)
            · exact h3 (Fin.ext e3.symm)
          simp only [hna, h1, h2, h3, ↓reduceIte, add_zero]
  simp_rw [hpt, Finset.sum_add_distrib]
  have hsingle : ∀ (a : Fin (2 * k)) (v : ℝ), (∑ j : Fin (2 * k), if j = a then v else 0) = v := fun a v => by
    rw [Finset.sum_eq_single a (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h)]; simp
  rw [hsingle, hsingle, hsingle]; ring

/-- Helper: splitting any sum over `Fin (2 * k)` into the first half `i` and antipodal half `i + k`. -/
private lemma sum_fin_two_mul (k : ℕ) (f : Fin (2 * k) → ℝ) :
    ∑ j : Fin (2 * k), f j =
      ∑ i : Fin k, (f ⟨i.val, by have := i.isLt; omega⟩ + f ⟨i.val + k, by have := i.isLt; omega⟩) := by
  rw [Finset.sum_add_distrib]
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 * k) => j.val < k) f).symm
  rw [hsplit]
  congr 1
  · symm
    refine Finset.sum_bij (fun i _ => (⟨i.val, by have := i.isLt; omega⟩ : Fin (2 * k)))
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; exact this))
      (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  · symm
    refine Finset.sum_bij (fun i _ => (⟨i.val + k, by have := i.isLt; omega⟩ : Fin (2 * k)))
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun j hj => ⟨⟨j.val - k, by have := j.isLt; have := (Finset.mem_filter.mp hj).2; omega⟩,
        Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
      (fun _ _ => rfl)

/-- **Theorem T02-F1 (Universal Antipodal Sum/Difference SOS Identity on `G_{2k}` for ALL `k ≥ 3`)**:
    For EVERY `k ≥ 3`, EVERY `α : ℝ`, and EVERY `w : Fin (2k) → ℝ`, letting `p = antiSum k w` and
    `d = antiDiff k w`:
    (1) `∑ i : Fin k, p i = ∑ j : Fin (2k), w j`;
    (2) `A_even k w = (1/2) ∑ (p_i^2 - d_i^2) + ∑_{C_k} p_i p_{i+1} + ∑ d_i^2 - (1/2) S_twist k d`;
    (3) `F_even k α w = 1 - ((1 - α)/2) ∑ p_i^2 + α ∑_{C_k} p_i p_{i+1} - ((1 - α)/2) ∑ d_i^2 - (α/2) S_twist k d`! -/
theorem F_even_antipodal_decomp (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (w : Fin (2 * k) → ℝ) :
    let p := antiSum k w
    let d := antiDiff k w
    (∑ i : Fin k, p i = ∑ j : Fin (2 * k), w j) ∧
    (A_even k w =
      (1 / 2) * ∑ i : Fin k, (p i) ^ 2 +
      ∑ i : Fin k, p i * p ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ +
      (1 / 2) * ∑ i : Fin k, (d i) ^ 2 - (1 / 2) * S_twist k d) ∧
    (F_even k α w =
      1 - ((1 - α) / 2) * ∑ i : Fin k, (p i) ^ 2 +
      α * ∑ i : Fin k, p i * p ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ -
      ((1 - α) / 2) * ∑ i : Fin k, (d i) ^ 2 - (α / 2) * S_twist k d) := by
  intro p d
  have hsum_p : ∑ i : Fin k, p i = ∑ j : Fin (2 * k), w j := by
    rw [sum_fin_two_mul k w]; rfl
  have hsq : ∑ j : Fin (2 * k), (w j) ^ 2 =
      (1 / 2) * ∑ i : Fin k, (p i) ^ 2 + (1 / 2) * ∑ i : Fin k, (d i) ^ 2 := by
    rw [sum_fin_two_mul k (fun j => (w j) ^ 2), ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [p, d, antiSum, antiDiff]; ring
  -- Split `A_even k w` into antipodal term + shift `+(k+1)` + shift `+(k-1)`!
  have hA : A_even k w =
      (1 / 2) * ∑ i : Fin k, (p i) ^ 2 +
      ∑ i : Fin k, p i * p ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ +
      (1 / 2) * ∑ i : Fin k, (d i) ^ 2 - (1 / 2) * S_twist k d := by
    rw [A_even_eq_three_nbrs k hk w]
    -- Split the 3-neighbor sum into 3 separate sums
    have hsplit3 :
        (∑ j : Fin (2 * k), w j *
          (w ⟨(j.val + k - 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ +
           w ⟨(j.val + k) % (2 * k), Nat.mod_lt _ (by omega)⟩ +
           w ⟨(j.val + k + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩)) =
        (∑ j : Fin (2 * k), w j * w ⟨(j.val + k) % (2 * k), Nat.mod_lt _ (by omega)⟩) +
        (∑ j : Fin (2 * k), w j * w ⟨(j.val + k + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) +
        (∑ j : Fin (2 * k), w j * w ⟨(j.val + k - 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    -- Shift `+(k-1)` equals shift `+(k+1)` by reindexing `j' = (j + k - 1) % (2k)`!
    have hsym_cross :
        (∑ j : Fin (2 * k), w j * w ⟨(j.val + k - 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) =
        (∑ j : Fin (2 * k), w j * w ⟨(j.val + k + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) := by
      refine Finset.sum_bij (fun j _ => ⟨(j.val + k - 1) % (2 * k), Nat.mod_lt _ (by omega)⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => Fin.ext (by
          have hv : (a.val + (k - 1)) % (2 * k) = (b.val + (k - 1)) % (2 * k) := by
            have := congrArg Fin.val heq; dsimp at this
            rwa [show a.val + k - 1 = a.val + (k - 1) by omega, show b.val + k - 1 = b.val + (k - 1) by omega] at this
          exact mod_add_inj a.isLt b.isLt (by omega) hv))
        (fun j _ => ⟨⟨(j.val + k + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _,
          Fin.ext (by
            change ((j.val + k + 1) % (2 * k) + k - 1) % (2 * k) = j.val
            rw [show j.val + k + 1 = j.val + (k + 1) by omega,
                show (j.val + (k + 1)) % (2 * k) + k - 1 = (j.val + (k + 1)) % (2 * k) + (2 * k - (k + 1)) by omega]
            exact mod_add_sub_cancel j.isLt (by omega))⟩)
        (fun j _ => by
          have hback : (⟨((j.val + k - 1) % (2 * k) + k + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = j :=
            Fin.ext (by
              change ((j.val + k - 1) % (2 * k) + k + 1) % (2 * k) = j.val
              rw [show j.val + k - 1 = j.val + (k - 1) by omega,
                  show (j.val + (k - 1)) % (2 * k) + k + 1 = (j.val + (k - 1)) % (2 * k) + (2 * k - (k - 1)) by omega]
              exact mod_add_sub_cancel j.isLt (by omega))
          rw [hback, mul_comm])
    -- Antipodal sum `∑_j w_j w_{j+k} = (1/2) ∑_i (p_i^2 - d_i^2)`!
    have hant :
        (∑ j : Fin (2 * k), w j * w ⟨(j.val + k) % (2 * k), Nat.mod_lt _ (by omega)⟩) =
        (1 / 2) * ∑ i : Fin k, ((p i) ^ 2 - (d i) ^ 2) := by
      rw [sum_fin_two_mul k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (⟨(i.val + k) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
          ⟨i.val + k, by have := i.isLt; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by have := i.isLt; omega))
      have h2 : (⟨(i.val + k + k) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
          ⟨i.val, by have := i.isLt; omega⟩ := Fin.ext (by
        change (i.val + k + k) % (2 * k) = i.val
        rw [show i.val + k + k = i.val + 2 * k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := i.isLt; omega)])
      dsimp only; rw [h1, h2]; dsimp [p, d, antiSum, antiDiff]; ring
    -- Cross sum `2 * ∑_j w_j w_{j+k+1} = ∑_i (p_i p_{i+1} + ε_i d_i d_{i+1})`!
    have hcross :
        2 * (∑ j : Fin (2 * k), w j * w ⟨(j.val + k + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) =
        ∑ i : Fin k, (p i * p ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ +
          if h : i.val + 1 < k then -(d i * d ⟨i.val + 1, h⟩)
          else d i * d ⟨0, by have := i.isLt; omega⟩) := by
      rw [sum_fin_two_mul k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hlt : i.val + 1 < k
      · simp only [hlt, ↓reduceDIte]
        have h1 : (⟨(i.val + k + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
            ⟨(i.val + 1) + k, by omega⟩ := Fin.ext (by
          change (i.val + k + 1) % (2 * k) = (i.val + 1) + k
          rw [Nat.mod_eq_of_lt (by omega)]; omega)
        have h2 : (⟨(i.val + k + k + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
            ⟨i.val + 1, by omega⟩ := Fin.ext (by
          change (i.val + k + k + 1) % (2 * k) = i.val + 1
          rw [show i.val + k + k + 1 = (i.val + 1) + 2 * k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        have h3 : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨i.val + 1, hlt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hlt)
        rw [h1, h2, h3]; dsimp [p, d, antiSum, antiDiff]; ring
      · simp only [hlt, ↓reduceDIte]
        have hi_last : i.val + 1 = k := by have := i.isLt; omega
        have h1 : (⟨(i.val + k + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
            ⟨0, by omega⟩ := Fin.ext (by
          change (i.val + k + 1) % (2 * k) = 0
          rw [show i.val + k + 1 = 2 * k by omega, Nat.mod_self])
        have h2 : (⟨(i.val + k + k + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
            ⟨0 + k, by omega⟩ := Fin.ext (by
          change (i.val + k + k + 1) % (2 * k) = 0 + k
          rw [show i.val + k + k + 1 = k + 2 * k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega)
        have h3 : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ :=
          Fin.ext (by change (i.val + 1) % k = 0; rw [hi_last, Nat.mod_self])
        rw [h1, h2, h3]; dsimp [p, d, antiSum, antiDiff]; ring
    -- Exact twisted square identity: `S_twist k d = 2 ∑ d_i^2 - 2 ∑ ε_i d_i d_{i+1}`!
    have htwist : S_twist k d =
        2 * ∑ i : Fin k, (d i) ^ 2 -
        2 * ∑ i : Fin k, (if h : i.val + 1 < k then -(d i * d ⟨i.val + 1, h⟩)
                          else d i * d ⟨0, by have := i.isLt; omega⟩) := by
      have hshift_sq : ∑ i : Fin k, (d ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) ^ 2 =
          ∑ i : Fin k, (d i) ^ 2 := by
        refine Finset.sum_bij (fun i _ => ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ heq => Fin.ext (mod_add_inj a.isLt b.isLt (by omega) (congrArg Fin.val heq)))
          (fun j _ => ⟨⟨(j.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _,
            Fin.ext (by
              change ((j.val + k - 1) % k + 1) % k = j.val
              rw [show j.val + k - 1 = j.val + (k - 1) by omega,
                  show (j.val + (k - 1)) % k + 1 = (j.val + (k - 1)) % k + (k - (k - 1)) by omega]
              exact mod_add_sub_cancel j.isLt (by omega))⟩)
          (fun _ _ => rfl)
      have hexp : S_twist k d =
          (∑ i : Fin k, (d i) ^ 2) + (∑ i : Fin k, (d ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) ^ 2) -
          2 * ∑ i : Fin k, (if h : i.val + 1 < k then -(d i * d ⟨i.val + 1, h⟩)
                            else d i * d ⟨0, by have := i.isLt; omega⟩) := by
        unfold S_twist
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hlt : i.val + 1 < k
        · have hmod : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨i.val + 1, hlt⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hlt)
          simp only [hlt, ↓reduceDIte, hmod]; ring
        · have hi_last : i.val + 1 = k := by have := i.isLt; omega
          have hmod : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ :=
            Fin.ext (by change (i.val + 1) % k = 0; rw [hi_last, Nat.mod_self])
          simp only [hlt, ↓reduceDIte, hmod]; ring
      linarith
    rw [hsplit3, hsym_cross]
    have hsplit_p : ∑ i : Fin k, ((p i) ^ 2 - (d i) ^ 2) =
        (∑ i : Fin k, (p i) ^ 2) - (∑ i : Fin k, (d i) ^ 2) := Finset.sum_sub_distrib _ _
    have hsplit_c : ∑ i : Fin k, (p i * p ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ +
          if h : i.val + 1 < k then -(d i * d ⟨i.val + 1, h⟩)
          else d i * d ⟨0, by have := i.isLt; omega⟩) =
        (∑ i : Fin k, p i * p ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) +
        (∑ i : Fin k, if h : i.val + 1 < k then -(d i * d ⟨i.val + 1, h⟩)
                      else d i * d ⟨0, by have := i.isLt; omega⟩) := Finset.sum_add_distrib
    linarith
  refine ⟨hsum_p, hA, ?_⟩
  unfold F_even; rw [hsq, hA]; ring

/-- Exact identification of `F_even 3 α w` with `F_prism6 α w` from `T02_CoexistenceAndEven`. -/
theorem F_even_three_eq_prism6 (α : ℝ) (w : Fin 6 → ℝ) :
    F_even 3 α w = F_prism6 α w := by
  unfold F_even F_prism6
  rw [A_even_eq_three_nbrs 3 (le_refl 3) w]
  change 1 - ∑ i : Fin 6, (w i) ^ 2 + α * ∑ i : Fin 6, w i *
      (w ⟨(i.val + 3 - 1) % 6, Nat.mod_lt _ (by omega)⟩ +
       w ⟨(i.val + 3) % 6, Nat.mod_lt _ (by omega)⟩ +
       w ⟨(i.val + 3 + 1) % 6, Nat.mod_lt _ (by omega)⟩) = _
  rw [Fin.sum_univ_six, Fin.sum_univ_six]
  have hv3 : ((3 : Fin 6).val) = 3 := rfl
  have hv4 : ((4 : Fin 6).val) = 4 := rfl
  have hv5 : ((5 : Fin 6).val) = 5 := rfl
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hv4, hv5,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod]
  have hf0 : (⟨0, by omega⟩ : Fin 6) = 0 := rfl
  have hf1 : (⟨1, by omega⟩ : Fin 6) = 1 := rfl
  have hf2 : (⟨2, by omega⟩ : Fin 6) = 2 := rfl
  have hf3 : (⟨3, by omega⟩ : Fin 6) = 3 := rfl
  have hf4 : (⟨4, by omega⟩ : Fin 6) = 4 := rfl
  have hf5 : (⟨5, by omega⟩ : Fin 6) = 5 := rfl
  simp only [hf0, hf1, hf2, hf3, hf4, hf5]; ring

/-- Exact identification of `F_even 4 α w` with `F_mobius8 α w` from `T02_CoexistenceAndEven`. -/
theorem F_even_four_eq_mobius8 (α : ℝ) (w : Fin 8 → ℝ) :
    F_even 4 α w = F_mobius8 α w := by
  unfold F_even F_mobius8 A_mobius8
  rw [A_even_eq_three_nbrs 4 (by omega) w]
  change 1 - ∑ i : Fin 8, (w i) ^ 2 + α * ∑ i : Fin 8, w i *
      (w ⟨(i.val + 4 - 1) % 8, Nat.mod_lt _ (by omega)⟩ +
       w ⟨(i.val + 4) % 8, Nat.mod_lt _ (by omega)⟩ +
       w ⟨(i.val + 4 + 1) % 8, Nat.mod_lt _ (by omega)⟩) = _
  rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
  have hv3 : ((3 : Fin 8).val) = 3 := rfl
  have hv4 : ((4 : Fin 8).val) = 4 := rfl
  have hv5 : ((5 : Fin 8).val) = 5 := rfl
  have hv6 : ((6 : Fin 8).val) = 6 := rfl
  have hv7 : ((7 : Fin 8).val) = 7 := rfl
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hv4, hv5, hv6, hv7,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod]
  have hf0 : (⟨0, by omega⟩ : Fin 8) = 0 := rfl
  have hf1 : (⟨1, by omega⟩ : Fin 8) = 1 := rfl
  have hf2 : (⟨2, by omega⟩ : Fin 8) = 2 := rfl
  have hf3 : (⟨3, by omega⟩ : Fin 8) = 3 := rfl
  have hf4 : (⟨4, by omega⟩ : Fin 8) = 4 := rfl
  have hf5 : (⟨5, by omega⟩ : Fin 8) = 5 := rfl
  have hf6 : (⟨6, by omega⟩ : Fin 8) = 6 := rfl
  have hf7 : (⟨7, by omega⟩ : Fin 8) = 7 := rfl
  simp only [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7]; ring

/-! =========================================================================
    PART 2: COMPLETE FINITE-GRAPH CLASSIFICATION FOR ALL `k ≥ 5` & ALL `α > 0`
    ========================================================================= -/

/-- **Theorem T02-F2 (Exact Reduction of `G_{2k}` to `C_k` for ALL `k ≥ 5`, `0 < α < 1`)**:
    For EVERY `k ≥ 5`, EVERY `0 < α < 1`, and EVERY `w : Fin (2k) → ℝ`:
      `F_even k α w ≤ 1 + ((1 - α) / 2) * (F_cycle k (α / (1 - α)) (antiSum k w) - 1)`,
    with equality **if and only if** `w` is antipodal-symmetric (`∀ i : Fin k, w i = w (i + k)`).
    In particular, on `(φ_inv, 1)` (where `α / (1 - α) > φ_gold`), the exact global maximum on `Δ_{2k}`
    is `(1 + α) / 2 + 1 / (3 + α)`, attained uniquely up to rotation by the antipodal-doubled `P_3`! -/
theorem even_graph_below_one_reduction (k : ℕ) (hk : 5 ≤ k) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    let β : ℝ := α / (1 - α)
    (∀ w : Fin (2 * k) → ℝ,
      F_even k α w ≤ 1 + ((1 - α) / 2) * (F_cycle k β (antiSum k w) - 1) ∧
      (F_even k α w = 1 + ((1 - α) / 2) * (F_cycle k β (antiSum k w) - 1) ↔
        ∀ i : Fin k, w ⟨i.val, by have := i.isLt; omega⟩ = w ⟨i.val + k, by have := i.isLt; omega⟩)) ∧
    -- Immediate transport of the terminal doubled-`P_3` phase on `(φ_inv, 1)`!
    (φ_inv < α →
      ∀ w : Fin (2 * k) → ℝ, (∀ j, 0 ≤ w j) → ∑ j : Fin (2 * k), w j = 1 →
        F_even k α w ≤ (1 + α) / 2 + 1 / (3 + α) ∧
        (F_even k α w = (1 + α) / 2 + 1 / (3 + α) ↔
          (∀ i : Fin k, w ⟨i.val, by have := i.isLt; omega⟩ = w ⟨i.val + k, by have := i.isLt; omega⟩) ∧
          ∃ sh : ℕ, cycleShift k sh (antiSum k w) = embedPath 0 (by omega) (w_path3_rat β))) := by
  intro β
  have h1ma : 0 < 1 - α := sub_pos.mpr hα1
  have hred : ∀ w : Fin (2 * k) → ℝ,
      F_even k α w ≤ 1 + ((1 - α) / 2) * (F_cycle k β (antiSum k w) - 1) ∧
      (F_even k α w = 1 + ((1 - α) / 2) * (F_cycle k β (antiSum k w) - 1) ↔
        ∀ i : Fin k, w ⟨i.val, by have := i.isLt; omega⟩ = w ⟨i.val + k, by have := i.isLt; omega⟩) := by
    intro w
    have hdec := (F_even_antipodal_decomp k (by omega) α w).2.2
    have hcyc : 1 + ((1 - α) / 2) * (F_cycle k β (antiSum k w) - 1) =
        1 - ((1 - α) / 2) * ∑ i : Fin k, (antiSum k w i) ^ 2 +
        α * ∑ i : Fin k, antiSum k w i * antiSum k w ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
      unfold F_cycle; dsimp [β]; field_simp [h1ma.ne']; ring
    have hgap : (1 + ((1 - α) / 2) * (F_cycle k β (antiSum k w) - 1)) - F_even k α w =
        ((1 - α) / 2) * ∑ i : Fin k, (antiDiff k w i) ^ 2 + (α / 2) * S_twist k (antiDiff k w) := by
      linarith
    have hS_nn : 0 ≤ S_twist k (antiDiff k w) :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> exact sq_nonneg _
    have hd_nn : 0 ≤ ∑ i : Fin k, (antiDiff k w i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have ht1 : 0 ≤ ((1 - α) / 2) * ∑ i : Fin k, (antiDiff k w i) ^ 2 := mul_nonneg (by linarith) hd_nn
    have ht2 : 0 ≤ (α / 2) * S_twist k (antiDiff k w) := mul_nonneg (by linarith) hS_nn
    refine ⟨by linarith, ⟨fun heq => ?_, fun hsym => ?_⟩⟩
    · have hz1 : ((1 - α) / 2) * ∑ i : Fin k, (antiDiff k w i) ^ 2 = 0 := by linarith
      have hsq0 : ∑ i : Fin k, (antiDiff k w i) ^ 2 = 0 := (mul_eq_zero.mp hz1).resolve_left (by linarith)
      intro i
      have hi0 := sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsq0 i (Finset.mem_univ _))
      dsimp [antiDiff] at hi0; linarith
    · have hd0 : ∀ i : Fin k, antiDiff k w i = 0 := fun i => by dsimp [antiDiff]; linarith [hsym i]
      have hsq0 : ∑ i : Fin k, (antiDiff k w i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by rw [hd0 i]; ring
      have hS0 : S_twist k (antiDiff k w) = 0 := by
        unfold S_twist; refine Finset.sum_eq_zero fun i _ => by split_ifs <;> simp [hd0]
      rw [hsq0, hS0] at hgap; linarith
  refine ⟨hred, ?_⟩
  intro hphi w hw hsum1
  have hβ_phi : φ_gold < β := by
    dsimp [β]; rw [lt_div_iff₀ h1ma]
    have hprod : φ_gold * φ_inv = 1 := by
      unfold φ_gold φ_inv; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
    have hsum_phi : φ_gold * (1 - φ_inv) = φ_inv := by
      have h1 : φ_gold - 1 = φ_inv := by unfold φ_gold φ_inv; ring
      linarith
    have hφ_pos : 0 < φ_gold := by unfold φ_gold; positivity
    nlinarith
  have hp_nn : ∀ i : Fin k, 0 ≤ antiSum k w i := fun i => add_nonneg (hw _) (hw _)
  have hp_sum : ∑ i : Fin k, antiSum k w i = 1 := by
    rw [(F_even_antipodal_decomp k (by omega) α w).1, hsum1]
  have hcas := (cycle_complete_chebyshev_cascade k hk).2.2.2.2 β hβ_phi (antiSum k w) hp_nn hp_sum
  have hval_eq : 1 + ((1 - α) / 2) * (2 * (β + 1) ^ 2 / (4 * β + 3) - 1) =
      (1 + α) / 2 + 1 / (3 + α) := by
    dsimp [β]
    have h3a : (0 : ℝ) < 3 + α := by linarith
    have hden : 4 * (α / (1 - α)) + 3 = (3 + α) / (1 - α) := by field_simp [h1ma.ne']; ring
    rw [hden]; field_simp [h1ma.ne', h3a.ne']; ring
  have hr := hred w
  have hbd : 1 + ((1 - α) / 2) * (F_cycle k β (antiSum k w) - 1) ≤ (1 + α) / 2 + 1 / (3 + α) := by
    rw [← hval_eq]
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right hcas.1 1) (by linarith : 0 ≤ (1 - α) / 2)
    linarith
  refine ⟨le_trans hr.1 hbd, ⟨fun heq => ?_, fun ⟨hsym, hpat⟩ => ?_⟩⟩
  · have h1 : F_even k α w = 1 + ((1 - α) / 2) * (F_cycle k β (antiSum k w) - 1) :=
      le_antisymm hr.1 (by linarith)
    have h2 : 1 + ((1 - α) / 2) * (F_cycle k β (antiSum k w) - 1) =
        1 + ((1 - α) / 2) * (2 * (β + 1) ^ 2 / (4 * β + 3) - 1) := by linarith
    have h3 : F_cycle k β (antiSum k w) = 2 * (β + 1) ^ 2 / (4 * β + 3) := by
      have : ((1 - α) / 2) * (F_cycle k β (antiSum k w) - 2 * (β + 1) ^ 2 / (4 * β + 3)) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left (by linarith)]
    exact ⟨hr.2.mp h1, hcas.2.mp h3⟩
  · rw [hr.2.mpr hsym, hcas.2.mpr hpat, hval_eq]

/-- **Lemma T02-F3 (Triangle-Freeness & Weighted Mantel Bound `A_even k w ≤ 1/2` for ALL `k ≥ 4`)**:
    For EVERY `k ≥ 4`, `G_{2k}` is triangle-free (`evenAdj k a b → evenAdj k b c → ¬ evenAdj k a c`)
    and `A_even k w ≤ 1 / 2` for every `w ∈ Δ_{2k}`! -/
theorem even_graph_triangle_free_mantel (k : ℕ) (hk : 4 ≤ k) :
    (∀ a b c : Fin (2 * k), evenAdj k a b → evenAdj k b c → ¬ evenAdj k a c) ∧
    (∀ w : Fin (2 * k) → ℝ, (∀ j, 0 ≤ w j) → ∑ j : Fin (2 * k), w j = 1 → A_even k w ≤ 1 / 2) := by
  have htf : ∀ a b c : Fin (2 * k), evenAdj k a b → evenAdj k b c → ¬ evenAdj k a c := by
    intro a b c hab hbc hac
    have hex_d : ∀ x y : Fin (2 * k), evenAdj k x y →
        ∃ d : ℕ, (d = k - 1 ∨ d = k ∨ d = k + 1) ∧ y.val = (x.val + d) % (2 * k) := by
      rintro x y (h | h | h)
      · exact ⟨k - 1, Or.inl rfl, by rw [← h, show x.val + k - 1 = x.val + (k - 1) by omega]⟩
      · exact ⟨k, Or.inr (Or.inl rfl), h.symm⟩
      · exact ⟨k + 1, Or.inr (Or.inr rfl), by rw [← h, show x.val + k + 1 = x.val + (k + 1) by omega]⟩
    obtain ⟨d1, hd1, h1⟩ := hex_d a b hab
    obtain ⟨d2, hd2, h2⟩ := hex_d b c hbc
    obtain ⟨d3, hd3, h3⟩ := hex_d a c hac
    have hc1 : c.val = (a.val + (d1 + d2) % (2 * k)) % (2 * k) := by
      rw [h2, h1, mod_add_shift, Nat.add_assoc]
      symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hne : (d1 + d2) % (2 * k) ≠ d3 := by
      rcases hd1 with rfl | rfl | rfl <;> rcases hd2 with rfl | rfl | rfl <;>
        rcases hd3 with rfl | rfl | rfl
      all_goals first
        | (rw [Nat.mod_eq_of_lt (by omega)]; omega)
        | (rw [mod_eq_sub_of_ge (by omega) (by omega)]; omega)
    exact mod_add_ne_of_lt (Nat.mod_lt _ (by omega)) (by rcases hd3 with rfl | rfl | rfl <;> omega) hne (hc1.symm.trans h3)
  refine ⟨htf, ?_⟩
  intro w hw hsum1
  let deg : Fin (2 * k) → ℝ := fun i => ∑ j : Fin (2 * k), if evenAdj k i j then w j else 0
  have hsym : ∀ a b : Fin (2 * k), evenAdj k a b → evenAdj k b a := by
    rintro a b (h | h | h)
    · right; right
      rw [← h, show a.val + k - 1 = a.val + (k - 1) by omega,
          show (a.val + (k - 1)) % (2 * k) + k + 1 = (a.val + (k - 1)) % (2 * k) + (2 * k - (k - 1)) by omega]
      exact mod_add_sub_cancel a.isLt (by omega)
    · right; left
      rw [← h, show (a.val + k) % (2 * k) + k = (a.val + k) % (2 * k) + (2 * k - k) by omega]
      exact mod_add_sub_cancel a.isLt (by omega)
    · left
      rw [← h, show a.val + k + 1 = a.val + (k + 1) by omega,
          show (a.val + (k + 1)) % (2 * k) + k - 1 = (a.val + (k + 1)) % (2 * k) + (2 * k - (k + 1)) by omega]
      exact mod_add_sub_cancel a.isLt (by omega)
  have hE : A_even k w = ∑ i : Fin (2 * k), w i * deg i := by
    unfold A_even; refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [deg]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have hdeg_sum_le : ∀ a b : Fin (2 * k), evenAdj k a b → deg a + deg b ≤ 1 := fun a b hab => by
    dsimp [deg]; rw [← Finset.sum_add_distrib, ← hsum1]
    refine Finset.sum_le_sum fun c _ => ?_
    by_cases hac : evenAdj k a c
    · have hnbc : ¬ evenAdj k b c := fun hbc => htf a b c hab hbc hac
      simp only [hac, hnbc, ↓reduceIte, add_zero, le_refl]
    · by_cases hbc : evenAdj k b c
      · simp only [hac, hbc, ↓reduceIte, zero_add, le_refl]
      · simp only [hac, hbc, ↓reduceIte, add_zero]; exact hw c
  -- Exact weighted Mantel-Friendship identity: `A - 2 ∑ w_i deg_i^2 = ∑_{a~b} w_a w_b (1 - deg a - deg b) ≥ 0`!
  have h2sq : 2 * ∑ i : Fin (2 * k), w i * (deg i) ^ 2 ≤ A_even k w := by
    have hpair_deg : 2 * ∑ i : Fin (2 * k), w i * (deg i) ^ 2 =
        ∑ a : Fin (2 * k), ∑ b : Fin (2 * k), if evenAdj k a b then w a * w b * (deg a + deg b) else 0 := by
      have h1 : ∑ a : Fin (2 * k), ∑ b : Fin (2 * k), (if evenAdj k a b then w a * w b * deg a else 0) =
          ∑ a : Fin (2 * k), w a * (deg a) ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have : ∀ b, (if evenAdj k a b then w a * w b * deg a else 0) =
            (w a * deg a) * (if evenAdj k a b then w b else 0) := fun b => by split_ifs <;> ring
        simp_rw [this, ← Finset.mul_sum]; dsimp [deg]; ring
      have h2 : ∑ a : Fin (2 * k), ∑ b : Fin (2 * k), (if evenAdj k a b then w a * w b * deg b else 0) =
          ∑ b : Fin (2 * k), w b * (deg b) ^ 2 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
        have : ∀ a, (if evenAdj k a b then w a * w b * deg b else 0) =
            (w b * deg b) * (if evenAdj k b a then w a else 0) := fun a => by
          by_cases hab : evenAdj k a b
          · have hba := hsym a b hab; simp only [hab, hba, ↓reduceIte]; ring
          · have hnba : ¬ evenAdj k b a := fun hba => hab (hsym b a hba)
            simp only [hab, hnba, ↓reduceIte, mul_zero]
        simp_rw [this, ← Finset.mul_sum]; dsimp [deg]; ring
      have hadd : (∑ a : Fin (2 * k), ∑ b : Fin (2 * k), if evenAdj k a b then w a * w b * (deg a + deg b) else 0) =
          (∑ a : Fin (2 * k), ∑ b : Fin (2 * k), if evenAdj k a b then w a * w b * deg a else 0) +
          (∑ a : Fin (2 * k), ∑ b : Fin (2 * k), if evenAdj k a b then w a * w b * deg b else 0) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      linarith
    have hdiff : A_even k w - 2 * ∑ i : Fin (2 * k), w i * (deg i) ^ 2 =
        ∑ a : Fin (2 * k), ∑ b : Fin (2 * k), if evenAdj k a b then w a * w b * (1 - deg a - deg b) else 0 := by
      rw [hpair_deg]; unfold A_even
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    have hnn : 0 ≤ A_even k w - 2 * ∑ i : Fin (2 * k), w i * (deg i) ^ 2 := by
      rw [hdiff]
      refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
      by_cases hab : evenAdj k a b
      · simp only [hab, ↓reduceIte]
        exact mul_nonneg (mul_nonneg (hw a) (hw b)) (by linarith [hdeg_sum_le a b hab])
      · simp only [hab, ↓reduceIte, le_refl]
    linarith
  have hCS : (A_even k w) ^ 2 ≤ (∑ i : Fin (2 * k), w i) * (∑ i : Fin (2 * k), w i * (deg i) ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin (2 * k) => Real.sqrt (w i)) (fun i : Fin (2 * k) => Real.sqrt (w i) * deg i)
    have hL : ∑ i : Fin (2 * k), Real.sqrt (w i) * (Real.sqrt (w i) * deg i) = A_even k w := by
      rw [hE]; refine Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
    have hR1 : ∑ i : Fin (2 * k), (Real.sqrt (w i)) ^ 2 = ∑ i : Fin (2 * k), w i :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hw i)
    have hR2 : ∑ i : Fin (2 * k), (Real.sqrt (w i) * deg i) ^ 2 = ∑ i : Fin (2 * k), w i * (deg i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hw i)]
    rwa [hL, hR1, hR2] at h1
  have hAnn : 0 ≤ A_even k w := by
    unfold A_even; refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs <;> [exact mul_nonneg (hw i) (hw j); exact le_refl 0]
  rw [hsum1, one_mul] at hCS
  nlinarith

/-- Uniform `C_4` weight vector on `G_{2k}` supported on `{c, c+1, c+k, c+1+k}` (`c : Fin k`). -/
noncomputable def w_even_C4 (k : ℕ) (c : Fin k) : Fin (2 * k) → ℝ := fun j =>
  if j.val = c.val ∨ j.val = (c.val + 1) % k ∨ j.val = c.val + k ∨ j.val = (c.val + 1) % k + k
  then 1 / 4 else 0

/-- 1D coexistence segment weight vector at `α = 1` on `G_{2k}` (`c : Fin k`, `u ∈ [0, 1/2]`):
    antipodal-symmetric with `p_c = 1/2`, `p_{c-1} = u`, `p_{c+1} = 1/2 - u`. -/
noncomputable def w_even_seg1 (k : ℕ) (c : Fin k) (u : ℝ) : Fin (2 * k) → ℝ := fun j =>
  let r : ℕ := j.val % k
  if r = c.val then 1 / 4
  else if r = (c.val + k - 1) % k then u / 2
  else if r = (c.val + 1) % k then (1 / 2 - u) / 2
  else 0

/-- Exact cycle edge-sum bound on `C_k` (`k ≥ 5`): `∑ p_i p_{i+1} ≤ 1/4`, with equality
    iff `p` is a 3-path `(u, 1/2, 1/2 - u)` (`0 ≤ u ≤ 1/2`) centered at some `c : Fin k`! -/
private lemma cycle_edge_sum_le_quarter (k : ℕ) (hk : 5 ≤ k) (p : Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : Fin k, p i = 1) :
    ∑ i : Fin k, p i * p ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ ≤ 1 / 4 ∧
    (∑ i : Fin k, p i * p ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = 1 / 4 ↔
      ∃ (c : Fin k) (u : ℝ), 0 ≤ u ∧ u ≤ 1 / 2 ∧
        ∀ i : Fin k, p i =
          if i = c then 1 / 2
          else if i.val = (c.val + k - 1) % k then u
          else if i.val = (c.val + 1) % k then 1 / 2 - u
          else 0) := by
  let nxt : Fin k → Fin k := fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  let prv : Fin k → Fin k := fun i => ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
  have hprv_val : ∀ i : Fin k, (prv i).val = (i.val + (k - 1)) % k := fun i => by
    dsimp [prv]; rw [show i.val + k - 1 = i.val + (k - 1) by omega]
  have hnxt_val : ∀ i : Fin k, (nxt i).val = (i.val + 1) % k := fun _ => rfl
  have hnxt2_val : ∀ i : Fin k, (nxt (nxt i)).val = (i.val + 2) % k := fun i => by
    dsimp [nxt]; rw [mod_add_shift]
  have hprv2_val : ∀ i : Fin k, (prv (prv i)).val = (i.val + (k - 2)) % k := fun i => by
    dsimp [prv]
    rw [show i.val + k - 1 = i.val + (k - 1) by omega,
        show (i.val + (k - 1)) % k + k - 1 = (i.val + (k - 1)) % k + (k - 1) by omega,
        mod_add_shift, show i.val + (k - 1) + (k - 1) = (i.val + (k - 2)) + k by omega, Nat.add_mod_right]
  have hprv_nxt : ∀ i : Fin k, prv (nxt i) = i := fun i => Fin.ext (by
    rw [hprv_val, hnxt_val]; exact mod_add_sub_cancel i.isLt (by omega))
  have hnxt_prv : ∀ i : Fin k, nxt (prv i) = i := fun i => Fin.ext (by
    rw [hnxt_val, hprv_val, show (i.val + (k - 1)) % k + 1 = (i.val + (k - 1)) % k + (k - (k - 1)) by omega]
    exact mod_add_sub_cancel i.isLt (by omega))
  have h_ne_shift : ∀ (i : Fin k) (d1 d2 : ℕ), d1 < k → d2 < k → d1 ≠ d2 →
      (i.val + d1) % k ≠ (i.val + d2) % k := fun i d1 d2 h1 h2 hne => mod_add_ne_of_lt h1 h2 hne
  have h_i_mod : ∀ i : Fin k, i.val = (i.val + 0) % k := fun i => by rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
  let deg : Fin k → ℝ := fun i => p (prv i) + p (nxt i)
  set S : ℝ := ∑ i : Fin k, p i * p (nxt i)
  have hsym_prv : ∑ i : Fin k, p i * p (prv i) = S := by
    dsimp [S]
    refine Finset.sum_bij (fun i _ => prv i) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => by have := congrArg nxt h; rwa [hnxt_prv, hnxt_prv] at this)
      (fun j _ => ⟨nxt j, Finset.mem_univ _, hprv_nxt j⟩)
      (fun i _ => by rw [hnxt_prv, mul_comm])
  have h2S : 2 * S = ∑ i : Fin k, p i * deg i := by
    have : ∑ i : Fin k, p i * deg i = (∑ i : Fin k, p i * p (prv i)) + (∑ i : Fin k, p i * p (nxt i)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by dsimp [deg]; ring
    linarith
  have h4distinct : ∀ i : Fin k,
      p (prv i) + p i + p (nxt i) + p (nxt (nxt i)) ≤ 1 := fun i => by
    have hd1 : prv i ≠ i := fun h => h_ne_shift i (k - 1) 0 (by omega) (by omega) (by omega)
      (by rw [← hprv_val, ← h_i_mod]; exact congrArg Fin.val h)
    have hd2 : prv i ≠ nxt i := fun h => h_ne_shift i (k - 1) 1 (by omega) (by omega) (by omega)
      (by rw [← hprv_val, ← hnxt_val]; exact congrArg Fin.val h)
    have hd3 : prv i ≠ nxt (nxt i) := fun h => h_ne_shift i (k - 1) 2 (by omega) (by omega) (by omega)
      (by rw [← hprv_val, ← hnxt2_val]; exact congrArg Fin.val h)
    have hd4 : i ≠ nxt i := fun h => h_ne_shift i 0 1 (by omega) (by omega) (by omega)
      (by rw [← h_i_mod, ← hnxt_val]; exact congrArg Fin.val h)
    have hd5 : i ≠ nxt (nxt i) := fun h => h_ne_shift i 0 2 (by omega) (by omega) (by omega)
      (by rw [← h_i_mod, ← hnxt2_val]; exact congrArg Fin.val h)
    have hd6 : nxt i ≠ nxt (nxt i) := fun h => h_ne_shift i 1 2 (by omega) (by omega) (by omega)
      (by rw [← hnxt_val, ← hnxt2_val]; exact congrArg Fin.val h)
    let T : Finset (Fin k) := {prv i, i, nxt i, nxt (nxt i)}
    have hT : ∑ j ∈ T, p j = p (prv i) + p i + p (nxt i) + p (nxt (nxt i)) := by
      dsimp [T]
      rw [Finset.sum_insert (by simp [hd1, hd2, hd3]),
          Finset.sum_insert (by simp [hd4, hd5]),
          Finset.sum_pair hd6]; ring
    rw [← hT, ← hsum]
    exact Finset.sum_le_univ_sum_of_nonneg hp
  have hdeg_le : ∀ i : Fin k, deg i + deg (nxt i) ≤ 1 := fun i => by
    dsimp [deg]; rw [hprv_nxt]; linarith [h4distinct i]
  -- Weighted Mantel on `C_k`: `2 S - 2 ∑ p_i deg_i^2 = 2 ∑ p_i p_{i+1} (1 - deg_i - deg_{i+1}) ≥ 0`!
  have hdiff_id : 2 * S - 2 * ∑ i : Fin k, p i * (deg i) ^ 2 =
      2 * ∑ i : Fin k, p i * p (nxt i) * (1 - deg i - deg (nxt i)) := by
    have h1 : ∑ i : Fin k, p i * p (nxt i) * deg (nxt i) = ∑ i : Fin k, p i * p (prv i) * deg i := by
      refine Finset.sum_bij (fun i _ => nxt i) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by have := congrArg prv h; rwa [hprv_nxt, hprv_nxt] at this)
        (fun j _ => ⟨prv j, Finset.mem_univ _, hnxt_prv j⟩)
        (fun i _ => by rw [hprv_nxt]; ring)
    have hsum_deg2 : ∑ i : Fin k, p i * (deg i) ^ 2 =
        (∑ i : Fin k, p i * p (nxt i) * deg i) + (∑ i : Fin k, p i * p (prv i) * deg i) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by dsimp [deg]; ring
    have hexp : ∑ i : Fin k, p i * p (nxt i) * (1 - deg i - deg (nxt i)) =
        S - (∑ i : Fin k, p i * p (nxt i) * deg i) - (∑ i : Fin k, p i * p (nxt i) * deg (nxt i)) := by
      dsimp [S]; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have h2sq : 2 * ∑ i : Fin k, p i * (deg i) ^ 2 ≤ 2 * S := by
    have hnn : 0 ≤ ∑ i : Fin k, p i * p (nxt i) * (1 - deg i - deg (nxt i)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hp i) (hp (nxt i))) (by linarith [hdeg_le i])
    linarith
  have hCS : (2 * S) ^ 2 ≤ (∑ i : Fin k, p i) * (∑ i : Fin k, p i * (deg i) ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin k => Real.sqrt (p i)) (fun i : Fin k => Real.sqrt (p i) * deg i)
    have hL : ∑ i : Fin k, Real.sqrt (p i) * (Real.sqrt (p i) * deg i) = 2 * S := by
      rw [h2S]; refine Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, Real.mul_self_sqrt (hp i)]
    have hR1 : ∑ i : Fin k, (Real.sqrt (p i)) ^ 2 = ∑ i : Fin k, p i :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hp i)
    have hR2 : ∑ i : Fin k, (Real.sqrt (p i) * deg i) ^ 2 = ∑ i : Fin k, p i * (deg i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hp i)]
    rwa [hL, hR1, hR2] at h1
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hp (nxt i))
  rw [hsum, one_mul] at hCS
  have hS_le : S ≤ 1 / 4 := by nlinarith
  refine ⟨hS_le, ⟨fun hSeq => ?_, ?_⟩⟩
  · -- Equality `S = 1/4`: every active vertex has `deg i = 1/2` and every active edge supports ALL mass in its 4-window!
    have hsq_eq : ∑ i : Fin k, p i * (deg i) ^ 2 = 1 / 4 := by nlinarith
    have hdeg_half : ∀ i : Fin k, 0 < p i → deg i = 1 / 2 := fun i hi => by
      have hvar : ∑ j : Fin k, p j * (deg j - 1 / 2) ^ 2 = 0 := by
        have hexp : ∑ j : Fin k, p j * (deg j - 1 / 2) ^ 2 =
            (∑ j : Fin k, p j * (deg j) ^ 2) - (∑ j : Fin k, p j * deg j) + (1 / 4) * ∑ j : Fin k, p j := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hp j) (sq_nonneg _))).mp hvar i (Finset.mem_univ _)
      have hsq0 : (deg i - 1 / 2) ^ 2 = 0 := (mul_eq_zero.mp hj0).resolve_left hi.ne'
      linarith [sq_eq_zero_iff.mp hsq0]
    have hwin_eq : ∀ i : Fin k, 0 < p i → 0 < p (nxt i) →
        ∀ j : Fin k, j ≠ prv i → j ≠ i → j ≠ nxt i → j ≠ nxt (nxt i) → p j = 0 := fun i hi hni => by
      have hsum_zero : ∑ a : Fin k, p a * p (nxt a) * (1 - deg a - deg (nxt a)) = 0 := by linarith
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        mul_nonneg (mul_nonneg (hp a) (hp (nxt a))) (by linarith [hdeg_le a]))).mp hsum_zero i (Finset.mem_univ _)
      have h1d : 1 - deg i - deg (nxt i) = 0 := (mul_eq_zero.mp ha0).resolve_left (mul_pos hi hni).ne'
      have h4sum : p (prv i) + p i + p (nxt i) + p (nxt (nxt i)) = 1 := by
        dsimp [deg] at h1d; rw [hprv_nxt] at h1d; linarith
      intro j hj1 hj2 hj3 hj4
      let T : Finset (Fin k) := {prv i, i, nxt i, nxt (nxt i)}
      have hj_not : j ∉ T := by simp [T, hj1, hj2, hj3, hj4]
      have hd1 : prv i ≠ i := fun h => h_ne_shift i (k - 1) 0 (by omega) (by omega) (by omega)
        (by rw [← hprv_val, ← h_i_mod]; exact congrArg Fin.val h)
      have hd2 : prv i ≠ nxt i := fun h => h_ne_shift i (k - 1) 1 (by omega) (by omega) (by omega)
        (by rw [← hprv_val, ← hnxt_val]; exact congrArg Fin.val h)
      have hd3 : prv i ≠ nxt (nxt i) := fun h => h_ne_shift i (k - 1) 2 (by omega) (by omega) (by omega)
        (by rw [← hprv_val, ← hnxt2_val]; exact congrArg Fin.val h)
      have hd4 : i ≠ nxt i := fun h => h_ne_shift i 0 1 (by omega) (by omega) (by omega)
        (by rw [← h_i_mod, ← hnxt_val]; exact congrArg Fin.val h)
      have hd5 : i ≠ nxt (nxt i) := fun h => h_ne_shift i 0 2 (by omega) (by omega) (by omega)
        (by rw [← h_i_mod, ← hnxt2_val]; exact congrArg Fin.val h)
      have hd6 : nxt i ≠ nxt (nxt i) := fun h => h_ne_shift i 1 2 (by omega) (by omega) (by omega)
        (by rw [← hnxt_val, ← hnxt2_val]; exact congrArg Fin.val h)
      have hT : ∑ x ∈ T, p x = 1 := by
        dsimp [T]
        rw [Finset.sum_insert (by simp [hd1, hd2, hd3]), Finset.sum_insert (by simp [hd4, hd5]), Finset.sum_pair hd6]
        linarith
      have hcomp : ∑ x ∈ Finset.univ \ T, p x = 0 := by
        have := Finset.sum_sdiff (Finset.subset_univ T) (f := p)
        linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hp x)).mp hcomp j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj_not⟩)
    -- Pick an active edge `{a, nxt a}` (must exist since `S = 1/4 > 0`)!
    have ⟨a, ha_pos, hna_pos⟩ : ∃ a : Fin k, 0 < p a ∧ 0 < p (nxt a) := by
      by_contra hno; push Not at hno
      have hS0 : S = 0 := Finset.sum_eq_zero fun i _ => by
        rcases eq_or_lt_of_le (hp i) with hi0 | hipos
        · rw [← hi0, zero_mul]
        · rw [le_antisymm (hno i hipos) (hp (nxt i)), mul_zero]
      linarith
    -- Cannot have BOTH `p (prv a) > 0` AND `p (nxt (nxt a)) > 0` (since `k ≥ 5` makes `prv (prv a) ≠ nxt (nxt a)`)!
    rcases eq_or_lt_of_le (hp (prv a)) with hpa0 | hpa_pos
    · -- `p (prv a) = 0`: center at `c = nxt a`, `u = p a`!
      refine ⟨nxt a, p a, hp a, ?_, ?_⟩
      · have := hdeg_half (nxt a) hna_pos; dsimp [deg] at this; rw [hprv_nxt] at this; linarith [hp (nxt (nxt a))]
      · intro i
        have hpa_val : p (nxt a) = 1 / 2 := by
          have := hdeg_half a ha_pos; dsimp [deg] at this; linarith
        have hna2_val : p (nxt (nxt a)) = 1 / 2 - p a := by
          have := hdeg_half (nxt a) hna_pos; dsimp [deg] at this; rw [hprv_nxt] at this; linarith
        by_cases h1 : i = nxt a
        · rw [h1]; simp [hpa_val]
        · by_cases h2 : i.val = ((nxt a).val + k - 1) % k
          · have hi_eq : i = a := by
              have hpa : i = prv (nxt a) := Fin.ext h2
              rwa [hprv_nxt] at hpa
            simp only [h1, h2, ↓reduceIte]; rw [hi_eq]
          · by_cases h3 : i.val = ((nxt a).val + 1) % k
            · have hi_eq : i = nxt (nxt a) := Fin.ext h3
              simp only [h1, h2, ↓reduceIte]; simp only [h3, ↓reduceIte]; rw [hi_eq, hna2_val]
            · simp only [h1, h2, h3, ↓reduceIte]
              by_cases hpa : i = prv a
              · rw [hpa]; exact hpa0.symm
              · refine hwin_eq a ha_pos hna_pos i hpa ?_ h1 ?_
                · intro hia; apply h2; rw [hia]; exact (congrArg Fin.val (hprv_nxt a)).symm
                · intro hnn; apply h3; rw [hnn]
    · -- `p (prv a) > 0`: then `{prv a, a}` is active, forcing `p (nxt (nxt a)) = 0`, so center at `c = a`, `u = p (prv a)`!
      have hna2_zero : p (nxt (nxt a)) = 0 := by
        refine hwin_eq (prv a) hpa_pos (by rwa [hnxt_prv]) (nxt (nxt a)) ?_ ?_ ?_ ?_
        · intro h; exact h_ne_shift a 2 (k - 2) (by omega) (by omega) (by omega)
            (by rw [← hnxt2_val, ← hprv2_val]; exact congrArg Fin.val h)
        · intro h; exact h_ne_shift a 2 (k - 1) (by omega) (by omega) (by omega)
            (by rw [← hnxt2_val, ← hprv_val]; exact congrArg Fin.val h)
        · intro h; rw [hnxt_prv] at h; exact h_ne_shift a 2 0 (by omega) (by omega) (by omega)
            (by rw [← hnxt2_val, ← h_i_mod]; exact congrArg Fin.val h)
        · intro h; rw [hnxt_prv] at h; exact h_ne_shift a 2 1 (by omega) (by omega) (by omega)
            (by rw [← hnxt2_val, ← hnxt_val]; exact congrArg Fin.val h)
      have hpa_val : p a = 1 / 2 := by
        have := hdeg_half (nxt a) hna_pos; dsimp [deg] at this; rw [hprv_nxt] at this; linarith
      have hna_val : p (nxt a) = 1 / 2 - p (prv a) := by
        have := hdeg_half a ha_pos; dsimp [deg] at this; linarith
      refine ⟨a, p (prv a), hp (prv a), by linarith [hp (nxt a)], ?_⟩
      intro i
      by_cases h1 : i = a
      · rw [h1]; simp [hpa_val]
      · by_cases h2 : i.val = (a.val + k - 1) % k
        · have hi_eq : i = prv a := Fin.ext h2
          simp only [h1, h2, ↓reduceIte]; rw [hi_eq]
        · by_cases h3 : i.val = (a.val + 1) % k
          · have hi_eq : i = nxt a := Fin.ext h3
            simp only [h1, h2, ↓reduceIte]; simp only [h3, ↓reduceIte]; rw [hi_eq, hna_val]
          · simp only [h1, h2, h3, ↓reduceIte]
            by_cases hnn : i = nxt (nxt a)
            · rw [hnn]; exact hna2_zero
            · exact hwin_eq a ha_pos hna_pos i (fun h => h2 (congrArg Fin.val h)) h1
                (fun h => h3 (congrArg Fin.val h)) hnn
  · -- Converse: any 3-path `(u, 1/2, 1/2 - u)` centered at `c` gives `S = 1/4`!
    rintro ⟨c, u, _, _, hp_eq⟩
    have hc_ne_p : c ≠ prv c := fun h => h_ne_shift c 0 (k - 1) (by omega) (by omega) (by omega)
      (by rw [← h_i_mod, ← hprv_val]; exact congrArg Fin.val h)
    have hc_ne_n : c ≠ nxt c := fun h => h_ne_shift c 0 1 (by omega) (by omega) (by omega)
      (by rw [← h_i_mod, ← hnxt_val]; exact congrArg Fin.val h)
    have hp_ne_n : prv c ≠ nxt c := fun h => h_ne_shift c (k - 1) 1 (by omega) (by omega) (by omega)
      (by rw [← hprv_val, ← hnxt_val]; exact congrArg Fin.val h)
    have hpc : p c = 1 / 2 := by rw [hp_eq c]; simp
    have hpp : p (prv c) = u := by
      rw [hp_eq (prv c)]
      have hval : (prv c).val = (c.val + k - 1) % k := rfl
      simp only [hc_ne_p.symm, ↓reduceIte]; simp only [hval, ↓reduceIte]
    have hpn : p (nxt c) = 1 / 2 - u := by
      rw [hp_eq (nxt c)]
      have h1 : ¬ ((nxt c).val = (c.val + k - 1) % k) := fun h => hp_ne_n (Fin.ext h.symm)
      have hval : (nxt c).val = (c.val + 1) % k := rfl
      simp only [hc_ne_n.symm, h1, ↓reduceIte]; simp only [hval, ↓reduceIte]
    have hpt : ∀ i : Fin k, p i * p (nxt i) =
        (if i = prv c then u * (1 / 2) else 0) + (if i = c then (1 / 2) * (1 / 2 - u) else 0) := fun i => by
      by_cases h1 : i = prv c
      · subst h1; rw [hnxt_prv, hpp, hpc]; simp [hc_ne_p.symm]
      · by_cases h2 : i = c
        · subst h2; rw [hpc, hpn]; simp [hc_ne_p]
        · have hzero : p i * p (nxt i) = 0 := by
            by_cases h3 : i = nxt c
            · subst h3
              have hnn0 : p (nxt (nxt c)) = 0 := by
                rw [hp_eq (nxt (nxt c))]
                have ha : nxt (nxt c) ≠ c := fun h => h_ne_shift c 2 0 (by omega) (by omega) (by omega)
                  (by rw [← hnxt2_val, ← h_i_mod]; exact congrArg Fin.val h)
                have hb : ¬ ((nxt (nxt c)).val = (c.val + k - 1) % k) := fun h =>
                  h_ne_shift c 2 (k - 1) (by omega) (by omega) (by omega)
                    (by rw [← hnxt2_val, ← show (c.val + k - 1) % k = (c.val + (k - 1)) % k by rw [show c.val + k - 1 = c.val + (k - 1) by omega]]; exact h)
                have hc' : ¬ ((nxt (nxt c)).val = (c.val + 1) % k) := fun h =>
                  h_ne_shift c 2 1 (by omega) (by omega) (by omega) (by rw [← hnxt2_val]; exact h)
                simp [ha, hb, hc']
              rw [hnn0, mul_zero]
            · have hi0 : p i = 0 := by
                rw [hp_eq i]
                have hb : ¬ (i.val = (c.val + k - 1) % k) := fun h => h1 (Fin.ext h)
                have hc' : ¬ (i.val = (c.val + 1) % k) := fun h => h3 (Fin.ext h)
                simp [h2, hb, hc']
              rw [hi0, zero_mul]
          simp [h1, h2, hzero]
    dsimp [S]; simp_rw [hpt, Finset.sum_add_distrib]
    have hsingle : ∀ (a : Fin k) (v : ℝ), (∑ i : Fin k, if i = a then v else 0) = v := fun a v => by
      rw [Finset.sum_eq_single a (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    rw [hsingle, hsingle]; ring

private lemma w_even_C4_eq_seg0 (k : ℕ) (hk : 5 ≤ k) (c : Fin k) :
    w_even_C4 k c = w_even_seg1 k c 0 := by
  ext j; unfold w_even_C4 w_even_seg1; dsimp only
  have hj := j.isLt; have hc := c.isLt
  have hc_mod : c.val = (c.val + 0) % k := by rw [Nat.add_zero, Nat.mod_eq_of_lt hc]
  have hcp_val : (c.val + k - 1) % k = (c.val + (k - 1)) % k := by rw [show c.val + k - 1 = c.val + (k - 1) by omega]
  have hlt_c1 : (c.val + 1) % k < k := Nat.mod_lt _ (by omega)
  have hne_p_c1 : (c.val + k - 1) % k ≠ (c.val + 1) % k := fun h =>
    mod_add_ne_of_lt (a := c.val) (n := k) (by omega : k - 1 < k) (by omega : 1 < k) (by omega) (by rw [← hcp_val]; exact h)
  rcases mod_lt2_cases hj with ⟨hjlt, hjmod⟩ | ⟨hjge, hjmod⟩
  · rw [hjmod]
    by_cases h1 : j.val = c.val
    · have hor : j.val = c.val ∨ j.val = (c.val + 1) % k ∨ j.val = c.val + k ∨ j.val = (c.val + 1) % k + k := Or.inl h1
      simp only [hor, ↓reduceIte]; simp only [h1, ↓reduceIte]
    · by_cases h2 : j.val = (c.val + k - 1) % k
      · have hnor : ¬ (j.val = c.val ∨ j.val = (c.val + 1) % k ∨ j.val = c.val + k ∨ j.val = (c.val + 1) % k + k) := by
          rintro (e | e | e | e)
          · exact h1 e
          · exact hne_p_c1 (h2.symm.trans e)
          · omega
          · omega
        simp only [hnor, ↓reduceIte]; simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; norm_num
      · by_cases h3 : j.val = (c.val + 1) % k
        · have hor : j.val = c.val ∨ j.val = (c.val + 1) % k ∨ j.val = c.val + k ∨ j.val = (c.val + 1) % k + k := Or.inr (Or.inl h3)
          simp only [hor, ↓reduceIte]; simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; simp only [h3, ↓reduceIte]; norm_num
        · have hnor : ¬ (j.val = c.val ∨ j.val = (c.val + 1) % k ∨ j.val = c.val + k ∨ j.val = (c.val + 1) % k + k) := by
            rintro (e | e | e | e)
            · exact h1 e
            · exact h3 e
            · omega
            · omega
          simp only [hnor, ↓reduceIte]; simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; simp only [h3, ↓reduceIte]
  · rw [hjmod]
    by_cases h1 : j.val - k = c.val
    · have hor : j.val = c.val ∨ j.val = (c.val + 1) % k ∨ j.val = c.val + k ∨ j.val = (c.val + 1) % k + k := Or.inr (Or.inr (Or.inl (by omega)))
      simp only [hor, ↓reduceIte]; simp only [h1, ↓reduceIte]
    · by_cases h2 : j.val - k = (c.val + k - 1) % k
      · have hnor : ¬ (j.val = c.val ∨ j.val = (c.val + 1) % k ∨ j.val = c.val + k ∨ j.val = (c.val + 1) % k + k) := by
          rintro (e | e | e | e)
          · omega
          · omega
          · omega
          · exact hne_p_c1 (h2.symm.trans (show j.val - k = (c.val + 1) % k by omega))
        simp only [hnor, ↓reduceIte]; simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; norm_num
      · by_cases h3 : j.val - k = (c.val + 1) % k
        · have hor : j.val = c.val ∨ j.val = (c.val + 1) % k ∨ j.val = c.val + k ∨ j.val = (c.val + 1) % k + k := Or.inr (Or.inr (Or.inr (by omega)))
          simp only [hor, ↓reduceIte]; simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; simp only [h3, ↓reduceIte]; norm_num
        · have hnor : ¬ (j.val = c.val ∨ j.val = (c.val + 1) % k ∨ j.val = c.val + k ∨ j.val = (c.val + 1) % k + k) := by
            rintro (e | e | e | e) <;> omega
          simp only [hnor, ↓reduceIte]; simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; simp only [h3, ↓reduceIte]

/-- **Theorem T02-F4 (Complete `α = 1` & `α > 1` Classification + Universal `1/16` Latent Heat on `G_{2k}`, `k ≥ 5`)**:
    For EVERY `k ≥ 5`:
    (1) **`α = 1`**: `F_even k 1 w ≤ 5 / 4` on `Δ_{2k}`, with equality **iff** `w = w_even_seg1 k c u`
        for some `c : Fin k` and `u ∈ [0, 1/2]` (a 1D coexistence necklace of `k` segments joining
        consecutive uniform `C_4`'s!);
    (2) **`α > 1`**: `F_even k α w ≤ (3 + 2 * α) / 4` on `Δ_{2k}`, with equality **iff** `w = w_even_C4 k c`
        for some `c : Fin k` (the `k` uniform 4-cycles `C_4`);
    (3) **Universal Constant Latent-Heat Jump `ΔE(1) = 1/16`**: at `α = 1`, the `t`-energy jumps from
        `7/16` (the `α → 1⁻` limit of the doubled `P_3` state `u = 1/4`) to `1/2` (the uniform `C_4` state),
        giving `ΔE(1) = 1/2 - 7/16 = 1/16` INDEPENDENT OF `k` for ALL `k ≥ 5`! -/
theorem even_graph_at_one_and_above (k : ℕ) (hk : 5 ≤ k) :
    (∀ w : Fin (2 * k) → ℝ, (∀ j, 0 ≤ w j) → ∑ j : Fin (2 * k), w j = 1 →
      F_even k 1 w ≤ 5 / 4 ∧
      (F_even k 1 w = 5 / 4 ↔ ∃ (c : Fin k) (u : ℝ), 0 ≤ u ∧ u ≤ 1 / 2 ∧ w = w_even_seg1 k c u)) ∧
    (∀ α : ℝ, 1 < α → ∀ w : Fin (2 * k) → ℝ, (∀ j, 0 ≤ w j) → ∑ j : Fin (2 * k), w j = 1 →
      F_even k α w ≤ (3 + 2 * α) / 4 ∧
      (F_even k α w = (3 + 2 * α) / 4 ↔ ∃ c : Fin k, w = w_even_C4 k c)) ∧
    (A_even k (w_even_C4 k ⟨0, by omega⟩) - A_even k (w_even_seg1 k ⟨0, by omega⟩ (1 / 4)) = 1 / 16) := by
  -- Helper: if `S_twist k d = 0` and `∃ i0, d i0 = 0`, then `∀ i, d i = 0`!
  have htwist_zero_of_one : ∀ (d : Fin k → ℝ), S_twist k d = 0 → (∃ i0 : Fin k, d i0 = 0) → ∀ i : Fin k, d i = 0 := by
    intro d hS ⟨i0, hi0⟩
    have hstep : ∀ i : Fin k, (d i) ^ 2 = (d ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) ^ 2 := fun i => by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by split_ifs <;> exact sq_nonneg _)).mp
        hS i (Finset.mem_univ _)
      by_cases hlt : i.val + 1 < k
      · simp only [hlt, ↓reduceDIte] at hterm
        have hmod : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨i.val + 1, hlt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hlt)
        rw [hmod]; have hlin := sq_eq_zero_iff.mp hterm; nlinarith
      · simp only [hlt, ↓reduceDIte] at hterm
        have hi_last : i.val + 1 = k := by have := i.isLt; omega
        have hmod : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ :=
          Fin.ext (by change (i.val + 1) % k = 0; rw [hi_last, Nat.mod_self])
        rw [hmod]; have hlin := sq_eq_zero_iff.mp hterm; nlinarith
    have hchain : ∀ m : ℕ, (d ⟨(i0.val + m) % k, Nat.mod_lt _ (by omega)⟩) ^ 2 = (d i0) ^ 2 := fun m => by
      induction m with
      | zero =>
        have h0 : (⟨(i0.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i0 :=
          Fin.ext (by change (i0.val + 0) % k = i0.val; rw [Nat.add_zero, Nat.mod_eq_of_lt i0.isLt])
        rw [h0]
      | succ m ih =>
        let j : Fin k := ⟨(i0.val + m) % k, Nat.mod_lt _ (by omega)⟩
        have hnext : (⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
            ⟨(i0.val + (m + 1)) % k, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by change ((i0.val + m) % k + 1) % k = (i0.val + (m + 1)) % k; rw [mod_add_shift, Nat.add_assoc])
        rw [← hnext, ← hstep j]; exact ih
    intro i
    have hm := hchain (i.val + k - i0.val)
    have hid : (⟨(i0.val + (i.val + k - i0.val)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i :=
      Fin.ext (by
        change (i0.val + (i.val + k - i0.val)) % k = i.val
        have := i0.isLt; have := i.isLt
        rw [show i0.val + (i.val + k - i0.val) = i.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
    rw [hid, hi0] at hm; simpa using hm
  -- Helper: evaluate `antiSum` and `antiDiff` on `w_even_seg1 k c u`
  have hseg_proj : ∀ (c : Fin k) (u : ℝ),
      (∀ i : Fin k, antiDiff k (w_even_seg1 k c u) i = 0) ∧
      (∀ i : Fin k, antiSum k (w_even_seg1 k c u) i =
        if i = c then 1 / 2
        else if i.val = (c.val + k - 1) % k then u
        else if i.val = (c.val + 1) % k then 1 / 2 - u
        else 0) := fun c u => by
    constructor
    · intro i; unfold antiDiff w_even_seg1; dsimp only
      rw [Nat.mod_eq_of_lt i.isLt, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]; ring
    · intro i; unfold antiSum w_even_seg1; dsimp only
      rw [Nat.mod_eq_of_lt i.isLt, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      by_cases h1 : i = c
      · rw [h1]; simp only [↓reduceIte]; ring
      · have h1' : i.val ≠ c.val := fun h => h1 (Fin.ext h)
        simp only [h1, h1', ↓reduceIte]
        by_cases h2 : i.val = (c.val + k - 1) % k
        · simp only [h2, ↓reduceIte]; ring
        · simp only [h2, ↓reduceIte]
          by_cases h3 : i.val = (c.val + 1) % k
          · simp only [h3, ↓reduceIte]; ring
          · simp only [h3, ↓reduceIte, add_zero]
  -- Helper: `w_even_C4 k c` equals `w_even_seg1 k c 0`!
  have hC4_eq_seg : ∀ c : Fin k, w_even_C4 k c = w_even_seg1 k c 0 := w_even_C4_eq_seg0 k hk
  -- Helper: `A_even k (w_even_seg1 k c u) = 1/2 - u * (1/2 - u)`!
  have hA_seg : ∀ (c : Fin k) (u : ℝ),
      A_even k (w_even_seg1 k c u) = 1 / 2 - u * (1 / 2 - u) := fun c u => by
    have hdec := (F_even_antipodal_decomp k (by omega) 1 (w_even_seg1 k c u)).2.1
    have ⟨hd0, hp_eq⟩ := hseg_proj c u
    have hS0 : S_twist k (antiDiff k (w_even_seg1 k c u)) = 0 := by
      unfold S_twist; exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp [hd0]
    have hd20 : ∑ i : Fin k, (antiDiff k (w_even_seg1 k c u) i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hd0 i]; ring
    let cP : Fin k := ⟨(c.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    let cN : Fin k := ⟨(c.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hc_mod : c.val = (c.val + 0) % k := by rw [Nat.add_zero, Nat.mod_eq_of_lt c.isLt]
    have hcP_val : cP.val = (c.val + (k - 1)) % k := by dsimp [cP]; rw [show c.val + k - 1 = c.val + (k - 1) by omega]
    have hcP : c ≠ cP := fun h => mod_add_ne_of_lt (a := c.val) (n := k) (by omega : 0 < k) (by omega : k - 1 < k) (by omega)
      (by rw [← hc_mod, ← hcP_val]; exact congrArg Fin.val h)
    have hcN : c ≠ cN := fun h => mod_add_ne_of_lt (a := c.val) (n := k) (by omega : 0 < k) (by omega : 1 < k) (by omega)
      (by rw [← hc_mod]; exact congrArg Fin.val h)
    have hPN : cP ≠ cN := fun h => mod_add_ne_of_lt (a := c.val) (n := k) (by omega : k - 1 < k) (by omega : 1 < k) (by omega)
      (by rw [← hcP_val]; exact congrArg Fin.val h)
    have hsq_p : ∑ i : Fin k, (antiSum k (w_even_seg1 k c u) i) ^ 2 = (1 / 2) ^ 2 + u ^ 2 + (1 / 2 - u) ^ 2 := by
      have hpt : ∀ i : Fin k, (antiSum k (w_even_seg1 k c u) i) ^ 2 =
          (if i = c then (1 / 2) ^ 2 else 0) + (if i = cP then u ^ 2 else 0) + (if i = cN then (1 / 2 - u) ^ 2 else 0) := fun i => by
        rw [hp_eq i]
        by_cases h1 : i = c
        · subst h1; simp [hcP, hcN]
        · by_cases h2 : i = cP
          · subst h2; have h2v : cP.val = (c.val + k - 1) % k := rfl
            simp [h1, h2v, hPN]
          · by_cases h3 : i = cN
            · subst h3; have h2v : ¬ (cN.val = (c.val + k - 1) % k) := fun h => hPN (Fin.ext h.symm)
              have h3v : cN.val = (c.val + 1) % k := rfl
              simp only [h1, h2, h2v, ↓reduceIte]; simp only [h3v, ↓reduceIte]; ring
            · have h2v : ¬ (i.val = (c.val + k - 1) % k) := fun h => h2 (Fin.ext h)
              have h3v : ¬ (i.val = (c.val + 1) % k) := fun h => h3 (Fin.ext h)
              simp [h1, h2, h3, h2v, h3v]
      simp_rw [hpt, Finset.sum_add_distrib]
      have hs : ∀ (a : Fin k) (v : ℝ), (∑ i : Fin k, if i = a then v else 0) = v := fun a v => by
        rw [Finset.sum_eq_single a (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h)]; simp
      rw [hs, hs, hs]
    have hedg_p : ∑ i : Fin k, antiSum k (w_even_seg1 k c u) i *
        antiSum k (w_even_seg1 k c u) ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = 1 / 4 := by
      have hpC : antiSum k (w_even_seg1 k c u) c = 1 / 2 := by rw [hp_eq c]; simp
      have hpP : antiSum k (w_even_seg1 k c u) cP = u := by
        rw [hp_eq cP]; have hv : cP.val = (c.val + k - 1) % k := rfl
        simp only [hcP.symm, hv, ↓reduceIte]
      have hpN : antiSum k (w_even_seg1 k c u) cN = 1 / 2 - u := by
        rw [hp_eq cN]; have h2v : ¬ (cN.val = (c.val + k - 1) % k) := fun h => hPN (Fin.ext h.symm)
        have hv : cN.val = (c.val + 1) % k := rfl
        simp only [hcN.symm, h2v, ↓reduceIte]; simp only [hv, ↓reduceIte]
      have hpt : ∀ i : Fin k, antiSum k (w_even_seg1 k c u) i *
          antiSum k (w_even_seg1 k c u) ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ =
          (if i = cP then u * (1 / 2) else 0) + (if i = c then (1 / 2) * (1 / 2 - u) else 0) := fun i => by
        by_cases h1 : i = cP
        · rw [h1]
          have hn : (⟨(cP.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = c :=
            Fin.ext (by
              change (cP.val + 1) % k = c.val
              rw [hcP_val, show (c.val + (k - 1)) % k + 1 = (c.val + (k - 1)) % k + (k - (k - 1)) by omega]
              exact mod_add_sub_cancel c.isLt (by omega))
          rw [hn, hpP, hpC]; simp [hcP.symm]
        · by_cases h2 : i = c
          · rw [h2]
            have hn : (⟨(c.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = cN := rfl
            rw [hn, hpC, hpN]; simp [hcP]
          · have h0 : antiSum k (w_even_seg1 k c u) i *
                antiSum k (w_even_seg1 k c u) ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = 0 := by
              by_cases h3 : i = cN
              · subst h3
                let cNN : Fin k := ⟨(cN.val + 1) % k, Nat.mod_lt _ (by omega)⟩
                have hcNN_val : cNN.val = (c.val + 2) % k := by dsimp [cNN, cN]; rw [mod_add_shift]
                have hnn0 : antiSum k (w_even_seg1 k c u) cNN = 0 := by
                  rw [hp_eq cNN]
                  have ha : cNN ≠ c := fun h => mod_add_ne_of_lt (a := c.val) (n := k) (by omega : 2 < k) (by omega : 0 < k) (by omega)
                    (by rw [← hcNN_val, ← hc_mod]; exact congrArg Fin.val h)
                  have hb : ¬ (cNN.val = (c.val + k - 1) % k) := fun h =>
                    mod_add_ne_of_lt (a := c.val) (n := k) (by omega : 2 < k) (by omega : k - 1 < k) (by omega)
                      (by rw [← hcNN_val, ← hcP_val]; exact h)
                  have hc' : ¬ (cNN.val = (c.val + 1) % k) := fun h =>
                    mod_add_ne_of_lt (a := c.val) (n := k) (by omega : 2 < k) (by omega : 1 < k) (by omega)
                      (by rw [← hcNN_val]; exact h)
                  simp [ha, hb, hc']
                change _ * antiSum k (w_even_seg1 k c u) cNN = 0; rw [hnn0, mul_zero]
              · have hi0 : antiSum k (w_even_seg1 k c u) i = 0 := by
                  rw [hp_eq i]
                  have hb : ¬ (i.val = (c.val + k - 1) % k) := fun h => h1 (Fin.ext h)
                  have hc' : ¬ (i.val = (c.val + 1) % k) := fun h => h3 (Fin.ext h)
                  simp [h2, hb, hc']
                rw [hi0, zero_mul]
            simp [h1, h2, h0]
      simp_rw [hpt, Finset.sum_add_distrib]
      have hs : ∀ (a : Fin k) (v : ℝ), (∑ i : Fin k, if i = a then v else 0) = v := fun a v => by
        rw [Finset.sum_eq_single a (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h)]; simp
      rw [hs, hs]; ring
    rw [hdec, hsq_p, hedg_p, hd20, hS0]; ring
  -- Part (1): `α = 1`
  have hpart1 : ∀ w : Fin (2 * k) → ℝ, (∀ j, 0 ≤ w j) → ∑ j : Fin (2 * k), w j = 1 →
      F_even k 1 w ≤ 5 / 4 ∧
      (F_even k 1 w = 5 / 4 ↔ ∃ (c : Fin k) (u : ℝ), 0 ≤ u ∧ u ≤ 1 / 2 ∧ w = w_even_seg1 k c u) := by
    intro w hw hsum1
    have hdec := (F_even_antipodal_decomp k (by omega) 1 w).2.2
    have hp_nn : ∀ i : Fin k, 0 ≤ antiSum k w i := fun i => add_nonneg (hw _) (hw _)
    have hp_sum : ∑ i : Fin k, antiSum k w i = 1 := by
      rw [(F_even_antipodal_decomp k (by omega) 1 w).1, hsum1]
    have hcyc := cycle_edge_sum_le_quarter k hk (antiSum k w) hp_nn hp_sum
    have hS_nn : 0 ≤ S_twist k (antiDiff k w) :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> exact sq_nonneg _
    have hF1 : F_even k 1 w =
        1 + ∑ i : Fin k, antiSum k w i * antiSum k w ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ -
          (1 / 2) * S_twist k (antiDiff k w) := by linarith
    refine ⟨by linarith [hcyc.1], ⟨fun heq => ?_, ?_⟩⟩
    · have hS0 : S_twist k (antiDiff k w) = 0 := by linarith [hcyc.1]
      have hedg : ∑ i : Fin k, antiSum k w i * antiSum k w ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = 1 / 4 := by linarith
      obtain ⟨c, u, hu0, hu2, hp_eq⟩ := hcyc.2.mp hedg
      -- Since `k ≥ 5`, vertex `i0 = (c + 2) % k` has `antiSum k w i0 = 0`, forcing `antiDiff k w i0 = 0`, hence `antiDiff ≡ 0`!
      let i0 : Fin k := ⟨(c.val + 2) % k, Nat.mod_lt _ (by omega)⟩
      have hi0_p : antiSum k w i0 = 0 := by
        rw [hp_eq i0]
        have hc_mod : c.val = (c.val + 0) % k := by rw [Nat.add_zero, Nat.mod_eq_of_lt c.isLt]
        have ha : i0 ≠ c := fun h => mod_add_ne_of_lt (a := c.val) (n := k) (by omega : 2 < k) (by omega : 0 < k) (by omega)
          (by rw [← hc_mod]; exact congrArg Fin.val h)
        have hb : ¬ (i0.val = (c.val + k - 1) % k) := fun h =>
          mod_add_ne_of_lt (a := c.val) (n := k) (by omega : 2 < k) (by omega : k - 1 < k) (by omega)
            (by rw [← show c.val + k - 1 = c.val + (k - 1) by omega]; exact h)
        have hc' : ¬ (i0.val = (c.val + 1) % k) := fun h =>
          mod_add_ne_of_lt (a := c.val) (n := k) (by omega : 2 < k) (by omega : 1 < k) (by omega) h
        simp [ha, hb, hc']
      have hi0_d : antiDiff k w i0 = 0 := by
        dsimp [antiSum, antiDiff] at hi0_p ⊢
        linarith [hw ⟨i0.val, by have := i0.isLt; omega⟩, hw ⟨i0.val + k, by have := i0.isLt; omega⟩]
      have hd_all0 : ∀ i : Fin k, antiDiff k w i = 0 := htwist_zero_of_one _ hS0 ⟨i0, hi0_d⟩
      refine ⟨c, u, hu0, hu2, ?_⟩
      ext j
      let r : Fin k := ⟨j.val % k, Nat.mod_lt _ (by omega)⟩
      have hj_eq : w j = antiSum k w r / 2 := by
        have hpr := hp_eq r; have hdr := hd_all0 r
        dsimp [antiSum, antiDiff] at hdr ⊢
        by_cases hlt : j.val < k
        · have hjr : (⟨r.val, by have := r.isLt; omega⟩ : Fin (2 * k)) = j :=
            Fin.ext (by change j.val % k = j.val; exact Nat.mod_eq_of_lt hlt)
          rw [hjr] at hdr ⊢; linarith
        · have hjr : (⟨r.val + k, by have := r.isLt; omega⟩ : Fin (2 * k)) = j :=
            Fin.ext (by change j.val % k + k = j.val; rw [mod_eq_sub_of_ge (by omega) j.isLt]; omega)
          rw [hjr] at hdr ⊢; linarith
      rw [hj_eq, hp_eq r]; unfold w_even_seg1; dsimp only [r]
      by_cases h1 : (⟨j.val % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = c
      · have h1v : j.val % k = c.val := congrArg Fin.val h1
        simp only [h1, ↓reduceIte]; simp only [h1v, ↓reduceIte]; norm_num
      · have h1v : ¬ (j.val % k = c.val) := fun h => h1 (Fin.ext h)
        by_cases h2 : j.val % k = (c.val + k - 1) % k
        · simp only [h1, ↓reduceIte]; simp only [h1v, ↓reduceIte]; simp only [h2, ↓reduceIte]
        · by_cases h3 : j.val % k = (c.val + 1) % k
          · simp only [h1, ↓reduceIte]; simp only [h1v, ↓reduceIte]; simp only [h2, ↓reduceIte]; simp only [h3, ↓reduceIte]
          · simp only [h1, ↓reduceIte]; simp only [h1v, ↓reduceIte]; simp only [h2, ↓reduceIte]; simp only [h3, ↓reduceIte]; norm_num
    · rintro ⟨c, u, hu0, hu2, rfl⟩
      have hA := hA_seg c u
      have ⟨hd0, hp_eq⟩ := hseg_proj c u
      have hS0 : S_twist k (antiDiff k (w_even_seg1 k c u)) = 0 := by
        unfold S_twist; exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp [hd0]
      have hdec' := (F_even_antipodal_decomp k (by omega) 1 (w_even_seg1 k c u)).2.2
      have hce := (cycle_edge_sum_le_quarter k hk (antiSum k (w_even_seg1 k c u))
        (fun i => add_nonneg (hw _) (hw _)) (by rw [(F_even_antipodal_decomp k (by omega) 1 _).1, hsum1])).2.mpr
        ⟨c, u, hu0, hu2, hp_eq⟩
      linarith
  -- Part (2): `α > 1`
  have hpart2 : ∀ α : ℝ, 1 < α → ∀ w : Fin (2 * k) → ℝ, (∀ j, 0 ≤ w j) → ∑ j : Fin (2 * k), w j = 1 →
      F_even k α w ≤ (3 + 2 * α) / 4 ∧
      (F_even k α w = (3 + 2 * α) / 4 ↔ ∃ c : Fin k, w = w_even_C4 k c) := by
    intro α hα1 w hw hsum1
    have h1 := hpart1 w hw hsum1
    have hM := (even_graph_triangle_free_mantel k (by omega)).2 w hw hsum1
    have hsplit : F_even k α w = F_even k 1 w + (α - 1) * A_even k w := by unfold F_even; ring
    have hle : F_even k α w ≤ (3 + 2 * α) / 4 := by nlinarith
    refine ⟨hle, ⟨fun heq => ?_, ?_⟩⟩
    · have hF1 : F_even k 1 w = 5 / 4 := by nlinarith
      have hA_eq : A_even k w = 1 / 2 := by nlinarith
      obtain ⟨c, u, hu0, hu2, rfl⟩ := h1.2.mp hF1
      have hAu := hA_seg c u
      have hu_prod : u * (1 / 2 - u) = 0 := by linarith
      rcases mul_eq_zero.mp hu_prod with rfl | hu_half
      · exact ⟨c, (hC4_eq_seg c).symm⟩
      · have hu_eq : u = 1 / 2 := by linarith
        subst hu_eq
        refine ⟨⟨(c.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩, ?_⟩
        rw [hC4_eq_seg]
        ext j; unfold w_even_seg1; dsimp only
        have hc := c.isLt
        have hc_mod : c.val = (c.val + 0) % k := by rw [Nat.add_zero, Nat.mod_eq_of_lt hc]
        have hcp_val : (c.val + k - 1) % k = (c.val + (k - 1)) % k := by rw [show c.val + k - 1 = c.val + (k - 1) by omega]
        have hcpp_val : ((c.val + k - 1) % k + k - 1) % k = (c.val + (k - 2)) % k := by
          rw [hcp_val, show (c.val + (k - 1)) % k + k - 1 = (c.val + (k - 1)) % k + (k - 1) by omega,
              mod_add_shift, show c.val + (k - 1) + (k - 1) = (c.val + (k - 2)) + k by omega, Nat.add_mod_right]
        have hn1 : ((c.val + k - 1) % k + 1) % k = c.val := by
          rw [hcp_val, show (c.val + (k - 1)) % k + 1 = (c.val + (k - 1)) % k + (k - (k - 1)) by omega]
          exact mod_add_sub_cancel hc (by omega)
        by_cases h1' : j.val % k = c.val
        · have hne : ¬ (j.val % k = (c.val + k - 1) % k) := fun h =>
            mod_add_ne_of_lt (a := c.val) (n := k) (by omega : 0 < k) (by omega : k - 1 < k) (by omega)
              (by rw [← hc_mod, ← hcp_val]; exact h1'.symm.trans h)
          have hne2 : ¬ (j.val % k = ((c.val + k - 1) % k + k - 1) % k) := fun h =>
            mod_add_ne_of_lt (a := c.val) (n := k) (by omega : 0 < k) (by omega : k - 2 < k) (by omega)
              (by rw [← hc_mod, ← hcpp_val]; exact h1'.symm.trans h)
          simp only [hne, hne2, ↓reduceIte]; simp only [h1', hn1, ↓reduceIte]; norm_num
        · simp only [h1', ↓reduceIte]
          by_cases h2' : j.val % k = (c.val + k - 1) % k
          · simp only [h2', ↓reduceIte]; norm_num
          · simp only [h2', ↓reduceIte]
            by_cases h3' : j.val % k = (c.val + 1) % k
            · have hne2 : ¬ (j.val % k = ((c.val + k - 1) % k + k - 1) % k) := fun h =>
                mod_add_ne_of_lt (a := c.val) (n := k) (by omega : 1 < k) (by omega : k - 2 < k) (by omega)
                  (by rw [← hcpp_val]; exact h3'.symm.trans h)
              have hne3 : ¬ (j.val % k = c.val) := h1'
              simp only [hne2, hn1, hne3, ↓reduceIte]; simp only [h3', ↓reduceIte]; norm_num
            · simp only [h3', ↓reduceIte]
              by_cases h4' : j.val % k = ((c.val + k - 1) % k + k - 1) % k
              · simp only [h4', ↓reduceIte]; norm_num
              · simp only [h4', hn1, h1', ↓reduceIte]
    · rintro ⟨c, rfl⟩
      rw [hC4_eq_seg c] at hsplit h1 ⊢
      have hF1 := h1.2.mpr ⟨c, 0, le_refl 0, by norm_num, rfl⟩
      have hA := hA_seg c 0
      rw [hF1, hA] at hsplit; linarith
  -- Part (3): Universal `1/16` latent heat jump!
  refine ⟨hpart1, hpart2, ?_⟩
  rw [hC4_eq_seg, hA_seg, hA_seg]; norm_num

/-! =========================================================================
    PART 3: CONTINUOUS BOREL FOLDING & UNIVERSAL 4-EDGE ALTERNATING CHAIN
            ATOMIC RIGIDITY (`∃! u0 ∈ [0, 1)`) FOR ALL EVEN `m = 2k ≥ 6`
    ========================================================================= -/

private lemma liftIco_mem_Ico_even (x : UnitAddCircle) : liftIco x ∈ Set.Ico (0 : ℝ) 1 := by
  induction x using QuotientAddGroup.induction_on with
  | H t => exact ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩

private lemma coeC_liftIco_even (x : UnitAddCircle) : coeC (liftIco x) = x := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    change coeC (Int.fract t) = coeC t; dsimp [coeC]; rw [QuotientAddGroup.eq]
    change -(Int.fract t) + t ∈ AddSubgroup.zmultiples (1 : ℝ)
    refine ⟨⌊t⌋, ?_⟩; simp only [zsmul_eq_mul, mul_one, Int.fract]; ring

private lemma liftIco_coe_of_mem_even {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) : liftIco (coeC t) = t :=
  Int.fract_eq_self.mpr ht

private lemma measurable_liftIco_even : Measurable liftIco := by
  refine measurable_of_Iio fun a => ?_
  by_cases ha0 : a ≤ 0
  · have : liftIco ⁻¹' Set.Iio a = ∅ := by
      ext x; simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      exact le_trans ha0 (liftIco_mem_Ico_even x).1
    rw [this]; exact MeasurableSet.empty
  · push Not at ha0
    by_cases ha1 : 1 ≤ a
    · have : liftIco ⁻¹' Set.Iio a = Set.univ := by
        ext x; simp only [mem_preimage, mem_Iio, mem_univ, iff_true]
        exact lt_of_lt_of_le (liftIco_mem_Ico_even x).2 ha1
      rw [this]; exact MeasurableSet.univ
    · push Not at ha1
      have heq : liftIco ⁻¹' Set.Iio a = {coeC 0} ∪ Metric.ball (coeC (a / 2)) (a / 2) := by
        ext x; simp only [mem_preimage, mem_Iio, mem_union, mem_singleton_iff, Metric.mem_ball]
        have hx := liftIco_mem_Ico_even x
        constructor
        · intro hlt
          rcases eq_or_lt_of_le hx.1 with h0 | hpos
          · left; rw [← coeC_liftIco_even x, ← h0]
          · right; rw [← coeC_liftIco_even x, dist_eq_norm]; dsimp [coeC]; rw [← QuotientAddGroup.mk_sub]
            have habs : |liftIco x - a / 2| ≤ |(1 : ℝ)| / 2 := by rw [abs_one, abs_le]; constructor <;> linarith
            rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr habs, abs_lt]
            constructor <;> linarith
        · rintro (rfl | hball)
          · rw [liftIco_coe_of_mem_even ⟨le_refl _, by norm_num⟩]; exact ha0
          · rw [← coeC_liftIco_even x, dist_eq_norm] at hball; dsimp [coeC] at hball
            rw [← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq] at hball
            let n : ℤ := round (liftIco x - a / 2)
            have hlo : -1 / 2 < liftIco x - a / 2 := by linarith [hx.1]
            have hhi : liftIco x - a / 2 < 1 := by linarith [hx.2]
            rcases le_or_gt n 0 with hn0 | hn1
            · rcases eq_or_lt_of_le hn0 with hn0_eq | hneg
              · rw [show round (liftIco x - a / 2) = 0 from hn0_eq, Int.cast_zero, sub_zero] at hball
                linarith [(abs_lt.mp hball).2]
              · have : (round (liftIco x - a / 2) : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
                linarith [(abs_lt.mp hball).2]
            · have : (1 : ℝ) ≤ (round (liftIco x - a / 2) : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
              linarith [(abs_lt.mp hball).1, hx.2]
      rw [heq]; exact (measurableSet_singleton _).union Metric.isOpen_ball.measurableSet

/-- Raw half-open bin `evenBin k j = {x ∈ S^1 : liftIco x ∈ [j/(2k), (j+1)/(2k))}` (`j : Fin (2k)`). -/
def evenBin (k : ℕ) (j : Fin (2 * k)) : Set UnitAddCircle :=
  {x | liftIco x ∈ Set.Ico ((j.val : ℝ) / ((2 * k : ℕ) : ℝ)) (((j.val + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ))}

/-- Local normalized offset inside `evenBin k j`: `evenLocalCoord k j x = (2k) * liftIco x - j ∈ [0, 1)`. -/
noncomputable def evenLocalCoord (k : ℕ) (j : Fin (2 * k)) (x : UnitAddCircle) : ℝ :=
  ((2 * k : ℕ) : ℝ) * liftIco x - (j.val : ℝ)

/-- Folded bin weight vector `evenWeight k μ j = (μ (evenBin k j)).toReal`. -/
noncomputable def evenWeight (k : ℕ) (μ : Measure UnitAddCircle) (j : Fin (2 * k)) : ℝ :=
  (μ (evenBin k j)).toReal

/-- Rotated regular `2k`-gon lattice point `evenPt k u0 j = coeC ((j + u0) / (2k))`. -/
noncomputable def evenPt (k : ℕ) (u0 : ℝ) (j : Fin (2 * k)) : UnitAddCircle :=
  coeC (((j.val : ℝ) + u0) / ((2 * k : ℕ) : ℝ))

/-- Rotated regular `2k`-gon atomic Borel measure `∑_{j : Fin (2k)} w_j δ_{evenPt k u0 j}`. -/
noncomputable def evenAtomicMeasure (k : ℕ) (u0 : ℝ) (w : Fin (2 * k) → ℝ) : Measure UnitAddCircle :=
  Measure.sum (fun j : Fin (2 * k) => ENNReal.ofReal (w j) • Measure.dirac (evenPt k u0 j))

private lemma measurableSet_evenBin (k : ℕ) (j : Fin (2 * k)) : MeasurableSet (evenBin k j) :=
  measurable_liftIco_even measurableSet_Ico

private lemma evenBin_partition (k : ℕ) (hk : 3 ≤ k) :
    (∀ i j : Fin (2 * k), i ≠ j → Disjoint (evenBin k i) (evenBin k j)) ∧
    (⋃ j : Fin (2 * k), evenBin k j) = Set.univ := by
  have hm_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · intro i j hne; rw [Set.disjoint_left]; intro x hi hj
    have hlt1 := (div_le_iff₀ hm_pos).mp hi.1; have hlt2 := (lt_div_iff₀ hm_pos).mp hi.2
    have hlt3 := (div_le_iff₀ hm_pos).mp hj.1; have hlt4 := (lt_div_iff₀ hm_pos).mp hj.2
    have hne_v : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_v with hlt | hgt
    · have : ((i.val + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hlt
      linarith
    · have : ((j.val + 1 : ℕ) : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hgt
      linarith
  · ext x; simp only [mem_iUnion, mem_univ, iff_true]
    have hx := liftIco_mem_Ico_even x
    have hnn : 0 ≤ ((2 * k : ℕ) : ℝ) * liftIco x := mul_nonneg hm_pos.le hx.1
    have hlt : ((2 * k : ℕ) : ℝ) * liftIco x < ((2 * k : ℕ) : ℝ) := by nlinarith [hx.2]
    refine ⟨⟨Nat.floor (((2 * k : ℕ) : ℝ) * liftIco x), (Nat.floor_lt hnn).mpr hlt⟩, ?_⟩
    change liftIco x ∈ Set.Ico _ _
    constructor
    · rw [div_le_iff₀ hm_pos]; dsimp only; linarith [Nat.floor_le hnn]
    · rw [lt_div_iff₀ hm_pos]; dsimp only
      have hlt1 := Nat.lt_floor_add_one (((2 * k : ℕ) : ℝ) * liftIco x)
      push_cast at hlt1 ⊢; linarith

/-- Exact pairwise arc distance geometry on `evenBin k i × evenBin k j` (`k ≥ 3`)! -/
private lemma even_bin_geometry (k : ℕ) (hk : 3 ≤ k) (i j : Fin (2 * k))
    {x y : UnitAddCircle} (hx : x ∈ evenBin k i) (hy : y ∈ evenBin k j) :
    let m : ℝ := ((2 * k : ℕ) : ℝ)
    let u : ℝ := evenLocalCoord k i x
    let v : ℝ := evenLocalCoord k j y
    (0 ≤ u ∧ u < 1 ∧ 0 ≤ v ∧ v < 1) ∧
    (i = j → dist x y < 1 / m) ∧
    (j.val = (i.val + 1) % (2 * k) → (1 / m ≤ dist x y ↔ u ≤ v)) ∧
    (j.val = (i.val + k - 1) % (2 * k) → (((k - 1 : ℕ) : ℝ) / m ≤ dist x y ↔ u ≤ v)) ∧
    (j.val = (i.val + k) % (2 * k) → ((k - 1 : ℕ) : ℝ) / m ≤ dist x y) ∧
    (¬ evenAdj k i j → dist x y < ((k - 1 : ℕ) : ℝ) / m) := by
  intro m u v
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hu0 : 0 ≤ u := by dsimp [u, evenLocalCoord]; linarith [(div_le_iff₀ hm_pos).mp hx.1]
  have hu1 : u < 1 := by dsimp [u, evenLocalCoord]; have := (lt_div_iff₀ hm_pos).mp hx.2; push_cast at this; linarith
  have hv0 : 0 ≤ v := by dsimp [v, evenLocalCoord]; linarith [(div_le_iff₀ hm_pos).mp hy.1]
  have hv1 : v < 1 := by dsimp [v, evenLocalCoord]; have := (lt_div_iff₀ hm_pos).mp hy.2; push_cast at this; linarith
  have hlx : liftIco x = ((i.val : ℝ) + u) / m := by dsimp [u, evenLocalCoord, m]; field_simp [hm_pos.ne']; ring
  have hly : liftIco y = ((j.val : ℝ) + v) / m := by dsimp [v, evenLocalCoord, m]; field_simp [hm_pos.ne']; ring
  -- Helper: compute `dist x y` when `(j - i - d)` is a multiple of `2k` and `|d + (v - u)| ≤ k`!
  have hdist_of_shift : ∀ (d : ℤ),
      (∃ q : ℤ, (j.val : ℤ) - (i.val : ℤ) - d = ((2 * k : ℕ) : ℤ) * q) →
      |(d : ℝ) + (v - u)| ≤ (k : ℝ) →
      dist x y = |(d : ℝ) + (v - u)| / m := fun d ⟨q, hq⟩ hle_k => by
    rw [← coeC_liftIco_even x, ← coeC_liftIco_even y, dist_comm, dist_eq_norm]
    dsimp [coeC]; rw [← QuotientAddGroup.mk_sub, hlx, hly]
    have hshift : (((j.val : ℝ) + v) / m - ((i.val : ℝ) + u) / m : UnitAddCircle) =
        ((((d : ℝ) + (v - u)) / m : ℝ) : UnitAddCircle) := by
      rw [QuotientAddGroup.eq]; refine ⟨-q, ?_⟩
      simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
      have hqr : (j.val : ℝ) - (i.val : ℝ) - (d : ℝ) = m * (q : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) hq; push_cast at this; dsimp [m]; push_cast; linarith
      field_simp [hm_pos.ne']; nlinarith
    rw [hshift]
    have hhalf : |((d : ℝ) + (v - u)) / m| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_one, abs_div, abs_of_pos hm_pos, div_le_div_iff₀ hm_pos two_pos]
      have hm_eq : m = 2 * (k : ℝ) := by dsimp [m]; push_cast; ring
      linarith
    rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr hhalf, abs_div, abs_of_pos hm_pos]
  refine ⟨⟨hu0, hu1, hv0, hv1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- Same bin: `d = 0`
    intro heq; subst heq
    have hdist := hdist_of_shift 0 ⟨0, by omega⟩ (by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      rw [Int.cast_zero, zero_add, abs_le]; constructor <;> linarith)
    rw [hdist, Int.cast_zero, zero_add, div_lt_div_iff_of_pos_right hm_pos, abs_lt]
    constructor <;> linarith
  · -- Shift `+1`: `d = 1`
    intro hj1
    have hmod : ∃ q : ℤ, (j.val : ℤ) - (i.val : ℤ) - 1 = ((2 * k : ℕ) : ℤ) * q := by
      have hi := i.isLt
      rcases mod_lt2_cases (a := i.val + 1) (n := 2 * k) (by omega) with ⟨hlt, hmeq⟩ | ⟨hge, hmeq⟩
      · exact ⟨0, by omega⟩
      · exact ⟨-1, by omega⟩
    have hpos : 0 < (1 : ℝ) + (v - u) := by linarith
    have hdist := hdist_of_shift 1 hmod (by
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [Int.cast_one, abs_of_pos hpos]; linarith)
    rw [hdist, Int.cast_one, abs_of_pos hpos, div_le_div_iff_of_pos_right hm_pos]
    constructor <;> intro h <;> linarith
  · -- Shift `+(k - 1)`: `d = k - 1`
    intro hjk1
    have hmod : ∃ q : ℤ, (j.val : ℤ) - (i.val : ℤ) - ((k - 1 : ℕ) : ℤ) = ((2 * k : ℕ) : ℤ) * q := by
      have hi := i.isLt
      rcases mod_lt2_cases (a := i.val + k - 1) (n := 2 * k) (by omega) with ⟨hlt, hmeq⟩ | ⟨hge, hmeq⟩
      · exact ⟨0, by omega⟩
      · exact ⟨-1, by omega⟩
    have hpos : 0 < ((k - 1 : ℕ) : ℝ) + (v - u) := by
      have : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k - 1)
      linarith
    have hle_k : |(((k - 1 : ℕ) : ℤ) : ℝ) + (v - u)| ≤ (k : ℝ) := by
      rw [Int.cast_natCast, abs_of_pos hpos, Nat.cast_sub (by omega : 1 ≤ k)]; norm_num; linarith
    have hdist := hdist_of_shift ((k - 1 : ℕ) : ℤ) hmod hle_k
    rw [hdist, Int.cast_natCast, abs_of_pos hpos, div_le_div_iff_of_pos_right hm_pos]
    constructor <;> intro h <;> linarith
  · -- Antipodal shift `+k`: `d = k` if `v ≤ u`, `d = -k` if `u < v`!
    intro hjk
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
    have hjk_cases : (i.val + k < 2 * k ∧ j.val = i.val + k) ∨ (2 * k ≤ i.val + k ∧ j.val = i.val + k - 2 * k) := by
      have hi := i.isLt
      rcases mod_lt2_cases (a := i.val + k) (n := 2 * k) (by omega) with ⟨hlt, hmeq⟩ | ⟨hge, hmeq⟩
      · exact Or.inl ⟨hlt, by omega⟩
      · exact Or.inr ⟨hge, by omega⟩
    rcases le_or_gt v u with hvu | huv
    · have hmod : ∃ q : ℤ, (j.val : ℤ) - (i.val : ℤ) - (k : ℤ) = ((2 * k : ℕ) : ℤ) * q := by
        rcases hjk_cases with ⟨_, h⟩ | ⟨_, h⟩
        · exact ⟨0, by omega⟩
        · exact ⟨-1, by omega⟩
      have hpos : 0 < (k : ℝ) + (v - u) := by
        have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hdist := hdist_of_shift (k : ℤ) hmod (by rw [Int.cast_natCast, abs_of_pos hpos]; linarith)
      rw [hdist, Int.cast_natCast, abs_of_pos hpos, div_le_div_iff_of_pos_right hm_pos, hkm1]; linarith
    · have hmod : ∃ q : ℤ, (j.val : ℤ) - (i.val : ℤ) - (-(k : ℤ)) = ((2 * k : ℕ) : ℤ) * q := by
        rcases hjk_cases with ⟨_, h⟩ | ⟨_, h⟩
        · exact ⟨1, by omega⟩
        · exact ⟨0, by omega⟩
      have hneg : -(k : ℝ) + (v - u) < 0 := by
        have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hdist := hdist_of_shift (-(k : ℤ)) hmod (by
        rw [Int.cast_neg, Int.cast_natCast, abs_of_neg hneg]; linarith)
      rw [hdist, Int.cast_neg, Int.cast_natCast, abs_of_neg hneg, div_le_div_iff_of_pos_right hm_pos, hkm1]; linarith
  · -- Non-adjacent (`¬ evenAdj k i j`): signed residue `d` has `|d| ≤ k - 2`, so `dist < (k - 1) / m`!
    intro hna
    have hi := i.isLt; have hj := j.isLt
    have hnot1 : (i.val + k - 1) % (2 * k) ≠ j.val := fun h => hna (Or.inl h)
    have hnot2 : (i.val + k) % (2 * k) ≠ j.val := fun h => hna (Or.inr (Or.inl h))
    have hnot3 : (i.val + k + 1) % (2 * k) ≠ j.val := fun h => hna (Or.inr (Or.inr h))
    have ⟨d, hd_abs, hd_mod⟩ : ∃ d : ℤ, |d| ≤ (k : ℤ) - 2 ∧
        (∃ q : ℤ, (j.val : ℤ) - (i.val : ℤ) - d = ((2 * k : ℕ) : ℤ) * q) := by
      let r : ℕ := if i.val ≤ j.val then j.val - i.val else j.val + 2 * k - i.val
      have hr_lt : r < 2 * k := by dsimp [r]; split_ifs <;> omega
      have hr_q : ∃ q : ℤ, (j.val : ℤ) - (i.val : ℤ) - (r : ℤ) = ((2 * k : ℕ) : ℤ) * q := by
        dsimp [r]; split_ifs
        · exact ⟨0, by omega⟩
        · exact ⟨-1, by omega⟩
      have hr_ne : r ≠ k - 1 ∧ r ≠ k ∧ r ≠ k + 1 := by
        have hstep : ∀ d0 : ℕ, d0 < 2 * k → r = d0 → (i.val + d0) % (2 * k) = j.val := fun d0 hd0 hre => by
          dsimp [r] at hre; split_ifs at hre
          · rw [show i.val + d0 = j.val by omega, Nat.mod_eq_of_lt hj]
          · rw [show i.val + d0 = j.val + 2 * k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        refine ⟨fun h => hnot1 (by rw [show i.val + k - 1 = i.val + (k - 1) by omega]; exact hstep (k - 1) (by omega) h),
                fun h => hnot2 (hstep k (by omega) h),
                fun h => hnot3 (by rw [show i.val + k + 1 = i.val + (k + 1) by omega]; exact hstep (k + 1) (by omega) h)⟩
      by_cases hr : r ≤ k - 2
      · exact ⟨(r : ℤ), by rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega, hr_q⟩
      · obtain ⟨q0, hq0⟩ := hr_q
        refine ⟨(r : ℤ) - (2 * k : ℤ), ?_, ⟨q0 + 1, by push_cast at hq0 ⊢; linarith⟩⟩
        have hr_ge : k + 2 ≤ r := by omega
        rw [abs_le]; omega
    have hd_r : |(d : ℝ)| ≤ (k : ℝ) - 2 := by exact_mod_cast hd_abs
    have hlt_km1 : |(d : ℝ) + (v - u)| < ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hvu_abs : |v - u| < 1 := by rw [abs_lt]; constructor <;> linarith
      calc |(d : ℝ) + (v - u)| ≤ |(d : ℝ)| + |v - u| := abs_add_le _ _
        _ < ((k : ℝ) - 2) + 1 := by linarith
        _ = (k : ℝ) - 1 := by ring
    have hle_k : |(d : ℝ) + (v - u)| ≤ (k : ℝ) := by
      have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      linarith
    rw [hdist_of_shift d hd_mod hle_k, div_lt_div_iff_of_pos_right hm_pos]
    exact hlt_km1

/-- **Theorem T02-F5 (Zero-Loss Borel Folding & Exact Lattice Realization for ALL Even `m = 2k ≥ 6`)**:
    For EVERY `k ≥ 3` (`m = 2k ≥ 6`), `s = 1 / (2k)`, `t = (k - 1) / (2k)`, and `α ≥ 0`:
    (1) **Zero-Loss Folding**: Every Borel probability measure `μ ∈ P(UnitAddCircle)` satisfies
        `twoThresholdMetricEnergy s t α μ ≤ F_even k α (evenWeight k μ)`, with equality for `α > 0`
        implying BOTH zero-loss `s`-edge ordering (`i → i+1`) and zero-loss `t`-edge ordering (`i → i+k-1`);
    (2) **Exact Lattice Attainment**: For ANY `u0 ∈ [0, 1)` and ANY `w ∈ Δ_{2k}`,
        `evenAtomicMeasure k u0 w` is a Borel probability measure with `evenWeight = w` and
        `twoThresholdMetricEnergy s t α (evenAtomicMeasure k u0 w) = F_even k α w`! -/
theorem circle_even_borel_folding_and_attainment (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 ≤ α) :
    let m : ℝ := ((2 * k : ℕ) : ℝ)
    let s : ℝ := 1 / m
    let t : ℝ := ((k - 1 : ℕ) : ℝ) / m
    (∀ (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ],
      (∀ j, 0 ≤ evenWeight k μ j) ∧ ∑ j : Fin (2 * k), evenWeight k μ j = 1 ∧
      twoThresholdMetricEnergy s t α μ ≤ F_even k α (evenWeight k μ) ∧
      (0 < α → twoThresholdMetricEnergy s t α μ = F_even k α (evenWeight k μ) →
        (∀ i : Fin (2 * k),
          let i1 : Fin (2 * k) := ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
          μ.prod μ {p : UnitAddCircle × UnitAddCircle |
            p.1 ∈ evenBin k i ∧ p.2 ∈ evenBin k i1 ∧ evenLocalCoord k i1 p.2 < evenLocalCoord k i p.1} = 0) ∧
        (∀ i : Fin (2 * k),
          let it : Fin (2 * k) := ⟨(i.val + k - 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
          μ.prod μ {p : UnitAddCircle × UnitAddCircle |
            p.1 ∈ evenBin k i ∧ p.2 ∈ evenBin k it ∧ evenLocalCoord k it p.2 < evenLocalCoord k i p.1} = 0))) ∧
    (∀ (u0 : ℝ), u0 ∈ Set.Ico (0 : ℝ) 1 → ∀ (w : Fin (2 * k) → ℝ), (∀ j, 0 ≤ w j) → ∑ j, w j = 1 →
      IsProbabilityMeasure (evenAtomicMeasure k u0 w) ∧
      evenWeight k (evenAtomicMeasure k u0 w) = w ∧
      twoThresholdMetricEnergy s t α (evenAtomicMeasure k u0 w) = F_even k α w) := by
  intro m s t
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have ⟨hdisj, hunion⟩ := evenBin_partition k hk
  constructor
  · intro μ _
    have hw_nn : ∀ j, 0 ≤ evenWeight k μ j := fun j => ENNReal.toReal_nonneg
    have hsum_enn : ∑ j : Fin (2 * k), μ (evenBin k j) = 1 := by
      have hdisj' : Pairwise (fun i j : Fin (2 * k) => Disjoint (evenBin k i) (evenBin k j)) :=
        fun i j hne => hdisj i j hne
      have h1 := measure_iUnion (μ := μ) hdisj' (measurableSet_evenBin k)
      rw [tsum_fintype] at h1; rw [← h1, hunion, measure_univ]
    have hw_sum : ∑ j : Fin (2 * k), evenWeight k μ j = 1 := by
      unfold evenWeight
      rw [← ENNReal.toReal_sum (fun j _ => measure_ne_top μ _), hsum_enn, ENNReal.toReal_one]
    -- Product partition over `Fin (2k) × Fin (2k)`!
    have hprod_sum : ∀ {E : Set (UnitAddCircle × UnitAddCircle)}, MeasurableSet E →
        μ.prod μ E = ∑ i : Fin (2 * k), ∑ j : Fin (2 * k), μ.prod μ (E ∩ (evenBin k i ×ˢ evenBin k j)) := fun {E} hE => by
      have hpart : E = ⋃ p : Fin (2 * k) × Fin (2 * k), E ∩ (evenBin k p.1 ×ˢ evenBin k p.2) := by
        ext ⟨x, y⟩; simp only [mem_iUnion, mem_inter_iff, mem_prod]
        constructor
        · intro hxy
          have hx : x ∈ ⋃ i, evenBin k i := by rw [hunion]; trivial
          have hy : y ∈ ⋃ j, evenBin k j := by rw [hunion]; trivial
          obtain ⟨i, hi⟩ := mem_iUnion.mp hx; obtain ⟨j, hj⟩ := mem_iUnion.mp hy
          exact ⟨(i, j), hxy, hi, hj⟩
        · rintro ⟨_, hxy, _, _⟩; exact hxy
      have hpd : Pairwise (fun p q : Fin (2 * k) × Fin (2 * k) =>
          Disjoint (E ∩ (evenBin k p.1 ×ˢ evenBin k p.2)) (E ∩ (evenBin k q.1 ×ˢ evenBin k q.2))) := by
        intro p q hne; rw [Set.disjoint_left]; rintro ⟨x, y⟩ ⟨_, hp1, hp2⟩ ⟨_, hq1, hq2⟩
        by_cases h1 : p.1 = q.1
        · have h2 : p.2 ≠ q.2 := fun h2 => hne (Prod.ext h1 h2)
          exact Set.disjoint_left.mp (hdisj p.2 q.2 h2) hp2 hq2
        · exact Set.disjoint_left.mp (hdisj p.1 q.1 h1) hp1 hq1
      conv_lhs => rw [hpart]
      rw [measure_iUnion hpd (fun p => hE.inter ((measurableSet_evenBin k p.1).prod (measurableSet_evenBin k p.2)))]
      rw [tsum_fintype, Fintype.sum_prod_type]
    have hEs_meas : MeasurableSet (distGeSet (X := UnitAddCircle) s) :=
      (isClosed_le continuous_const continuous_dist).measurableSet
    have hEt_meas : MeasurableSet (distGeSet (X := UnitAddCircle) t) :=
      (isClosed_le continuous_const continuous_dist).measurableSet
    have hterm_s : ∀ i j : Fin (2 * k),
        μ.prod μ (distGeSet s ∩ (evenBin k i ×ˢ evenBin k j)) ≤
        if i = j then 0 else μ (evenBin k i) * μ (evenBin k j) := fun i j => by
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, nonpos_iff_eq_zero]
        have hemp : distGeSet s ∩ (evenBin k i ×ˢ evenBin k i) = ∅ := by
          ext ⟨x, y⟩; simp only [mem_inter_iff, mem_prod, mem_empty_iff_false, iff_false, not_and]
          intro hge hx hy; have hlt := (even_bin_geometry k hk i i hx hy).2.1 rfl
          change s ≤ dist x y at hge; linarith
        rw [hemp, measure_empty]
      · simp only [hij, ↓reduceIte, ← Measure.prod_prod]
        exact measure_mono inter_subset_right
    have hterm_t : ∀ i j : Fin (2 * k),
        μ.prod μ (distGeSet t ∩ (evenBin k i ×ˢ evenBin k j)) ≤
        if evenAdj k i j then μ (evenBin k i) * μ (evenBin k j) else 0 := fun i j => by
      by_cases hadj : evenAdj k i j
      · simp only [hadj, ↓reduceIte, ← Measure.prod_prod]
        exact measure_mono inter_subset_right
      · simp only [hadj, ↓reduceIte, nonpos_iff_eq_zero]
        have hemp : distGeSet t ∩ (evenBin k i ×ˢ evenBin k j) = ∅ := by
          ext ⟨x, y⟩; simp only [mem_inter_iff, mem_prod, mem_empty_iff_false, iff_false, not_and]
          intro hge hx hy; have hlt := (even_bin_geometry k hk i j hx hy).2.2.2.2.2 hadj
          change t ≤ dist x y at hge; linarith
        rw [hemp, measure_empty]
    have hEs_le : (μ.prod μ (distGeSet s)).toReal ≤ 1 - ∑ i : Fin (2 * k), (evenWeight k μ i) ^ 2 := by
      have h1 : μ.prod μ (distGeSet s) ≤ ∑ i : Fin (2 * k), ∑ j : Fin (2 * k),
          if i = j then 0 else μ (evenBin k i) * μ (evenBin k j) := by
        rw [hprod_sum hEs_meas]
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm_s i j
      have hfin : ∑ i : Fin (2 * k), ∑ j : Fin (2 * k),
          (if i = j then (0 : ℝ≥0∞) else μ (evenBin k i) * μ (evenBin k j)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun i _ => ENNReal.sum_ne_top.mpr fun j _ => by
          split_ifs <;> [exact ENNReal.zero_ne_top; exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
      have h2 := ENNReal.toReal_mono hfin h1
      rw [ENNReal.toReal_sum (fun i _ => ENNReal.sum_ne_top.mpr fun j _ => by
        split_ifs <;> [exact ENNReal.zero_ne_top; exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)])] at h2
      have h3 : ∑ i : Fin (2 * k), (∑ j : Fin (2 * k),
          if i = j then (0 : ℝ≥0∞) else μ (evenBin k i) * μ (evenBin k j)).toReal =
          1 - ∑ i : Fin (2 * k), (evenWeight k μ i) ^ 2 := by
        have hrow : ∀ i : Fin (2 * k), (∑ j : Fin (2 * k),
            if i = j then (0 : ℝ≥0∞) else μ (evenBin k i) * μ (evenBin k j)).toReal =
            ∑ j : Fin (2 * k), (evenWeight k μ i * evenWeight k μ j - if i = j then (evenWeight k μ i) ^ 2 else 0) := fun i => by
          rw [ENNReal.toReal_sum (fun j _ => by
            split_ifs <;> [exact ENNReal.zero_ne_top; exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)])]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i = j
          · subst hij; simp [sq]
          · simp [hij, evenWeight, ENNReal.toReal_mul]
        simp_rw [hrow, Finset.sum_sub_distrib]
        have hfull : ∑ i : Fin (2 * k), ∑ j : Fin (2 * k), evenWeight k μ i * evenWeight k μ j = 1 := by
          rw [← Finset.sum_mul_sum, hw_sum, mul_one]
        have hdiag : ∑ i : Fin (2 * k), ∑ j : Fin (2 * k), (if i = j then (evenWeight k μ i) ^ 2 else 0) =
            ∑ i : Fin (2 * k), (evenWeight k μ i) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by
            rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (fun h => absurd (Finset.mem_univ _) h)]; simp
        linarith
      linarith
    have hEt_le : (μ.prod μ (distGeSet t)).toReal ≤ A_even k (evenWeight k μ) := by
      have h1 : μ.prod μ (distGeSet t) ≤ ∑ i : Fin (2 * k), ∑ j : Fin (2 * k),
          if evenAdj k i j then μ (evenBin k i) * μ (evenBin k j) else 0 := by
        rw [hprod_sum hEt_meas]
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm_t i j
      have hfin : ∑ i : Fin (2 * k), ∑ j : Fin (2 * k),
          (if evenAdj k i j then μ (evenBin k i) * μ (evenBin k j) else (0 : ℝ≥0∞)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun i _ => ENNReal.sum_ne_top.mpr fun j _ => by
          split_ifs <;> [exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _); exact ENNReal.zero_ne_top]
      have h2 := ENNReal.toReal_mono hfin h1
      rw [ENNReal.toReal_sum (fun i _ => ENNReal.sum_ne_top.mpr fun j _ => by
        split_ifs <;> [exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _); exact ENNReal.zero_ne_top])] at h2
      have h3 : ∑ i : Fin (2 * k), (∑ j : Fin (2 * k),
          if evenAdj k i j then μ (evenBin k i) * μ (evenBin k j) else (0 : ℝ≥0∞)).toReal =
          A_even k (evenWeight k μ) := by
        unfold A_even; refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.toReal_sum (fun j _ => by
          split_ifs <;> [exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _); exact ENNReal.zero_ne_top])]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [evenWeight, ENNReal.toReal_mul]
      linarith
    have hfold : twoThresholdMetricEnergy s t α μ ≤ F_even k α (evenWeight k μ) := by
      unfold twoThresholdMetricEnergy F_even; nlinarith
    refine ⟨hw_nn, hw_sum, hfold, fun hα_pos heq => ?_⟩
    unfold twoThresholdMetricEnergy F_even at heq
    have hEs_eq : (μ.prod μ (distGeSet s)).toReal = 1 - ∑ i : Fin (2 * k), (evenWeight k μ i) ^ 2 := by nlinarith
    have hEt_eq : (μ.prod μ (distGeSet t)).toReal = A_even k (evenWeight k μ) := by nlinarith
    -- Extract exact zero-loss on every `(i, i+1)` (`s`-edge) and `(i, i+k-1)` (`t`-edge)!
    have hterm_s_eq : ∀ i j : Fin (2 * k), i ≠ j →
        μ.prod μ (distGeSet s ∩ (evenBin k i ×ˢ evenBin k j)) = μ (evenBin k i) * μ (evenBin k j) := fun i j hij => by
      have hsum_eq : ∑ a : Fin (2 * k), ∑ b : Fin (2 * k), μ.prod μ (distGeSet s ∩ (evenBin k a ×ˢ evenBin k b)) =
          ∑ a : Fin (2 * k), ∑ b : Fin (2 * k), if a = b then 0 else μ (evenBin k a) * μ (evenBin k b) := by
        rw [← hprod_sum hEs_meas]
        have hfin_lhs : μ.prod μ (distGeSet s) ≠ ⊤ := measure_ne_top _ _
        have hfin_rhs : ∑ a : Fin (2 * k), ∑ b : Fin (2 * k),
            (if a = b then (0 : ℝ≥0∞) else μ (evenBin k a) * μ (evenBin k b)) ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun a _ => ENNReal.sum_ne_top.mpr fun b _ => by
            split_ifs <;> [exact ENNReal.zero_ne_top; exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
        rw [← ENNReal.toReal_eq_toReal_iff' hfin_lhs hfin_rhs, hEs_eq]
        rw [ENNReal.toReal_sum (fun a _ => ENNReal.sum_ne_top.mpr fun b _ => by
          split_ifs <;> [exact ENNReal.zero_ne_top; exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)])]
        have hrow : ∀ a : Fin (2 * k), (∑ b : Fin (2 * k),
            if a = b then (0 : ℝ≥0∞) else μ (evenBin k a) * μ (evenBin k b)).toReal =
            ∑ b : Fin (2 * k), (evenWeight k μ a * evenWeight k μ b - if a = b then (evenWeight k μ a) ^ 2 else 0) := fun a => by
          rw [ENNReal.toReal_sum (fun b _ => by
            split_ifs <;> [exact ENNReal.zero_ne_top; exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)])]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases h : a = b
          · subst h; simp [sq]
          · simp [h, evenWeight, ENNReal.toReal_mul]
        simp_rw [hrow, Finset.sum_sub_distrib]
        have hfull : ∑ a : Fin (2 * k), ∑ b : Fin (2 * k), evenWeight k μ a * evenWeight k μ b = 1 := by
          rw [← Finset.sum_mul_sum, hw_sum, mul_one]
        have hdiag : ∑ a : Fin (2 * k), ∑ b : Fin (2 * k), (if a = b then (evenWeight k μ a) ^ 2 else 0) =
            ∑ a : Fin (2 * k), (evenWeight k μ a) ^ 2 :=
          Finset.sum_congr rfl fun a _ => by
            rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd (Finset.mem_univ _) h)]; simp
        linarith
      -- Pairwise sum equality with termwise `≤` gives termwise `=` (via `ENNReal.toReal`)!
      have hfin_rhs_pt : ∀ a b : Fin (2 * k),
          (if a = b then (0 : ℝ≥0∞) else μ (evenBin k a) * μ (evenBin k b)) ≠ ⊤ := fun a b => by
        split_ifs <;> [exact ENNReal.zero_ne_top; exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
      have hfin_row : ∀ a : Fin (2 * k),
          (∑ b : Fin (2 * k), if a = b then (0 : ℝ≥0∞) else μ (evenBin k a) * μ (evenBin k b)) ≠ ⊤ := fun a =>
        ENNReal.sum_ne_top.mpr fun b _ => hfin_rhs_pt a b
      have hle_row : ∀ a : Fin (2 * k),
          (∑ b : Fin (2 * k), μ.prod μ (distGeSet s ∩ (evenBin k a ×ˢ evenBin k b))) ≤
          (∑ b : Fin (2 * k), if a = b then 0 else μ (evenBin k a) * μ (evenBin k b)) :=
        fun a => Finset.sum_le_sum fun b _ => hterm_s a b
      have hrow_eq : (∑ b : Fin (2 * k), μ.prod μ (distGeSet s ∩ (evenBin k i ×ˢ evenBin k b))) =
          (∑ b : Fin (2 * k), if i = b then 0 else μ (evenBin k i) * μ (evenBin k b)) := by
        have hsum_r := congrArg ENNReal.toReal hsum_eq
        rw [ENNReal.toReal_sum (fun a _ => ne_top_of_le_ne_top (hfin_row a) (hle_row a)),
            ENNReal.toReal_sum (fun a _ => hfin_row a)] at hsum_r
        have hrow_r := (Finset.sum_eq_sum_iff_of_le (fun a _ => ENNReal.toReal_mono (hfin_row a) (hle_row a))).mp hsum_r i (Finset.mem_univ _)
        exact (ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top (hfin_row i) (hle_row i)) (hfin_row i)).mp hrow_r
      have hpt_eq : μ.prod μ (distGeSet s ∩ (evenBin k i ×ˢ evenBin k j)) =
          if i = j then 0 else μ (evenBin k i) * μ (evenBin k j) := by
        have hrow_r := congrArg ENNReal.toReal hrow_eq
        rw [ENNReal.toReal_sum (fun b _ => measure_ne_top _ _),
            ENNReal.toReal_sum (fun b _ => hfin_rhs_pt i b)] at hrow_r
        have hpt_r := (Finset.sum_eq_sum_iff_of_le (fun b _ => ENNReal.toReal_mono (hfin_rhs_pt i b) (hterm_s i b))).mp hrow_r j (Finset.mem_univ _)
        exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (hfin_rhs_pt i j)).mp hpt_r
      simpa [hij] using hpt_eq
    have hterm_t_eq : ∀ i j : Fin (2 * k), evenAdj k i j →
        μ.prod μ (distGeSet t ∩ (evenBin k i ×ˢ evenBin k j)) = μ (evenBin k i) * μ (evenBin k j) := fun i j hadj => by
      have hsum_eq : ∑ a : Fin (2 * k), ∑ b : Fin (2 * k), μ.prod μ (distGeSet t ∩ (evenBin k a ×ˢ evenBin k b)) =
          ∑ a : Fin (2 * k), ∑ b : Fin (2 * k), if evenAdj k a b then μ (evenBin k a) * μ (evenBin k b) else 0 := by
        rw [← hprod_sum hEt_meas]
        have hfin_lhs : μ.prod μ (distGeSet t) ≠ ⊤ := measure_ne_top _ _
        have hfin_rhs : ∑ a : Fin (2 * k), ∑ b : Fin (2 * k),
            (if evenAdj k a b then μ (evenBin k a) * μ (evenBin k b) else (0 : ℝ≥0∞)) ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun a _ => ENNReal.sum_ne_top.mpr fun b _ => by
            split_ifs <;> [exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _); exact ENNReal.zero_ne_top]
        rw [← ENNReal.toReal_eq_toReal_iff' hfin_lhs hfin_rhs, hEt_eq]
        rw [ENNReal.toReal_sum (fun a _ => ENNReal.sum_ne_top.mpr fun b _ => by
          split_ifs <;> [exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _); exact ENNReal.zero_ne_top])]
        unfold A_even; refine Finset.sum_congr rfl fun a _ => ?_
        rw [ENNReal.toReal_sum (fun b _ => by
          split_ifs <;> [exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _); exact ENNReal.zero_ne_top])]
        refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp [evenWeight, ENNReal.toReal_mul]
      have hfin_rhs_pt : ∀ a b : Fin (2 * k),
          (if evenAdj k a b then μ (evenBin k a) * μ (evenBin k b) else (0 : ℝ≥0∞)) ≠ ⊤ := fun a b => by
        split_ifs <;> [exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _); exact ENNReal.zero_ne_top]
      have hfin_row : ∀ a : Fin (2 * k),
          (∑ b : Fin (2 * k), if evenAdj k a b then μ (evenBin k a) * μ (evenBin k b) else (0 : ℝ≥0∞)) ≠ ⊤ := fun a =>
        ENNReal.sum_ne_top.mpr fun b _ => hfin_rhs_pt a b
      have hle_row : ∀ a : Fin (2 * k),
          (∑ b : Fin (2 * k), μ.prod μ (distGeSet t ∩ (evenBin k a ×ˢ evenBin k b))) ≤
          (∑ b : Fin (2 * k), if evenAdj k a b then μ (evenBin k a) * μ (evenBin k b) else 0) :=
        fun a => Finset.sum_le_sum fun b _ => hterm_t a b
      have hrow_eq : (∑ b : Fin (2 * k), μ.prod μ (distGeSet t ∩ (evenBin k i ×ˢ evenBin k b))) =
          (∑ b : Fin (2 * k), if evenAdj k i b then μ (evenBin k i) * μ (evenBin k b) else 0) := by
        have hsum_r := congrArg ENNReal.toReal hsum_eq
        rw [ENNReal.toReal_sum (fun a _ => ne_top_of_le_ne_top (hfin_row a) (hle_row a)),
            ENNReal.toReal_sum (fun a _ => hfin_row a)] at hsum_r
        have hrow_r := (Finset.sum_eq_sum_iff_of_le (fun a _ => ENNReal.toReal_mono (hfin_row a) (hle_row a))).mp hsum_r i (Finset.mem_univ _)
        exact (ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top (hfin_row i) (hle_row i)) (hfin_row i)).mp hrow_r
      have hpt_eq : μ.prod μ (distGeSet t ∩ (evenBin k i ×ˢ evenBin k j)) =
          if evenAdj k i j then μ (evenBin k i) * μ (evenBin k j) else 0 := by
        have hrow_r := congrArg ENNReal.toReal hrow_eq
        rw [ENNReal.toReal_sum (fun b _ => measure_ne_top _ _),
            ENNReal.toReal_sum (fun b _ => hfin_rhs_pt i b)] at hrow_r
        have hpt_r := (Finset.sum_eq_sum_iff_of_le (fun b _ => ENNReal.toReal_mono (hfin_rhs_pt i b) (hterm_t i b))).mp hrow_r j (Finset.mem_univ _)
        exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (hfin_rhs_pt i j)).mp hpt_r
      simpa [hadj] using hpt_eq
    constructor
    · -- Zero-loss `s`-edges `i → (i + 1) % (2k)`
      intro i i1
      have hne : i ≠ i1 := fun h => mod_add_ne_of_lt (a := i.val) (n := 2 * k) (by omega : 0 < 2 * k) (by omega : 1 < 2 * k) (by omega)
        (by rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]; exact congrArg Fin.val h)
      have heq_m := hterm_s_eq i i1 hne
      have hsub_eq : {p : UnitAddCircle × UnitAddCircle |
          p.1 ∈ evenBin k i ∧ p.2 ∈ evenBin k i1 ∧ evenLocalCoord k i1 p.2 < evenLocalCoord k i p.1} =
          (evenBin k i ×ˢ evenBin k i1) \ distGeSet s := by
        ext ⟨x, y⟩; simp only [mem_ofPred_eq, mem_sdiff, mem_prod]
        constructor
        · rintro ⟨hx, hy, hlt⟩
          refine ⟨⟨hx, hy⟩, fun hge => ?_⟩
          have hle := (even_bin_geometry k hk i i1 hx hy).2.2.1 rfl |>.mp hge
          linarith
        · rintro ⟨⟨hx, hy⟩, hnot⟩
          refine ⟨hx, hy, ?_⟩
          by_contra hge; push Not at hge
          exact hnot ((even_bin_geometry k hk i i1 hx hy).2.2.1 rfl |>.mpr hge)
      have hadd := measure_inter_add_sdiff (μ := μ.prod μ) (evenBin k i ×ˢ evenBin k i1) hEs_meas
      rw [Set.inter_comm, heq_m, Measure.prod_prod] at hadd
      have hzero : μ.prod μ ((evenBin k i ×ˢ evenBin k i1) \ distGeSet s) = 0 := by
        have hfin : μ (evenBin k i) * μ (evenBin k i1) ≠ ⊤ := ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
        exact (ENNReal.add_right_inj hfin).mp (by rw [add_zero]; exact hadd)
      rwa [hsub_eq]
    · -- Zero-loss `t`-edges `i → (i + k - 1) % (2k)`
      intro i it
      have hadj : evenAdj k i it := Or.inl rfl
      have heq_m := hterm_t_eq i it hadj
      have hsub_eq : {p : UnitAddCircle × UnitAddCircle |
          p.1 ∈ evenBin k i ∧ p.2 ∈ evenBin k it ∧ evenLocalCoord k it p.2 < evenLocalCoord k i p.1} =
          (evenBin k i ×ˢ evenBin k it) \ distGeSet t := by
        ext ⟨x, y⟩; simp only [mem_ofPred_eq, mem_sdiff, mem_prod]
        constructor
        · rintro ⟨hx, hy, hlt⟩
          refine ⟨⟨hx, hy⟩, fun hge => ?_⟩
          have hle := (even_bin_geometry k hk i it hx hy).2.2.2.1 rfl |>.mp hge
          linarith
        · rintro ⟨⟨hx, hy⟩, hnot⟩
          refine ⟨hx, hy, ?_⟩
          by_contra hge; push Not at hge
          exact hnot ((even_bin_geometry k hk i it hx hy).2.2.2.1 rfl |>.mpr hge)
      have hadd := measure_inter_add_sdiff (μ := μ.prod μ) (evenBin k i ×ˢ evenBin k it) hEt_meas
      rw [Set.inter_comm, heq_m, Measure.prod_prod] at hadd
      have hzero : μ.prod μ ((evenBin k i ×ˢ evenBin k it) \ distGeSet t) = 0 := by
        have hfin : μ (evenBin k i) * μ (evenBin k it) ≠ ⊤ := ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
        exact (ENNReal.add_right_inj hfin).mp (by rw [add_zero]; exact hadd)
      rwa [hsub_eq]
  · -- Part (2): Exact lattice attainment by `evenAtomicMeasure k u0 w`!
    intro u0 hu0 w hw hsum1
    let μ := evenAtomicMeasure k u0 w
    have hpt_mem : ∀ j : Fin (2 * k), evenPt k u0 j ∈ evenBin k j := fun j => by
      unfold evenPt evenBin
      have hval : ((j.val : ℝ) + u0) / m ∈ Set.Ico (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg (by linarith [hu0.1, (Nat.cast_nonneg j.val : (0 : ℝ) ≤ j.val)]) hm_pos.le
        · rw [div_lt_one hm_pos]
          have hj1 : ((j.val + 1 : ℕ) : ℝ) ≤ m := by dsimp [m]; exact_mod_cast Nat.succ_le_of_lt j.isLt
          push_cast at hj1; linarith [hu0.2]
      change liftIco (coeC (((j.val : ℝ) + u0) / m)) ∈ Set.Ico _ _
      rw [liftIco_coe_of_mem_even hval]
      constructor
      · exact div_le_div_of_nonneg_right (by linarith [hu0.1]) hm_pos.le
      · exact div_lt_div_of_pos_right (by push_cast; linarith [hu0.2]) hm_pos
    have hpt_coord : ∀ j : Fin (2 * k), evenLocalCoord k j (evenPt k u0 j) = u0 := fun j => by
      unfold evenLocalCoord evenPt
      have hval : ((j.val : ℝ) + u0) / m ∈ Set.Ico (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg (by linarith [hu0.1, (Nat.cast_nonneg j.val : (0 : ℝ) ≤ j.val)]) hm_pos.le
        · rw [div_lt_one hm_pos]
          have hj1 : ((j.val + 1 : ℕ) : ℝ) ≤ m := by dsimp [m]; exact_mod_cast Nat.succ_le_of_lt j.isLt
          push_cast at hj1; linarith [hu0.2]
      rw [liftIco_coe_of_mem_even hval]; field_simp [hm_pos.ne']; ring
    have hμ_apply : ∀ {A : Set UnitAddCircle}, MeasurableSet A →
        μ A = ∑ j : Fin (2 * k), ENNReal.ofReal (w j) * A.indicator (1 : UnitAddCircle → ENNReal) (evenPt k u0 j) := fun hA => by
      unfold μ evenAtomicMeasure; rw [Measure.sum_apply _ hA, tsum_fintype]
      refine Finset.sum_congr rfl fun j _ => by rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
    have hprob : IsProbabilityMeasure μ := by
      constructor; rw [hμ_apply MeasurableSet.univ]
      simp only [Set.indicator_univ, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hw j), hsum1, ENNReal.ofReal_one]
    have hwt : evenWeight k μ = w := by
      ext j; unfold evenWeight; rw [hμ_apply (measurableSet_evenBin k j)]
      rw [Finset.sum_eq_single j]
      · simp [hpt_mem j, ENNReal.toReal_ofReal (hw j)]
      · intro i _ hij
        have hnot : evenPt k u0 i ∉ evenBin k j := Set.disjoint_left.mp (hdisj i j hij) (hpt_mem i)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hprod_eval : ∀ {E : Set (UnitAddCircle × UnitAddCircle)}, MeasurableSet E →
        (μ.prod μ E).toReal = ∑ i : Fin (2 * k), ∑ j : Fin (2 * k),
          if (evenPt k u0 i, evenPt k u0 j) ∈ E then w i * w j else 0 := fun {E} hE => by
      have hfin : ∀ j : Fin (2 * k), IsFiniteMeasure (ENNReal.ofReal (w j) • Measure.dirac (evenPt k u0 j)) := fun j => by
        constructor; rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top
      have hprod_eq : μ.prod μ = Measure.sum (fun i : Fin (2 * k) =>
          Measure.sum (fun j : Fin (2 * k) =>
            (ENNReal.ofReal (w i) * ENNReal.ofReal (w j)) • Measure.dirac (evenPt k u0 i, evenPt k u0 j))) := by
        unfold μ evenAtomicMeasure; rw [Measure.prod_sum_left]; congr 1; funext i
        rw [Measure.prod_sum_right]; congr 1; funext j; rw [Measure.prod_smul_left]
        have hr : (Measure.dirac (evenPt k u0 i)).prod (ENNReal.ofReal (w j) • Measure.dirac (evenPt k u0 j)) =
            ENNReal.ofReal (w j) • (Measure.dirac (evenPt k u0 i)).prod (Measure.dirac (evenPt k u0 j)) := by
          ext S hS; rw [Measure.prod_apply hS, smul_apply, Measure.prod_apply hS]; simp [smul_eq_mul]
        rw [hr, smul_smul, Measure.dirac_prod_dirac]
      rw [hprod_eq, Measure.sum_apply _ hE, tsum_fintype]
      have hinner : ∀ i : Fin (2 * k),
          (Measure.sum (fun j : Fin (2 * k) =>
            (ENNReal.ofReal (w i) * ENNReal.ofReal (w j)) • Measure.dirac (evenPt k u0 i, evenPt k u0 j))) E =
          ∑ j : Fin (2 * k), ENNReal.ofReal (if (evenPt k u0 i, evenPt k u0 j) ∈ E then w i * w j else 0) := fun i => by
        rw [Measure.sum_apply _ hE, tsum_fintype]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE]
        by_cases hm : (evenPt k u0 i, evenPt k u0 j) ∈ E <;> simp [hm, ENNReal.ofReal_mul (hw i)]
      have hnn : ∀ i j : Fin (2 * k), 0 ≤ if (evenPt k u0 i, evenPt k u0 j) ∈ E then w i * w j else 0 := fun i j => by
        split_ifs <;> [exact mul_nonneg (hw i) (hw j); exact le_refl 0]
      simp_rw [hinner]
      have hinner2 : ∀ i : Fin (2 * k),
          (∑ j : Fin (2 * k), ENNReal.ofReal (if (evenPt k u0 i, evenPt k u0 j) ∈ E then w i * w j else 0)) =
          ENNReal.ofReal (∑ j : Fin (2 * k), if (evenPt k u0 i, evenPt k u0 j) ∈ E then w i * w j else 0) := fun i =>
        (ENNReal.ofReal_sum_of_nonneg fun j _ => hnn i j).symm
      simp_rw [hinner2]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hnn i j),
          ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j)]
    have hEs_meas : MeasurableSet (distGeSet (X := UnitAddCircle) s) :=
      (isClosed_le continuous_const continuous_dist).measurableSet
    have hEt_meas : MeasurableSet (distGeSet (X := UnitAddCircle) t) :=
      (isClosed_le continuous_const continuous_dist).measurableSet
    have hdist_s : ∀ i j : Fin (2 * k), s ≤ dist (evenPt k u0 i) (evenPt k u0 j) ↔ i ≠ j := fun i j => by
      constructor
      · intro hge hij; subst hij; rw [dist_self] at hge; dsimp [s] at hge; linarith [div_pos one_pos hm_pos]
      · intro hne
        have hgeo := even_bin_geometry k hk i j (hpt_mem i) (hpt_mem j)
        by_cases hj1 : j.val = (i.val + 1) % (2 * k)
        · exact (hgeo.2.2.1 hj1).mpr (by rw [hpt_coord, hpt_coord])
        · by_cases hi1 : i.val = (j.val + 1) % (2 * k)
          · rw [dist_comm]; exact ((even_bin_geometry k hk j i (hpt_mem j) (hpt_mem i)).2.2.1 hi1).mpr
              (by rw [hpt_coord, hpt_coord])
          · -- `|j - i| mod 2k ≥ 2`, so `dist ≥ 2 / m > 1 / m = s`!
            unfold evenPt; rw [dist_eq_norm]; dsimp [coeC]; rw [← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
            have hsub : ((i.val : ℝ) + u0) / m - ((j.val : ℝ) + u0) / m =
                (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / m := by push_cast; field_simp [hm_pos.ne']; ring
            rw [hsub]
            let q : ℤ := round ((((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / m)
            have hnum : (1 : ℤ) ≤ |(i.val : ℤ) - (j.val : ℤ) - q * ((2 * k : ℕ) : ℤ)| := by
              have hne_z : (i.val : ℤ) - (j.val : ℤ) - q * ((2 * k : ℕ) : ℤ) ≠ 0 := by
                intro h0
                have hi : (i.val : ℤ) < ((2 * k : ℕ) : ℤ) := by exact_mod_cast i.isLt
                have hj : (j.val : ℤ) < ((2 * k : ℕ) : ℤ) := by exact_mod_cast j.isLt
                have hi0 : (0 : ℤ) ≤ i.val := Int.natCast_nonneg _
                have hj0 : (0 : ℤ) ≤ j.val := Int.natCast_nonneg _
                have h2k_pos : (0 : ℤ) < ((2 * k : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < 2 * k)
                have hne_v : (i.val : ℤ) ≠ (j.val : ℤ) := fun h => hne (Fin.ext (by exact_mod_cast h))
                have hq0 : q = 0 := by nlinarith
                rw [hq0, zero_mul, sub_zero] at h0; exact hne_v (sub_eq_zero.mp h0)
              exact Int.one_le_abs hne_z
            have heq_f : (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / m - (q : ℝ) =
                (((i.val : ℤ) - (j.val : ℤ) - q * ((2 * k : ℕ) : ℤ) : ℤ) : ℝ) / m := by
              dsimp [m]; push_cast; field_simp [hm_pos.ne']
            rw [heq_f, abs_div, abs_of_pos hm_pos]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hnum) hm_pos.le
    have hdist_t : ∀ i j : Fin (2 * k), t ≤ dist (evenPt k u0 i) (evenPt k u0 j) ↔ evenAdj k i j := fun i j => by
      have hgeo := even_bin_geometry k hk i j (hpt_mem i) (hpt_mem j)
      constructor
      · intro hge; by_contra hna; linarith [hgeo.2.2.2.2.2 hna]
      · rintro (h1 | h2 | h3)
        · exact (hgeo.2.2.2.1 h1.symm).mpr (by rw [hpt_coord, hpt_coord])
        · exact hgeo.2.2.2.2.1 h2.symm
        · rw [dist_comm]
          have hsym : i.val = (j.val + k - 1) % (2 * k) := by
            rw [← h3, show i.val + k + 1 = i.val + (k + 1) by omega,
                show (i.val + (k + 1)) % (2 * k) + k - 1 = (i.val + (k + 1)) % (2 * k) + (2 * k - (k + 1)) by omega]
            exact (mod_add_sub_cancel i.isLt (by omega)).symm
          exact ((even_bin_geometry k hk j i (hpt_mem j) (hpt_mem i)).2.2.2.1 hsym).mpr (by rw [hpt_coord, hpt_coord])
    refine ⟨hprob, hwt, ?_⟩
    unfold twoThresholdMetricEnergy F_even A_even
    rw [hprod_eval hEs_meas, hprod_eval hEt_meas]
    have hEs_val : (∑ i : Fin (2 * k), ∑ j : Fin (2 * k),
        if (evenPt k u0 i, evenPt k u0 j) ∈ distGeSet s then w i * w j else 0) =
        1 - ∑ i : Fin (2 * k), (w i) ^ 2 := by
      have hfull : ∑ i : Fin (2 * k), ∑ j : Fin (2 * k), w i * w j = 1 := by
        rw [← Finset.sum_mul_sum, hsum1, mul_one]
      have hpt : ∀ i j : Fin (2 * k),
          (if (evenPt k u0 i, evenPt k u0 j) ∈ distGeSet s then w i * w j else 0) =
          w i * w j - if i = j then (w i) ^ 2 else 0 := fun i j => by
        change (if s ≤ dist (evenPt k u0 i) (evenPt k u0 j) then w i * w j else 0) = _
        simp only [hdist_s i j]; by_cases h : i = j
        · subst h; simp [sq]
        · simp [h]
      simp_rw [hpt, Finset.sum_sub_distrib]
      have hdiag : ∑ i : Fin (2 * k), ∑ j : Fin (2 * k), (if i = j then (w i) ^ 2 else 0) =
          ∑ i : Fin (2 * k), (w i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (fun h => absurd (Finset.mem_univ _) h)]; simp
      linarith
    have hEt_val : (∑ i : Fin (2 * k), ∑ j : Fin (2 * k),
        if (evenPt k u0 i, evenPt k u0 j) ∈ distGeSet t then w i * w j else 0) =
        ∑ i : Fin (2 * k), ∑ j : Fin (2 * k), if evenAdj k i j then w i * w j else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change (if t ≤ dist (evenPt k u0 i) (evenPt k u0 j) then w i * w j else 0) = _
      simp only [hdist_t i j]
    rw [hEs_val, hEt_val]

/-- **Helper Lemma (Measure-Theoretic Monotone Locking Along Any Ordered Cycle)**:
    If a nonempty set of active bins `S` has a cyclic ordering `u_{i_0} ≤ u_{i_1} ≤ ... ≤ u_{i_r} = u_{i_0}`
    a.e. under `μ ⊗ μ`, then ALL bins in the cycle concentrate on a SINGLE common local offset `u0 ∈ [0, 1)`! -/
private lemma prod_lt_zero_forces_le_const (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    (k : ℕ) (i j : Fin (2 * k))
    (hzero : μ.prod μ {p : UnitAddCircle × UnitAddCircle |
      p.1 ∈ evenBin k i ∧ p.2 ∈ evenBin k j ∧ evenLocalCoord k j p.2 < evenLocalCoord k i p.1} = 0)
    (c : ℝ) :
    μ {x ∈ evenBin k i | c < evenLocalCoord k i x} * μ {y ∈ evenBin k j | evenLocalCoord k j y ≤ c} = 0 := by
  have hsub : {x ∈ evenBin k i | c < evenLocalCoord k i x} ×ˢ {y ∈ evenBin k j | evenLocalCoord k j y ≤ c} ⊆
      {p : UnitAddCircle × UnitAddCircle |
        p.1 ∈ evenBin k i ∧ p.2 ∈ evenBin k j ∧ evenLocalCoord k j p.2 < evenLocalCoord k i p.1} := by
    rintro ⟨x, y⟩ ⟨⟨hx, hxc⟩, ⟨hy, hyc⟩⟩; exact ⟨hx, hy, lt_of_le_of_lt hyc hxc⟩
  rw [← Measure.prod_prod]
  exact measure_mono_null hsub hzero

/-- **Theorem T02-F6 (Universal Alternating-Chain Atomic Rigidity Lock `∃! u0 ∈ [0, 1)` for ALL Even `m = 2k ≥ 6`, ALL `α > 0`)**:
    Let `k ≥ 3` (`m = 2k ≥ 6`), `s = 1 / (2k)`, `t = (k - 1) / (2k)`, and `α > 0`.
    Suppose `μ ∈ P(UnitAddCircle)` attains zero-loss folding `twoThresholdMetricEnergy s t α μ = F_even k α (evenWeight k μ)`
    AND the active bins `{j | 0 < evenWeight k μ j}` are strongly connected under the directed zero-loss
    edges `x → (x + 1) % (2k)` (`s`-edge) and `x → (x + k - 1) % (2k)` (`t`-edge) via NONEMPTY directed paths
    (`Relation.TransGen`).
    Then there exists a **UNIQUE** rotation offset `u0 ∈ [0, 1)` such that
      `μ = evenAtomicMeasure k u0 (evenWeight k μ)`! -/
theorem circle_even_atomic_rigidity_unique (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α)
    (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    (hfold_eq : twoThresholdMetricEnergy (1 / ((2 * k : ℕ) : ℝ)) (((k - 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) α μ =
      F_even k α (evenWeight k μ))
    (hlock : ∀ a b : Fin (2 * k), 0 < evenWeight k μ a → 0 < evenWeight k μ b →
      Relation.TransGen
        (fun x y : Fin (2 * k) =>
          0 < evenWeight k μ x ∧ 0 < evenWeight k μ y ∧
          (y.val = (x.val + 1) % (2 * k) ∨ y.val = (x.val + k - 1) % (2 * k))) a b) :
    ∃! u0 : ℝ, u0 ∈ Set.Ico (0 : ℝ) 1 ∧ μ = evenAtomicMeasure k u0 (evenWeight k μ) := by
  have hm_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have ⟨hdisj, hunion⟩ := evenBin_partition k hk
  have hF := (circle_even_borel_folding_and_attainment k hk α hα.le).1 μ
  have ⟨hw_nn, hw_sum, _, hzl⟩ := hF
  have ⟨hzl_s, hzl_t⟩ := hzl hα hfold_eq
  -- Step 1: Along ANY single directed lock edge `a → b` (`+1` or `+(k-1)`), `μ_a(u > c) * μ_b(u ≤ c) = 0`!
  have hstep_zero : ∀ a b : Fin (2 * k),
      (b.val = (a.val + 1) % (2 * k) ∨ b.val = (a.val + k - 1) % (2 * k)) →
      ∀ c : ℝ, μ {x ∈ evenBin k a | c < evenLocalCoord k a x} *
               μ {y ∈ evenBin k b | evenLocalCoord k b y ≤ c} = 0 := fun a b hdir c => by
    rcases hdir with h1 | h2
    · have hb : b = ⟨(a.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ := Fin.ext h1
      rw [hb]; exact prod_lt_zero_forces_le_const μ k a _ (hzl_s a) c
    · have hb : b = ⟨(a.val + k - 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ := Fin.ext h2
      rw [hb]; exact prod_lt_zero_forces_le_const μ k a _ (hzl_t a) c
  -- Step 2: Single-step propagation of `μ_x(u > c) ≠ 0` and `μ_y(u ≤ c) = 0`!
  have hprop_step : ∀ a b : Fin (2 * k),
      0 < evenWeight k μ a → 0 < evenWeight k μ b →
      (b.val = (a.val + 1) % (2 * k) ∨ b.val = (a.val + k - 1) % (2 * k)) →
      ∀ c : ℝ, μ {x ∈ evenBin k a | c < evenLocalCoord k a x} ≠ 0 →
               μ {y ∈ evenBin k b | evenLocalCoord k b y ≤ c} = 0 ∧
               μ {y ∈ evenBin k b | c < evenLocalCoord k b y} ≠ 0 := by
    intro a b _ hwb hdir c ha_ne
    have hprod0 := hstep_zero a b hdir c
    have hb_le0 : μ {y ∈ evenBin k b | evenLocalCoord k b y ≤ c} = 0 :=
      (mul_eq_zero.mp hprod0).resolve_left ha_ne
    have hsplit : evenBin k b =
        {y ∈ evenBin k b | evenLocalCoord k b y ≤ c} ∪ {y ∈ evenBin k b | c < evenLocalCoord k b y} := by
      ext y; simp only [mem_union, mem_ofPred_eq]; constructor
      · intro hy; rcases le_or_gt (evenLocalCoord k b y) c with h | h <;> [left; right] <;> exact ⟨hy, h⟩
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    have hb_ne0 : μ (evenBin k b) ≠ 0 := fun h0 => by
      unfold evenWeight at hwb; rw [h0, ENNReal.toReal_zero] at hwb; linarith
    have hb_gt_ne : μ {y ∈ evenBin k b | c < evenLocalCoord k b y} ≠ 0 := fun hgt0 => by
      have hle : μ (evenBin k b) ≤ μ {y ∈ evenBin k b | evenLocalCoord k b y ≤ c} +
          μ {y ∈ evenBin k b | c < evenLocalCoord k b y} := by
        conv_lhs => rw [hsplit]
        exact measure_union_le _ _
      rw [hb_le0, hgt0, add_zero] at hle
      exact hb_ne0 (nonpos_iff_eq_zero.mp hle)
    exact ⟨hb_le0, hb_gt_ne⟩
  -- Step 3: Transitive propagation along `Relation.TransGen`!
  have hprop_trans : ∀ a b : Fin (2 * k), 0 < evenWeight k μ a → 0 < evenWeight k μ b →
      ∀ c : ℝ, μ {x ∈ evenBin k a | c < evenLocalCoord k a x} ≠ 0 →
               μ {y ∈ evenBin k b | evenLocalCoord k b y ≤ c} = 0 := by
    intro a b hwa hwb c ha_ne
    have hgen : ∀ {x y : Fin (2 * k)},
        Relation.TransGen
          (fun u v : Fin (2 * k) =>
            0 < evenWeight k μ u ∧ 0 < evenWeight k μ v ∧
            (v.val = (u.val + 1) % (2 * k) ∨ v.val = (u.val + k - 1) % (2 * k))) x y →
        μ {z ∈ evenBin k x | c < evenLocalCoord k x z} ≠ 0 →
        μ {z ∈ evenBin k y | evenLocalCoord k y z ≤ c} = 0 ∧
        μ {z ∈ evenBin k y | c < evenLocalCoord k y z} ≠ 0 := by
      intro x y hpath
      induction hpath with
      | single h => exact hprop_step _ _ h.1 h.2.1 h.2.2 c
      | tail _ hstep ih =>
        intro hx_ne
        exact hprop_step _ _ hstep.1 hstep.2.1 hstep.2.2 c (ih hx_ne).2
    exact (hgen (hlock a b hwa hwb) ha_ne).1
  -- Step 4: Pick an active bin `a0` and define the common atomic offset `u0 := sInf S`!
  have ⟨a0, ha0_pos⟩ : ∃ a0 : Fin (2 * k), 0 < evenWeight k μ a0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ j : Fin (2 * k), evenWeight k μ j = 0 :=
      Finset.sum_eq_zero fun j _ => le_antisymm (hall j) (hw_nn j)
    linarith
  have ha0_ne0 : μ (evenBin k a0) ≠ 0 := fun h0 => by
    unfold evenWeight at ha0_pos; rw [h0, ENNReal.toReal_zero] at ha0_pos; linarith
  let S : Set ℝ := {c : ℝ | μ {x ∈ evenBin k a0 | evenLocalCoord k a0 x ≤ c} ≠ 0}
  have hS_bdd : ∀ c ∈ S, (0 : ℝ) ≤ c := by
    intro c hc; by_contra hneg; push Not at hneg
    have hemp : {x ∈ evenBin k a0 | evenLocalCoord k a0 x ≤ c} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro hx; have h0 := (even_bin_geometry k hk a0 a0 hx hx).1.1; linarith
    exact hc (by rw [hemp, measure_empty])
  have hS_nonempty : S.Nonempty := by
    refine ⟨1, ?_⟩
    have heq : {x ∈ evenBin k a0 | evenLocalCoord k a0 x ≤ 1} = evenBin k a0 := by
      ext x; simp only [mem_ofPred_eq, and_iff_left_iff_imp]
      intro hx; exact (even_bin_geometry k hk a0 a0 hx hx).1.2.1.le
    dsimp [S]; rw [heq]; exact ha0_ne0
  let u0 : ℝ := sInf S
  have hu0_ge0 : 0 ≤ u0 := le_csInf hS_nonempty hS_bdd
  have hu0_lt1 : u0 < 1 := by
    have hunion_n : evenBin k a0 = ⋃ n : ℕ, {x ∈ evenBin k a0 | evenLocalCoord k a0 x ≤ 1 - 1 / ((n + 1 : ℕ) : ℝ)} := by
      ext x; simp only [mem_iUnion, mem_ofPred_eq]; constructor
      · intro hx
        have hlt1 := (even_bin_geometry k hk a0 a0 hx hx).1.2.1
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt1)
        exact ⟨n, hx, by push_cast; linarith⟩
      · rintro ⟨_, hx, _⟩; exact hx
    have hex_n : ∃ n : ℕ, μ {x ∈ evenBin k a0 | evenLocalCoord k a0 x ≤ 1 - 1 / ((n + 1 : ℕ) : ℝ)} ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : μ (evenBin k a0) = 0 := by
        rw [hunion_n]; exact measure_iUnion_null hall
      exact ha0_ne0 h0
    obtain ⟨n, hn⟩ := hex_n
    have hle : u0 ≤ 1 - 1 / ((n + 1 : ℕ) : ℝ) := csInf_le ⟨0, hS_bdd⟩ hn
    have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    linarith
  -- Step 5: Every active bin `b` concentrates ENTIRELY on `evenPt k u0 b`!
  have hbin_conc : ∀ b : Fin (2 * k), 0 < evenWeight k μ b →
      μ (evenBin k b \ {evenPt k u0 b}) = 0 := fun b hwb => by
    have hlt_zero : μ {y ∈ evenBin k b | evenLocalCoord k b y < u0} = 0 := by
      have hun : {y ∈ evenBin k b | evenLocalCoord k b y < u0} =
          ⋃ n : ℕ, {y ∈ evenBin k b | evenLocalCoord k b y ≤ u0 - 1 / ((n + 1 : ℕ) : ℝ)} := by
        ext y; simp only [mem_ofPred_eq, mem_iUnion]; constructor
        · rintro ⟨hy, hlt⟩
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
          exact ⟨n, hy, by push_cast; linarith⟩
        · rintro ⟨n, hy, hle⟩
          have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
          exact ⟨hy, by linarith⟩
      rw [hun]; refine measure_iUnion_null fun n => ?_
      set c := u0 - 1 / ((n + 1 : ℕ) : ℝ)
      have hc_lt : c < u0 := by dsimp [c]; linarith [show (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) by positivity]
      have hc_notS : c ∉ S := fun hcS => not_lt.mpr (csInf_le ⟨0, hS_bdd⟩ hcS) hc_lt
      have ha0_le0 : μ {x ∈ evenBin k a0 | evenLocalCoord k a0 x ≤ c} = 0 := by
        dsimp [S] at hc_notS; push Not at hc_notS; exact hc_notS
      have ha0_gt_ne : μ {x ∈ evenBin k a0 | c < evenLocalCoord k a0 x} ≠ 0 := fun hgt0 => by
        have hsp : evenBin k a0 = {x ∈ evenBin k a0 | evenLocalCoord k a0 x ≤ c} ∪
            {x ∈ evenBin k a0 | c < evenLocalCoord k a0 x} := by
          ext x; simp only [mem_union, mem_ofPred_eq]; constructor
          · intro hx; rcases le_or_gt (evenLocalCoord k a0 x) c with h | h <;> [left; right] <;> exact ⟨hx, h⟩
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        have hle : μ (evenBin k a0) ≤ μ {x ∈ evenBin k a0 | evenLocalCoord k a0 x ≤ c} +
            μ {x ∈ evenBin k a0 | c < evenLocalCoord k a0 x} := by
          conv_lhs => rw [hsp]
          exact measure_union_le _ _
        rw [ha0_le0, hgt0, add_zero] at hle
        exact ha0_ne0 (nonpos_iff_eq_zero.mp hle)
      exact hprop_trans a0 b ha0_pos hwb c ha0_gt_ne
    have hgt_zero : μ {y ∈ evenBin k b | u0 < evenLocalCoord k b y} = 0 := by
      have hun : {y ∈ evenBin k b | u0 < evenLocalCoord k b y} =
          ⋃ n : ℕ, {y ∈ evenBin k b | u0 + 1 / ((n + 1 : ℕ) : ℝ) < evenLocalCoord k b y} := by
        ext y; simp only [mem_ofPred_eq, mem_iUnion]; constructor
        · rintro ⟨hy, hgt⟩
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
          exact ⟨n, hy, by push_cast; linarith⟩
        · rintro ⟨n, hy, hgt⟩
          have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
          exact ⟨hy, by linarith⟩
      rw [hun]; refine measure_iUnion_null fun n => ?_
      have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      obtain ⟨c, hcS, hc_lt⟩ := exists_lt_of_csInf_lt hS_nonempty (by linarith : u0 < u0 + 1 / ((n + 1 : ℕ) : ℝ))
      have hb_gt_c : μ {y ∈ evenBin k b | c < evenLocalCoord k b y} = 0 := by
        by_contra hb_ne
        exact hcS (hprop_trans b a0 hwb ha0_pos c hb_ne)
      exact measure_mono_null (by rintro y ⟨hy, hgt⟩; exact ⟨hy, lt_trans hc_lt hgt⟩) hb_gt_c
    have hsub : evenBin k b \ {evenPt k u0 b} ⊆
        {y ∈ evenBin k b | evenLocalCoord k b y < u0} ∪ {y ∈ evenBin k b | u0 < evenLocalCoord k b y} := by
      intro y ⟨hy, hne⟩; simp only [mem_union, mem_ofPred_eq]
      rcases lt_trichotomy (evenLocalCoord k b y) u0 with hlt | heq | hgt
      · exact Or.inl ⟨hy, hlt⟩
      · exfalso; apply hne; simp only [mem_singleton_iff]
        have hly : liftIco y = ((b.val : ℝ) + u0) / ((2 * k : ℕ) : ℝ) := by
          unfold evenLocalCoord at heq; rw [eq_div_iff hm_pos.ne']; linarith
        rw [← coeC_liftIco_even y, hly]; rfl
      · exact Or.inr ⟨hy, hgt⟩
    exact measure_mono_null hsub (measure_union_null hlt_zero hgt_zero)
  -- Step 6: Assemble `μ = evenAtomicMeasure k u0 (evenWeight k μ)` and prove uniqueness of `u0`!
  have hpt_mem : ∀ j : Fin (2 * k), evenPt k u0 j ∈ evenBin k j := fun j => by
    unfold evenPt evenBin
    have hval : ((j.val : ℝ) + u0) / ((2 * k : ℕ) : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (by linarith [hu0_ge0, (Nat.cast_nonneg j.val : (0 : ℝ) ≤ j.val)]) hm_pos.le
      · rw [div_lt_one hm_pos]
        have hj1 : ((j.val + 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
        push_cast at hj1 ⊢; linarith
    change liftIco (coeC (((j.val : ℝ) + u0) / ((2 * k : ℕ) : ℝ))) ∈ Set.Ico _ _
    rw [liftIco_coe_of_mem_even hval]
    exact ⟨div_le_div_of_nonneg_right (by linarith) hm_pos.le,
           div_lt_div_of_pos_right (by push_cast; linarith) hm_pos⟩
  have hμ_eq : μ = evenAtomicMeasure k u0 (evenWeight k μ) := by
    ext A hA
    have hpart : A = ⋃ j : Fin (2 * k), A ∩ evenBin k j := by
      ext x; simp only [mem_iUnion, mem_inter_iff]; constructor
      · intro hx; have : x ∈ ⋃ j, evenBin k j := by rw [hunion]; trivial
        obtain ⟨j, hj⟩ := mem_iUnion.mp this; exact ⟨j, hx, hj⟩
      · rintro ⟨_, hx, _⟩; exact hx
    have hpd : Pairwise (fun i j : Fin (2 * k) => Disjoint (A ∩ evenBin k i) (A ∩ evenBin k j)) :=
      fun i j hne => (hdisj i j hne).mono inter_subset_right inter_subset_right
    conv_lhs => rw [hpart]
    rw [measure_iUnion hpd (fun j => hA.inter (measurableSet_evenBin k j)), tsum_fintype]
    unfold evenAtomicMeasure
    rw [Measure.sum_apply _ hA, tsum_fintype]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
    rcases eq_or_lt_of_le (hw_nn j) with hj0 | hjpos
    · have hmj0 : μ (evenBin k j) = 0 := by
        unfold evenWeight at hj0
        exact (ENNReal.toReal_eq_zero_iff _).mp hj0.symm |>.resolve_right (measure_ne_top _ _)
      rw [← hj0, ENNReal.ofReal_zero, zero_mul]
      exact measure_mono_null inter_subset_right hmj0
    · have hconc := hbin_conc j hjpos
      have hsing_eq : μ {evenPt k u0 j} = ENNReal.ofReal (evenWeight k μ j) := by
        have hadd := measure_inter_add_sdiff (evenBin k j) (measurableSet_singleton (evenPt k u0 j)) (μ := μ)
        rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr (hpt_mem j)), hconc, add_zero] at hadd
        rw [hadd]; unfold evenWeight; exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      by_cases hmem : evenPt k u0 j ∈ A
      · simp only [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, ← hsing_eq]
        have hsub2 : (A ∩ evenBin k j) \ {evenPt k u0 j} ⊆ evenBin k j \ {evenPt k u0 j} :=
          sdiff_subset_sdiff_left inter_subset_right
        have hdiff0 : μ ((A ∩ evenBin k j) \ {evenPt k u0 j}) = 0 := measure_mono_null hsub2 hconc
        have hadd := measure_inter_add_sdiff (A ∩ evenBin k j) (measurableSet_singleton (evenPt k u0 j)) (μ := μ)
        have hsub_pt : {evenPt k u0 j} ⊆ A ∩ evenBin k j := Set.singleton_subset_iff.mpr ⟨hmem, hpt_mem j⟩
        rw [Set.inter_eq_right.mpr hsub_pt, hdiff0, add_zero] at hadd
        exact hadd.symm
      · simp only [Set.indicator_of_notMem hmem, mul_zero]
        have hsub : A ∩ evenBin k j ⊆ evenBin k j \ {evenPt k u0 j} := by
          intro x ⟨hxA, hxj⟩; exact ⟨hxj, fun heq => hmem (heq ▸ hxA)⟩
        exact measure_mono_null hsub hconc
  refine ⟨u0, ⟨⟨hu0_ge0, hu0_lt1⟩, hμ_eq⟩, ?_⟩
  -- Uniqueness: any `u1 ∈ [0, 1)` with `μ = evenAtomicMeasure k u1 (evenWeight k μ)` must equal `u0`!
  rintro u1 ⟨hu1, hμ1⟩
  have heval := congrArg (fun ν : Measure UnitAddCircle => ν {evenPt k u0 a0}) (hμ_eq.symm.trans hμ1)
  have hA := measurableSet_singleton (evenPt k u0 a0)
  have hpt1_mem : ∀ j : Fin (2 * k), evenPt k u1 j ∈ evenBin k j := fun j => by
    unfold evenPt evenBin
    have hval : ((j.val : ℝ) + u1) / ((2 * k : ℕ) : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (by linarith [hu1.1, (Nat.cast_nonneg j.val : (0 : ℝ) ≤ j.val)]) hm_pos.le
      · rw [div_lt_one hm_pos]
        have hj1 : ((j.val + 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
        push_cast at hj1 ⊢; linarith [hu1.2]
    change liftIco (coeC (((j.val : ℝ) + u1) / ((2 * k : ℕ) : ℝ))) ∈ Set.Ico _ _
    rw [liftIco_coe_of_mem_even hval]
    exact ⟨div_le_div_of_nonneg_right (by linarith [hu1.1]) hm_pos.le,
           div_lt_div_of_pos_right (by push_cast; linarith [hu1.2]) hm_pos⟩
  have hlhs : evenAtomicMeasure k u0 (evenWeight k μ) {evenPt k u0 a0} = ENNReal.ofReal (evenWeight k μ a0) := by
    unfold evenAtomicMeasure; rw [Measure.sum_apply _ hA, tsum_fintype]
    rw [Finset.sum_eq_single a0]
    · rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]; simp
    · intro j _ hne
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
      have hnot : evenPt k u0 j ≠ evenPt k u0 a0 := fun heq =>
        Set.disjoint_left.mp (hdisj j a0 hne) (hpt_mem j) (heq ▸ hpt_mem a0)
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrhs : evenAtomicMeasure k u1 (evenWeight k μ) {evenPt k u0 a0} =
      if evenPt k u1 a0 = evenPt k u0 a0 then ENNReal.ofReal (evenWeight k μ a0) else 0 := by
    unfold evenAtomicMeasure; rw [Measure.sum_apply _ hA, tsum_fintype]
    rw [Finset.sum_eq_single a0]
    · rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
      by_cases h : evenPt k u1 a0 = evenPt k u0 a0 <;> simp [h]
    · intro j _ hne
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
      have hnot : evenPt k u1 j ≠ evenPt k u0 a0 := fun heq =>
        Set.disjoint_left.mp (hdisj j a0 hne) (hpt1_mem j) (heq ▸ hpt_mem a0)
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs, hrhs] at heval
  have hpt_eq : evenPt k u1 a0 = evenPt k u0 a0 := by
    by_contra hne; simp only [hne, ↓reduceIte] at heval
    have hpos_enn : ENNReal.ofReal (evenWeight k μ a0) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr ha0_pos).ne'
    exact hpos_enn heval
  have hcoord : ∀ u ∈ Set.Ico (0 : ℝ) 1, evenLocalCoord k a0 (evenPt k u a0) = u := fun u hu => by
    unfold evenLocalCoord evenPt
    have hval : ((a0.val : ℝ) + u) / ((2 * k : ℕ) : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (by linarith [hu.1, (Nat.cast_nonneg a0.val : (0 : ℝ) ≤ a0.val)]) hm_pos.le
      · rw [div_lt_one hm_pos]
        have hj1 : ((a0.val + 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt a0.isLt
        push_cast at hj1 ⊢; linarith [hu.2]
    rw [liftIco_coe_of_mem_even hval]; field_simp [hm_pos.ne']; ring
  have h1 := hcoord u1 hu1
  have h0 := hcoord u0 ⟨hu0_ge0, hu0_lt1⟩
  rw [hpt_eq] at h1; exact h1.symm.trans h0

/-- Helper: Any antipodal-symmetric weight vector `w` whose `C_k`-support `{i : Fin k | 0 < w i + w (i+k)}`
    contains a connected arc of `≥ 2` vertices satisfies the `Relation.TransGen` lock! -/
private lemma lock_of_antipodal_connected_arc (k : ℕ) (hk : 3 ≤ k)
    (w : Fin (2 * k) → ℝ)
    (hsym : ∀ i : Fin k, w ⟨i.val, by have := i.isLt; omega⟩ = w ⟨i.val + k, by have := i.isLt; omega⟩)
    (harc : ∀ a b : Fin k, 0 < w ⟨a.val, by have := a.isLt; omega⟩ → 0 < w ⟨b.val, by have := b.isLt; omega⟩ →
      Relation.TransGen
        (fun x y : Fin k =>
          0 < w ⟨x.val, by have := x.isLt; omega⟩ ∧ 0 < w ⟨y.val, by have := y.isLt; omega⟩ ∧
          (y.val = (x.val + 1) % k ∨ x.val = (y.val + 1) % k)) a b) :
    ∀ a b : Fin (2 * k), 0 < w a → 0 < w b →
      Relation.TransGen
        (fun x y : Fin (2 * k) =>
          0 < w x ∧ 0 < w y ∧
          (y.val = (x.val + 1) % (2 * k) ∨ y.val = (x.val + k - 1) % (2 * k))) a b := by
  let step : Fin (2 * k) → Fin (2 * k) → Prop := fun x y =>
    0 < w x ∧ 0 < w y ∧ (y.val = (x.val + 1) % (2 * k) ∨ y.val = (x.val + k - 1) % (2 * k))
  -- Core 4-edge alternating chain on ANY adjacent active pair `i, (i+1)%k`:
  -- `i → i+1 → i+k → i+k+1 → i` (modulo `2k`) connects ALL FOUR vertices `{i, i+1, i+k, i+k+1}` cyclically!
  have hfour_cycle : ∀ i : Fin k,
      0 < w ⟨i.val, by have := i.isLt; omega⟩ →
      0 < w ⟨(i.val + 1) % k, Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩ →
      let a0 : Fin (2 * k) := ⟨i.val, by have := i.isLt; omega⟩
      let a1 : Fin (2 * k) := ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
      let b0 : Fin (2 * k) := ⟨(i.val + k) % (2 * k), Nat.mod_lt _ (by omega)⟩
      let b1 : Fin (2 * k) := ⟨(i.val + k + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
      step a0 a1 ∧ step a1 b0 ∧ step b0 b1 ∧ step b1 a0 := by
    intro i hi hi1 a0 a1 b0 b1
    have hmod_lt : (i.val + 1) % k < 2 * k := Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)
    have hwa0 : 0 < w a0 := hi
    have hwb0 : 0 < w b0 := by
      have heq : b0 = ⟨i.val + k, by have := i.isLt; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by have := i.isLt; omega))
      rw [heq, ← hsym i]; exact hi
    have hwa1 : 0 < w a1 := by
      by_cases hlt : i.val + 1 < k
      · have heq : a1 = ⟨(i.val + 1) % k, hmod_lt⟩ := Fin.ext (by change (i.val + 1) % (2 * k) = (i.val + 1) % k; rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)])
        rwa [heq]
      · have hi_last : i.val + 1 = k := by have := i.isLt; omega
        have heq1 : (⟨(i.val + 1) % k, hmod_lt⟩ : Fin (2 * k)) = ⟨0, by omega⟩ :=
          Fin.ext (by change (i.val + 1) % k = 0; rw [hi_last, Nat.mod_self])
        have heq2 : a1 = ⟨0 + k, by omega⟩ := Fin.ext (by change (i.val + 1) % (2 * k) = 0 + k; rw [hi_last, Nat.mod_eq_of_lt (by omega)]; omega)
        rw [heq1] at hi1; rw [heq2, ← hsym ⟨0, by omega⟩]; exact hi1
    have hwb1 : 0 < w b1 := by
      by_cases hlt : i.val + 1 < k
      · have heq : b1 = ⟨(i.val + 1) + k, by omega⟩ := Fin.ext (by change (i.val + k + 1) % (2 * k) = (i.val + 1) + k; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        have heq0 : (⟨(i.val + 1) % k, hmod_lt⟩ : Fin (2 * k)) = ⟨i.val + 1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hlt)
        rw [heq0] at hi1; rw [heq, ← hsym ⟨i.val + 1, hlt⟩]; exact hi1
      · have hi_last : i.val + 1 = k := by have := i.isLt; omega
        have heq1 : (⟨(i.val + 1) % k, hmod_lt⟩ : Fin (2 * k)) = ⟨0, by omega⟩ :=
          Fin.ext (by change (i.val + 1) % k = 0; rw [hi_last, Nat.mod_self])
        have heq2 : b1 = ⟨0, by omega⟩ := Fin.ext (by change (i.val + k + 1) % (2 * k) = 0; rw [show i.val + k + 1 = 2 * k by omega, Nat.mod_self])
        rw [heq1] at hi1; rwa [heq2]
    refine ⟨⟨hwa0, hwa1, Or.inl rfl⟩, ⟨hwa1, hwb0, Or.inr ?_⟩, ⟨hwb0, hwb1, Or.inl ?_⟩, ⟨hwb1, hwa0, Or.inr ?_⟩⟩
    · change (i.val + k) % (2 * k) = ((i.val + 1) % (2 * k) + k - 1) % (2 * k)
      rw [show (i.val + 1) % (2 * k) + k - 1 = (i.val + 1) % (2 * k) + (k - 1) by omega,
          mod_add_shift, show i.val + 1 + (k - 1) = i.val + k by omega]
    · change (i.val + k + 1) % (2 * k) = ((i.val + k) % (2 * k) + 1) % (2 * k)
      rw [mod_add_shift]
    · change i.val = ((i.val + k + 1) % (2 * k) + k - 1) % (2 * k)
      rw [show i.val + k + 1 = i.val + (k + 1) by omega,
          show (i.val + (k + 1)) % (2 * k) + k - 1 = (i.val + (k + 1)) % (2 * k) + (2 * k - (k + 1)) by omega]
      exact (mod_add_sub_cancel (by have := i.isLt; omega) (by omega)).symm
  -- From `hfour_cycle`, any single undirected edge `x ~ y` on `C_k` lifts to directed paths between ALL 4 lifts!
  have hlift_edge : ∀ x y : Fin k,
      0 < w ⟨x.val, by have := x.isLt; omega⟩ → 0 < w ⟨y.val, by have := y.isLt; omega⟩ →
      (y.val = (x.val + 1) % k ∨ x.val = (y.val + 1) % k) →
      ∀ (a b : Fin (2 * k)), a.val % k = x.val → b.val % k = y.val → Relation.TransGen step a b := by
    intro x y hwx hwy hedg a b hax hby
    have h4 : ∀ i : Fin k, 0 < w ⟨i.val, by have := i.isLt; omega⟩ →
        0 < w ⟨(i.val + 1) % k, Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩ →
        ∀ (u v : Fin (2 * k)),
          (u.val % k = i.val ∨ u.val % k = (i.val + 1) % k) →
          (v.val % k = i.val ∨ v.val % k = (i.val + 1) % k) →
          Relation.TransGen step u v := by
      intro i hi hi1 u v hu hv
      have ⟨s1, s2, s3, s4⟩ := hfour_cycle i hi hi1
      let a0 : Fin (2 * k) := ⟨i.val, by have := i.isLt; omega⟩
      let a1 : Fin (2 * k) := ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
      let b0 : Fin (2 * k) := ⟨(i.val + k) % (2 * k), Nat.mod_lt _ (by omega)⟩
      let b1 : Fin (2 * k) := ⟨(i.val + k + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
      have hmem4 : ∀ z : Fin (2 * k), (z.val % k = i.val ∨ z.val % k = (i.val + 1) % k) →
          z = a0 ∨ z = a1 ∨ z = b0 ∨ z = b1 := fun z hz => by
        have hzi := z.isLt; have hii := i.isLt
        rcases mod_lt2_cases hzi with ⟨hzlt, hzmod⟩ | ⟨hzge, hzmod⟩
        · rcases hz with h1 | h2
          · rw [hzmod] at h1; left; exact Fin.ext (by change z.val = i.val; omega)
          · rcases mod_lt2_cases (a := i.val + 1) (n := k) (by omega) with ⟨hi1, hi1m⟩ | ⟨hi1, hi1m⟩
            · rw [hzmod, hi1m] at h2; right; left; exact Fin.ext (by change z.val = (i.val + 1) % (2 * k); rw [Nat.mod_eq_of_lt (by omega)]; omega)
            · rw [hzmod, hi1m] at h2; right; right; right; exact Fin.ext (by change z.val = (i.val + k + 1) % (2 * k); rw [show i.val + k + 1 = 2 * k by omega, Nat.mod_self]; omega)
        · rcases hz with h1 | h2
          · rw [hzmod] at h1; right; right; left; exact Fin.ext (by change z.val = (i.val + k) % (2 * k); rw [Nat.mod_eq_of_lt (by omega)]; omega)
          · rcases mod_lt2_cases (a := i.val + 1) (n := k) (by omega) with ⟨hi1, hi1m⟩ | ⟨hi1, hi1m⟩
            · rw [hzmod, hi1m] at h2; right; right; right; exact Fin.ext (by change z.val = (i.val + k + 1) % (2 * k); rw [Nat.mod_eq_of_lt (by omega)]; omega)
            · rw [hzmod, hi1m] at h2; right; left; exact Fin.ext (by change z.val = (i.val + 1) % (2 * k); rw [Nat.mod_eq_of_lt (by omega)]; omega)
      have t01 : Relation.TransGen step a0 a1 := .single s1
      have t12 : Relation.TransGen step a1 b0 := .single s2
      have t23 : Relation.TransGen step b0 b1 := .single s3
      have t30 : Relation.TransGen step b1 a0 := .single s4
      have hcyc : ∀ p q : Fin (2 * k),
          (p = a0 ∨ p = a1 ∨ p = b0 ∨ p = b1) → (q = a0 ∨ q = a1 ∨ q = b0 ∨ q = b1) →
          Relation.TransGen step p q := by
        rintro p q (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl)
        · exact ((t01.trans t12).trans t23).trans t30
        · exact t01
        · exact t01.trans t12
        · exact (t01.trans t12).trans t23
        · exact (t12.trans t23).trans t30
        · exact ((t12.trans t23).trans t30).trans t01
        · exact t12
        · exact t12.trans t23
        · exact t23.trans t30
        · exact (t23.trans t30).trans t01
        · exact ((t23.trans t30).trans t01).trans t12
        · exact t23
        · exact t30
        · exact t30.trans t01
        · exact (t30.trans t01).trans t12
        · exact ((t30.trans t01).trans t12).trans t23
      exact hcyc u v (hmem4 u hu) (hmem4 v hv)
    rcases hedg with hyx | hxy
    · have hwy' : 0 < w ⟨(x.val + 1) % k, by omega⟩ := by
        have heq : (⟨(x.val + 1) % k, by omega⟩ : Fin (2 * k)) = ⟨y.val, by have := y.isLt; omega⟩ := Fin.ext hyx.symm
        rwa [heq]
      exact h4 x hwx hwy' a b (Or.inl hax) (Or.inr (by rw [hby, hyx]))
    · have hwx' : 0 < w ⟨(y.val + 1) % k, by omega⟩ := by
        have heq : (⟨(y.val + 1) % k, by omega⟩ : Fin (2 * k)) = ⟨x.val, by have := x.isLt; omega⟩ := Fin.ext hxy.symm
        rwa [heq]
      exact h4 y hwy hwx' a b (Or.inr (by rw [hax, hxy])) (Or.inl hby)
  -- Lift `harc` across `Relation.TransGen`!
  intro a b hwa hwb
  let ra : Fin k := ⟨a.val % k, Nat.mod_lt _ (by omega)⟩
  let rb : Fin k := ⟨b.val % k, Nat.mod_lt _ (by omega)⟩
  have hwra : 0 < w ⟨ra.val, by have := ra.isLt; omega⟩ := by
    by_cases hlt : a.val < k
    · have heq : (⟨ra.val, by have := ra.isLt; omega⟩ : Fin (2 * k)) = a := Fin.ext (by dsimp [ra]; exact Nat.mod_eq_of_lt hlt)
      rwa [heq]
    · have heq : (⟨ra.val + k, by have := ra.isLt; omega⟩ : Fin (2 * k)) = a :=
        Fin.ext (by change a.val % k + k = a.val; rw [mod_eq_sub_of_ge (by omega) a.isLt]; omega)
      rw [hsym ra, heq]; exact hwa
  have hwrb : 0 < w ⟨rb.val, by have := rb.isLt; omega⟩ := by
    by_cases hlt : b.val < k
    · have heq : (⟨rb.val, by have := rb.isLt; omega⟩ : Fin (2 * k)) = b := Fin.ext (by change b.val % k = b.val; exact Nat.mod_eq_of_lt hlt)
      rwa [heq]
    · have heq : (⟨rb.val + k, by have := rb.isLt; omega⟩ : Fin (2 * k)) = b :=
        Fin.ext (by change b.val % k + k = b.val; rw [mod_eq_sub_of_ge (by omega) b.isLt]; omega)
      rw [hsym rb, heq]; exact hwb
  have hpath := harc ra rb hwra hwrb
  have hgen : ∀ {x y : Fin k},
      Relation.TransGen
        (fun u v : Fin k =>
          0 < w ⟨u.val, by have := u.isLt; omega⟩ ∧ 0 < w ⟨v.val, by have := v.isLt; omega⟩ ∧
          (v.val = (u.val + 1) % k ∨ u.val = (v.val + 1) % k)) x y →
      ∀ (u v : Fin (2 * k)), u.val % k = x.val → v.val % k = y.val → Relation.TransGen step u v := by
    intro x y hp
    induction hp with
    | single h => exact hlift_edge _ _ h.1 h.2.1 h.2.2
    | @tail y z _ hstep ih =>
      intro u v hu hv
      let mid : Fin (2 * k) := ⟨y.val, by have := y.isLt; omega⟩
      have hmid : mid.val % k = y.val := Nat.mod_eq_of_lt y.isLt
      exact (ih u mid hu hmid).trans (hlift_edge y z hstep.1 hstep.2.1 hstep.2.2 mid v hmid hv)
  exact hgen hpath a b rfl rfl

/-- **Theorem T02-F7 (Continuous `O(2)` Unification Master Theorem for Even `m = 2k ≥ 6`)**:
    For EVERY even `m = 2k ≥ 6` (`k ≥ 3`), `s = 1 / (2k)`, `t = (k - 1) / (2k)`, and EVERY `α > 0`
    (with reverse attainment separately guaranteed by `circle_even_borel_folding_and_attainment.2`):
    1. **`k = 3` (`m = 6`, prism `K_3 □ K_2`)**: exact continuous Borel upper bounds and necessity of
       unique rotated lattice atomic rigidity `∃! u0 ∈ [0, 1)` across `(0, 1)` (`(5+3α)/6`),
       `{1}` (`4/3`), and `(1, ∞)` (`2(1+α)/3`).
    2. **`k = 4` (`m = 8`, Möbius ladder `M_8`)**: exact continuous Borel upper bounds and necessity of
       unique rotated lattice atomic rigidity `∃! u0 ∈ [0, 1)` across `(0, 1)` (`(7+3α)/8`),
       `{1}` (`5/4`), and `(1, ∞)` (`(3+2α)/4`).
    3. **`k ≥ 5` (`m = 2k ≥ 10`, prism `C_k □ K_2` for odd `k`, Möbius ladder `M_{2k}` for even `k`)**:
       - `φ_inv < α < 1`: exact continuous Borel upper bound `(1+α)/2 + 1/(3+α)` and `∃! u0 ∈ [0, 1)`
         atomic rigidity (the full interval `0 < α < 1` is additionally covered by
         `circle_even_below_one_atomic_rigidity_unique` below);
       - `α = 1`: exact continuous Borel upper bound `5/4`, with equality implying `w = w_even_seg1 k c u`
         (`0 ≤ u ≤ 1/2`) and `∃! u0 ∈ [0, 1)` atomic rigidity;
       - `α > 1`: exact continuous Borel upper bound `(3 + 2α)/4`, with equality implying `w = w_even_C4 k c`
         and `∃! u0 ∈ [0, 1)` atomic rigidity! -/
theorem circle_even_O2_unification_master :
    -- (1) `k = 3` (`m = 6`, `K_3 □ K_2`): ALL `α > 0`
    (∀ (α : ℝ), 0 < α → ∀ (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ],
      (α < 1 → twoThresholdMetricEnergy (1 / 6) (1 / 3) α μ ≤ (5 + 3 * α) / 6 ∧
        (twoThresholdMetricEnergy (1 / 6) (1 / 3) α μ = (5 + 3 * α) / 6 →
          ∃! u0 : ℝ, u0 ∈ Set.Ico (0 : ℝ) 1 ∧ μ = evenAtomicMeasure 3 u0 (fun _ => 1 / 6))) ∧
      (α = 1 → twoThresholdMetricEnergy (1 / 6) (1 / 3) 1 μ ≤ 4 / 3 ∧
        (twoThresholdMetricEnergy (1 / 6) (1 / 3) 1 μ = 4 / 3 →
          ∃! u0 : ℝ, u0 ∈ Set.Ico (0 : ℝ) 1 ∧ μ = evenAtomicMeasure 3 u0 (evenWeight 3 μ))) ∧
      (1 < α → twoThresholdMetricEnergy (1 / 6) (1 / 3) α μ ≤ 2 * (1 + α) / 3 ∧
        (twoThresholdMetricEnergy (1 / 6) (1 / 3) α μ = 2 * (1 + α) / 3 →
          ∃! u0 : ℝ, u0 ∈ Set.Ico (0 : ℝ) 1 ∧ μ = evenAtomicMeasure 3 u0 (evenWeight 3 μ)))) ∧
    -- (2) `k = 4` (`m = 8`, `M_8`): ALL `α > 0`
    (∀ (α : ℝ), 0 < α → ∀ (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ],
      (α < 1 → twoThresholdMetricEnergy (1 / 8) (3 / 8) α μ ≤ (7 + 3 * α) / 8 ∧
        (twoThresholdMetricEnergy (1 / 8) (3 / 8) α μ = (7 + 3 * α) / 8 →
          ∃! u0 : ℝ, u0 ∈ Set.Ico (0 : ℝ) 1 ∧ μ = evenAtomicMeasure 4 u0 (fun _ => 1 / 8))) ∧
      (α = 1 → twoThresholdMetricEnergy (1 / 8) (3 / 8) 1 μ ≤ 5 / 4 ∧
        (twoThresholdMetricEnergy (1 / 8) (3 / 8) 1 μ = 5 / 4 →
          ∃! u0 : ℝ, u0 ∈ Set.Ico (0 : ℝ) 1 ∧ μ = evenAtomicMeasure 4 u0 (evenWeight 4 μ))) ∧
      (1 < α → twoThresholdMetricEnergy (1 / 8) (3 / 8) α μ ≤ (3 + 2 * α) / 4 ∧
        (twoThresholdMetricEnergy (1 / 8) (3 / 8) α μ = (3 + 2 * α) / 4 →
          ∃! u0 : ℝ, u0 ∈ Set.Ico (0 : ℝ) 1 ∧ μ = evenAtomicMeasure 4 u0 (evenWeight 4 μ)))) ∧
    -- (3) ALL `k ≥ 5` (`m = 2k ≥ 10`, `C_k □ K_2` for odd `k`, `M_{2k}` for even `k`): `(φ_inv, 1)`, `{1}`, `(1, ∞)`
    (∀ (k : ℕ), 5 ≤ k → ∀ (α : ℝ), 0 < α →
      let m : ℝ := ((2 * k : ℕ) : ℝ)
      let s : ℝ := 1 / m
      let t : ℝ := ((k - 1 : ℕ) : ℝ) / m
      ∀ (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ],
        (φ_inv < α → α < 1 →
          twoThresholdMetricEnergy s t α μ ≤ (1 + α) / 2 + 1 / (3 + α) ∧
          (twoThresholdMetricEnergy s t α μ = (1 + α) / 2 + 1 / (3 + α) →
            ∃! u0 : ℝ, u0 ∈ Set.Ico (0 : ℝ) 1 ∧ μ = evenAtomicMeasure k u0 (evenWeight k μ))) ∧
        (α = 1 →
          twoThresholdMetricEnergy s t 1 μ ≤ 5 / 4 ∧
          (twoThresholdMetricEnergy s t 1 μ = 5 / 4 →
            (∃ (c : Fin k) (u : ℝ), 0 ≤ u ∧ u ≤ 1 / 2 ∧ evenWeight k μ = w_even_seg1 k c u) ∧
            ∃! u0 : ℝ, u0 ∈ Set.Ico (0 : ℝ) 1 ∧ μ = evenAtomicMeasure k u0 (evenWeight k μ))) ∧
        (1 < α →
          twoThresholdMetricEnergy s t α μ ≤ (3 + 2 * α) / 4 ∧
          (twoThresholdMetricEnergy s t α μ = (3 + 2 * α) / 4 →
            (∃ c : Fin k, evenWeight k μ = w_even_C4 k c) ∧
            ∃! u0 : ℝ, u0 ∈ Set.Ico (0 : ℝ) 1 ∧ μ = evenAtomicMeasure k u0 (evenWeight k μ)))) := by
  -- Helper: full-support positive vector on `Fin (2k)` satisfies `lock_of_antipodal_connected_arc`
  have hlock_full : ∀ (k : ℕ) (hk : 3 ≤ k) (w : Fin (2 * k) → ℝ), (∀ j, 0 < w j) →
      ∀ a b : Fin (2 * k), 0 < w a → 0 < w b →
        Relation.TransGen
          (fun x y : Fin (2 * k) =>
            0 < w x ∧ 0 < w y ∧ (y.val = (x.val + 1) % (2 * k) ∨ y.val = (x.val + k - 1) % (2 * k))) a b := by
    intro k hk w hpos a b _ _
    let step : Fin (2 * k) → Fin (2 * k) → Prop := fun x y =>
      0 < w x ∧ 0 < w y ∧ (y.val = (x.val + 1) % (2 * k) ∨ y.val = (x.val + k - 1) % (2 * k))
    have hstep1 : ∀ x : Fin (2 * k), step x ⟨(x.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ :=
      fun x => ⟨hpos _, hpos _, Or.inl rfl⟩
    have hwalk : ∀ d : ℕ, 1 ≤ d → ∀ x : Fin (2 * k),
        Relation.TransGen step x ⟨(x.val + d) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
      intro d hd
      induction d with
      | zero => omega
      | succ d ih =>
        intro x
        by_cases hd0 : d = 0
        · subst hd0; exact .single (hstep1 x)
        · let mid : Fin (2 * k) := ⟨(x.val + d) % (2 * k), Nat.mod_lt _ (by omega)⟩
          have hnxt : (⟨(mid.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
              ⟨(x.val + (d + 1)) % (2 * k), Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by dsimp [mid]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])
          exact (ih (by omega) x).trans (.single (by rw [← hnxt]; exact hstep1 mid))
    have hd_pos : 1 ≤ b.val + 2 * k - a.val := by have := a.isLt; omega
    have hres := hwalk (b.val + 2 * k - a.val) hd_pos a
    have heq : (⟨(a.val + (b.val + 2 * k - a.val)) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = b :=
      Fin.ext (by
        change (a.val + (b.val + 2 * k - a.val)) % (2 * k) = b.val
        have ha := a.isLt; have hb := b.isLt
        rw [show a.val + (b.val + 2 * k - a.val) = b.val + 2 * k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb])
    rwa [heq] at hres
  refine ⟨?_, ?_, ?_⟩
  · -- (1) `k = 3` (`m = 6`, `K_3 □ K_2`)
    intro α hα μ _
    have hF := (circle_even_borel_folding_and_attainment 3 (le_refl 3) α hα.le).1 μ
    have ⟨hw_nn, hw_sum, hfold, _⟩ := hF
    have hsum6 : evenWeight 3 μ 0 + evenWeight 3 μ 1 + evenWeight 3 μ 2 +
        evenWeight 3 μ 3 + evenWeight 3 μ 4 + evenWeight 3 μ 5 = 1 := by
      rw [← Fin.sum_univ_six]; exact hw_sum
    have hst_eq : (1 / ((2 * 3 : ℕ) : ℝ) = 1 / 6) ∧ (((3 - 1 : ℕ) : ℝ) / ((2 * 3 : ℕ) : ℝ) = 1 / 3) := by norm_num
    rw [hst_eq.1, hst_eq.2, F_even_three_eq_prism6] at hfold
    have hpr := prism_m6_exact_phase_diagram
    -- Helper: `k = 3` triangle lock on `{0, 2, 4}` or `{1, 3, 5}` (3-edge `t`-cycle `+2 mod 6`!)
    have htri_lock : ∀ (A : ℝ), 0 ≤ A → A ≤ 1 →
        evenWeight 3 μ = ![A / 3, (1 - A) / 3, A / 3, (1 - A) / 3, A / 3, (1 - A) / 3] →
        ∀ a b : Fin 6, 0 < evenWeight 3 μ a → 0 < evenWeight 3 μ b →
          Relation.TransGen
            (fun x y : Fin 6 =>
              0 < evenWeight 3 μ x ∧ 0 < evenWeight 3 μ y ∧
              (y.val = (x.val + 1) % 6 ∨ y.val = (x.val + 3 - 1) % 6)) a b := by
      intro A hA0 hA1 hw_eq
      rcases eq_or_lt_of_le hA0 with rfl | hA_pos
      · -- `A = 0`: active `{1, 3, 5}` locked by `1 → 3 → 5 → 1` (`+2 mod 6`)!
        intro a b ha hb
        let step : Fin 6 → Fin 6 → Prop := fun x y =>
          0 < evenWeight 3 μ x ∧ 0 < evenWeight 3 μ y ∧ (y.val = (x.val + 1) % 6 ∨ y.val = (x.val + 3 - 1) % 6)
        have h1 : 0 < evenWeight 3 μ 1 := by rw [hw_eq]; norm_num
        have h3 : 0 < evenWeight 3 μ 3 := by rw [hw_eq]; norm_num
        have h5 : 0 < evenWeight 3 μ 5 := by rw [hw_eq]; norm_num
        have s13 : Relation.TransGen step 1 3 := .single ⟨h1, h3, Or.inr (by decide)⟩
        have s35 : Relation.TransGen step 3 5 := .single ⟨h3, h5, Or.inr (by decide)⟩
        have s51 : Relation.TransGen step 5 1 := .single ⟨h5, h1, Or.inr (by decide)⟩
        change Relation.TransGen step a b
        fin_cases a <;> fin_cases b <;> dsimp only <;>
          first | (rw [hw_eq] at ha; simp at ha; done) | (rw [hw_eq] at hb; simp at hb; done) |
            exact s13 | exact s35 | exact s51 | exact s13.trans s35 | exact s35.trans s51 |
            exact s51.trans s13 | exact (s13.trans s35).trans s51 |
            exact (s35.trans s51).trans s13 | exact (s51.trans s13).trans s35
      · rcases eq_or_lt_of_le hA1 with rfl | hA_lt1
        · -- `A = 1`: active `{0, 2, 4}` locked by `0 → 2 → 4 → 0` (`+2 mod 6`)!
          intro a b ha hb
          let step : Fin 6 → Fin 6 → Prop := fun x y =>
            0 < evenWeight 3 μ x ∧ 0 < evenWeight 3 μ y ∧ (y.val = (x.val + 1) % 6 ∨ y.val = (x.val + 3 - 1) % 6)
          have h0 : 0 < evenWeight 3 μ 0 := by rw [hw_eq]; norm_num
          have h2 : 0 < evenWeight 3 μ 2 := by rw [hw_eq]; norm_num
          have h4 : 0 < evenWeight 3 μ 4 := by rw [hw_eq]; norm_num
          have s02 : Relation.TransGen step 0 2 := .single ⟨h0, h2, Or.inr (by decide)⟩
          have s24 : Relation.TransGen step 2 4 := .single ⟨h2, h4, Or.inr (by decide)⟩
          have s40 : Relation.TransGen step 4 0 := .single ⟨h4, h0, Or.inr (by decide)⟩
          change Relation.TransGen step a b
          fin_cases a <;> fin_cases b <;> dsimp only <;>
            first | (rw [hw_eq] at ha; simp at ha; done) | (rw [hw_eq] at hb; simp at hb; done) |
              exact s02 | exact s24 | exact s40 | exact s02.trans s24 | exact s24.trans s40 |
              exact s40.trans s02 | exact (s02.trans s24).trans s40 |
              exact (s24.trans s40).trans s02 | exact (s40.trans s02).trans s24
        · -- `0 < A < 1`: ALL 6 bins strictly positive!
          refine hlock_full 3 (le_refl 3) (evenWeight 3 μ) fun j => ?_
          rw [hw_eq]; fin_cases j <;> dsimp <;> linarith
    refine ⟨?_, ?_, ?_⟩
    · intro hα1
      have hbd := hpr.2.1 α hα hα1 (evenWeight 3 μ) hsum6
      refine ⟨le_trans hfold hbd.1, fun heq => ?_⟩
      have hpr_eq : F_prism6 α (evenWeight 3 μ) = (5 + 3 * α) / 6 := le_antisymm hbd.1 (by linarith)
      have hw_unif := hbd.2.mp hpr_eq
      have hfold_eq : twoThresholdMetricEnergy (1 / ((2 * 3 : ℕ) : ℝ)) (((3 - 1 : ℕ) : ℝ) / ((2 * 3 : ℕ) : ℝ)) α μ =
          F_even 3 α (evenWeight 3 μ) := by rw [hst_eq.1, hst_eq.2, F_even_three_eq_prism6]; linarith
      have hrig := circle_even_atomic_rigidity_unique 3 (le_refl 3) α hα μ hfold_eq
        (hlock_full 3 (le_refl 3) (evenWeight 3 μ) fun j => by rw [hw_unif]; norm_num)
      simpa [hw_unif] using hrig
    · intro hα1; subst hα1
      have hbd := hpr.2.2.1 (evenWeight 3 μ) hw_nn hsum6
      refine ⟨le_trans hfold hbd.1, fun heq => ?_⟩
      have hpr_eq : F_prism6 1 (evenWeight 3 μ) = 4 / 3 := le_antisymm hbd.1 (by linarith)
      obtain ⟨A, hA0, hA1, hw_seg⟩ := hbd.2.mp hpr_eq
      have hfold_eq : twoThresholdMetricEnergy (1 / ((2 * 3 : ℕ) : ℝ)) (((3 - 1 : ℕ) : ℝ) / ((2 * 3 : ℕ) : ℝ)) 1 μ =
          F_even 3 1 (evenWeight 3 μ) := by rw [hst_eq.1, hst_eq.2, F_even_three_eq_prism6]; linarith
      exact circle_even_atomic_rigidity_unique 3 (le_refl 3) 1 zero_lt_one μ hfold_eq (htri_lock A hA0 hA1 hw_seg)
    · intro hα1
      have hbd := hpr.2.2.2.1 α hα1 (evenWeight 3 μ) hw_nn hsum6
      refine ⟨le_trans hfold hbd.1, fun heq => ?_⟩
      have hpr_eq : F_prism6 α (evenWeight 3 μ) = 2 * (1 + α) / 3 := le_antisymm hbd.1 (by linarith)
      have htri := hbd.2.mp hpr_eq
      have hfold_eq : twoThresholdMetricEnergy (1 / ((2 * 3 : ℕ) : ℝ)) (((3 - 1 : ℕ) : ℝ) / ((2 * 3 : ℕ) : ℝ)) α μ =
          F_even 3 α (evenWeight 3 μ) := by rw [hst_eq.1, hst_eq.2, F_even_three_eq_prism6]; linarith
      rcases htri with hw1 | hw2
      · exact circle_even_atomic_rigidity_unique 3 (le_refl 3) α hα μ hfold_eq
          (htri_lock 1 (by norm_num) (le_refl 1) (by rw [hw1]; ext j; fin_cases j <;> norm_num))
      · exact circle_even_atomic_rigidity_unique 3 (le_refl 3) α hα μ hfold_eq
          (htri_lock 0 (le_refl 0) (by norm_num) (by rw [hw2]; ext j; fin_cases j <;> norm_num))
  · -- (2) `k = 4` (`m = 8`, `M_8`)
    intro α hα μ _
    have hF := (circle_even_borel_folding_and_attainment 4 (by omega) α hα.le).1 μ
    have ⟨hw_nn, hw_sum, hfold, _⟩ := hF
    have hst_eq : (1 / ((2 * 4 : ℕ) : ℝ) = 1 / 8) ∧ (((4 - 1 : ℕ) : ℝ) / ((2 * 4 : ℕ) : ℝ) = 3 / 8) := by norm_num
    rw [hst_eq.1, hst_eq.2, F_even_four_eq_mobius8] at hfold
    have hm8 := mobius_m8_exact_phase_diagram
    -- Helper: ANY point in the 2D `M_8` square `(a, b, 1/4-a, 1/4-b, a, b, 1/4-a, 1/4-b)` (`a,b ∈ [0, 1/4]`) is antipodal-connected!
    have hm8_sq_lock : ∀ (a b : ℝ), 0 ≤ a → a ≤ 1 / 4 → 0 ≤ b → b ≤ 1 / 4 →
        evenWeight 4 μ = ![a, b, 1 / 4 - a, 1 / 4 - b, a, b, 1 / 4 - a, 1 / 4 - b] →
        ∀ x y : Fin 8, 0 < evenWeight 4 μ x → 0 < evenWeight 4 μ y →
          Relation.TransGen
            (fun u v : Fin 8 =>
              0 < evenWeight 4 μ u ∧ 0 < evenWeight 4 μ v ∧
              (v.val = (u.val + 1) % 8 ∨ v.val = (u.val + 4 - 1) % 8)) x y := by
      intro a b ha0 ha4 hb0 hb4 hw_eq
      refine lock_of_antipodal_connected_arc 4 (by omega) (evenWeight 4 μ)
        (fun i => by rw [hw_eq]; fin_cases i <;> rfl) ?_
      intro x y hx hy
      let R : Fin 4 → Fin 4 → Prop := fun u v =>
        0 < evenWeight 4 μ ⟨u.val, by have := u.isLt; omega⟩ ∧
        0 < evenWeight 4 μ ⟨v.val, by have := v.isLt; omega⟩ ∧
        (v.val = (u.val + 1) % 4 ∨ u.val = (v.val + 1) % 4)
      -- At least one of `{0, 2}` is active (since `a + (1/4 - a) = 1/4 > 0`) AND at least one of `{1, 3}` is active,
      -- and EVERY element of `{0, 2}` is adjacent to EVERY element of `{1, 3}` on `C_4`!!
      have hadj_even_odd : ∀ u v : Fin 4,
          (u = 0 ∨ u = 2) → (v = 1 ∨ v = 3) →
          0 < evenWeight 4 μ ⟨u.val, by have := u.isLt; omega⟩ →
          0 < evenWeight 4 μ ⟨v.val, by have := v.isLt; omega⟩ →
          R u v ∧ R v u := by
        intro u v hu hv hwu hwv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          exact ⟨⟨hwu, hwv, by decide⟩, ⟨hwv, hwu, by decide⟩⟩
      have hex_odd : ∃ v : Fin 4, (v = 1 ∨ v = 3) ∧ 0 < evenWeight 4 μ ⟨v.val, by have := v.isLt; omega⟩ := by
        rcases eq_or_lt_of_le hb0 with rfl | hbp
        · exact ⟨3, Or.inr rfl, by rw [hw_eq]; norm_num⟩
        · exact ⟨1, Or.inl rfl, by rw [hw_eq]; simpa using hbp⟩
      have hex_even : ∃ u : Fin 4, (u = 0 ∨ u = 2) ∧ 0 < evenWeight 4 μ ⟨u.val, by have := u.isLt; omega⟩ := by
        rcases eq_or_lt_of_le ha0 with rfl | hap
        · exact ⟨2, Or.inr rfl, by rw [hw_eq]; norm_num⟩
        · exact ⟨0, Or.inl rfl, by rw [hw_eq]; simpa using hap⟩
      obtain ⟨v0, hv0, hwv0⟩ := hex_odd
      obtain ⟨u0, hu0, hwu0⟩ := hex_even
      have hx_par : (x = 0 ∨ x = 2) ∨ (x = 1 ∨ x = 3) := by fin_cases x <;> simp
      have hy_par : (y = 0 ∨ y = 2) ∨ (y = 1 ∨ y = 3) := by fin_cases y <;> simp
      rcases hx_par with hxe | hxo <;> rcases hy_par with hye | hyo
      · exact (Relation.TransGen.single (hadj_even_odd x v0 hxe hv0 hx hwv0).1).trans
          (Relation.TransGen.single (hadj_even_odd y v0 hye hv0 hy hwv0).2)
      · exact Relation.TransGen.single (hadj_even_odd x y hxe hyo hx hy).1
      · exact Relation.TransGen.single (hadj_even_odd y x hye hxo hy hx).2
      · exact (Relation.TransGen.single (hadj_even_odd u0 x hu0 hxo hwu0 hx).2).trans
          (Relation.TransGen.single (hadj_even_odd u0 y hu0 hyo hwu0 hy).1)
    refine ⟨?_, ?_, ?_⟩
    · intro hα1
      have hbd := hm8.2.2.1 α hα hα1 (evenWeight 4 μ) hw_sum
      refine ⟨le_trans hfold hbd.1, fun heq => ?_⟩
      have hm_eq : F_mobius8 α (evenWeight 4 μ) = (7 + 3 * α) / 8 := le_antisymm hbd.1 (by linarith)
      have hw_unif := hbd.2.mp hm_eq
      have hfold_eq : twoThresholdMetricEnergy (1 / ((2 * 4 : ℕ) : ℝ)) (((4 - 1 : ℕ) : ℝ) / ((2 * 4 : ℕ) : ℝ)) α μ =
          F_even 4 α (evenWeight 4 μ) := by rw [hst_eq.1, hst_eq.2, F_even_four_eq_mobius8]; linarith
      have hrig := circle_even_atomic_rigidity_unique 4 (by omega) α hα μ hfold_eq
        (hlock_full 4 (by omega) (evenWeight 4 μ) fun j => by rw [hw_unif]; norm_num)
      simpa [hw_unif] using hrig
    · intro hα1; subst hα1
      have hbd := hm8.2.2.2.1 (evenWeight 4 μ) hw_nn hw_sum
      refine ⟨le_trans hfold hbd.1, fun heq => ?_⟩
      have hm_eq : F_mobius8 1 (evenWeight 4 μ) = 5 / 4 := le_antisymm hbd.1 (by linarith)
      obtain ⟨a, b, ha0, ha4, hb0, hb4, hw_sq⟩ := hbd.2.mp hm_eq
      have hfold_eq : twoThresholdMetricEnergy (1 / ((2 * 4 : ℕ) : ℝ)) (((4 - 1 : ℕ) : ℝ) / ((2 * 4 : ℕ) : ℝ)) 1 μ =
          F_even 4 1 (evenWeight 4 μ) := by rw [hst_eq.1, hst_eq.2, F_even_four_eq_mobius8]; linarith
      exact circle_even_atomic_rigidity_unique 4 (by omega) 1 zero_lt_one μ hfold_eq
        (hm8_sq_lock a b ha0 ha4 hb0 hb4 hw_sq)
    · intro hα1
      have hbd := hm8.2.2.2.2.1 α hα1 (evenWeight 4 μ) hw_nn hw_sum
      refine ⟨le_trans hfold hbd.1, fun heq => ?_⟩
      have hm_eq : F_mobius8 α (evenWeight 4 μ) = (3 + 2 * α) / 4 := le_antisymm hbd.1 (by linarith)
      have hc4 := hbd.2.mp hm_eq
      have hfold_eq : twoThresholdMetricEnergy (1 / ((2 * 4 : ℕ) : ℝ)) (((4 - 1 : ℕ) : ℝ) / ((2 * 4 : ℕ) : ℝ)) α μ =
          F_even 4 α (evenWeight 4 μ) := by rw [hst_eq.1, hst_eq.2, F_even_four_eq_mobius8]; linarith
      rcases hc4 with hw1 | hw2 | hw3 | hw4
      · exact circle_even_atomic_rigidity_unique 4 (by omega) α hα μ hfold_eq
          (hm8_sq_lock (1 / 4) (1 / 4) (by norm_num) (le_refl _) (by norm_num) (le_refl _) (by rw [hw1]; ext j; fin_cases j <;> norm_num))
      · exact circle_even_atomic_rigidity_unique 4 (by omega) α hα μ hfold_eq
          (hm8_sq_lock (1 / 4) 0 (by norm_num) (le_refl _) (le_refl _) (by norm_num) (by rw [hw2]; ext j; fin_cases j <;> norm_num))
      · exact circle_even_atomic_rigidity_unique 4 (by omega) α hα μ hfold_eq
          (hm8_sq_lock 0 (1 / 4) (le_refl _) (by norm_num) (by norm_num) (le_refl _) (by rw [hw3]; ext j; fin_cases j <;> norm_num))
      · exact circle_even_atomic_rigidity_unique 4 (by omega) α hα μ hfold_eq
          (hm8_sq_lock 0 0 (le_refl _) (by norm_num) (le_refl _) (by norm_num) (by rw [hw4]; ext j; fin_cases j <;> norm_num))
  · -- (3) ALL `k ≥ 5` (`m = 2k ≥ 10`, `C_k □ K_2` / `M_{2k}`)
    intro k hk α hα m s t μ _
    have hF := (circle_even_borel_folding_and_attainment k (by omega) α hα.le).1 μ
    have ⟨hw_nn, hw_sum, hfold, _⟩ := hF
    -- Helper: any 3-path `(u, 1/2, 1/2 - u)` (`0 ≤ u ≤ 1/2`) or uniform edge (`u = 0`) centered at `c` on `C_k` is connected!
    have hseg_lock : ∀ (c : Fin k) (u : ℝ), 0 ≤ u → u ≤ 1 / 2 →
        evenWeight k μ = w_even_seg1 k c u →
        ∀ a b : Fin (2 * k), 0 < evenWeight k μ a → 0 < evenWeight k μ b →
          Relation.TransGen
            (fun x y : Fin (2 * k) =>
              0 < evenWeight k μ x ∧ 0 < evenWeight k μ y ∧
              (y.val = (x.val + 1) % (2 * k) ∨ y.val = (x.val + k - 1) % (2 * k))) a b := by
      intro c u hu0 hu2 hw_eq
      refine lock_of_antipodal_connected_arc k (by omega) (evenWeight k μ)
        (fun i => by rw [hw_eq]; unfold w_even_seg1; dsimp only; rw [Nat.mod_eq_of_lt i.isLt, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]) ?_
      let cP : Fin k := ⟨(c.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
      let cN : Fin k := ⟨(c.val + 1) % k, Nat.mod_lt _ (by omega)⟩
      let R : Fin k → Fin k → Prop := fun x y =>
        0 < evenWeight k μ ⟨x.val, by have := x.isLt; omega⟩ ∧
        0 < evenWeight k μ ⟨y.val, by have := y.isLt; omega⟩ ∧
        (y.val = (x.val + 1) % k ∨ x.val = (y.val + 1) % k)
      have hwc : 0 < evenWeight k μ ⟨c.val, by have := c.isLt; omega⟩ := by
        rw [hw_eq]; unfold w_even_seg1; dsimp only; rw [Nat.mod_eq_of_lt c.isLt]; norm_num
      have hsub3 : ∀ x : Fin k, 0 < evenWeight k μ ⟨x.val, by have := x.isLt; omega⟩ → x = c ∨ x = cP ∨ x = cN := by
        intro x hx; rw [hw_eq] at hx; unfold w_even_seg1 at hx; dsimp only at hx; rw [Nat.mod_eq_of_lt x.isLt] at hx
        by_cases h1 : x.val = c.val
        · exact Or.inl (Fin.ext h1)
        · by_cases h2 : x.val = (c.val + k - 1) % k
          · exact Or.inr (Or.inl (Fin.ext h2))
          · by_cases h3 : x.val = (c.val + 1) % k
            · exact Or.inr (Or.inr (Fin.ext h3))
            · simp only [h1, h2, h3, ↓reduceIte] at hx; linarith
      have hc_self : Relation.TransGen R c c := by
        have hc_mod : c.val = (c.val + 0) % k := by rw [Nat.add_zero, Nat.mod_eq_of_lt c.isLt]
        have hcP_val : cP.val = (c.val + (k - 1)) % k := by dsimp [cP]; rw [show c.val + k - 1 = c.val + (k - 1) by omega]
        rcases eq_or_lt_of_le hu0 with rfl | hup
        · have hwN : 0 < evenWeight k μ ⟨cN.val, by have := cN.isLt; omega⟩ := by
            rw [hw_eq]; unfold w_even_seg1; dsimp only; rw [Nat.mod_eq_of_lt cN.isLt]
            have h1 : (c.val + 1) % k ≠ c.val := fun h =>
              mod_add_ne_of_lt (a := c.val) (n := k) (by omega : 1 < k) (by omega : 0 < k) (by omega) (by rw [← hc_mod]; exact h)
            have h2 : (c.val + 1) % k ≠ (c.val + k - 1) % k := fun h =>
              mod_add_ne_of_lt (a := c.val) (n := k) (by omega : 1 < k) (by omega : k - 1 < k) (by omega) (by rw [← hcP_val]; exact h)
            change 0 < if (c.val + 1) % k = c.val then 1 / 4
              else if (c.val + 1) % k = (c.val + k - 1) % k then (0 : ℝ) / 2
              else if (c.val + 1) % k = (c.val + 1) % k then (1 / 2 - 0) / 2 else 0
            simp only [h1, h2, ↓reduceIte]; norm_num
          exact (Relation.TransGen.single ⟨hwc, hwN, Or.inl rfl⟩).trans (Relation.TransGen.single ⟨hwN, hwc, Or.inr rfl⟩)
        · have hwP : 0 < evenWeight k μ ⟨cP.val, by have := cP.isLt; omega⟩ := by
            rw [hw_eq]; unfold w_even_seg1; dsimp only; rw [Nat.mod_eq_of_lt cP.isLt]
            have h1 : (c.val + k - 1) % k ≠ c.val := fun h =>
              mod_add_ne_of_lt (a := c.val) (n := k) (by omega : k - 1 < k) (by omega : 0 < k) (by omega) (by rw [← hcP_val, ← hc_mod]; exact h)
            change 0 < if (c.val + k - 1) % k = c.val then 1 / 4
              else if (c.val + k - 1) % k = (c.val + k - 1) % k then u / 2
              else if (c.val + k - 1) % k = (c.val + 1) % k then (1 / 2 - u) / 2 else 0
            simp only [h1, ↓reduceIte]; linarith
          have he : c.val = (cP.val + 1) % k := by
            rw [hcP_val, show (c.val + (k - 1)) % k + 1 = (c.val + (k - 1)) % k + (k - (k - 1)) by omega]
            exact (mod_add_sub_cancel c.isLt (by omega)).symm
          exact (Relation.TransGen.single ⟨hwc, hwP, Or.inr he⟩).trans (Relation.TransGen.single ⟨hwP, hwc, Or.inl he⟩)
      have hc_from_cP : c.val = (cP.val + 1) % k := by
        have hcP_val : cP.val = (c.val + (k - 1)) % k := by dsimp [cP]; rw [show c.val + k - 1 = c.val + (k - 1) by omega]
        rw [hcP_val, show (c.val + (k - 1)) % k + 1 = (c.val + (k - 1)) % k + (k - (k - 1)) by omega]
        exact (mod_add_sub_cancel c.isLt (by omega)).symm
      have hto_c : ∀ x : Fin k, 0 < evenWeight k μ ⟨x.val, by have := x.isLt; omega⟩ → Relation.TransGen R x c := by
        intro x hx
        rcases hsub3 x hx with rfl | rfl | rfl
        · exact hc_self
        · exact .single ⟨hx, hwc, Or.inl hc_from_cP⟩
        · exact .single ⟨hx, hwc, Or.inr rfl⟩
      have hfrom_c : ∀ y : Fin k, 0 < evenWeight k μ ⟨y.val, by have := y.isLt; omega⟩ → Relation.TransGen R c y := by
        intro y hy
        rcases hsub3 y hy with rfl | rfl | rfl
        · exact hc_self
        · exact .single ⟨hwc, hy, Or.inr hc_from_cP⟩
        · exact .single ⟨hwc, hy, Or.inl rfl⟩
      intro x y hx hy
      exact (hto_c x hx).trans (hfrom_c y hy)
    refine ⟨?_, ?_, ?_⟩
    · -- `φ_inv < α < 1`: terminal doubled `P_3` phase!
      intro hphi hα1
      have hred := (even_graph_below_one_reduction k hk α hα hα1).2 hphi (evenWeight k μ) hw_nn hw_sum
      refine ⟨le_trans hfold hred.1, fun heq => ?_⟩
      have hfeq : F_even k α (evenWeight k μ) = (1 + α) / 2 + 1 / (3 + α) := le_antisymm hred.1 (by linarith)
      obtain ⟨hsym, sh, hsh⟩ := hred.2.mp hfeq
      have hfold_eq : twoThresholdMetricEnergy s t α μ = F_even k α (evenWeight k μ) := by linarith
      refine circle_even_atomic_rigidity_unique k (by omega) α hα μ hfold_eq
        (lock_of_antipodal_connected_arc k (by omega) (evenWeight k μ) hsym ?_)
      -- Active `C_k`-support is a contiguous 3-vertex path `{p0, p1, p2}` (`w_path3_rat β` is strictly positive on `{0, 1, 2}`)!
      have hβ_pos : 0 < α / (1 - α) := div_pos hα (sub_pos.mpr hα1)
      have hp_eq : ∀ i : Fin k, antiSum k (evenWeight k μ) i = 2 * evenWeight k μ ⟨i.val, by have := i.isLt; omega⟩ := fun i => by
        unfold antiSum; rw [← hsym i]; ring
      let p0 : Fin k := ⟨sh % k, Nat.mod_lt _ (by omega)⟩
      let p1 : Fin k := ⟨(p0.val + 1) % k, Nat.mod_lt _ (by omega)⟩
      let p2 : Fin k := ⟨(p0.val + 2) % k, Nat.mod_lt _ (by omega)⟩
      have hval_at : ∀ i : Fin k, evenWeight k μ ⟨i.val, by have := i.isLt; omega⟩ =
          embedPath (r := 3) (s := k) 0 (by omega) (w_path3_rat (α / (1 - α)))
            ⟨(i.val + k - sh % k) % k, Nat.mod_lt _ (by omega)⟩ / 2 := fun i => by
        let idx : Fin k := ⟨(i.val + k - sh % k) % k, Nat.mod_lt _ (by omega)⟩
        have h1 := congrFun hsh idx
        unfold cycleShift at h1
        have hback : (⟨(idx.val + sh) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i := Fin.ext (by
          change ((i.val + k - sh % k) % k + sh) % k = i.val
          have hi := i.isLt; have hs := Nat.mod_lt sh (by omega : 0 < k)
          rw [mod_add_shift, Nat.add_mod, mod_add_shift,
              show i.val + k - sh % k + sh % k = i.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi])
        rw [hback, hp_eq i] at h1; linarith
      have hw_p0 : 0 < evenWeight k μ ⟨p0.val, by have := p0.isLt; omega⟩ := by
        rw [hval_at p0]
        have h0 : (⟨(p0.val + k - sh % k) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ :=
          Fin.ext (by change (sh % k + k - sh % k) % k = 0; rw [show sh % k + k - sh % k = k by omega, Nat.mod_self])
        rw [h0]
        change 0 < ((α / (1 - α) + 1) / (4 * (α / (1 - α)) + 3)) / 2
        positivity
      have hw_p1 : 0 < evenWeight k μ ⟨p1.val, by have := p1.isLt; omega⟩ := by
        rw [hval_at p1]
        have h1 : (⟨(p1.val + k - sh % k) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨1, by omega⟩ :=
          Fin.ext (by
            change ((sh % k + 1) % k + k - sh % k) % k = 1
            have hs := Nat.mod_lt sh (by omega : 0 < k)
            rw [show (sh % k + 1) % k + k - sh % k = (sh % k + 1) % k + (k - sh % k) by omega,
                mod_add_shift, show sh % k + 1 + (k - sh % k) = 1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        rw [h1]
        change 0 < ((2 * (α / (1 - α)) + 1) / (4 * (α / (1 - α)) + 3)) / 2
        positivity
      have hw_p2 : 0 < evenWeight k μ ⟨p2.val, by have := p2.isLt; omega⟩ := by
        rw [hval_at p2]
        have h2 : (⟨(p2.val + k - sh % k) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨2, by omega⟩ :=
          Fin.ext (by
            change ((sh % k + 2) % k + k - sh % k) % k = 2
            have hs := Nat.mod_lt sh (by omega : 0 < k)
            rw [show (sh % k + 2) % k + k - sh % k = (sh % k + 2) % k + (k - sh % k) by omega,
                mod_add_shift, show sh % k + 2 + (k - sh % k) = 2 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
        rw [h2]
        change 0 < ((α / (1 - α) + 1) / (4 * (α / (1 - α)) + 3)) / 2
        positivity
      have hsub3 : ∀ x : Fin k, 0 < evenWeight k μ ⟨x.val, by have := x.isLt; omega⟩ → x = p0 ∨ x = p1 ∨ x = p2 := by
        intro x hx; rw [hval_at x] at hx; unfold embedPath at hx
        by_cases hlt : (x.val + k - sh % k) % k < 3
        · have hx' := x.isLt; have hs := Nat.mod_lt sh (by omega : 0 < k)
          have hback_x : ∀ d : ℕ, (x.val + k - sh % k) % k = d → x.val = (sh % k + d) % k := fun d hd => by
            rw [← hd, show sh % k + (x.val + k - sh % k) % k = (x.val + k - sh % k) % k + sh % k by omega,
                mod_add_shift, show x.val + k - sh % k + sh % k = x.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx']
          have hcases : (x.val + k - sh % k) % k = 0 ∨ (x.val + k - sh % k) % k = 1 ∨ (x.val + k - sh % k) % k = 2 := by omega
          rcases hcases with h0 | h1 | h2
          · left; exact Fin.ext (by change x.val = sh % k; rw [hback_x 0 h0, Nat.add_zero, Nat.mod_eq_of_lt hs])
          · right; left; exact Fin.ext (by change x.val = (sh % k + 1) % k; exact hback_x 1 h1)
          · right; right; exact Fin.ext (by change x.val = (sh % k + 2) % k; exact hback_x 2 h2)
        · have hnot : ¬ (0 ≤ (x.val + k - sh % k) % k ∧ (x.val + k - sh % k) % k < 0 + 3) := by omega
          simp only [hnot, ↓reduceDIte, zero_div] at hx; linarith
      let R : Fin k → Fin k → Prop := fun x y =>
        0 < evenWeight k μ ⟨x.val, by have := x.isLt; omega⟩ ∧
        0 < evenWeight k μ ⟨y.val, by have := y.isLt; omega⟩ ∧
        (y.val = (x.val + 1) % k ∨ x.val = (y.val + 1) % k)
      have hp12 : p2.val = (p1.val + 1) % k := by
        change (sh % k + 2) % k = ((sh % k + 1) % k + 1) % k
        have h : ((sh % k + 1) % k + 1) % k = (sh % k + 1 + 1) % k := mod_add_shift
        rw [h]
      have r01 : Relation.TransGen R p0 p1 := .single ⟨hw_p0, hw_p1, Or.inl rfl⟩
      have r10 : Relation.TransGen R p1 p0 := .single ⟨hw_p1, hw_p0, Or.inr rfl⟩
      have r12 : Relation.TransGen R p1 p2 := .single ⟨hw_p1, hw_p2, Or.inl hp12⟩
      have r21 : Relation.TransGen R p2 p1 := .single ⟨hw_p2, hw_p1, Or.inr hp12⟩
      intro x y hx hy
      rcases hsub3 x hx with rfl | rfl | rfl <;> rcases hsub3 y hy with rfl | rfl | rfl
      · exact r01.trans r10
      · exact r01
      · exact r01.trans r12
      · exact r10
      · exact r10.trans r01
      · exact r12
      · exact r21.trans r10
      · exact r21
      · exact r21.trans r12
    · -- `α = 1`: 1D necklace of `k` segments `w_even_seg1 k c u`
      intro hα1; subst hα1
      have h1 := (even_graph_at_one_and_above k hk).1 (evenWeight k μ) hw_nn hw_sum
      refine ⟨le_trans hfold h1.1, fun heq => ?_⟩
      have hfeq : F_even k 1 (evenWeight k μ) = 5 / 4 := le_antisymm h1.1 (by linarith)
      obtain ⟨c, u, hu0, hu2, hw_seg⟩ := h1.2.mp hfeq
      have hfold_eq : twoThresholdMetricEnergy s t 1 μ = F_even k 1 (evenWeight k μ) := by linarith
      exact ⟨⟨c, u, hu0, hu2, hw_seg⟩,
        circle_even_atomic_rigidity_unique k (by omega) 1 zero_lt_one μ hfold_eq (hseg_lock c u hu0 hu2 hw_seg)⟩
    · -- `α > 1`: the `k` uniform `C_4` cycles `w_even_C4 k c`
      intro hα1
      have h2 := (even_graph_at_one_and_above k hk).2.1 α hα1 (evenWeight k μ) hw_nn hw_sum
      refine ⟨le_trans hfold h2.1, fun heq => ?_⟩
      have hfeq : F_even k α (evenWeight k μ) = (3 + 2 * α) / 4 := le_antisymm h2.1 (by linarith)
      obtain ⟨c, hw_c4⟩ := h2.2.mp hfeq
      have hfold_eq : twoThresholdMetricEnergy s t α μ = F_even k α (evenWeight k μ) := by linarith
      have hw_seg0 : evenWeight k μ = w_even_seg1 k c 0 := hw_c4.trans (w_even_C4_eq_seg0 k hk c)
      exact ⟨⟨c, hw_c4⟩,
        circle_even_atomic_rigidity_unique k (by omega) α hα μ hfold_eq (hseg_lock c 0 (le_refl 0) (by norm_num) hw_seg0)⟩

/-- **Theorem T02-F8 (Universal Below-One Atomic Rigidity & `C_k` Reduction for ALL `k ≥ 5`, ALL `0 < α < 1`)**:
    Closes the entire interval `0 < α < 1` (including `0 < α ≤ φ_inv`!) for EVERY `k ≥ 5` (`m = 2k ≥ 10`,
    `G_{2k} = Cay(ℤ/(2k)ℤ, {k - 1, k, k + 1})`, i.e., `C_k □ K_2` for odd `k` and `M_{2k}` for even `k`):
    every global Borel maximizer `μ ∈ P(UnitAddCircle)` of `I_{1/(2k), (k-1)/(2k), α}` is purely atomic on a
    **unique** rotated regular `2k`-gon lattice (`∃! u0 ∈ [0, 1)`), has antipodal-symmetric bin weights
    `w_i = w_{i+k}`, and its antipodal sum `p = antiSum k w` globally maximizes `F_cycle k (α / (1 - α))` on `Δ_k`
    (transporting all five regimes of `cycle_complete_chebyshev_cascade` onto `UnitAddCircle`). -/
theorem circle_even_below_one_atomic_rigidity_unique (k : ℕ) (hk : 5 ≤ k) (α : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1)
    (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    (hopt : ∀ ν : Measure UnitAddCircle, IsProbabilityMeasure ν →
      twoThresholdMetricEnergy (1 / ((2 * k : ℕ) : ℝ)) (((k - 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) α ν ≤
      twoThresholdMetricEnergy (1 / ((2 * k : ℕ) : ℝ)) (((k - 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) α μ) :
    (∃! u0 : ℝ, u0 ∈ Set.Ico (0 : ℝ) 1 ∧ μ = evenAtomicMeasure k u0 (evenWeight k μ)) ∧
    (∀ i : Fin k, evenWeight k μ ⟨i.val, by have := i.isLt; omega⟩ =
      evenWeight k μ ⟨i.val + k, by have := i.isLt; omega⟩) ∧
    (∀ p' : Fin k → ℝ, (∀ i, 0 ≤ p' i) → ∑ i, p' i = 1 →
      F_cycle k (α / (1 - α)) p' ≤ F_cycle k (α / (1 - α)) (antiSum k (evenWeight k μ))) := by
  let s : ℝ := 1 / ((2 * k : ℕ) : ℝ)
  let t : ℝ := ((k - 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)
  let β : ℝ := α / (1 - α)
  have hβ : 0 < β := div_pos hα0 (by linarith)
  have hF := (circle_even_borel_folding_and_attainment k (by omega) α hα0.le).1 μ
  obtain ⟨hw_nn, hw_sum, hfold, _⟩ := hF
  have hatt := (circle_even_borel_folding_and_attainment k (by omega) α hα0.le).2 0 ⟨le_refl 0, zero_lt_one⟩
  have hfold_eq : twoThresholdMetricEnergy s t α μ = F_even k α (evenWeight k μ) := by
    refine le_antisymm hfold ?_
    obtain ⟨hprob, _, heq⟩ := hatt (evenWeight k μ) hw_nn hw_sum
    have hle := hopt (evenAtomicMeasure k 0 (evenWeight k μ)) hprob
    exact heq ▸ hle
  have hw_max : ∀ w' : Fin (2 * k) → ℝ, (∀ j, 0 ≤ w' j) → ∑ j, w' j = 1 →
      F_even k α w' ≤ F_even k α (evenWeight k μ) := by
    intro w' hw'n hw's
    obtain ⟨hprob, _, heq⟩ := hatt w' hw'n hw's
    have hle := hopt (evenAtomicMeasure k 0 w') hprob
    linarith
  have hred := (even_graph_below_one_reduction k hk α hα0 hα1).1
  -- Lift any `p' ∈ Δ_k` to an antipodal-symmetric `w' ∈ Δ_{2k}` with `antiSum k w' = p'`
  have hlift : ∀ p' : Fin k → ℝ, (∀ i, 0 ≤ p' i) → ∑ i, p' i = 1 →
      ∃ w' : Fin (2 * k) → ℝ, (∀ j, 0 ≤ w' j) ∧ ∑ j, w' j = 1 ∧
        F_even k α w' = 1 + (1 - α) / 2 * (F_cycle k β p' - 1) := by
    intro p' hp'n hp's
    let w' : Fin (2 * k) → ℝ := fun j => p' ⟨j.val % k, Nat.mod_lt _ (by omega)⟩ / 2
    have hw'n : ∀ j, 0 ≤ w' j := fun j => div_nonneg (hp'n _) (by norm_num)
    have hw'sym : ∀ i : Fin k, w' ⟨i.val, by have := i.isLt; omega⟩ =
        w' ⟨i.val + k, by have := i.isLt; omega⟩ := by
      intro i; dsimp only [w']
      congr 2; apply Fin.ext; change i.val % k = (i.val + k) % k
      rw [Nat.add_mod_right]
    have hanti_eq : antiSum k w' = p' := by
      funext i; unfold antiSum; dsimp only [w']
      have h1 : (⟨i.val % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      have h2 : (⟨(i.val + k) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i :=
        Fin.ext (by change (i.val + k) % k = i.val; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
      rw [h1, h2]; ring
    have hw's : ∑ j, w' j = 1 := by
      have hsum := (F_even_antipodal_decomp k (by omega) α w').1
      rw [hanti_eq, hp's] at hsum; exact hsum.symm
    have hfeq : F_even k α w' = 1 + (1 - α) / 2 * (F_cycle k β p' - 1) := by
      rw [← hanti_eq]; exact (hred w').2.mpr hw'sym
    exact ⟨w', hw'n, hw's, hfeq⟩
  let p : Fin k → ℝ := antiSum k (evenWeight k μ)
  have hp_nn : ∀ i, 0 ≤ p i := fun i => add_nonneg (hw_nn _) (hw_nn _)
  have hp_sum : ∑ i, p i = 1 := by
    rw [(F_even_antipodal_decomp k (by omega) α (evenWeight k μ)).1, hw_sum]
  have hsym : ∀ i : Fin k, evenWeight k μ ⟨i.val, by have := i.isLt; omega⟩ =
      evenWeight k μ ⟨i.val + k, by have := i.isLt; omega⟩ := by
    obtain ⟨w', hw'n, hw's, hw'eq⟩ := hlift p hp_nn hp_sum
    have h1 := (hred (evenWeight k μ)).1
    have h2 := hw_max w' hw'n hw's
    exact (hred (evenWeight k μ)).2.mp (le_antisymm h1 (by linarith))
  have hp_max : ∀ p' : Fin k → ℝ, (∀ i, 0 ≤ p' i) → ∑ i, p' i = 1 →
      F_cycle k β p' ≤ F_cycle k β p := by
    intro p' hp'n hp's
    obtain ⟨w', hw'n, hw's, hw'eq⟩ := hlift p' hp'n hp's
    have h1 := hw_max w' hw'n hw's
    have h2 := (hred (evenWeight k μ)).2.mpr hsym
    have hpos : (0 : ℝ) < (1 - α) / 2 := by linarith
    nlinarith
  have hp_twice : ∀ i : Fin k, p i = 2 * evenWeight k μ ⟨i.val, by have := i.isLt; omega⟩ := by
    intro i; dsimp only [p]; unfold antiSum; rw [← hsym i]; ring
  -- Apply `cycle_maximizer_connected_support_ge3` to `p` on `C_k` (`k ≥ 5`, `β > 0`)!
  let R : Fin k → Fin k → Prop := fun x y =>
    0 < evenWeight k μ ⟨x.val, by have := x.isLt; omega⟩ ∧
    0 < evenWeight k μ ⟨y.val, by have := y.isLt; omega⟩ ∧
    (y.val = (x.val + 1) % k ∨ x.val = (y.val + 1) % k)
  have harc : ∀ a b : Fin k,
      0 < evenWeight k μ ⟨a.val, by have := a.isLt; omega⟩ →
      0 < evenWeight k μ ⟨b.val, by have := b.isLt; omega⟩ →
      Relation.TransGen R a b := by
    have hconn := cycle_maximizer_connected_support_ge3 k hk β hβ p hp_nn hp_sum hp_max
    rcases hconn with hall | ⟨sh, a0, b0, hlen, hb_lt, hsupp_iff⟩
    · have hw_pos : ∀ i : Fin k, 0 < evenWeight k μ ⟨i.val, by have := i.isLt; omega⟩ := fun i => by
        have := hall i; linarith [hp_twice i]
      have hstep : ∀ x : Fin k, R x ⟨(x.val + 1) % k, Nat.mod_lt _ (by omega)⟩ :=
        fun x => ⟨hw_pos x, hw_pos _, Or.inl rfl⟩
      have hwalk : ∀ d : ℕ, 1 ≤ d → ∀ x : Fin k,
          Relation.TransGen R x ⟨(x.val + d) % k, Nat.mod_lt _ (by omega)⟩ := by
        intro d hd
        induction d with
        | zero => omega
        | succ d ih =>
          intro x
          by_cases hd0 : d = 0
          · subst hd0; exact .single (hstep x)
          · let mid : Fin k := ⟨(x.val + d) % k, Nat.mod_lt _ (by omega)⟩
            have hnxt : (⟨(mid.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                ⟨(x.val + (d + 1)) % k, Nat.mod_lt _ (by omega)⟩ :=
              Fin.ext (by dsimp [mid]; rw [mod_add_shift, Nat.add_assoc])
            exact (ih (by omega) x).trans (.single (by rw [← hnxt]; exact hstep mid))
      intro a b _ _
      have hd_pos : 1 ≤ b.val + k - a.val := by have := a.isLt; omega
      have hres := hwalk (b.val + k - a.val) hd_pos a
      have heq : (⟨(a.val + (b.val + k - a.val)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = b :=
        Fin.ext (by
          change (a.val + (b.val + k - a.val)) % k = b.val
          rw [show a.val + (b.val + k - a.val) = b.val + k by have := a.isLt; omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt])
      rwa [heq] at hres
    · let idxOf : ℕ → Fin k := fun n => ⟨(n + sh) % k, Nat.mod_lt _ (by omega)⟩
      have hidx_pos : ∀ n : ℕ, a0 ≤ n → n ≤ b0 →
          0 < evenWeight k μ ⟨(idxOf n).val, by have := (idxOf n).isLt; omega⟩ := by
        intro n hna hnb
        have hlt : n < k := by omega
        have hp_pos : 0 < p (idxOf n) := (hsupp_iff ⟨n, hlt⟩).mpr ⟨hna, hnb⟩
        linarith [hp_twice (idxOf n)]
      have hstep_fwd : ∀ n : ℕ, a0 ≤ n → n + 1 ≤ b0 → R (idxOf n) (idxOf (n + 1)) := by
        intro n hna hnb
        refine ⟨hidx_pos n hna (by omega), hidx_pos (n + 1) (by omega) hnb, Or.inl ?_⟩
        change (n + 1 + sh) % k = ((n + sh) % k + 1) % k
        rw [mod_add_shift]; congr 1; omega
      have hstep_bwd : ∀ n : ℕ, a0 ≤ n → n + 1 ≤ b0 → R (idxOf (n + 1)) (idxOf n) := by
        intro n hna hnb
        refine ⟨hidx_pos (n + 1) (by omega) hnb, hidx_pos n hna (by omega), Or.inr ?_⟩
        change (n + 1 + sh) % k = ((n + sh) % k + 1) % k
        rw [mod_add_shift]; congr 1; omega
      have hwalk_up : ∀ d : ℕ, 1 ≤ d → ∀ u : ℕ, a0 ≤ u → u + d ≤ b0 →
          Relation.TransGen R (idxOf u) (idxOf (u + d)) := by
        intro d hd
        induction d with
        | zero => omega
        | succ d ih =>
          intro u hu hud
          by_cases hd0 : d = 0
          · subst hd0; exact .single (hstep_fwd u hu hud)
          · exact (ih (by omega) u hu (by omega)).trans (.single (by
              have := hstep_fwd (u + d) (by omega) (by omega)
              rwa [Nat.add_assoc] at this))
      have hwalk_dn : ∀ d : ℕ, 1 ≤ d → ∀ u : ℕ, a0 ≤ u → u + d ≤ b0 →
          Relation.TransGen R (idxOf (u + d)) (idxOf u) := by
        intro d hd
        induction d with
        | zero => omega
        | succ d ih =>
          intro u hu hud
          by_cases hd0 : d = 0
          · subst hd0; exact .single (hstep_bwd u hu hud)
          · exact (Relation.TransGen.single (by
              have := hstep_bwd (u + d) (by omega) (by omega)
              rwa [Nat.add_assoc] at this)).trans (ih (by omega) u hu (by omega))
      intro a b hwa hwb
      let na : ℕ := (a.val + k - sh % k) % k
      let nb : ℕ := (b.val + k - sh % k) % k
      have hna_lt : na < k := Nat.mod_lt _ (by omega)
      have hnb_lt : nb < k := Nat.mod_lt _ (by omega)
      have hback_a : idxOf na = a := Fin.ext (by
        change ((a.val + k - sh % k) % k + sh) % k = a.val
        have hs := Nat.mod_lt sh (by omega : 0 < k)
        rw [mod_add_shift, Nat.add_mod, mod_add_shift,
            show a.val + k - sh % k + sh % k = a.val + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt])
      have hback_b : idxOf nb = b := Fin.ext (by
        change ((b.val + k - sh % k) % k + sh) % k = b.val
        have hs := Nat.mod_lt sh (by omega : 0 < k)
        rw [mod_add_shift, Nat.add_mod, mod_add_shift,
            show b.val + k - sh % k + sh % k = b.val + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt])
      have hna_mem : a0 ≤ na ∧ na ≤ b0 :=
        (hsupp_iff ⟨na, hna_lt⟩).mp (by change 0 < p (idxOf na); rw [hback_a, hp_twice a]; linarith)
      have hnb_mem : a0 ≤ nb ∧ nb ≤ b0 :=
        (hsupp_iff ⟨nb, hnb_lt⟩).mp (by change 0 < p (idxOf nb); rw [hback_b, hp_twice b]; linarith)
      rw [← hback_a, ← hback_b]
      rcases lt_trichotomy na nb with hlt | heq | hgt
      · have := hwalk_up (nb - na) (by omega) na hna_mem.1 (by omega)
        rwa [show na + (nb - na) = nb by omega] at this
      · rw [heq]
        by_cases hltb : nb + 1 ≤ b0
        · exact (Relation.TransGen.single (hstep_fwd nb hnb_mem.1 hltb)).trans (.single (hstep_bwd nb hnb_mem.1 hltb))
        · have hge : a0 ≤ nb - 1 := by omega
          have h1 : nb - 1 + 1 = nb := by omega
          have hf := hstep_fwd (nb - 1) hge (by omega)
          have hb := hstep_bwd (nb - 1) hge (by omega)
          rw [h1] at hf hb
          exact (Relation.TransGen.single hb).trans (.single hf)
      · have := hwalk_dn (na - nb) (by omega) nb hnb_mem.1 (by omega)
        rwa [show nb + (na - nb) = na by omega] at this
  exact ⟨circle_even_atomic_rigidity_unique k (by omega) α hα0 μ hfold_eq
      (lock_of_antipodal_connected_arc k (by omega) (evenWeight k μ) hsym harc), hsym, hp_max⟩

end TheoremataNoctis.T02
