module

public import FccCharts
import FccCellProof
import FccLengthProof
import FccQuantLinear
import FccQuantRotate
import Mathlib.Tactic.Abel

/-!
P12. Fix one vertex and choose a proper rotation by least squares. The resulting
displacement field satisfies the normal equations. Its edge variations control its norm
uniformly, so the quadratic remainder can be absorbed for a sufficiently close match.
-/

public section

namespace Fcc

/-- Quadratic error for the variation along a unit vector. -/
private theorem variationBound {v z : Point} {d : ℝ}
    (hv : ‖v‖ = 1) (hd : |‖v + z‖ - 1| ≤ d) :
    |inner ℝ v z| ≤ d + ‖z‖ ^ 2 / 2 := by
  have h := (lengthEstimate v z (norm_pos_iff.mp (by rw [hv]; norm_num))).2
  rw [hv, div_one, mul_one, Set.mem_Icc] at h
  rw [abs_le] at hd ⊢
  constructor <;> linarith [sq_nonneg ‖z‖]

/-- An edge of the original cell contributes at most the prescribed length error plus
a term quadratic in the largest displacement. -/
private theorem edgeVariationBound {ι : Type*} [Fintype ι] (x u : ι → Point) (R : OrthogonalMap)
    {i j : ι} {d : ℝ} (hij : dist (x i) (x j) = 1) (hd : |dist (u i) (u j) - 1| ≤ d) :
    let w := fun k => R.symm (u k) - x k
    |inner ℝ (x j - x i) (w j - w i)| ≤ d + 2 * ‖w‖ ^ 2 := by
  intro w
  have hv : ‖x j - x i‖ = 1 := by rw [← dist_eq_norm, dist_comm, hij]
  have he : (x j - x i) + (w j - w i) = R.symm (u j - u i) := by
    unfold w
    rw [map_sub]
    abel
  have hw : ‖w j - w i‖ ≤ 2 * ‖w‖ := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm w j) (norm_le_pi_norm w i))
  refine (variationBound (z := w j - w i) (d := d) hv ?_).trans ?_
  · rwa [he, R.symm.norm_map, ← dist_eq_norm, dist_comm]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hw 2]

/-- The best residual stays small because the identity is a competitor. -/
private theorem residual_bound {ι : Type*} [Fintype ι] (hc : Fintype.card ι ≤ 6)
    (x u w : ι → Point) (hm : (∑ i, ‖w i‖ ^ 2) ≤ ∑ i, ‖u i - x i‖ ^ 2)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i, ‖u i - x i‖ ≤ 2 * ε) :
    ‖w‖ ≤ 6 * ε := by
  have ht := Finset.sum_le_card_nsmul Finset.univ (fun i => ‖u i - x i‖ ^ 2)
    ((2 * ε) ^ 2) (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _)
  rw [nsmul_eq_mul, Finset.card_univ] at ht
  have hb : (Fintype.card ι : ℝ) ≤ 6 := by exact_mod_cast hc
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hi := Finset.single_le_sum (f := fun j => ‖w j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  refine hi.trans (hm.trans (ht.trans ?_))
  nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (2 * ε)), sq_nonneg ε]

private theorem fit_numbered {n : ℕ} (k : Fin n) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (P : Finset Point) (e : Fin n ≃ P), unitCell P →
      ∀ (u : Point → Point) (d : ℝ),
        (∀ i, dist (u (e i).val) (e i).val ≤ ε) →
        (∀ i ∈ P, ∀ j ∈ P, dist i j = 1 → |dist (u i) (u j) - 1| ≤ d) →
        ∃ (R : OrthogonalMap) (b : Point), isRotation R ∧
          ∀ z ∈ P, dist (u z) (b + R z) ≤ C * d := by
  obtain ⟨a, ha, hgap⟩ := uniformCellVariation k
  refine ⟨a / 24, 2 / a, by positivity, by positivity, ?_⟩
  intro P e hP u d hu he
  let p := fun i => (e i).val
  let x := fun i => p i - p k
  let v := fun i => u (p i) - u (p k)
  obtain ⟨R, hR, hm, hn⟩ := leastRotation x v
  let w := fun i => R.symm (v i) - x i
  have hsmall : ‖w‖ ≤ 6 * (a / 24) := by
    have hc : Fintype.card (Fin n) ≤ 6 := by
      rw [Fintype.card_congr e, Fintype.card_coe]
      rcases hP with h | h <;> simp [h.1]
    refine residual_bound hc x v w hm (by positivity) fun i => ?_
    have eq : v i - x i = (u (p i) - p i) - (u (p k) - p k) := by unfold v x; abel
    rw [eq, two_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact add_le_add (hu i) (hu k)
  have hlin : a * ‖w‖ ≤ d + 2 * ‖w‖ ^ 2 := by
    have hw : w k = 0 := by simp [w, v, x]
    refine hgap P e hP w hw hn _ ?_
    intro i j hij
    refine edgeVariationBound x v R hij ?_
    rw [dist_sub_right] at hij
    unfold v
    rw [dist_sub_right]
    exact he _ (e i).property _ (e j).property hij
  have hnorm : ‖w‖ ≤ 2 / a * d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    nlinarith [mul_le_mul_of_nonneg_right hsmall (norm_nonneg w)]
  refine ⟨R, u (p k) - R (p k), hR, fun z hz => ?_⟩
  obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
  have heq : p i = z := congrArg Subtype.val hi
  have hw : R (w i) = u z - (u (p k) - R (p k) + R z) := by
    unfold w v x
    rw [map_sub, R.apply_symm_apply, map_sub, heq]
    abel
  rw [dist_eq_norm, ← hw, R.norm_map]
  exact (norm_le_pi_norm w i).trans hnorm

/-- P12. Infinitesimal rigidity and a common local estimate for both regular cells. -/
theorem cellProof : cellClaim := by
  obtain ⟨s, A, hs, hA, h₄⟩ := fit_numbered (0 : Fin 4)
  obtain ⟨t, B, ht, hB, h₆⟩ := fit_numbered (0 : Fin 6)
  refine ⟨min s t, max A B, lt_min hs ht, hA.trans_le (le_max_left _ _), ?_⟩
  intro P hP
  refine ⟨cellKernel P hP, ?_⟩
  intro u d hd hu he
  rcases hP with h | h
  · let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe P).trans h.1)).symm
    obtain ⟨R, b, hR, hb⟩ := h₄ P e (.inl h) u d
      (fun i => (hu _ (e i).property).trans (min_le_left _ _)) he
    exact ⟨R, b, hR, fun z hz => (hb z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)⟩
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe P).trans h.1)).symm
  obtain ⟨R, b, hR, hb⟩ := h₆ P e (.inr h) u d
    (fun i => (hu _ (e i).property).trans (min_le_right _ _)) he
  exact ⟨R, b, hR, fun z hz => (hb z hz).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hd)⟩

end Fcc
