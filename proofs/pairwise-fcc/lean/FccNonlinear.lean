module

public import FccLengthProof
import Mathlib.Tactic.Abel

/-!
P29. Apply the norm remainder to the long displacement and each supporting edge.
The conditional theorem leaves the common rotation and its three estimates in P27–P28 open.
-/

public section

open scoped Classical

namespace Fcc

/-- Express the diameter in the order used by the edge differential. -/
theorem pairLength (u : Point → Point) (i j : Point) :
    edgeLength u s(i, j) = dist (u j) (u i) := by
  have h : {z : Point | z ∈ s(i, j)} = {i, j} := by
    ext z
    exact Sym2.mem_iff
  rw [edgeLength, h, Set.image_pair, Metric.diam_pair, dist_comm]

/-- After alignment the length error and the squared length change are both quadratic. -/
private theorem relativeError (R : OrthogonalMap) (u : Point → Point) (i j : Point) :
    let W := fun z => R.symm (u z) - z
    let d := dist (u j) (u i) - ‖j - i‖
    |d - inner ℝ (j - i) (W j - W i) / ‖j - i‖| ≤ dist (W j) (W i) ^ 2 / (2 * ‖j - i‖) ∧
      d ^ 2 ≤ dist (W j) (W i) ^ 2 := by
  intro W d
  by_cases h : j = i
  · simp [d, h]
  have hd : ‖(j - i) + (W j - W i)‖ = dist (u j) (u i) := by
    have heq : (j - i) + (W j - W i) = R.symm (u j - u i) := by
      dsimp only [W]
      rw [map_sub]
      abel
    rw [heq, R.symm.norm_map, dist_eq_norm]
  dsimp only [d]
  rw [← hd, dist_eq_norm (W j)]
  have hb := (lengthEstimate (j - i) (W j - W i) (sub_ne_zero.mpr h)).2
  refine ⟨(abs_of_nonneg hb.1).le.trans hb.2, ?_⟩
  rw [sq_le_sq, abs_of_nonneg (norm_nonneg (W j - W i))]
  simpa only [add_sub_cancel_left] using abs_norm_sub_norm_le ((j - i) + (W j - W i)) (j - i)

/-- Only the maximum coefficient enters the sum of the edge remainders. -/
private theorem weightedError (R : OrthogonalMap) (u : Point → Point)
    {E : Finset Edge} {c : Edge → ℝ} {B : ℝ}
    (hE : ∀ e ∈ E, unitBond e ∧ |c e| ≤ B) :
    let W := fun z => R.symm (u z) - z
    |(∑ e ∈ E, c e * edgeForm W e) - ∑ e ∈ E, c e * (edgeLength u e - 1)| ≤
      |B| * ((∑ e ∈ E, edgeLength W e ^ 2) / 2) := by
  intro W
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  rw [← mul_sub, abs_mul, abs_sub_comm]
  obtain ⟨⟨i, _, j, _, hu, hpair⟩, hc⟩ := hE e he
  refine mul_le_mul (hc.trans (le_abs_self B)) ?_ (abs_nonneg _) (abs_nonneg B)
  rw [hpair, pairLength, pairLength]
  simpa only [hu, mul_one, div_one, edgeForm, Sym2.lift_mk, W] using (relativeError R u i j).1

/-- A single alignment yields both P29 bounds after multiplying C by one plus the coefficient
bound in absolute value. The rotation, configuration and edge support stay fixed. -/
theorem nonlinearBounds {B C Q : ℝ} {u : Point → Point} {v x : Point}
    {E : Finset Edge} {c : Edge → ℝ} (h0 : u 0 = x)
    (ha : alignedBounds C Q u v E) (hr : represents v E c)
    (hE : ∀ e ∈ E, unitBond e ∧ |c e| ≤ B) :
    let K := (1 + |B|) * C
    let d := dist (u v) x - ‖v‖
    alignedBounds K Q u v E ∧
    |d - ∑ e ∈ E, c e * (edgeLength u e - 1)| ≤ K * Q ∧ d ^ 2 ≤ K * ‖v‖ * Q := by
  intro K d
  obtain ⟨R, hR, hI, hD, hL, hS⟩ := ha
  let W := fun z => R.symm (u z) - z
  have hQ : 0 ≤ C * Q := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hS
  have hK : C * Q ≤ K * Q := by
    rw [show K = (1 + |B|) * C from rfl, mul_assoc]
    exact le_mul_of_one_le_left hQ (le_add_of_nonneg_right (abs_nonneg B))
  have hKv : C * ‖v‖ * Q ≤ K * ‖v‖ * Q := by
    rw [mul_right_comm C, mul_right_comm K]
    exact mul_le_mul_of_nonneg_right hK (norm_nonneg v)
  have hlong : |d - longForm v W| ≤ dist (W v) (W 0) ^ 2 / (2 * ‖v‖) ∧
      d ^ 2 ≤ dist (W v) (W 0) ^ 2 := by
    simpa only [d, longForm, W, h0, sub_zero] using relativeError R u 0 v
  refine ⟨⟨R, hR, hI, hD.trans hK, hL.trans hKv, hS.trans hK⟩, ?_,
    hlong.2.trans (hL.trans hKv)⟩
  have hsmall : dist (W v) (W 0) ^ 2 / (2 * ‖v‖) ≤ C * Q / 2 := by
    by_cases hv : v = 0
    · simpa only [hv, dist_self, zero_pow two_ne_zero, zero_div] using div_nonneg hQ two_pos.le
    refine (div_le_div_of_nonneg_right hL (mul_nonneg two_pos.le (norm_nonneg v))).trans ?_
    rw [mul_right_comm C, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hv)]
  refine (abs_sub_le _ (longForm v W) _).trans ?_
  calc
    _ ≤ C * Q / 2 + |B| * (C * Q / 2) := by
      refine add_le_add (hlong.1.trans hsmall) ?_
      rw [hr W]
      exact (weightedError R u hE).trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hS two_pos.le) (abs_nonneg B))
    _ = (1 + |B|) * (C * Q / 2) := by rw [add_mul, one_mul]
    _ ≤ K * Q := by
      rw [show K = (1 + |B|) * C from rfl, mul_assoc (1 + |B|) C Q]
      exact mul_le_mul_of_nonneg_left (half_le_self hQ) (add_nonneg zero_le_one (abs_nonneg B))

/-- The alignment part of P27–P28 suffices for the entire bond strain claim. -/
theorem bondStrainOfAlignment
    (halign : ∀ B : ℝ, 0 < B → ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ (α T : ℝ), 0 < α → α < a → ∀ (X : Finset Point) (x : Point) (u : Point → Point),
      separated α X → chart α T B X x u → ∀ v ∈ lattice, 1 < ‖v‖ → 40 * ‖v‖ ≤ T →
      ∀ (E : Finset Edge) (c : Edge → ℝ), represents v E c →
      (∀ e ∈ E, unitBond e ∧ nearSegment v e ∧ |c e| ≤ B) →
        let Q := localStrain α ‖v‖ X x
        alignedBounds C Q u v E) : bondStrainClaim := by
  intro B hB
  obtain ⟨a, C, ha, hC, h⟩ := halign B hB
  refine ⟨a, (1 + |B|) * C, ha, mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg B)) hC,
    ?_⟩
  intro α T hα hsmall X x u hsep hchart v hv hlen hT E c hr hE
  have haligned := h α T hα hsmall X x u hsep hchart v hv hlen hT E c hr hE
  exact nonlinearBounds hchart.1 haligned hr fun e he => ⟨(hE e he).1, (hE e he).2.2⟩

end Fcc
