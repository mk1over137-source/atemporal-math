/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
-/
import Thermal.InverseAll

/-!
# An odd two-coordinate variation

The minimum over four antipodal translates bounds the variation by the
original density. The two sign changes preserve each coordinate marginal.
-/

open MeasureTheory Set Real Filter

noncomputable section

namespace Thermal.Flip

variable {n : ℕ} (i j : Fin n) (P : (Fin n → Circle) → ℝ)

/-- Replace just one point by its antipode. -/
def turn (x : Fin n → Circle) : Fin n → Circle :=
  (fun k => if k = i then -1 else 1) * x

theorem turn_apply (x : Fin n → Circle) (k : Fin n) :
    turn i x k = if k = i then -(x k) else x k := by
  unfold turn
  apply Circle.coe_injective
  by_cases h : k = i <;> simp [h]

theorem twice (x : Fin n → Circle) : turn i (turn i x) = x := by
  ext1 k
  by_cases h : k = i <;> simp [turn_apply, h]

theorem commute (x : Fin n → Circle) : turn i (turn j x) = turn j (turn i x) := by
  unfold turn
  rw [mul_left_comm]

theorem turn_measurable : Measurable (turn i) := measurable_const.mul measurable_id

variable (ν : Measure Circle) [ν.IsHaarMeasure]

theorem turn_preserving : MeasurePreserving (turn i) (Measure.pi fun _ => ν)
    (Measure.pi fun _ => ν) := measurePreserving_mul_left _ _

theorem turn_integral (F : (Fin n → Circle) → ℝ) :
    (∫ x, F (turn i x) ∂Measure.pi (fun _ => ν)) = ∫ x, F x ∂Measure.pi (fun _ => ν) :=
  (turn_preserving i ν).integral_comp (Homeomorph.mulLeft _).measurableEmbedding F

/-- Common lower envelope of the density along the four rotations. -/
def cap (x : Fin n → Circle) : ℝ :=
  min (min (P x) (P (turn i x))) (min (P (turn j x)) (P (turn i (turn j x))))

private theorem cap_i (x : Fin n → Circle) : cap i j P (turn i x) = cap i j P x := by
  unfold cap
  rw [twice, commute j i, twice, min_comm (P (turn i x)), min_comm (P (turn i (turn j x)))]

private theorem cap_j (x : Fin n → Circle) : cap i j P (turn j x) = cap i j P x := by
  unfold cap
  rw [twice, min_comm]

theorem cap_pos (hp : ∀ᵐ x ∂Measure.pi (fun _ => ν), 0 < P x) :
    ∀ᵐ x ∂Measure.pi (fun _ => ν), 0 < cap i j P x := by
  have hi := (turn_preserving i ν).quasiMeasurePreserving.ae hp
  have hj := (turn_preserving j ν).quasiMeasurePreserving.ae hp
  have hij := (turn_preserving j ν).quasiMeasurePreserving.ae hi
  filter_upwards [hp, hi, hj, hij] with x hx hix hjx hijx
  exact lt_min (lt_min hx hix) (lt_min hjx hijx)

theorem opposite (a b : Circle) : dist (-a) (-b) = dist a b := by
  change dist ((-a : Circle) : ℂ) ((-b : Circle) : ℂ) = dist (a : ℂ) (b : ℂ)
  rw [Circle.coe_neg, Circle.coe_neg, dist_neg_neg]

theorem opposite_swap (a b : Circle) : dist a (-b) = dist (-a) b := by
  simpa using opposite (-a) b

/-- The signed variation, with sign chosen to remove close pairs. -/
def changePair (x : Fin n → Circle) : ℝ :=
  cap i j P x * ((dist (-(x i)) (x j) - dist (x i) (x j)) / 2)

theorem odd_i (hij : i ≠ j) (x : Fin n → Circle) :
    changePair i j P (turn i x) = -changePair i j P x := by
  unfold changePair
  rw [cap_i]
  simp only [turn_apply, ite_true, ite_eq_right hij.symm, neg_neg]
  ring

theorem odd_j (hij : i ≠ j) (x : Fin n → Circle) :
    changePair i j P (turn j x) = -changePair i j P x := by
  unfold changePair
  rw [cap_j]
  simp only [turn_apply, ite_true, ite_eq_right hij, opposite_swap, neg_neg]
  ring

theorem measurable_change (hP : Measurable P) : Measurable (changePair i j P) := by
  have hc : Measurable (cap i j P) :=
    (hP.min (hP.comp (turn_measurable i))).min
      ((hP.comp (turn_measurable j)).min
        ((hP.comp (turn_measurable i)).comp (turn_measurable j)))
  exact hc.mul (by fun_prop)

theorem change_le (hp : ∀ x, 0 ≤ P x) (x : Fin n → Circle) :
    |changePair i j P x| ≤ P x := by
  have h (a b : Circle) : dist a b ≤ 2 := by
    change dist (a : ℂ) (b : ℂ) ≤ 2
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by simp; norm_num)
  have hn : 0 ≤ cap i j P x :=
    le_min (le_min (hp _) (hp _)) (le_min (hp _) (hp _))
  have hl : cap i j P x ≤ P x := (min_le_left _ _).trans (min_le_left _ _)
  rw [changePair, abs_mul, abs_of_nonneg hn]
  refine (mul_le_of_le_one_right hn (abs_le.mpr ⟨?_, ?_⟩)).trans hl
  · linarith only [h (x i) (x j), dist_nonneg (x := -(x i)) (y := x j)]
  · linarith only [h (-(x i)) (x j), dist_nonneg (x := x i) (y := x j)]

omit [ν.IsHaarMeasure] in
theorem integrable_change (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hi : Integrable P (Measure.pi fun _ => ν)) :
    Integrable (changePair i j P) (Measure.pi fun _ => ν) :=
  hi.mono' (measurable_change i j P hP).aestronglyMeasurable
    (ae_of_all _ (change_le i j P hp))

private theorem integral_odd {f : (Fin n → Circle) → ℝ} (hf : ∀ x, f (turn i x) = -f x) :
    (∫ x, f x ∂Measure.pi (fun _ => ν)) = 0 := by
  have h := turn_integral i ν f
  simp_rw [hf, integral_neg] at h
  linarith only [h]

theorem integral_change (hij : i ≠ j) :
    (∫ x, changePair i j P x ∂Measure.pi (fun _ => ν)) = 0 :=
  integral_odd i ν (odd_i i j P hij)

private theorem marginal_odd {f : (Fin n → Circle) → ℝ}
    (hf : ∀ x, f (turn i x) = -f x) (k : Fin n) (h : k ≠ i)
    {s : Set Circle} (hs : MeasurableSet s) :
    (∫ x in (fun x => x k) ⁻¹' s, f x ∂Measure.pi (fun _ => ν)) = 0 := by
  rw [← integral_indicator (hs.preimage (measurable_pi_apply k))]
  refine integral_odd i ν fun x => ?_
  by_cases hx : x k ∈ s <;> simp [indicator, turn_apply, h, hx, hf]

theorem setIntegral_change (hij : i ≠ j) (k : Fin n) {s : Set Circle} (hs : MeasurableSet s) :
    (∫ x in (fun x => x k) ⁻¹' s, changePair i j P x ∂Measure.pi (fun _ => ν)) = 0 := by
  by_cases h : k = i
  · subst k
    exact marginal_odd j ν (odd_j i j P hij) i hij hs
  exact marginal_odd i ν (odd_i i j P hij) k h hs

end Thermal.Flip
