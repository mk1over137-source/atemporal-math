/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Assisted by OpenAI Codex.
-/
import Thermal.EqualHighFlips

/-!
# Strict improvement in the cost of a positive law

A mixed difference isolates one summand of the pair energy. The variation
has strictly positive integral against this difference, by monotonicity
of the logarithm off the two diagonals.
-/

open MeasureTheory Set Filter Real

noncomputable section

namespace Thermal.Flip

variable {n : ℕ} (i j : Fin n)

private def diff (G : (Fin n → Circle) → ℝ) (x : Fin n → Circle) : ℝ :=
  G x - G (turn i x) - G (turn j x) + G (turn i (turn j x))

private theorem diff_zero (G : (Fin n → Circle) → ℝ)
    (h : (∀ x, G (turn i x) = G x) ∨ (∀ x, G (turn j x) = G x))
    (x : Fin n → Circle) : diff i j G x = 0 := by
  unfold diff
  rcases h with h | h
  · rw [h, h]
    ring
  · rw [commute i j, h, h]
    ring

private theorem diff_sum {ι : Type*} (s : Finset ι) (g : ι → (Fin n → Circle) → ℝ)
    (x : Fin n → Circle) :
    diff i j (fun x => ∑ k ∈ s, g k x) x = ∑ k ∈ s, diff i j (g k) x := by
  simp only [diff, Finset.sum_add_distrib, Finset.sum_sub_distrib]

private theorem diff_pair (hij : i < j) (x : Fin n → Circle) :
    diff i j pairSum x = 2 * (log (dist (-(x i)) (x j)) - log (dist (x i) (x j))) := by
  let g := fun (k l : Fin n) (y : Fin n → Circle) => -log (dist (y k) (y l))
  have h (k l r : Fin n) (hk : k ≠ r) (hl : l ≠ r) : ∀ y, g k l (turn r y) = g k l y := by
    intro y
    simp [g, turn_apply, hk, hl]
  change diff i j (fun y => ∑ k, ∑ l ∈ Finset.Ioi k, g k l y) x = _
  rw [diff_sum i j Finset.univ (fun k y => ∑ l ∈ Finset.Ioi k, g k l y),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [diff_sum i j (Finset.Ioi i) (g i),
      Finset.sum_eq_single_of_mem j (Finset.mem_Ioi.mpr hij)]
    · simp only [diff, g, turn_apply, ite_true, ite_eq_right hij.ne, ite_eq_right hij.ne',
        opposite_swap, neg_neg]
      ring
    exact fun l _ hl => diff_zero i j _ (Or.inr (h i l j hij.ne hl)) x
  · intro k _ hk
    rw [diff_sum i j (Finset.Ioi k) (g k)]
    refine Finset.sum_eq_zero fun l hl => diff_zero i j _ ?_ x
    by_cases he : l = i
    · subst l
      exact Or.inr (h k i j ((Finset.mem_Ioi.mp hl).trans hij).ne hij.ne)
    exact Or.inl (h k l i hk he)

variable (ν : Measure Circle) [ν.IsHaarMeasure]

private theorem integral_diff (G f : (Fin n → Circle) → ℝ)
    (hi : Integrable (fun x => f x * G x) (Measure.pi fun _ => ν))
    (h₁ : ∀ x, f (turn i x) = -f x) (h₂ : ∀ x, f (turn j x) = -f x) :
    let μ := Measure.pi fun _ : Fin n => ν
    Integrable (fun x => f x * diff i j G x) μ ∧
    (∫ x, f x * diff i j G x ∂μ) = 4 * ∫ x, f x * G x ∂μ := by
  let F := fun x => f x * G x
  let μ := Measure.pi fun _ : Fin n => ν
  have hI : Integrable (fun x => F (turn i x)) μ :=
    (turn_preserving i ν).integrable_comp_of_integrable hi
  have hJ : Integrable (fun x => F (turn j x)) μ :=
    (turn_preserving j ν).integrable_comp_of_integrable hi
  have hIJ : Integrable (fun x => F (turn i (turn j x))) μ :=
    (turn_preserving j ν).integrable_comp_of_integrable hI
  have he (x) : f x * diff i j G x =
      (F x + F (turn i x)) + F (turn j x) + F (turn i (turn j x)) := by
    unfold F diff
    rw [h₁, h₂, h₁, h₂]
    ring
  simp_rw [he]
  refine ⟨((hi.add hI).add hJ).add hIJ, ?_⟩
  have hF : Integrable F μ := hi
  rw [integral_add ((hF.fun_add hI).fun_add hJ) hIJ, integral_add (hF.fun_add hI) hJ,
    integral_add hF hI,
    turn_integral j ν (fun x => F (turn i x)), turn_integral i ν F, turn_integral j ν F]
  unfold F
  ring

private theorem sign {m a b : ℝ} (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    0 < m * ((a - b) / 2) * (2 * (log a - log b)) := by
  rw [show m * ((a - b) / 2) * (2 * (log a - log b)) =
    m * ((a - b) * (log a - log b)) by ring]
  refine mul_pos hm ?_
  rcases lt_or_gt_of_ne hne with h | h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (log_lt_log ha h))
  exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (log_lt_log hb h))

variable {P : (Fin n → Circle) → ℝ}

private theorem diff_strict (hij : i < j)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => ν), 0 < P x) :
    ∀ᵐ x ∂Measure.pi (fun _ => ν),
      let v := changePair i j P x * diff i j pairSum x
      0 ≤ v ∧ (v = 0 → dist (-(x i)) (x j) = dist (x i) (x j)) := by
  have := Weighted.haar_nullSingleton ν
  have hd := distinct_ae (n := n) ν
  filter_upwards [hd, (turn_preserving i ν).quasiMeasurePreserving.ae hd,
    cap_pos i j P ν hp] with x hx hy hm
  have h : 0 < dist (-(x i)) (x j) := by
    simpa [turn_apply, hij.ne'] using dist_pos.mpr (hy.ne hij.ne)
  dsimp only [changePair]
  rw [diff_pair i j hij]
  by_cases he : dist (-(x i)) (x j) = dist (x i) (x j)
  · simp [he]
  have ht := sign hm h (dist_pos.mpr (hx.ne hij.ne)) he
  exact ⟨ht.le, fun hz => (ht.ne' hz).elim⟩

private theorem diff_pos (hij : i < j)
    (hp : ∀ᵐ x ∂Measure.pi (fun _ => ν), 0 < P x)
    (hi : Integrable (fun x => changePair i j P x * diff i j pairSum x)
      (Measure.pi fun _ => ν)) :
    0 < ∫ x, changePair i j P x * diff i j pairSum x ∂Measure.pi (fun _ => ν) := by
  have ht := diff_strict i j ν hij hp
  have hn : 0 ≤ᵐ[Measure.pi fun _ => ν] fun x => changePair i j P x * diff i j pairSum x :=
    ht.mono fun _ hx => hx.1
  refine (integral_nonneg_of_ae hn).lt_of_ne fun hz => ?_
  have he := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz.symm
  have hf : (fun x : Fin n → Circle => dist (-(x i)) (x j)) =ᵐ[Measure.pi fun _ => ν]
      fun x => dist (x i) (x j) :=
    (ht.and he).mono fun _ hx => hx.1.2 hx.2
  have ha := Measure.eq_of_ae_eq hf (by fun_prop) (by fun_prop)
  have h₀ : (-1 : Circle) = 1 := dist_eq_zero.mp (by simpa using congrFun ha (fun _ => 1))
  have h₁ := congrArg (fun x : Circle => (x : ℂ)) h₀
  norm_num at h₁

omit [ν.IsHaarMeasure] in
/-- The cost integrand remains integrable when multiplying by the variation. -/
theorem int_change_pair (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ => ν)) :
    Integrable (fun x => changePair i j P x * pairSum x) (Measure.pi fun _ => ν) := by
  have hm : Measurable (pairSum (n := n) (X := Circle)) := by unfold pairSum; fun_prop
  refine hH.norm.mono' ((measurable_change i j P hP).mul hm).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp x)]
  exact mul_le_mul_of_nonneg_right (change_le i j P hp x) (abs_nonneg _)

/-- Removing the variation strictly lowers the interaction. -/
theorem gain (hij : i < j) (hP : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (hpos : ∀ᵐ x ∂Measure.pi (fun _ => ν), 0 < P x)
    (hH : Integrable (fun x => P x * pairSum x) (Measure.pi fun _ => ν)) :
    0 < ∫ x, changePair i j P x * pairSum x ∂Measure.pi (fun _ => ν) := by
  obtain ⟨hi, he⟩ := integral_diff i j ν pairSum (changePair i j P)
    (int_change_pair i j ν hP hp hH) (odd_i i j P hij.ne) (odd_j i j P hij.ne)
  linarith only [diff_pos i j ν hij hpos hi, he]

end Thermal.Flip
