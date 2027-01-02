/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingRemainderEvents

@[expose] public section

/-!
# Quadratic probability for two marked coordinates under a product
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {m : ℕ} {S : Set Circle} {f : Circle → ℝ}

/-- A general cost for removing an event from an integral. -/
theorem remainder_split {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {E : Set X} (R : Set X) (hE : MeasurableSet E)
    (hi : Integrable f μ) (hn : ∀ z, 0 ≤ f z) :
    (∫ y in R, f y ∂μ) ≤ (∫ y in E, f y ∂μ) + ∫ y in R \ E, f y ∂μ := by
  have hd : Disjoint (R \ E) E := disjoint_left.mpr fun _ h he => h.2 he
  rw [add_comm, ← setIntegral_union hd hE hi.integrableOn hi.integrableOn]
  refine setIntegral_mono_set hi.integrableOn (ae_of_all _ hn) (ae_of_all _ ?_)
  intro y hy
  by_cases h : y ∈ E
  · exact .inr h
  exact .inl ⟨hy, h⟩

private def oneMark (m : ℕ) (S : Set Circle) : Set (Fin m → Circle) :=
  {y | ∃ j, y j ∈ S}

private theorem oneMark_meas (m : ℕ) (hS : MeasurableSet S) :
    MeasurableSet (oneMark m S) := by
  rw [oneMark, ofPred_exists]
  exact MeasurableSet.iUnion fun j => hS.preimage (measurable_pi_apply j)

private def markPiece (S : Set Circle) (f : Circle → ℝ) (i : Fin (m + 1))
    (y : Fin (m + 1) → Circle) : ℝ :=
  S.indicator f (y i) *
    (oneMark m S).indicator (fun u => ∏ j, f (u j)) (others i y)

private theorem markPiece_nn (S : Set Circle) (hf : ∀ z, 0 ≤ f z)
    (i : Fin (m + 1)) (y : Fin (m + 1) → Circle) : 0 ≤ markPiece S f i y :=
  mul_nonneg (indicator_nonneg (fun z _ => hf z) _)
    (indicator_nonneg (fun u _ => Finset.prod_nonneg fun j _ => hf (u j)) _)

private theorem markPiece_ge (hf : ∀ z, 0 ≤ f z)
    {y : Fin (m + 1) → Circle} (hy : y ∈ twoMarks (m + 1) S) :
    (∏ k, f (y k)) ≤ ∑ i, markPiece S f i y := by
  obtain ⟨i, hi, k, hk, he⟩ := hy
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
  have hu : others i y ∈ oneMark m S := ⟨j, he⟩
  refine le_trans ?_ (Finset.single_le_sum (fun t _ => markPiece_nn S hf t y)
    (Finset.mem_univ i))
  rw [markPiece, indicator_of_mem hi, indicator_of_mem hu, Fin.prod_univ_succAbove _ i]
  exact le_rfl

variable [SigmaFinite ν]

private theorem markPiece_integral (hS : MeasurableSet S)
    (hi : Integrable f ν) (hf : ∀ z, 0 ≤ f z) (i : Fin (m + 1)) :
    Integrable (markPiece S f i) (configBase ν (m + 1)) ∧
    (∫ y, markPiece S f i y ∂configBase ν (m + 1)) ≤
      (∫ z in S, f z ∂ν) * (m * ((∫ z in S, f z ∂ν) * (∫ z, f z ∂ν) ^ (m - 1))) := by
  have hp : Integrable (fun u : Fin m → Circle => ∏ j, f (u j)) (configBase ν m) :=
    Integrable.fintype_prod (fun _ => hi)
  obtain ⟨h, he⟩ := split_integral i (hi.indicator hS) (hp.indicator (oneMark_meas m hS))
  refine ⟨h, he.trans_le ?_⟩
  rw [integral_indicator hS, integral_indicator (oneMark_meas m hS)]
  refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg hf)
  exact miss_integral (I := fun _ => S) (f := fun _ => f) (oneMark_meas m hS)
    (fun _ h => h) (fun _ => hS) (fun _ => hf) (fun _ => hi) (fun _ => le_rfl)
    (fun _ => le_rfl)

theorem product_twoMarks (m : ℕ) (hS : MeasurableSet S)
    (hi : Integrable f ν) (hf : ∀ z, 0 ≤ f z) :
    (∫ y in twoMarks (m + 1) S, ∏ k, f (y k) ∂configBase ν (m + 1)) ≤
      ((m + 1 : ℕ) : ℝ) * (m * (∫ z, f z ∂ν) ^ (m - 1)) * (∫ z in S, f z ∂ν) ^ 2 := by
  have h (i : Fin (m + 1)) := markPiece_integral hS hi hf i
  have ht := integrable_finsetSum Finset.univ (fun i _ => (h i).1)
  have hu := setIntegral_mono_on (Integrable.fintype_prod (fun _ => hi)).integrableOn
    ht.integrableOn (twoMarks_meas (m + 1) hS) (fun _ hy => markPiece_ge hf hy)
  refine hu.trans ((setIntegral_le_integral ht (ae_of_all _ fun y =>
    Finset.sum_nonneg fun i _ => markPiece_nn S hf i y)).trans ?_)
  rw [integral_finsetSum _ fun i _ => (h i).1]
  refine (Finset.sum_le_sum fun i _ => (h i).2).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

omit [SigmaFinite ν] in
theorem paired_pool_decay [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ =>
      (∫ y in twoMarks (m + 1) (beltG δ), ∏ k, balancedPool m x (y k)
        ∂configBase ν (m + 1)) / width x) atTop (𝓝 0) := by
  let C := ((m + 1 : ℕ) : ℝ) * (m * ((m + 1 : ℕ) : ℝ) ^ (m - 1))
  have hc : 0 ≤ C := by unfold C; positivity
  have hu := width_zero.const_mul (C * beltBound ν m δ ^ 2)
  rw [mul_zero] at hu
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact div_nonneg (integral_nonneg fun y =>
      Finset.prod_nonneg fun i _ => (balancedPool_pos m hx _).le) (exp_pos _).le
  filter_upwards [eventually_ge_atTop (0 : ℝ), width_zero.eventually_lt_const one_half_pos]
    with x hx hw
  have h := product_twoMarks m (measurable_beltG δ) (balanced_profile ν m hx).mass
    (balanced_profile ν m hx).nn
  rw [balancedPool_mass hν m hx] at h
  rw [div_le_iff₀ (show 0 < width x from exp_pos _)]
  refine h.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (beltPool_nonneg ν m hx δ) (beltPool_bound m hx hw.le hδ) 2)
    hc).trans_eq ?_)
  ring

end Thermal.Stability.Rate.Leading
