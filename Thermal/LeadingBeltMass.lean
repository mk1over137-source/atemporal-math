/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingBeltRatio

@[expose] public section

/-!
# Integrated errors after removing one marked coordinate
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading.Belt

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {x γ δ r : ℝ}
  {z : Circle} {s : Circle → ℝ}

theorem base_cont (i j : Fin (m + 1)) (hx : 0 ≤ x) : Continuous (base i j x) :=
  poissonP_continuous (pole_inside i j hx)

theorem base_int (ν : Measure Circle) [ν.IsHaarMeasure] (i j : Fin (m + 1)) (hx : 0 ≤ x) :
    Integrable (base i j x) ν :=
  (base_cont i j hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem base_mass (hν : ν.real univ = 2 * π) (i j : Fin (m + 1)) (hx : 0 ≤ x) :
    (∫ z, base i j x z ∂ν) = 1 := poissonP_mass ν hν (pole_inside i j hx)

theorem tail_cont (m : ℕ) (hx : 0 ≤ x) : Continuous (tail m x) := by
  have ha : Continuous (balancedA x) := poissonP_continuous (poleAt_internal hx)
  have hc : Continuous (balancedC m x) := continuous_const.mul
    (poissonP_continuous (by rw [norm_neg]; exact poleAt_internal hx))
  unfold tail
  fun_prop

theorem tail_int (ν : Measure Circle) [ν.IsHaarMeasure] (m : ℕ) (hx : 0 ≤ x) :
    Integrable (tail m x) ν :=
  (tail_cont m hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The same squared moment controls all the fixed-aperture tails. -/
theorem tail_mass (hν : ν.real univ = 2 * π) (m : ℕ) (hx : 0 ≤ x) :
    (∫ z, tail m x z ∂ν) = 2 * (m + 1 : ℝ) * width x := by
  have ha := poleAt_internal hx
  have hb : ‖-poleAt x‖ < 1 := by rwa [norm_neg]
  have h (a : ℂ) (h : ‖a‖ < 1) (w : Circle) :
      Integrable (fun z => poissonP a z * dist z w ^ 2) ν := by
    have hc := (poissonP_continuous h).mul (show Continuous (fun z => dist z w ^ 2) by fun_prop)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₁ := poissonP_square hν ha 1
  have h₂ := poissonP_square hν hb (-1)
  rw [integral_law ν (poissonP_continuous ha).measurable (fun z => (poissonP_pos ha z).le),
    Circle.coe_one, map_one, mul_one, Complex.conj_re] at h₁
  rw [integral_law ν (poissonP_continuous hb).measurable (fun z => (poissonP_pos hb z).le),
    Circle.coe_neg, Circle.coe_one, map_neg, map_neg, map_one, neg_mul_neg, mul_one,
    Complex.conj_re] at h₂
  simp only [smul_eq_mul] at h₁ h₂
  simp only [tail, balancedA, balancedC, mul_assoc (m : ℝ)]
  rw [integral_add (h _ ha 1) ((h _ hb (-1)).const_mul _), integral_const_mul, h₁, h₂]
  rw [show 2 - 2 * (poleAt x).re = 2 * width x by linarith only [poleAt_re x]]
  ring

theorem pool_int (ν : Measure Circle) [ν.IsHaarMeasure] (m : ℕ) (hx : 0 ≤ x) :
    Integrable (balancedPool m x) ν :=
  (pool_continuous m (poleAt_internal hx) (by rw [norm_neg]; exact poleAt_internal hx))
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem error_int (m : ℕ) (hx : 0 ≤ x) (hi : Integrable s ν) (r : ℝ) :
    Integrable (error m x r s) ν :=
  (hi.sub (pool_int ν m hx)).abs.add ((tail_int ν m hx).const_mul _)

theorem error_zero (m : ℕ) {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    {s : ℕ → Circle → ℝ} (hi : ∀ᶠ k in atTop, Integrable (s k) ν)
    (hν : ν.real univ = 2 * π)
    (hs : Tendsto (fun k => ∫ z, |s k z - balancedPool m (x k) z| ∂ν) atTop (𝓝 0)) (r : ℝ) :
    Tendsto (fun k => ∫ z, error m (x k) r (s k) z ∂ν) atTop (𝓝 0) := by
  have hd := width_zero.comp hx
  have ht := hs.add ((hd.const_mul (2 * (m + 1 : ℝ))).const_mul (1 + (r ^ 2)⁻¹))
  rw [mul_zero, mul_zero, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hi, hx.eventually_ge_atTop 0] with k hk hx'
  unfold error
  have hh : Integrable (fun z => |s k z - balancedPool m (x k) z|) ν :=
    (hk.sub (pool_int ν m hx')).abs
  rw [integral_add hh ((tail_int ν m hx').const_mul _),
    integral_const_mul, tail_mass hν m hx']
  rfl

end Thermal.Stability.Rate.Leading.Belt
