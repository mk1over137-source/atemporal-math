/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateMoment
public import Thermal.RateEntropy

@[expose] public section

/-!
# Entropy from one or two retained pieces

A single positive test function handles overlap and any leftover mass.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius

variable {ν : Measure Circle} [ν.IsHaarMeasure] {a b : ℂ}
  {f g ρ : Circle → ℝ} {C D : ℝ}

private theorem log_test {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * log y + x ≤ x * log x + y := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, hy.le]
  have hh := sqrt_gap_le h.le hy
  rw [log_div h.ne' hy.ne'] at hh
  linarith only [sq_nonneg (√x - √y), hh]

/-- Relative to normalized Haar measure, a probability density below
C times the Poisson law loses at most (C-1) log 4 from its entropy. -/
theorem kernel_probability (ha : ‖a‖ < 1) (u : Profile ν f)
    (hu : (∫ z, f z ∂ν) = 1) (h : ∀ᵐ z ∂ν, f z ≤ C * K a z / ν.real Set.univ) :
    -log (1 - ‖a‖ ^ 2) - (C - 1) * log 4 ≤
      (∫ z, f z * log (f z) ∂ν) + log (ν.real Set.univ) := by
  have hp : 0 < ν.real Set.univ := measureReal_univ_pos
  have h' : ∀ᵐ z ∂ν, f z ≤ C / ν.real Set.univ * K a z := by
    simpa only [div_mul_eq_mul_div] using h
  have h₁ := kernel_piece ha u.mass h'
  rw [hu, one_mul, div_mul_cancel₀ _ hp.ne'] at h₁
  let M := ν.real Set.univ
  have he (z : Circle) : f z * log (K a z) - f z * log M + f z ≤
      f z * log (f z) + K a z / M := by
    have he := log_test (u.nn z) (div_pos (K_pos ha z) hp)
    rwa [log_div (K_pos ha z).ne' hp.ne', mul_sub] at he
  have h₂ := integral_mono (((log_K_integrable ha u.mass).sub (u.mass.mul_const
    (log M))).add u.mass) (u.ent.add ((K_int ν ha).div_const M)) he
  simp only [Pi.add_apply, Pi.sub_apply] at h₂
  unfold M at h₂
  rw [integral_add ((log_K_integrable ha u.mass).sub' (u.mass.mul_const _)) u.mass,
    integral_sub (log_K_integrable ha u.mass) (u.mass.mul_const _),
    integral_add u.ent ((K_int ν ha).div_const _), integral_mul_const,
    integral_div, kernel_mass ν ha, hu, div_self hp.ne'] at h₂
  linarith only [h₁, h₂]

private theorem pair_test {u v r t s : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u + v ≤ r) (ht : 0 < t) (hs : 0 < s) :
    u * log t + v * log s ≤ r * log r + (1 + t + s) := by
  have h₀ : 0 ≤ r := (add_nonneg hu hv).trans h
  have h₁ : 0 ≤ log (1 + t + s) := log_nonneg (by linarith)
  have h₂ := log_test h₀ (show 0 < 1 + t + s by positivity)
  calc
    _ ≤ u * log (1 + t + s) + v * log (1 + t + s) :=
      add_le_add (mul_le_mul_of_nonneg_left (log_le_log ht (by linarith)) hu)
        (mul_le_mul_of_nonneg_left (log_le_log hs (by linarith)) hv)
    _ = (u + v) * log (1 + t + s) := (add_mul _ _ _).symm
    _ ≤ r * log (1 + t + s) := mul_le_mul_of_nonneg_right h h₁
    _ ≤ _ := (le_add_of_nonneg_right h₀).trans h₂

/-- Two pieces may overlap spatially. Only their sum has to fit below the
total density. No hypothesis on the support of the residual is needed. -/
theorem two_pieces (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (d : Profile ν ρ)
    (hf : Integrable f ν) (hg : Integrable g ν)
    (h : ∀ᵐ z ∂ν, 0 ≤ f z ∧ 0 ≤ g z ∧ f z + g z ≤ ρ z) :
    (∫ z, f z * log (K a z) ∂ν) + (∫ z, g z * log (K b z) ∂ν) ≤
      (∫ z, ρ z * log (ρ z) ∂ν) + 3 * ν.real Set.univ := by
  have hi : Integrable (fun z : Circle => 1 + K a z) ν :=
    (integrable_const (1 : ℝ)).add (K_int ν ha)
  have hj : Integrable (fun z : Circle => 1 + K a z + K b z) ν := hi.add (K_int ν hb)
  have ht : (∫ z, f z * log (K a z) + g z * log (K b z) ∂ν) ≤
      ∫ z, ρ z * log (ρ z) + (1 + K a z + K b z) ∂ν := by
    apply integral_mono_ae ((log_K_integrable ha hf).add (log_K_integrable hb hg))
      (d.ent.add hj)
    filter_upwards [h] with z hz
    exact pair_test hz.1 hz.2.1 hz.2.2 (K_pos ha z) (K_pos hb z)
  rw [integral_add (log_K_integrable ha hf) (log_K_integrable hb hg),
    integral_add d.ent hj, integral_add hi (K_int ν hb),
    integral_add (integrable_const _) (K_int ν ha), integral_const, smul_eq_mul,
    kernel_mass ν ha, kernel_mass ν hb] at ht
  linarith only [ht]

/-- A lower bound at the product of the two interior widths, with a
common retained mass and unequal domination constants. -/
theorem two_kernel_floor (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (d : Profile ν ρ)
    (hf : Integrable f ν) (hg : Integrable g ν)
    (h : ∀ᵐ z ∂ν, 0 ≤ f z ∧ 0 ≤ g z ∧ f z + g z ≤ ρ z)
    (hC : ∀ᵐ z ∂ν, f z ≤ C * K a z) (hD : ∀ᵐ z ∂ν, g z ≤ D * K b z)
    {m : ℝ} (hm : m ≤ ∫ z, f z ∂ν) (hn : m ≤ ∫ z, g z ∂ν) :
    m * (-log ((1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2))) ≤
      (∫ z, ρ z * log (ρ z) ∂ν) + (3 + (C + D) * log 4) * ν.real Set.univ := by
  have hu := kernel_piece ha hf hC
  have hv := kernel_piece hb hg hD
  have hz := two_pieces ha hb d hf hg h
  have hf₀ := integral_nonneg_of_ae (h.mono fun _ hz => hz.1)
  have hg₀ := integral_nonneg_of_ae (h.mono fun _ hz => hz.2.1)
  have hl : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hs (a : ℂ) (ha : ‖a‖ < 1) : log (1 - ‖a‖ ^ 2) ≤ 0 :=
    log_nonpos (numerator ha).le (sub_le_self _ (sq_nonneg _))
  rw [log_mul (numerator ha).ne' (numerator hb).ne']
  linarith only [hu, hv, hz, mul_le_mul_of_nonpos_right hm (hs a ha),
    mul_le_mul_of_nonpos_right hn (hs b hb), mul_nonneg hf₀ hl, mul_nonneg hg₀ hl]

end Thermal.Stability.Rate
