/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.EqualModes
public import Thermal.EqualProfiles

@[expose] public section

/-!
# Fourier identification of extremizing marginals
-/

open MeasureTheory MvPolynomial Filter
open scoped ComplexConjugate Topology

noncomputable section

namespace Thermal.Mobius

variable {n : ℕ}

open Real Set Poisson

variable {ν : Measure Circle} [ν.IsHaarMeasure] {ρ : Circle → ℝ} {a : Fin n → ℂ}

private theorem determine {f g : Circle → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h₀ : ∀ z, 0 ≤ f z) (h₁ : ∀ z, 0 ≤ g z) (hi : Integrable f ν) (hj : Integrable g ν)
    (he : ∀ k : ℕ, (∫ z, (f z : ℂ) * (z : ℂ)^k ∂ν) =
      ∫ z, (g z : ℂ) * (z : ℂ)^k ∂ν) : f =ᵐ[ν] g := by
  let := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  let := isFiniteMeasure_withDensity_ofReal hj.hasFiniteIntegral
  have hm : ν.withDensity (fun z => ENNReal.ofReal (f z)) =
      ν.withDensity (fun z => ENNReal.ofReal (g z)) := by
    apply measure_ext
    intro k
    rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (h₀ _), ENNReal.toReal_ofReal (h₁ _),
      Complex.real_smul] using! he k
  have hh := (withDensity_eq_iff_of_sigmaFinite hf.ennreal_ofReal.aemeasurable
    hg.ennreal_ofReal.aemeasurable).mp hm
  exact hh.mono fun z hz => (ENNReal.ofReal_eq_ofReal_iff (h₀ z) (h₁ z)).mp hz

theorem profile_moment (hν : ν.real univ = 2 * π) (ha : ∀ i, ‖a i‖ < 1) (k : ℕ) :
    (∫ z, (↑((∑ i, K (a i) z) / (2 * π)) : ℂ) * (z : ℂ)^k ∂ν) =
      ∑ i, conj (a i) ^ k := by
  have hi (i) : Integrable (fun z => K (a i) z • (z:ℂ)^k) ν :=
    ((K_continuous (ha i)).smul (by fun_prop : Continuous fun z : Circle => (z:ℂ)^k)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (z : Circle) : (↑((∑ i, K (a i) z) / (2 * π)) : ℂ) * (z : ℂ)^k =
      (∑ i, K (a i) z • (z:ℂ)^k) / ↑(2 * π : ℝ) := by
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sum,
      div_mul_eq_mul_div, Finset.sum_mul]
  simp_rw [he]
  rw [integral_div, integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [fun i => kernel_moment ν hν (ha i) k, Complex.real_smul]
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ (by exact_mod_cast two_pi_pos.ne')]

theorem profile_modes (hν : ν.real univ = 2 * π) (ha : ∀ i, ‖a i‖ < 1)
    (he : ρ =ᵐ[ν] fun z => (∑ i, K (a i) z) / (2 * π)) (k : ℕ) :
    circleModes ν ρ k = (∑ i, a i ^ (k+1)) / ((k:ℂ)+1) := by
  unfold circleModes
  rw [integral_congr_ae (he.mono fun z hz => congrArg
    (fun x : ℝ => (x:ℂ) * (z:ℂ) ^ (k+1)) hz), profile_moment hν ha]
  simp

theorem profile_of_modes (hν : ν.real univ = 2 * π) (ha : ∀ i, ‖a i‖ < 1)
    (hρ : Measurable ρ) (h0 : ∀ z, 0 ≤ ρ z) (hi : Integrable ρ ν)
    (hm : ∫ z, ρ z ∂ν = n)
    (he : ∀ k, circleModes ν ρ k = (∑ i, a i ^ (k+1)) / ((k:ℂ)+1)) :
    ρ =ᵐ[ν] fun z => (∑ i, K (a i) z) / (2 * π) := by
  have hc : Continuous (fun z => (∑ i, K (a i) z) / (2 * π)) :=
    (continuous_finsetSum _ fun i _ => K_continuous (ha i)).div_const _
  refine determine hρ hc.measurable h0 (fun z => div_nonneg
    (Finset.sum_nonneg fun i _ => (K_pos (ha i) z).le) two_pi_pos.le) hi
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
  intro k
  rw [profile_moment hν ha]
  cases k with
  | zero => simp [integral_complex_ofReal, hm]
  | succ k =>
    have hk : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h' := (div_left_inj₀ hk).mp (show conj (∫ z, (ρ z:ℂ) * (z:ℂ) ^ (k+1) ∂ν)
      / ((k:ℂ)+1) = _ from he k)
    simpa using congrArg (starRingEnd ℂ) h'

/-- The mode character recovered at positive time identifies the actual input
measure even for an initial density with no continuity assumption. -/
theorem of_gap (hν : ν.real univ = 2 * π) {γ : ℝ}
    (hγ : 0 < γ) (hg : γ ≤ 1) (hn : 0 < n)
    (hρ : Measurable ρ) (h0 : ∀ z, 0 ≤ ρ z) (hm : ∫ z, ρ z ∂ν = n)
    (hS : Integrable (fun z => ρ z * log (ρ z)) ν)
    (h : ZeroGap ν n γ (circleModes ν ρ)) : Profiles ν n γ ρ := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne (Nat.cast_ne_zero.mpr hn.ne'))
  have ht := Poisson.finite hi h0 hS
  have hp := fun s (hs : 0 < s) => p_positive ν h0 hn hm hs
  have hr := (zeroGap_iff_zeroRate ν hν hγ.le hg ht hp).mp h
  obtain ⟨a, ha, he, ht'⟩ := modes_of_zero ν hγ hg hn ht (hp 1 one_pos) hr
  exact ⟨a, ha, he, profile_of_modes hν ha hρ h0 hi hm ht'⟩

end Thermal.Mobius
