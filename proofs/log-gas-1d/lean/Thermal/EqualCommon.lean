/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
-/
import Thermal.EqualCommonMarginal
import Thermal.EqualAll

/-!
# Constructive attainment by a common pole at every allowed temperature
-/

open MeasureTheory Real Set Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Mobius

variable {n : ℕ} {a : ℂ} {β γ : ℝ} {ν : Measure Circle} [ν.IsHaarMeasure] {ρ : Circle → ℝ}

private theorem singleton_density (γ : ℝ) (x : Fin 1 → Circle) :
    Sharp.P 1 γ x = exp (-log (2 * π)) := by
  have hd : chordProduct x = 1 := by
    refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j hj => ?_
    exact (Finset.mem_Ioi.mp hj).ne.elim (Subsingleton.elim i j)
  have hg : log (Gamma (1 + γ) / Gamma (1 + γ)) = 0 := by
    by_cases h : Gamma (1 + γ) = 0 <;> simp [h]
  rw [Sharp.P, hd, Real.one_rpow, mul_one, angleCost, Nat.cast_one, mul_one, pow_one,
    hg, add_zero, pow_one, rpow_def_of_pos two_pi_pos, ← exp_sub]
  congr 1
  ring

private theorem clip (hν : ν.real univ = 2 * π) (hn : 0 < n) (ha : ‖a‖ < 1)
    (he : ρ =ᵐ[ν] fun z => (n : ℝ) * K a z / (2 * π)) (hγ : 0 ≤ γ) (h : γ ≤ 1 ∨ n = 1) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let W := fun r => gibbsWeight r (chordProduct (n := n)) ρ (circlePotential ν ρ)
    (fun x => W γ x / ∫ y, W γ y ∂μ) =ᵐ[μ] fun x => W (min γ 1) x / ∫ y, W (min γ 1) y ∂μ := by
  rcases h with h | rfl
  · rw [min_eq_left h]
  have hr := le_min hγ zero_le_one
  refine (one_normalized hν hn ha he hγ).trans (EventuallyEq.trans ?_
    (one_normalized hν hn ha he hr).symm)
  exact ae_of_all _ fun x => by simp only [singleton_density]

omit [ν.IsHaarMeasure] in
private theorem normalized_data [SFinite ν] (n : ℕ) (hρ : Measurable ρ) (h0 : ∀ z, 0 ≤ ρ z)
    (γ : ℝ) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let W := gibbsWeight γ (chordProduct (n := n)) ρ (circlePotential ν ρ)
    let P := fun x => W x / ∫ y, W y ∂μ
    Measurable P ∧ (∀ x, 0 ≤ P x) := by
  let W := gibbsWeight γ (chordProduct (n := n)) ρ (circlePotential ν ρ)
  have hW (x : Fin n → Circle) : 0 ≤ W x := by
    refine mul_nonneg (rpow_nonneg (chordProduct_nonneg x) _) (Finset.prod_nonneg fun i _ => ?_)
    exact mul_nonneg (exp_pos _).le (rpow_nonneg (div_nonneg (h0 _) (Nat.cast_nonneg _)) _)
  have hw : Measurable W := by
    have hV := Poisson.measurable_circlePotential ν hρ
    unfold W gibbsWeight chordProduct
    fun_prop
  exact ⟨hw.div_const _, fun x => div_nonneg (hW x) (integral_nonneg hW)⟩

/-- The untruncated normalized Gibbs weight built from a single disk point attains the circle
bound exactly up to inverse temperature two, with the one-particle exception at all temperatures. -/
theorem one_attains_iff (hν : ν.real univ = 2 * π) (hβ : 0 < β) (hn : 0 < n) (ha : ‖a‖ < 1) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let ρ := fun z => (n : ℝ) * K a z / (2 * π)
    let W := gibbsWeight (β / 2) (chordProduct (n := n)) ρ (circlePotential ν ρ)
    let P := fun x => W x / ∫ y, W y ∂μ
    (((β / 2) * (∫ y, ρ y * circlePotential ν ρ y ∂ν) +
      (1 - β / 2) * (∫ y, ρ y * log (ρ y) ∂ν) - Cayley.cost n (β / 2) : ℝ) : EReal) =
      (β : EReal) * Extended.integral μ (fun x => P x * pairSum x) +
        Extended.integral μ (fun x => P x * log (P x)) ↔
      β / 2 ≤ 1 ∨ n = 1 := by
  let ρ := fun z => (n : ℝ) * K a z / (2 * π)
  have he : ρ =ᵐ[ν] fun z => (n : ℝ) * K a z / (2 * π) := EventuallyEq.rfl
  have hc : Continuous ρ := (continuous_const.mul (K_continuous ha)).div_const _
  have h0 (z : Circle) : 0 ≤ ρ z :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (K_pos ha z).le) two_pi_pos.le
  have hent : Integrable (fun z => ρ z * log⁺ (ρ z)) ν :=
    (hc.mul (continuous_posLog.comp hc)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hγ := (half_pos hβ).le
  obtain ⟨hP, hp⟩ := normalized_data (ν := ν) n hc.measurable h0 (β / 2)
  have h := circle_free_energy_eq_iff ν hν hβ hn hc.measurable h0 hP hp
    (one_marginal hν hn ha he hγ) (one_mass hν hn ha he hγ) hent
  refine h.trans ⟨fun h => h.1, fun hs => ⟨hs, ?_, clip hν hn ha he hγ hs⟩⟩
  exact ⟨fun _ => a, fun _ => ha, fun _ _ _ => rfl, by simp [ρ]⟩

end Thermal.Mobius
