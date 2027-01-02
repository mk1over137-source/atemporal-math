/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateBudget
public import Thermal.RateCondition

@[expose] public section

/-!
# Cost of a count error on an arbitrary measurable event

Reserve the fraction 1 − p of the exceptional law's contribution for
Gibbs comparison. Keep the same factor on the main conditional deficit.
This avoids bounding the signed energy of the exceptional law by itself.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {u v σ w : Circle → ℝ}
  {p γ A L M Z : ℝ}

/-- Compare one pairing using a bounded difference of potentials. -/
theorem pairing_change (a : Profile ν u) (b : Profile ν σ) (c : Profile ν w)
    (h : ∀ᵐ z ∂ν, |circlePotential ν u z - circlePotential ν σ z| ≤ L) :
    |pairing ν w u - pairing ν w σ| ≤ (∫ z, w z ∂ν) * L := by
  have he (z) : w z * circlePotential ν u z - w z * circlePotential ν σ z =
      w z * (circlePotential ν u z - circlePotential ν σ z) := (mul_sub _ _ _).symm
  rw [pairing, pairing, ← integral_sub (c.pair_integrable a) (c.pair_integrable b),
    ← Real.norm_eq_abs, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (c.mass.mul_const L) ?_
  filter_upwards [h] with z hz
  rw [he, norm_mul, Real.norm_eq_abs (w z), abs_of_nonneg (c.nn z), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hz (c.nn z)

/-- The coefficient accounts for two copies of v and one of each other profile. -/
theorem difference_change (a : Profile ν u) (b : Profile ν σ) (c : Profile ν v)
    (hu : (∫ z, u z ∂ν) = M) (hs : (∫ z, σ z ∂ν) = M) (hv : (∫ z, v z ∂ν) = M)
    (h : ∀ᵐ z ∂ν, |circlePotential ν u z - circlePotential ν σ z| ≤ L) :
    differenceEnergy ν v σ ≤ differenceEnergy ν v u + 4 * M * L := by
  have h₁ := (abs_le.mp (pairing_change a b a h)).1
  have h₂ := (abs_le.mp (pairing_change a b b h)).1
  have h₃ := (abs_le.mp (pairing_change a b c h)).2
  rw [hu, pairing_comm a b] at h₁
  rw [hs] at h₂
  rw [hv] at h₃
  unfold differenceEnergy
  linarith only [h₁, h₂, h₃]

private theorem balance_cost {F G R H J B C : ℝ} (hp : 0 < p) (hq : p < 1)
    (hg : γ ≤ 1) (hR : 0 ≤ R) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (he : F = (1 - p) * G + p * R - binEntropy p + γ * p * (1 - p) * B +
      (1 - γ) * ((1 - p) * H + p * J))
    (hc : -log Z ≤ R + γ * (B + C) + (1 - γ) * J) :
    (1 - p) * (G - p * log Z) ≤ F + binEntropy p + γ * C * p * (1 - p) := by
  have ha := sub_nonneg.mpr hq.le
  have hb := sub_nonneg.mpr hg
  have h := mul_le_mul_of_nonneg_left hc (mul_nonneg hp.le ha)
  linarith only [he, h, mul_nonneg (sq_nonneg p) hR,
    mul_nonneg hb (mul_nonneg ha hH), mul_nonneg hb (mul_nonneg (sq_nonneg p) hJ)]

private theorem recover_cost {F G C : ℝ} (hp : 0 < p) (hq : p ≤ 1 / 2)
    (hz : 0 < Z) (hF : 0 ≤ F) (hf : F ≤ A)
    (h : (1 - p) * (G - p * log Z) ≤ F + binEntropy p + C * p * (1 - p)) :
    G + p * log (p / Z) ≤ F + (1 + 2 * (A + log 2) + C) * p := by
  have ht : 0 < 1 - p := by linarith only [hq]
  have hb : binEntropy p ≤ -p * log p + p := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
    linarith only [self_sub_one_le_mul_log ht.le]
  have hl : 0 ≤ A + log 2 := add_nonneg (hF.trans hf) (log_nonneg (by norm_num))
  have hi : p * (F + binEntropy p) ≤ 2 * p * (1 - p) * (A + log 2) := by
    apply (mul_le_mul_of_nonneg_left (add_le_add hf binEntropy_le_log_two) hp.le).trans
    exact mul_le_mul_of_nonneg_right
      (by nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hq)]) hl
  rw [log_div hp.ne' hz.ne']
  apply le_of_mul_le_mul_left _ ht
  linarith only [h, hi, mul_le_mul_of_nonneg_left hb ht.le]

variable {n : ℕ} {P : (Fin n → Circle) → ℝ} {ρ : Circle → ℝ}

/-- Cost of an exceptional event. First take the two conditional densities.
Then any comparison profile of the prescribed mass with the stated potential
control gives a bound. The leading coefficient of p log(p/Z) is one. -/
theorem event_price (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    (hγ : 0 < γ) (hg : γ < 1) (d : CircleData ν P ρ) (hF : deficit ν γ P ρ ≤ A)
    {E : Set (Fin n → Circle)} (hm : MeasurableSet E)
    (he : (∫ x in E, P x ∂Measure.pi (fun _ => ν)) = p) (hp : 0 < p) (hq : p ≤ 1 / 2) :
    let Q x := (1 - p)⁻¹ * Eᶜ.indicator P x
    let T x := p⁻¹ * E.indicator P x
    ∃ u v : Circle → ℝ, CircleData ν Q u ∧ CircleData ν T v ∧ ρ = mix p u v ∧
      ∀ (σ : Circle → ℝ) (L : ℝ), Profile ν σ → (∫ z, σ z ∂ν) = n →
        (∀ᵐ z ∂ν, |circlePotential ν u z - circlePotential ν σ z| ≤ L) →
        let Z := ∫ x in E, weight ν γ σ ρ x ∂Measure.pi (fun _ => ν)
        0 < Z ∧ deficit ν γ Q u + p * log (p / Z) ≤
          deficit ν γ P ρ + (1 + 2 * (A + log 2) + 4 * γ * n * L) * p := by
  have ht : p < 1 := by linarith only [hq]
  obtain ⟨u, v, hu, hv, hρ, r, s, hmix⟩ := conditional_deficit γ hn d hm he hp ht
  refine ⟨u, v, hu, hv, hρ, ?_⟩
  intro σ L a hσ h
  have hE : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => ν), 0 < p⁻¹ * E.indicator P x → x ∈ E := by
    refine ae_of_all _ fun x hx => ?_
    by_contra ho
    simp [ho] at hx
  have b := profile_of_law hn hu
  have c := profile_of_law hn hv
  have i := d.density_integrable hn
  obtain ⟨hz, hG⟩ := gibbs_restricted hn hγ.le hg.le hv a s i hm hE
  have hD := difference_change b a c hu.mass_eq hσ hv.mass_eq h
  have hG' := hG.trans (add_le_add_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hD hγ.le) _) _)
  have hcost := balance_cost hp ht hg.le (hv.nonneg hν hγ hg hn)
    (r.nonneg b i (hu.mass_eq.trans d.mass_eq.symm))
    (s.nonneg c i (hv.mass_eq.trans d.mass_eq.symm)) hmix hG'
  refine ⟨hz, ?_⟩
  rw [show 4 * γ * n * L = γ * (4 * n * L) by ring]
  exact recover_cost hp hq hz (d.nonneg hν hγ hg hn) hF hcost

end Thermal.Stability.Rate
