/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingExcluded

@[expose] public section

/-!
# First-order inequality including the entropy of the omitted mass
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ}
  {γ T p L : ℝ} {u ρ σ : Circle → ℝ} {P : (Fin n → Circle) → ℝ}
  {G : Set Circle} {E : Set (Fin n → Circle)}

theorem exclusion_price (hν : ν.real univ = 2 * π) (hn : 0 < n)
    (hγ : 0 < γ) (hg : γ < 1) (d : CircleData ν P ρ) (hs : deficit ν γ P ρ ≤ T)
    (hm : MeasurableSet E) (he : (∫ y in E, P y ∂configBase ν n) = p)
    (hp : 0 ≤ p) (hq : p < 1) (du : CircleData ν (retained p E P) u)
    (hG : MeasurableSet G) (ho : ∀ᵐ z ∂ν, z ∈ G → u z = 0)
    (a : Profile ν σ) (hσ : (∫ z, σ z ∂ν) = n)
    (ht : ∀ᵐ z ∂ν, |circlePotential ν u z - circlePotential ν σ z| ≤ L) :
    deficit ν γ (retained p E P) u - deficit ν γ P ρ + (1 - γ) * (∫ z in G, ρ z ∂ν) ≤
      exp T * (∫ y in E, weight ν γ σ ρ y ∂configBase ν n) +
      p * (priceRemainder p T + γ * (4 * n * L)) := by
  rcases hp.eq_or_lt with h | h
  · rw [retained, ite_eq_left h.symm] at du ⊢
    have e := same_intensity du d
    rw [deficit_intensity γ P e, omitted_null e hG ho, ← h]
    simpa using mul_nonneg (exp_pos T).le
      (show 0 ≤ ∫ y in E, weight ν γ σ ρ y ∂configBase ν n from
        integral_nonneg (weight_nonneg ν γ σ d.h0))
  obtain ⟨f, v, df, dv, -, r, s, hmix⟩ := conditional_deficit γ hn d hm he h hq
  rw [retained, ite_eq_right h.ne'] at du ⊢
  have e := same_intensity du df
  rw [deficit_intensity γ _ e]
  rw [potential_same e] at ht
  have hE : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => ν), 0 < p⁻¹ * E.indicator P x → x ∈ E := by
    refine ae_of_all _ fun x hx => ?_
    by_contra he'
    simp [he'] at hx
  have b := profile_of_law hn df
  have c := profile_of_law hn dv
  have i := d.density_integrable hn
  obtain ⟨hz, hGibbs⟩ := gibbs_restricted hn hγ.le hg.le dv a s i hm hE
  have hD := difference_change b a c df.mass_eq hσ dv.mass_eq ht
  have hcost := hGibbs.trans (add_le_add_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hD hγ.le) _) _)
  have hzero := omitted_mass r b i (df.mass_eq.trans d.mass_eq.symm) hG
    ((ho.and e).mono fun _ hz' hy => hz'.2.symm.trans (hz'.1 hy))
  exact sharp_balance h hq hz hs hg.le (dv.nonneg hν hγ hg hn)
    (s.nonneg c i (dv.mass_eq.trans d.mass_eq.symm)) hzero hmix hcost

end Thermal.Stability.Rate.Leading
