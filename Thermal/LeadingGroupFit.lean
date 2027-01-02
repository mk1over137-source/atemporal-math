/-
Copyright (c) 2026–2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCoercive

@[expose] public section

/-!
# Fitting both groups uniformly on an interior interval
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

open Mobius

variable {n m : ℕ} {ν : Measure Circle} [ν.IsHaarMeasure] {l r : ℝ}

/-- Retain the entropy term in the centred estimate after applying the disk map. -/
theorem group_fit_compact (hν : ν.real Set.univ = 2 * π) (hn : 0 < n) (hl : 0 < l) (hr : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ γ ∈ Icc l r, ∀ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
      CircleData ν P ρ → deficit ν γ P ρ < c →
      ∃ b : ℂ, ‖b‖ < 1 ∧
        0 ≤ relative ν ρ (fun z => n * poissonP b z) ∧
        c * relative ν ρ (fun z => n * poissonP b z) ≤ deficit ν γ P ρ ∧
        (∫ z, |ρ z - n * poissonP b z| ∂ν) ^ 2 ≤
          4 * n * relative ν ρ (fun z => n * poissonP b z) := by
  obtain ⟨c, hc, h⟩ := coercive_compact hν hl hr hn
  refine ⟨c, hc, ?_⟩
  intro γ hi P ρ d hd
  have hγ := hl.trans_le hi.1
  have hg := hi.2.trans_lt hr
  let _ := Weighted.haar_nullSingleton ν
  obtain ⟨b, hb, he⟩ := exists_density_center (d.density_integrable hn) d.h0
  obtain ⟨d', heq⟩ := d.move hn γ hb
  have hz := (moved_moment hb ρ ν).trans he
  simp only [Complex.real_smul] at hz
  have h₁ := h γ hi _ _ d' (by simp [circleModes, hz]) (heq.trans_lt hd)
  have hj := (d'.nonneg hν hγ hg hn).trans (d'.upper hν hγ hg hn)
  refine ⟨b, hb, ?_, ?_, fit_pinsker hν hn hb (profile_of_law hn d) d.mass_eq⟩
  · rw [relative_fit hn hb (profile_of_law hn d) d.mass_eq]
    exact d'.marginal_nonneg hν hn
  rw [relative_fit hn hb (profile_of_law hn d) d.mass_eq]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hj) hc.le).trans (h₁.trans_eq heq)

private theorem near_fit_compact (hν : ν.real Set.univ = 2 * π) (hn : 0 < n) (hl : 0 < l) (hr : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ γ ∈ Icc l r, ∀ (P : (Fin n → Circle) → ℝ) (u : Circle → ℝ) (α : ℂ),
      CircleData ν P u → ‖α‖ < 1 →
      (∫ z, |u z - n * poissonP α z| ∂ν) ≤ 1 / 4 → deficit ν γ P u < c / 64 →
      ∃ a : ℂ, ‖a‖ < 1 ∧ ‖pole α a‖ ≤ 1 / 2 ∧
        0 ≤ relative ν u (fun z => n * poissonP a z) ∧
        c * relative ν u (fun z => n * poissonP a z) ≤ deficit ν γ P u := by
  obtain ⟨c, hc, h⟩ := group_fit_compact hν hn hl hr
  refine ⟨c, hc, ?_⟩
  intro γ hi P u α d hα hx hf
  obtain ⟨a, ha, hr, he, hy⟩ := h γ hi P u d (by linarith only [hc, hf])
  refine ⟨a, ha, fit_half hν hn hα ha (profile_of_law hn d).mass hx hy ?_, hr, he⟩
  apply le_of_mul_le_mul_left _ hc
  linarith only [hf, he]

/-- Fit the singleton and the complementary density at the current parameter. -/
theorem fit_groups_compact (hν : ν.real Set.univ = 2 * π) (hm : 0 < m) (hl : 0 < l) (hr : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ γ ∈ Icc l r, ∀ (P : (Fin 1 → Circle) → ℝ) (Q : (Fin m → Circle) → ℝ)
      (u v w : Circle → ℝ) (α β : ℂ),
      CircleData ν P v → CircleData ν Q w → (∀ᵐ z ∂ν, u z = v z + w z) →
      ‖α‖ < 1 → ‖β‖ < 1 →
      (∫ z, |v z - poissonP α z| ∂ν) ≤ 1 / 4 →
      (∫ z, |w z - m * poissonP β z| ∂ν) ≤ 1 / 4 →
      deficit ν γ P v + deficit ν γ Q w < c / 64 →
      ∃ (H : ℝ) (a b : ℂ), 0 ≤ H ∧ H ≤ 1 / 64 ∧ ‖a‖ < 1 ∧ ‖b‖ < 1 ∧
        ‖pole α a‖ ≤ 1 / 2 ∧ ‖pole β b‖ ≤ 1 / 2 ∧ pairFit ν m u a b H ∧
        c * H ≤ deficit ν γ P v + deficit ν γ Q w ∧
        relative ν v (poissonP a) + relative ν w (fun z => m * poissonP b z) = H := by
  obtain ⟨c₁, h₁, f⟩ := near_fit_compact hν Nat.one_pos hl hr
  obtain ⟨c₂, h₂, g⟩ := near_fit_compact hν hm hl hr
  refine ⟨min c₁ c₂, lt_min h₁ h₂, ?_⟩
  intro γ hi P Q u v w α β d e hu hα hβ hv hw h
  have hp := d.nonneg hν (hl.trans_le hi.1) (hi.2.trans_lt hr) Nat.one_pos
  have hq := e.nonneg hν (hl.trans_le hi.1) (hi.2.trans_lt hr) hm
  have hv' : deficit ν γ P v < c₁ / 64 := by
    linarith only [h, hq, min_le_left c₁ c₂]
  have hw' : deficit ν γ Q w < c₂ / 64 := by
    linarith only [h, hp, min_le_right c₁ c₂]
  obtain ⟨a, ha, ha', p, r⟩ := f γ hi P v α d hα (by simpa using hv) hv'
  obtain ⟨b, hb, hb', q, s⟩ := g γ hi Q w β e hβ hw hw'
  simp only [Nat.cast_one, one_mul] at p r
  obtain ⟨hl, he⟩ := combine_fit h₁ h₂ h p q r s
  refine ⟨_, a, b, add_nonneg p q, hl, ha, hb, ha', hb', ?_, he, rfl⟩
  exact ⟨v, w, profile_of_law Nat.one_pos d, profile_of_law hm e, by simpa using d.mass_eq,
    e.mass_eq, hu, le_rfl⟩

end Thermal.Stability.Rate.Leading
