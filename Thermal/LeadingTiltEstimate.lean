/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTiltedEvent

@[expose] public section

/-!
# A tilt estimate with an arbitrary multiple of the fit cost
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {a ε K : ℝ}

/-- The same estimate serves for every measurable event. Only the two
explicit masses on the right depend on the event. -/
theorem selected_tilt (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (ha : 0 < a) (hk : 1 < K) (he : 0 < ε) :
    ∃ A > (0 : ℝ), ∀ {γ c L R : ℝ} {w : Window m}, Selected ν γ c L w →
      a ≤ γ → γ ≤ 1 → 1 ≤ R → (∀ z, w.σ z ≤ R * balancedPool m w.x z) →
      ∀ E : Set (Fin (m + 1) → Circle), MeasurableSet E →
      (∫ y in E, balancedW ν m γ w.x w.ρ y ∂configBase ν (m + 1)) ≤
        (K * R) ^ (m + 1) *
          (∫ y in E, balancedW ν m γ w.x (balancedPool m w.x) y ∂configBase ν (m + 1)) +
          (A * unitMass ν m w.x E + ε * (w.H + w.p)) := by
  obtain ⟨B, hB, h⟩ := overflow hν hm hk
  let N := ((m + 1 : ℕ) : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos m)
  let r := N * (B * N ^ (m + 1 - 1))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨A, hA, price⟩ := small_product_price m ha (div_pos he hr)
  refine ⟨A, hA, ?_⟩
  intro γ c L R w s hγ hg hR hσ E hE
  obtain ⟨U, hU, hu, hu'⟩ := h s
  have d := profile_of_law (Nat.succ_pos m) s.data
  have hd := ha.le.trans hγ
  obtain ⟨F, hF, sub, bad, h₁⟩ := tilt_restrict d s.hx hd hg hE hU (one_le_mul_of_one_le_of_one_le
    hk.le hR) fun z hz => (hu' z hz).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hσ z) (zero_le_one.trans hk.le))
  have h₂ := tilted_product_bound d s.hx hd hg hF (price hγ hg d.nn)
  have h₃ := setIntegral_mono_set (unitW_int ν m s.hx).integrableOn
    (ae_of_all _ (unitW_nonneg ν m _)) (show F ≤ᵐ[configBase ν (m + 1)] E from
      ae_of_all _ fun _ h => sub h)
  have h₄ := miss_integral (I := fun _ => U) (f := fun _ => w.ρ) hF bad
    (fun _ => hU) (fun _ => d.nn) (fun _ => d.mass) (fun _ => s.data.mass_eq.le) (fun _ => hu)
  refine h₁.trans (add_le_add le_rfl (h₂.trans (add_le_add (mul_le_mul_of_nonneg_left h₃ hA.le)
    ((mul_le_mul_of_nonneg_left h₄ (div_pos he hr).le).trans_eq ?_))))
  change ε / r * (N * (B * (w.H + w.p) * N ^ (m + 1 - 1))) = _
  rw [div_mul_eq_mul_div, div_eq_iff hr.ne']
  unfold r
  ring

end Thermal.Stability.Rate.Leading
