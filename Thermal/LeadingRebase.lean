/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingFactors

@[expose] public section

/-!
# Changing the reference in a two-component entropy fit
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {m : ℕ} {ν : Measure Circle} {f r s : Circle → ℝ} {H R : ℝ}

theorem relative_rebase (d : Profile ν f) (cr : Continuous r) (hr : ∀ z, 0 < r z)
    (cs : Continuous s) (hs : ∀ z, 0 < s z) (hR : 0 < R) (h : ∀ z, r z ≤ R * s z) :
    relative ν f s ≤ relative ν f r + (∫ z, f z ∂ν) * log R := by
  have a := reference_continuous cr hr d.mass
  have b := reference_continuous cs hs d.mass
  have hc : (∫ z, f z * log (r z) ∂ν) ≤
      ∫ z, f z * log (s z) + f z * log R ∂ν := by
    refine integral_mono a.cross (b.cross.add (d.mass.mul_const _)) fun z => ?_
    have hz := log_le_log (hr z) (h z)
    rw [log_mul hR.ne' (hs z).ne', add_comm] at hz
    simpa only [mul_add] using mul_le_mul_of_nonneg_left hz (d.nn z)
  rw [integral_add b.cross (d.mass.mul_const _), integral_mul_const] at hc
  rw [(relative_eq d.nn (ae_of_all _ b.support) d.ent b.cross).2,
    (relative_eq d.nn (ae_of_all _ a.support) d.ent a.cross).2]
  linarith only [hc]

theorem nominal_fit {c L γ : ℝ} {w : Window m} (hm : 0 < m) (d : Selected ν γ c L w)
    (a : dominatedPair w R) (hR : 0 < R) (h : pairFit ν m f w.a w.b H) :
    pairFit ν m f (poleAt w.x) (-poleAt w.x) (H + ((m : ℝ) + 1) * log R) := by
  have h₁ := poleAt_internal d.hx
  have h₂ : ‖-poleAt w.x‖ < 1 := by rwa [norm_neg]
  obtain ⟨u, v, du, dv, hu, hv, hf, he⟩ := h
  refine ⟨u, v, du, dv, hu, hv, hf, ?_⟩
  have hl := relative_rebase du (poissonP_continuous d.ha) (poissonP_pos d.ha)
    (poissonP_continuous h₁) (poissonP_pos h₁) hR a.1
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr := relative_rebase (r := fun z => m * poissonP w.b z)
    (s := fun z => m * poissonP (-poleAt w.x) z) dv (continuous_const.mul (poissonP_continuous d.hb))
    (fun z => mul_pos hm' (poissonP_pos d.hb z))
    (continuous_const.mul (poissonP_continuous h₂)) (fun z => mul_pos hm' (poissonP_pos h₂ z))
    hR (fun z => by rw [mul_left_comm R]; exact mul_le_mul_of_nonneg_left (a.2 z) hm'.le)
  rw [hu] at hl
  rw [hv] at hr
  linarith only [hl, hr, he]

end Thermal.Stability.Rate.Leading
