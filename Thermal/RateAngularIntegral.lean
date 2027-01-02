/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateAngularModel

@[expose] public section

/-!
# Transport of laws and intensity integrals
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Mobius
open scoped ComplexConjugate

/-- A change of frame preserving deficit and allowing fits to be returned. -/
def frameAction (T : Circle → Circle) : Prop :=
  Measurable T ∧ ∀ {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}
    {P : (Fin (m + 1) → Circle) → ℝ} {ρ : Circle → ℝ}, CircleData ν P ρ → ∀ γ : ℝ,
    ∃ Q v, CircleData ν Q v ∧ deficit ν γ Q v = deficit ν γ P ρ ∧ returnsFits ν P Q ∧
      ∀ f : Circle → ℝ, Measurable f →
        (∫ z, v z * f z ∂ν) = ∫ z, ρ z * f (T z) ∂ν

theorem frameAction.comp {S T : Circle → Circle} (hs : frameAction S) (ht : frameAction T) :
    frameAction (S ∘ T) := by
  refine ⟨hs.1.comp ht.1, ?_⟩
  intro ν _ m P ρ d γ
  obtain ⟨Q, v, dq, eq, rq, hq⟩ := ht.2 d γ
  obtain ⟨R, w, dr, er, rr, hr⟩ := hs.2 dq γ
  refine ⟨_, _, dr, er.trans eq, rq.trans rr, ?_⟩
  intro f hf
  exact (hr f hf).trans (hq (f ∘ S) (hf.comp hs.1))

theorem frameAction.shifted {u : ℂ} (hu : ‖u‖ < 1) : frameAction (shift hu) := by
  refine ⟨(shift_continuous hu).measurable, ?_⟩
  intro ν _ m P ρ d γ
  obtain ⟨dv, he⟩ := d.move (Nat.succ_pos m) γ hu
  refine ⟨_, _, dv, he, returnsFits.shift hu d.hP, ?_⟩
  intro f hf
  have hm : Measurable (fun z => movedDensity hu ρ z * f z) := dv.hρ.mul hf
  rw [(point_change ν hu).integral hm]
  apply integral_congr_ae
  filter_upwards with z
  rw [← mul_assoc, pull_density]

theorem frameAction.center {u : ℂ} (hu : ‖u‖ < 1) : frameAction (centerShift hu) :=
  frameAction.shifted (u := conj u) (by rwa [Complex.norm_conj])
end Thermal.Stability.Rate
