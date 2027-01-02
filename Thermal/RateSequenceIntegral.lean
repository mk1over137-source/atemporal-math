/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateSignedTransfer

@[expose] public section

/-!
# A fixed count determines the expected count
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

open Cutoff

variable {ν : Measure Circle} {n k : ℕ} {P : (Fin n → Circle) → ℝ} {ρ : Circle → ℝ}

theorem count_indicator (I : Set Circle) (x : Fin n → Circle) :
    (∑ i, I.indicator (fun _ => (1 : ℝ)) (x i)) = ((occupants I x).card : ℝ) := by
  classical
  simp [Set.indicator, occupants]

theorem mass_of_count (hn : 0 < n) (d : CircleData ν P ρ) (t : ℝ)
    (hs : ∀ᵐ x ∂configBase ν n, P x ≠ 0 → x ∈ countSet n k (Metric.ball 1 t)) :
    localMass ν ρ t 1 = k := by
  let I : Set Circle := Metric.ball 1 t
  let f := I.indicator (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator measurableSet_ball
  have he : (fun z => ρ z * f z) = fun z => if dist 1 z < t then ρ z else 0 := by
    funext z
    simp [f, I, Set.indicator, Metric.mem_ball, dist_comm z 1]
  have hi : Integrable (fun z => ρ z * f z) ν := by
    rw [he]
    exact local_integrable (d.density_integrable hn) _ _
  obtain ⟨-, hu⟩ := d.hm.integrate d.hP d.hp d.hρ d.h0 hf hi
  rw [he] at hu
  have hc : (fun x => P x * ∑ i, f (x i)) =ᵐ[configBase ν n] fun x => P x * (k : ℝ) := by
    filter_upwards [hs] with x hx
    by_cases hp : P x = 0
    · simp [hp]
    have ha : (occupants I x).card = k := hx hp
    rw [show (∑ i, f (x i)) = _ from count_indicator I x, ha]
  rw [localMass, ← hu, integral_congr_ae hc, integral_mul_const, d.h1, one_mul]
end Thermal.Stability.Rate
