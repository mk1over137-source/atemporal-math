/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingSelected
public import Thermal.LeadingTrialScale

@[expose] public section

/-!
# Data at a selected cut in the comparison frame
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

open Mobius

/-- A density in the balanced frame, the chosen cut and its fit. -/
structure Window (m : ℕ) where
  /-- Full joint density in the balanced frame. -/
  P : (Fin (m + 1) → Circle) → ℝ
  /-- Summed intensity. -/
  ρ : Circle → ℝ
  /-- Summed intensity conditional on the main event. -/
  u : Circle → ℝ
  /-- Logarithmic depth of the pair. -/
  x : ℝ
  /-- Aperture of the singleton cap. -/
  t : ℝ
  /-- Probability of exceptional occupation. -/
  p : ℝ
  /-- Total conditional fit entropy. -/
  H : ℝ
  /-- Fitted singleton centre. -/
  a : ℂ
  /-- Fitted heavy centre. -/
  b : ℂ

variable {m : ℕ} {ν : Measure Circle} {γ c L : ℝ}

/-- Open singleton cap. -/
def Window.I (w : Window m) := Metric.ball (1 : Circle) w.t
/-- Event with singleton count different from one. -/
def Window.E (w : Window m) := badCount (m + 1) w.I
/-- Law conditioned on the prescribed occupation. -/
def Window.Q (w : Window m) := retained w.p w.E w.P
/-- Intensity of the fitted Poisson pair. -/
def Window.σ (w : Window m) := pool m w.a w.b
/-- Shortfall from the threshold in this frame. -/
def Window.gap (w : Window m) (ν : Measure Circle) (γ : ℝ) :=
  threshold (m + 1) γ - deficit ν γ w.P w.ρ

theorem Window.meas (w : Window m) : MeasurableSet w.E :=
  measurable_badCount _ Metric.isOpen_ball.measurableSet

/-- All estimates use the same cut and the same centres. -/
structure Selected (ν : Measure Circle) {m : ℕ} (γ c L : ℝ) (w : Window m) : Prop where
  data : CircleData ν w.P w.ρ
  sub : deficit ν γ w.P w.ρ ≤ threshold (m + 1) γ
  hx : 0 ≤ w.x
  ht : w.t ∈ Icc (3 / 4) (5 / 4)
  mass : (∫ y in w.E, w.P y ∂configBase ν (m + 1)) = w.p
  hp : 0 ≤ w.p
  hq : w.p ≤ 1 / 2
  law : CircleData ν w.Q w.u
  hh : 0 ≤ w.H
  small : w.H ≤ 1 / 64
  ha : ‖w.a‖ < 1
  hb : ‖w.b‖ < 1
  left : ‖pole (-south (width w.x)) w.a‖ ≤ 1 / 2
  right : ‖pole (south (width w.x)) w.b‖ ≤ 1 / 2
  fit : pairFit ν m w.u w.a w.b w.H
  ent : relative ν (w.I.indicator w.u) (poissonP w.a) +
    relative ν (w.Iᶜ.indicator w.u) (fun z => m * poissonP w.b z) = w.H
  axis : threshold (m + 1) γ ≤ deficit ν γ w.Q w.u + axisCharge m 1 * axisMoment ν w.ρ
  price : threshold (m + 1) γ + c * w.H ≤ deficit ν γ w.Q w.u + L * (width w.x + w.p)

variable {w : Window m}

theorem Selected.density [ν.IsHaarMeasure] (s : Selected ν γ c L w) :
    ∀ᵐ z ∂ν, (1 - w.p) * w.u z ≤ w.ρ z :=
  retained_le (Nat.succ_pos m) s.data w.meas s.mass s.hp (by linarith only [s.hq]) s.law

theorem Selected.entropy (s : Selected ν γ c L w) (hm : 0 < m) :
    relative ν w.u w.σ ≤ w.H :=
  s.fit.entropy hm s.ha s.hb (profile_of_law (Nat.succ_pos m) s.law)

end Thermal.Stability.Rate.Leading
