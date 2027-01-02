/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingHoleSelect

@[expose] public section

/-!
# Applying the single-group price to both retained laws
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Hole


variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}
  {δ g ε : ℝ} {γ x : ℕ → ℝ} {u : ℕ → Circle → ℝ}

theorem tail_controls (hν : ν.real univ = 2 * π) (m : ℕ) (hδ : 0 < δ)
    (hx : Tendsto x atTop atTop) :
    ∀ᶠ j in atTop,
      (∫ z in (northCap δ)ᶜ, balancedA (x j) z ∂ν) ≤
        2 * π * tailCoeff m δ * width (x j) ∧
      (∫ z in (southCap δ)ᶜ, balancedC m (x j) z ∂ν) ≤
        2 * π * tailCoeff m δ * width (x j) := by
  filter_upwards [hx.eventually (eventually_ge_atTop 0),
    (width_zero.comp hx).eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)]
    with j hj hj'
  exact tails hν m hδ hj hj'.le

theorem left_price (hν : ν.real univ = 2 * π) (hδ : 0 < δ)
    (hx : Tendsto x atTop atTop) (hg : 0 < g) (hg' : g < 1) (hγ : Tendsto γ atTop (𝓝 g))
    {f : ℕ → (Fin 1 → Circle) → ℝ}
    (hf : ∀ᶠ j in atTop, CircleData ν (f j) ((northCap δ).indicator (u j)))
    (hr : Tendsto (fun j => leftFit ν δ (x j) (u j)) atTop (𝓝 0)) (hε : 0 < ε) :
    ∀ᶠ j in atTop, γ j * (∫ z in (northCap δ)ᶜ, balancedA (x j) z ∂ν) ≤
      deficit ν (γ j) (f j) ((northCap δ).indicator (u j)) + ε * width (x j) := by
  have ha := (hx.eventually (eventually_ge_atTop 0)).mono fun _ h => poleAt_internal h
  have hs := Eventually.of_forall (f := (atTop : Filter ℕ)) fun j => left_support ν (u j) δ
  have hh := (tail_controls hν 1 hδ hx).mono fun _ h => h.1
  have h := Fill.hole_price (I := northCap δ) (C := 2 * π * tailCoeff 1 δ)
    hν one_pos measurableSet_ball
    hg hg' hγ hx ha hf hs (by simpa only [Nat.cast_one, one_mul, balancedA] using hh)
    (by simpa only [Nat.cast_one, one_mul, balancedA, leftFit] using hr) hε
  simpa only [Nat.cast_one, one_mul, balancedA] using h

theorem right_price (hν : ν.real univ = 2 * π) (hm : 0 < m) (hδ : 0 < δ)
    (hx : Tendsto x atTop atTop) (hg : 0 < g) (hg' : g < 1) (hγ : Tendsto γ atTop (𝓝 g))
    {k : ℕ → (Fin m → Circle) → ℝ}
    (hk : ∀ᶠ j in atTop, CircleData ν (k j) ((northCap δ)ᶜ.indicator (u j)))
    (hs : ∀ᶠ j in atTop, ∀ᵐ z ∂ν.restrict (southCap δ)ᶜ, (northCap δ)ᶜ.indicator (u j) z = 0)
    (hr : Tendsto (fun j => rightFit ν m δ (x j) (u j)) atTop (𝓝 0)) (hε : 0 < ε) :
    ∀ᶠ j in atTop, γ j * (∫ z in (southCap δ)ᶜ, balancedC m (x j) z ∂ν) ≤
      deficit ν (γ j) (k j) ((northCap δ)ᶜ.indicator (u j)) + ε * width (x j) := by
  have ha := (hx.eventually (eventually_ge_atTop 0)).mono fun _ h => right_interior h
  have hh := (tail_controls hν m hδ hx).mono fun _ h => h.2
  exact Fill.hole_price hν hm measurableSet_ball hg hg' hγ hx ha hk hs hh hr hε

end Thermal.Stability.Rate.Leading.Hole
