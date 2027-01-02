/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingFillFinite

@[expose] public section

/-!
# Sharp price of the missing mass of a single group

Fix a tolerance for the potential and let the entropy error vanish.
The prefactor approaches one as that tolerance decreases. The proof
uses no relation between pole location and width apart from the stated
bound on the excluded mass.
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Fill


private theorem error_budget {n : ℕ} {x h q : ℕ → ℝ} {C ε : ℝ} (B : ℝ)
    (hx : Tendsto x atTop atTop) (hh : ∀ᶠ j in atTop, h j ≤ C * width (x j))
    (hp : ∀ᶠ j in atTop, 0 ≤ h j) (hq : Tendsto q atTop (𝓝 1)) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, (exp (h j) - exp (-4 * n * δ) *
      surviving n B (q j)) * h j ≤ ε * width (x j) := by
  let D := max C 1
  have hD : 0 < D := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hs : Tendsto h atTop (𝓝 0) := by
    have hw := (width_zero.comp hx).const_mul C
    rw [mul_zero] at hw
    exact squeeze_zero' hp hh hw
  have ht : Continuous (fun δ : ℝ => 1 - exp (-4 * n * δ)) := by fun_prop
  have ht' : 1 - exp (-4 * n * 0) < ε / D := by simpa using div_pos he hD
  obtain ⟨δ, hδ, hδ'⟩ := (eventually_mem_nhdsWithin.and
    ((ht.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually
      (gt_mem_nhds ht'))).exists
  have hq' := ((((hq.pow (n - 1)).const_sub 1).const_mul B).const_sub 1)
  rw [one_pow, sub_self, mul_zero, sub_zero] at hq'
  have hu := hs.rexp.sub (hq'.const_mul (exp (-4 * n * δ)))
  rw [exp_zero, mul_one] at hu
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hu.eventually_lt_const hδ', hh, hp] with j hj hj' hj''
  have hd := hj'.trans (mul_le_mul_of_nonneg_right (show C ≤ D from le_max_left _ _)
    (show 0 ≤ width (x j) from (exp_pos _).le))
  exact (mul_le_mul hj.le hd hj'' (div_pos he hD).le).trans_eq
    (by rw [← mul_assoc, div_mul_cancel₀ _ hD.ne'])

/-- Sharp one-group charge, for all moving exponents with limit strictly between zero and one. -/
theorem hole_price {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {I : Set Circle}
    {γ x : ℕ → ℝ} {g C : ℝ} {a : ℕ → ℂ} {P : ℕ → (Fin n → Circle) → ℝ}
    {u : ℕ → Circle → ℝ} (hν : ν.real univ = 2 * π) (hn : 0 < n)
    (hI : MeasurableSet I) (hg : 0 < g) (hl : g < 1) (hγ : Tendsto γ atTop (𝓝 g))
    (hx : Tendsto x atTop atTop) (ha : ∀ᶠ j in atTop, ‖a j‖ < 1)
    (hd : ∀ᶠ j in atTop, CircleData ν (P j) (u j))
    (hs : ∀ᶠ j in atTop, ∀ᵐ z ∂ν.restrict Iᶜ, u j z = 0)
    (hh : ∀ᶠ j in atTop, (∫ z in Iᶜ, n * poissonP (a j) z ∂ν) ≤ C * width (x j))
    (hr : Tendsto (fun j => relative ν (u j) (fun z => n * poissonP (a j) z)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, γ j * (∫ z in Iᶜ, n * poissonP (a j) z ∂ν) ≤
      deficit ν (γ j) (P j) (u j) + ε * width (x j) := by
  obtain ⟨B, _, hb⟩ := uniform_bound n hg
  have hq := overlap_limit hν hn hI ha hd hs hr
  have hp := ha.mono fun _ hj => hole_nonneg ν n I hj
  obtain ⟨δ, hδ, he⟩ := error_budget (n := n) B hx hh hp hq hε
  obtain ⟨r, hr', hu⟩ := small_potential hν hn hδ
  filter_upwards [ha, hd, hs, he, hr.eventually_lt_const hr',
    hγ.eventually_const_lt (half_lt_self hg), hγ.eventually_lt_const hl]
    with j ha' d hs' he' h₁ h₂ h₃
  have ht := hu ha' (profile_of_law hn d) d.mass_eq h₁.le
  have hf := finite_price hν hn ha' ((half_pos hg).trans h₂) h₃ hδ.le d hI hs' ht
    (hb (γ j) ⟨h₂.le, h₃.le⟩ ha')
  exact hf.trans (add_le_add le_rfl he')

end Thermal.Stability.Rate.Leading.Fill
