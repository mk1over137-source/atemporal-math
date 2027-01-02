/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Original proof developed with Anthropic Claude. Module port by OpenAI Codex.
-/
module

public import Mathlib

@[expose] public section

/-!
# The comparison lemma for the Liouville inequality `e'' ≥ 2 exp e` on `(0, 1)`
-/

open Set Filter Topology Real

namespace LogGas

/-- `M a = -2 log (sin (π a) / π)`, the solution of `M'' = 2 exp M` on `(0, 1)`. -/
noncomputable def liouville (a : ℝ) : ℝ := -2 * log (sin (π * a) / π)

theorem sin_pi_mul_pos {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) : 0 < sin (π * a) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ha.1) (by nlinarith [pi_pos, ha.2])

theorem exp_liouville {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    exp (liouville a) = (π / sin (π * a)) ^ 2 := by
  have h := sin_pi_mul_pos ha
  rw [liouville, show -2 * log (sin (π * a) / π) = log ((π / sin (π * a)) ^ 2) by
    rw [log_pow, ← inv_div, log_inv]; push_cast; ring, exp_log (by positivity)]

theorem hasDerivAt_liouville {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt liouville (-2 * π * cos (π * a) / sin (π * a)) a := by
  have h := sin_pi_mul_pos ha
  have h1 : HasDerivAt (fun a => sin (π * a) / π) (cos (π * a) * (π * 1) / π) a :=
    (((hasDerivAt_id a).const_mul π).sin).div_const π
  refine HasDerivAt.congr_deriv (f := liouville) ((h1.log (by positivity)).const_mul (-2)) ?_
  field_simp

theorem hasDerivAt_liouville' {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun a => -2 * π * cos (π * a) / sin (π * a)) (2 * exp (liouville a)) a := by
  have h := sin_pi_mul_pos ha
  have h1 : HasDerivAt (fun a => π * a) (π * 1) a := (hasDerivAt_id a).const_mul π
  have h2 := (h1.cos.const_mul (-2 * π)).div h1.sin h.ne'
  convert h2 using 1
  rw [exp_liouville ha]
  field_simp
  linear_combination (-1 : ℝ) * sin_sq_add_cos_sq (π * a)

/-- **Comparison lemma.**  Let `e` be twice differentiable on `(0, 1)` with `e'' ≥ 2 exp e`, and let
`e - M` tend to `0` at both ends, where `M a = -2 log (sin (π a) / π)`.  Then `e ≤ M`. -/
theorem le_liouville {e e' e'' : ℝ → ℝ} (h1 : ∀ a ∈ Ioo (0 : ℝ) 1, HasDerivAt e (e' a) a)
    (h2 : ∀ a ∈ Ioo (0 : ℝ) 1, HasDerivAt e' (e'' a) a)
    (h3 : ∀ a ∈ Ioo (0 : ℝ) 1, 2 * exp (e a) ≤ e'' a)
    (h0 : Tendsto (fun a => e a - liouville a) (𝓝[>] 0) (𝓝 0))
    (hone : Tendsto (fun a => e a - liouville a) (𝓝[<] 1) (𝓝 0)) :
    ∀ a ∈ Ioo (0 : ℝ) 1, e a ≤ liouville a := by
  intro a₀ ha₀
  by_contra hcon
  push Not at hcon
  set g : ℝ → ℝ := fun a => e a - liouville a with hg
  set g' : ℝ → ℝ := fun a => e' a - -2 * π * cos (π * a) / sin (π * a) with hg'
  set g'' : ℝ → ℝ := fun a => e'' a - 2 * exp (liouville a) with hg''
  have d1 : ∀ a ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' a) a := fun a ha =>
    (h1 a ha).sub (hasDerivAt_liouville ha)
  have d2 : ∀ a ∈ Ioo (0 : ℝ) 1, HasDerivAt g' (g'' a) a := fun a ha =>
    (h2 a ha).sub (hasDerivAt_liouville' ha)
  have hcont : ContinuousOn (extendFrom (Ioo 0 1) g) (Icc 0 1) :=
    continuousOn_Icc_extendFrom_Ioo
      (fun a ha => (d1 a ha).continuousAt.continuousWithinAt) h0 hone
  have ext0 : extendFrom (Ioo 0 1) g 0 = 0 := eq_lim_at_left_extendFrom_Ioo zero_lt_one h0
  have ext1 : extendFrom (Ioo 0 1) g 1 = 0 := eq_lim_at_right_extendFrom_Ioo zero_lt_one hone
  have extI : ∀ a ∈ Ioo (0 : ℝ) 1, extendFrom (Ioo 0 1) g a = g a := fun a ha =>
    extendFrom_extends (fun b hb => (d1 b hb).continuousAt.continuousWithinAt) a ha
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hcont
  have hc0 : 0 < extendFrom (Ioo 0 1) g c := by
    refine lt_of_lt_of_le ?_ (hmax (Ioo_subset_Icc_self ha₀))
    rw [extI a₀ ha₀]
    exact sub_pos.2 hcon
  have hcI : c ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hc.1 ?_, lt_of_le_of_ne hc.2 ?_⟩
    · rintro rfl
      exact hc0.ne' ext0
    · rintro rfl
      exact hc0.ne' ext1
  rw [extI c hcI] at hc0
  have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝 c := isOpen_Ioo.mem_nhds hcI
  have hlocmax : IsLocalMax g c := by
    filter_upwards [hnhds] with a ha
    have := hmax (Ioo_subset_Icc_self ha)
    rwa [mem_ofPred_eq, extI a ha, extI c hcI] at this
  have hg'c : g' c = 0 := hlocmax.hasDerivAt_eq_zero (d1 c hcI)
  have hpos : 0 < g'' c := by
    have hlt : exp (liouville c) < exp (e c) := exp_lt_exp.2 (sub_pos.1 hc0)
    have := h3 c hcI
    simp only [hg'']
    linarith
  -- `g' > 0` just to the right of `c`, so `g` increases there, against the maximum.
  have hslope := (hasDerivAt_iff_tendsto_slope.1 (d2 c hcI)).eventually (lt_mem_nhds hpos)
  have hright : ∀ᶠ a in 𝓝[>] c, 0 < g' a := by
    have hsub : Ioi c ⊆ {c}ᶜ := fun a ha => (mem_Ioi.1 ha).ne'
    have h := hslope.filter_mono (nhdsWithin_mono c hsub)
    filter_upwards [h, self_mem_nhdsWithin] with a ha hca
    rw [slope_def_field, hg'c, sub_zero] at ha
    exact (div_pos_iff_of_pos_right (sub_pos.2 hca)).1 ha
  have hin : ∀ᶠ a in 𝓝[>] c, a ∈ Ioo (0 : ℝ) 1 := mem_nhdsWithin_of_mem_nhds hnhds
  have hle : ∀ᶠ a in 𝓝[>] c, g a ≤ g c := hlocmax.filter_mono nhdsWithin_le_nhds
  obtain ⟨d, hcd, hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hright.and (hin.and hle))
  set b := (c + d) / 2 with hb
  have hcd' : c < d := hcd
  have hbI : b ∈ Ioo c d := ⟨by linarith, by linarith⟩
  have hsub : Icc c b ⊆ Ioo (0 : ℝ) 1 := fun a ha => by
    rcases ha.1.eq_or_lt with h | h
    · rwa [← h]
    · exact (hd ⟨h, ha.2.trans_lt hbI.2⟩).2.1
  have hmono : StrictMonoOn g (Icc c b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc c b)
      (fun a ha => (d1 a (hsub ha)).continuousAt.continuousWithinAt) fun a ha => ?_
    rw [interior_Icc] at ha
    rw [(d1 a (hsub (Ioo_subset_Icc_self ha))).deriv]
    exact (hd ⟨ha.1, ha.2.trans hbI.2⟩).1
  have h5 := hmono (left_mem_Icc.2 hbI.1.le) (right_mem_Icc.2 hbI.1.le) hbI.1
  have h6 : g b ≤ g c := (hd hbI).2.2
  exact absurd h5 (not_lt.2 h6)

end LogGas

#print axioms LogGas.le_liouville
