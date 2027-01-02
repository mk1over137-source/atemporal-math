/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingWindow
public import Thermal.LeadingPairPotential

@[expose] public section

/-!
# Comparing the fitted centres with the two prescribed poles
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {γ c L : ℝ} {w : Window m}

theorem Selected.groups (s : Selected ν γ c L w) (hm : 0 < m) :
    Profile ν (w.I.indicator w.u) ∧ Profile ν (w.Iᶜ.indicator w.u) ∧
    (∫ z, w.I.indicator w.u z ∂ν) = 1 ∧ (∫ z, w.Iᶜ.indicator w.u z ∂ν) = m := by
  obtain ⟨f, g, df, dg, -⟩ := retained_split hm (show (0 : ℝ) ≤ 0 by exact le_rfl) s.data
    (I := w.I) Metric.isOpen_ball.measurableSet s.mass s.law
  exact ⟨profile_of_law one_pos df, profile_of_law hm dg, by simpa using df.mass_eq, dg.mass_eq⟩

theorem Selected.centre_error (s : Selected ν γ c L w) (hν : ν.real univ = 2 * π) (hm : 0 < m) :
    let B := 2 * (m + 1 : ℝ) * w.p + poolError ν m (width w.x) w.ρ + 4 * (m + 1 : ℝ) * width w.x
    ‖pole (-south (width w.x)) w.a‖ ≤ B + √(4 * w.H) ∧
    ‖pole (south (width w.x)) w.b‖ ≤ B + √(4 * m * w.H) := by
  obtain ⟨df, dg, hf, hg⟩ := s.groups hm
  have hd : width w.x ≤ 1 := exp_le_one_iff.mpr (by linarith only [s.hx])
  have hb := south_interior (d := width w.x) (exp_pos _) hd
  have ha : ‖-south (width w.x)‖ < 1 := by rwa [norm_neg]
  have hn := Nat.succ_pos m
  have hu := s.law.density_integrable hn
  have hr := s.data.density_integrable hn
  obtain ⟨-, h₁, h₂⟩ := nominal_bounds m hν (exp_pos _) hd s.ht.1 s.ht.2 hu hr
  have hv := retention_distance hu hr s.law.h0 s.law.mass_eq s.data.mass_eq s.hp s.density
  have hl := fit_pinsker hν (by decide : 0 < (1 : ℕ)) s.ha df (by simpa using hf)
  have h₃ := fit_pinsker hν hm s.hb dg hg
  have he := rel_group_nonneg hν (by decide : 0 < (1 : ℕ)) s.ha df (by simpa using hf)
  have hk := rel_group_nonneg hν hm s.hb dg hg
  have ht := shifted_distance_via hν ha s.ha 1 one_pos.le df.mass
  have hs := shifted_distance_via hν hb s.hb m (Nat.cast_nonneg _) dg.mass
  simp only [Window.I, Nat.cast_add, Nat.cast_one, one_mul, mul_one] at *
  have hl' := le_sqrt_of_sq_le (hl.trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right hk).trans_eq s.ent) (by norm_num)))
  have hr' := le_sqrt_of_sq_le (h₃.trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left he).trans_eq s.ent) (by positivity)))
  constructor
  · exact ht.trans (add_le_add (h₁.trans (add_le_add (add_le_add hv le_rfl) le_rfl)) hl')
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact (le_mul_of_one_le_left (norm_nonneg _) hm').trans
    (hs.trans (add_le_add (h₂.trans (add_le_add (add_le_add hv le_rfl) le_rfl)) hr'))

end Thermal.Stability.Rate.Leading
