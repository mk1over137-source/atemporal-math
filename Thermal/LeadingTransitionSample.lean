/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTransitionFrame

@[expose] public section

/-!
# Normalized denominator at the moving marked coordinate
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Transition

open Cap

variable {a : ℕ → ℂ} {x γ : ℕ → ℝ} {I : ℕ → Set Circle} {p : Circle}
    {u s : ℝ} {z : ℕ → Circle} {v : ℕ → ℝ}

/-- A mark tending to the limiting pole, at a scale large compared with the depth. -/
structure Mark (a : ℕ → ℂ) (p : Circle) (z : ℕ → Circle) (v : ℕ → ℝ) : Prop where
  tends : Tendsto z atTop (𝓝 p)
  ratio : Tendsto (fun k => v k / den (a k) (z k)) atTop (𝓝 1)
  depth : Tendsto (fun k => (1 - ‖a k‖) / den (a k) (z k)) atTop (𝓝 0)
  positive : ∀ k, 0 < v k

private theorem sample_den (hf : Frame x a I p) (hs : s = 1 ∨ s = -1)
    (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hx : Tendsto x atTop atTop)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun k => den (a k) (sample p s (γ k) (width (x k)) u) /
      phase (γ k) (width (x k)) u) atTop (𝓝 1) := by
  have hc := sample_chord p hs hγ hx hu
  have hd := depth_zero hγ hx hu
  have hl := hc.sub hd
  have hr := hc.add hd
  rw [sub_zero] at hl
  rw [add_zero] at hr
  have hh := hf.aligned.and hf.depth
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr ?_ ?_
  · filter_upwards [hh] with k hk
    have h := (abs_le.mp (den_chord hk.1 (sample p s (γ k) (width (x k)) u))).1
    rw [hk.2] at h
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (phase_pos _ (exp_pos _) hu).le
  filter_upwards [hh] with k hk
  have h := (abs_le.mp (den_chord hk.1 (sample p s (γ k) (width (x k)) u))).2
  rw [hk.2] at h
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (phase_pos _ (exp_pos _) hu).le

theorem sample_mark (hf : Frame x a I p) (hs : s = 1 ∨ s = -1)
    (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hx : Tendsto x atTop atTop)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    Mark a p (fun k => sample p s (γ k) (width (x k)) u)
      (fun k => width (x k) + phase (γ k) (width (x k)) u) := by
  have hh := sample_den hf hs hγ hx hu
  have hd := depth_zero hγ hx hu
  have hr := (hd.add (tendsto_const_nhds (x := (1 : ℝ)))).div hh one_ne_zero
  have he := hd.div hh one_ne_zero
  rw [zero_add, div_one] at hr
  rw [zero_div] at he
  refine ⟨sample_zero p s hγ hx hu, hr.congr' ?_, he.congr' ?_,
    fun _ => add_pos (exp_pos _) (phase_pos _ (exp_pos _) hu)⟩
  · filter_upwards with k
    have hp := phase_pos (γ k) (show 0 < width (x k) from exp_pos _) hu
    rw [Pi.div_apply, ← div_self hp.ne', ← add_div, div_div_div_cancel_right₀ hp.ne']
  filter_upwards [hf.depth] with k hk
  rw [hk, Pi.div_apply, div_div_div_cancel_right₀
    (phase_pos _ (show 0 < width (x k) from exp_pos _) hu).ne']

theorem Frame.norm_limit (hf : Frame x a I p) :
    Tendsto (fun k => ‖a k‖) atTop (𝓝 1) := by
  simpa only [Complex.norm_conj, Circle.norm_coe] using hf.tends.norm

theorem Mark.image (hz : Mark a p z v) (hf : Frame x a I p) :
    Tendsto (fun k => move (a k) (z k)) atTop (𝓝 (-p)) := by
  have h := ((hf.norm_limit.const_add 1).mul hz.depth).const_mul 2
  rw [mul_zero, mul_zero] at h
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards [hf.inside, hf.aligned] with k hi hr
  refine (hr.neg.den_lower _).trans ?_
  rw [den_inverse hi]
  exact le_of_eq (by ring)

end Thermal.Stability.Rate.Leading.Transition
