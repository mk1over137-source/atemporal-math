/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTransitionUniform

@[expose] public section

/-!
# The corrected factors converge to one
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Transition

open Cap

variable {a : ℕ → ℂ} {x γ : ℕ → ℝ} {I : ℕ → Set Circle} {p : Circle}
    {z : ℕ → Circle} {v : ℕ → ℝ} {m : ℕ}

theorem Mark.stretch_limit (hz : Mark a p z v) (hf : Frame x a I p) :
    Tendsto (fun k => den (a k) (z k) * stretch (a k) (z k)) atTop (𝓝 1) := by
  have hh := den_tendsto hf.tends (hz.image hf)
  rw [distance_opposite] at hh
  have h := ((hf.norm_limit.pow 2).const_add 1).div hh two_ne_zero
  rw [show (1 + (1 : ℝ) ^ 2) / 2 = 1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [hf.inside] with k hk
  rw [Pi.div_apply, stretch, ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ (den_pos hk _).ne']

theorem Mark.leakage_zero (hz : Mark a p z v) (hf : Frame x a I p) :
    Tendsto (fun k => leakage (a k) (z k)) atTop (𝓝 0) := by
  have hh := ((hz.depth.mul (adjust_tendsto hf.tends)).mul (hz.stretch_limit hf)).pow 2
  rw [zero_mul, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hh
  refine hh.congr' ?_
  filter_upwards [hf.inside] with k hk
  rw [leakage_eq hk]
  have hp := den_pos hk (z k)
  field_simp

theorem Mark.root_limit (hz : Mark a p z v) (hf : Frame x a I p) (c : ℝ)
    (hγ : Tendsto γ atTop (𝓝 (1 / 2))) :
    Tendsto (fun k => adjusted (a k) c (γ k) (den (a k) (z k)) (z k))
      atTop (𝓝 1) := by
  have hl := (hz.stretch_limit hf).rpow (hγ.const_mul 2) (Or.inl one_ne_zero)
  have hr := (((hz.leakage_zero hf).const_mul c).const_add 1).rpow
    (hγ.const_sub 1) (Or.inl (by simp))
  have hh := hl.mul hr
  rw [mul_zero, add_zero, Real.one_rpow, Real.one_rpow, one_mul] at hh
  exact hh

theorem Mark.other_limit (hz : Mark a p z v) (hf : Frame x a I p) (c : ℝ)
    (hγ : Tendsto γ atTop (𝓝 (1 / 2))) {y : Circle} (hy : y ≠ p) :
    Tendsto (fun k => adjusted (a k) c (γ k) (dist (z k) y) y)
      atTop (𝓝 1) := by
  have hd := hz.tends.dist (tendsto_const_nhds (x := y))
  rw [dist_comm p y] at hd
  have hh := (hd.rpow (hγ.const_mul 2) (Or.inl (dist_pos.mpr hy).ne')).mul
    (factor_tendsto hf.tends hf.inside hy c hγ)
  rw [← Real.rpow_add (dist_pos.mpr hy), mul_neg, add_neg_cancel, Real.rpow_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hf.inside] with k hk
  exact (adjusted_eq hk dist_nonneg _ _ _).symm

theorem Mark.enters (hz : Mark a p z v) (hf : Frame x a I p)
    {y : Fin m → Circle} (hy : ∀ i, y i ≠ p) :
    ∀ᶠ k in atTop, prepend (z k) y ∈ allowed (m + 1) (a k) (I k) := by
  filter_upwards [hf.accepts (hz.image hf), hf.eventually_allowed hy] with k h₀ hj
  intro i
  refine Fin.cases h₀ (fun j => ?_) i
  rw [prepend, Fin.cons_succ]
  exact hj j

end Thermal.Stability.Rate.Leading.Transition
