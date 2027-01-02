/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingEntropyControl

@[expose] public section

/-!
# Convergence of the entropy residual for restored pairs
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} {m : ℕ} {g : ℝ} {γ x H e : ℕ → ℝ}
  {a b : ℕ → ℂ} {ρ : ℕ → Circle → ℝ}

private theorem divide_width (hx : Tendsto x atTop atTop)
    (h : Tendsto (fun j => e j * x j) atTop (𝓝 0)) :
    Tendsto e atTop (𝓝 0) := by
  refine (h.div_atTop hx).congr' ?_
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with j hj
  exact mul_div_cancel_right₀ _ hj.ne'

theorem drop_square (hx : Tendsto x atTop atTop)
    (h : Tendsto (fun j => H j * x j ^ 2) atTop (𝓝 0)) :
    Tendsto H atTop (𝓝 0) := by
  apply divide_width hx
  apply divide_width hx
  simpa only [mul_assoc, sq] using h

theorem pairDistance_decay [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (ha : ∀ j, ‖a j‖ < 1) (hb : ∀ j, ‖b j‖ < 1) (d : ∀ j, Profile ν (ρ j))
    (fit : ∀ᶠ j in atTop, pairFit ν m (ρ j) (a j) (b j) (H j))
    (hx : Tendsto x atTop atTop) (h : Tendsto (fun j => H j * x j ^ 2) atTop (𝓝 0)) :
    Tendsto (fun j => pairDistance ν m (ρ j) (a j) (b j) * x j) atTop (𝓝 0) := by
  have hs := (h.const_mul (8 * (m + 1 : ℝ))).sqrt
  rw [mul_zero, sqrt_zero] at hs
  have he (j) := pairDistance_nonneg ν m (ρ j) (a j) (b j)
  have hl := hx.eventually (eventually_ge_atTop 0)
  refine squeeze_zero' (hl.mono fun j hj => mul_nonneg (he j) hj) ?_ hs
  filter_upwards [fit, hl] with j hj hx'
  have ht := mul_le_mul_of_nonneg_right (pairDistance_bound hν hm (ha j) (hb j) (d j) hj)
    (sq_nonneg (x j))
  rw [← mul_pow, mul_assoc (8 * (m + 1 : ℝ))] at ht
  simpa only [sqrt_sq (mul_nonneg (he j) hx')] using sqrt_le_sqrt ht

private theorem restored_test_zero (ν : Measure Circle) (m : ℕ)
    (hγ : Tendsto γ atTop (𝓝 g)) (he : Tendsto e atTop (𝓝 0))
    (hex : Tendsto (fun j => e j * x j) atTop (𝓝 0)) :
    Tendsto (fun j => e j * (testCost m (γ j) (x j) + γ j * fitCost ν m))
      atTop (𝓝 0) := by
  have h₁ := (hγ.const_sub 1).add (hγ.mul_const (2 * (m + 1 : ℝ)))
  have h₂ := ((hγ.const_sub 1).mul_const (logPoolCost m 0)).add
    (hγ.mul_const (2 * ((m + 1 : ℝ) * log 32768) + fitCost ν m))
  have h := (hex.mul h₁).add (he.mul h₂)
  rw [zero_mul, zero_mul, zero_add] at h
  refine h.congr fun j => ?_
  unfold testCost logPoolCost
  ring

theorem restoredError_decay [ν.IsHaarMeasure] (hm : 0 < m)
    (ha : ∀ j, ‖a j‖ < 1) (hb : ∀ j, ‖b j‖ < 1)
    (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun j => x j + log (separation (a j) (b j))) atTop (𝓝 0))
    (hc : Tendsto (fun j => ‖a j + m * b j‖) atTop (𝓝 0))
    (hH : Tendsto H atTop (𝓝 0)) (hex : Tendsto (fun j => e j * x j) atTop (𝓝 0)) :
    Tendsto (fun j => restoredError ν m (γ j) (x j) (H j) (e j) (a j) (b j))
      atTop (𝓝 0) := by
  have hd := separation_decay ha hb hx hs
  have hf := frameCorrection_limit hm ha hb hd hc
  have h₁ := (((hγ.const_mul (m : ℝ)).const_add 1).mul hf).sub hs
  have h₂ := (hγ.const_sub 1).mul
    (((affinity_decay ν ha hb hd).const_mul (4 * √(m : ℝ))).add hH)
  have h₃ := restored_test_zero ν m hγ (divide_width hx hex) hex
  have h := (h₁.add h₂).add h₃
  simp only [mul_zero, sub_zero, add_zero] at h
  exact h

theorem entropy_limit_of_fit [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (hm : 0 < m) (hg : 0 < g) (hg' : g < 1)
    (ha : ∀ j, ‖a j‖ < 1) (hb : ∀ j, ‖b j‖ < 1)
    (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun j => x j + log (separation (a j) (b j))) atTop (𝓝 0))
    (hH : Tendsto (fun j => H j * x j ^ 2) atTop (𝓝 0))
    (fit : ∀ᶠ j in atTop, pairFit ν m (ρ j) (a j) (b j) (H j))
    (ht : ∀ᶠ j in atTop, width (x j) ^ 2 / 64 ≤ separation (a j) (b j))
    {P : ℕ → (Fin (m + 1) → Circle) → ℝ} (d : ∀ j, admissible ν (P j) (ρ j))
    (sub : ∀ j, deficit ν (γ j) (P j) (ρ j) ≤ threshold (m + 1) (γ j)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, Stability.joint ν (γ j) (P j) ≤
      x j + offset (m + 1) (γ j) + ε := by
  have dr (j) := profile_of_law (Nat.succ_pos m) (d j).1
  have he := pairDistance_decay hν hm ha hb dr fit hx hH
  have hv := divide_width hx he
  have hc : Tendsto (fun j => ‖a j + m * b j‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun j => pool_centred_bound hν m (ha j) (hb j) (dr j) (d j).2) hv
  have hh := drop_square hx hH
  have herr := restoredError_decay (ν := ν) hm ha hb hγ hx hs hc hh he
  intro ε hε
  filter_upwards [herr.eventually_lt_const hε, fit, ht, hh.eventually_lt_const one_pos,
    hx.eventually (eventually_ge_atTop 0), hγ.eventually_const_lt hg,
    hγ.eventually_lt_const hg', hv.eventually_lt_const
      (by positivity : 0 < (m + 1 : ℝ) / 4 + 1 / 8)] with j hε' hf ht' hH' hx' hl hu hv'
  exact (entropy_of_returned_fit hν hm (ha j) (hb j) hx' hl.le hu.le (d j) (sub j)
    hf hH'.le ht' hv'.le).trans (add_le_add_right hε'.le _)

end Thermal.Stability.Rate.Leading
