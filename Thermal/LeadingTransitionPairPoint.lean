/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTransitionPairBound

@[expose] public section

/-!
# Convergence of the regular factors with moving labels
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Transition

open Cap

variable {x γ : ℕ → ℝ} {a : ℕ → ℂ} {I : ℕ → Set Circle}
    {p z : Circle} {v : ℕ → Circle} {y : ℕ → Fin 2 → Circle}

theorem Frame.fix (hf : Frame x a I p) (hv : Tendsto v atTop (𝓝 (-p))) :
    Tendsto (fun k => move (a k) (v k)) atTop (𝓝 (-p)) := by
  have h := den_tendsto hf.tends hv
  rw [distance_opposite] at h
  have hh := (((hf.norm_limit.pow 2).const_sub 1).div h two_ne_zero).const_mul 2
  rw [one_pow, sub_self, zero_div, mul_zero] at hh
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh
  filter_upwards [hf.inside, hf.aligned] with k ha hr
  exact (hr.neg.den_lower _).trans_eq (by rw [den_inverse ha]; rfl)

private theorem cross_limit (hf : Frame x (fun k => -a k) I (-1))
    (hr : Frame x a (fun k => (I k)ᶜ) 1) (hv : Tendsto v atTop (𝓝 (-(-1) : Circle)))
    (hz : z ≠ 1) :
    Tendsto (fun k => crossFactor (a k) (-a k) (v k) (move (a k) z))
      atTop (𝓝 1) := by
  have ht := move_tendsto hr.tends hr.inside hz
  have h₁ := den_tendsto hf.tends hv
  have h₂ := den_tendsto hr.tends ht
  rw [distance_opposite] at h₁ h₂
  have h₃ := hv.dist ht
  rw [distance_opposite] at h₃
  have he := (((hr.norm_limit.pow 2).const_add 1).mul h₃).div (h₁.mul h₂) (by norm_num)
  rw [show (1 + (1 : ℝ) ^ 2) * 2 / (2 * 2) = 1 by norm_num] at he
  simp_rw [crossFactor, pole_opposite]
  exact he

private theorem factor_limit (m : ℕ) (hf : Frame x (fun k => -a k) I (-1))
    (hr : Frame x a (fun k => (I k)ᶜ) 1) (hγ : Tendsto γ atTop (𝓝 (1 / 2)))
    (hy : ∀ i, Tendsto (fun k => move (-a k) (y k i)) atTop (𝓝 (-(-1) : Circle)))
    (hz : z ≠ 1) :
    Tendsto (fun k => regularFactor m (a k) (γ k) (y k) z)
      atTop (𝓝 (dist z 1 ^ (2 * (1 / 2 : ℝ)))) := by
  have hd := (hf.fix (hy 1)).dist (tendsto_const_nhds (x := z))
  rw [neg_neg, dist_comm (1 : Circle) z] at hd
  have hu := (cross_limit hf hr (hy 0) hz).rpow (hγ.const_mul 2) (Or.inl one_ne_zero)
  have hv := correction_tendsto hr.tends hr.inside hz (m : ℝ)⁻¹ hγ
  have h := (hd.rpow (hγ.const_mul 2) (Or.inl (dist_pos.mpr hz).ne')).mul (hu.mul hv)
  rw [one_rpow, one_mul, mul_one] at h
  exact h

theorem regular_limit (hf : Frame x (fun k => -a k) I (-1))
    (hr : Frame x a (fun k => (I k)ᶜ) 1) (hγ : Tendsto γ atTop (𝓝 (1 / 2)))
    (hy : ∀ i, Tendsto (fun k => move (-a k) (y k i)) atTop (𝓝 (-(-1) : Circle)))
    {l : ℕ} {w : Fin l → Circle} (hw : ∀ j, w j ≠ 1) :
    Tendsto (fun k => regular l (a k) (I k) (γ k) (y k, w)) atTop
      (𝓝 (Sharp.P l (1 / 2) w * ∏ j, dist (w j) 1 ^ (2 * (1 / 2 : ℝ)))) := by
  have hp := tendsto_finsetProd (f := fun j k => regularFactor (l + 1) (a k) (γ k) (y k) (w j))
    (a := fun j => dist (w j) 1 ^ (2 * (1 / 2 : ℝ))) Finset.univ
    (fun j _ => factor_limit (l + 1) hf hr hγ hy (hw j))
  have ha : ∀ᶠ k in atTop, y k ∈ allowed 2 (-a k) (I k) :=
    eventually_all.mpr fun i => hf.accepts (hy i)
  refine ((sharp_tendsto one_half_pos hγ w).mul hp).congr' ?_
  filter_upwards [ha, hr.eventually_allowed hw] with k h₁ h₂
  rw [regular, Set.indicator_of_mem (show (y k, w) ∈ onSides l (a k) (I k) from ⟨h₁,h₂⟩)]

end Thermal.Stability.Rate.Leading.Transition
