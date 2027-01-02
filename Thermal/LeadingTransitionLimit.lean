/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTransitionPoints

@[expose] public section

/-!
# Limit of the quotient at each fixed configuration
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Transition

open Cap

variable {a : ℕ → ℂ} {x γ : ℕ → ℝ} {I : ℕ → Set Circle} {p : Circle}
    {z : ℕ → Circle} {v : ℕ → ℝ} {m : ℕ} {y : Fin m → Circle}

theorem Mark.numerator (hz : Mark a p z v) (hf : Frame x a I p)
    (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hy : ∀ i, y i ≠ p) (c : ℝ) :
    Tendsto (fun k => den (a k) (z k) ^ (2 * γ k) *
      singular (m + 1) (a k) (I k) c (γ k) (prepend (z k) y))
      atTop (𝓝 (insertion m (1 / 2) * Sharp.P m (1 / 2) y)) := by
  have hi := (insertion_continuous m one_half_pos).tendsto.comp hγ
  have hq := hi.mul (sharp_tendsto one_half_pos hγ y)
  have hh := tendsto_finsetProd
    (f := fun j k => adjusted (a k) c (γ k) (dist (z k) (y j)) (y j)) (a := fun _ => 1)
    Finset.univ (fun j _ => hz.other_limit hf c hγ (hy j))
  have hc := (hq.mul (hz.root_limit hf c hγ)).mul hh
  rw [Finset.prod_const_one, mul_one, mul_one] at hc
  refine hc.congr' ?_
  filter_upwards [hf.inside, interior hγ, hz.enters hf hy] with k hk hg he
  have ht := root_identity hk hg.1 he c
  rw [prepend_first, prepend_rest] at ht
  exact ht.symm

theorem Mark.denominator (hz : Mark a p z v) (hf : Frame x a I p)
    (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hy : ∀ i, y i ≠ p) :
    Tendsto (fun k => den (a k) (z k) ^ (2 * γ k) *
      spikes (m + 1) (a k) (γ k) (prepend (z k) y)) atTop (𝓝 1) := by
  have he := den_tendsto hf.tends hz.tends
  rw [dist_self] at he
  have h₀ := he.rpow (hγ.const_mul 2) (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num : (2 : ℝ) * (1 / 2) ≠ 0)] at h₀
  have hh := tendsto_finsetSum
    (f := fun j k => spike (a k) (γ k) (y j))
    (a := fun j => (dist (y j) p ^ (2 * (1 / 2 : ℝ)))⁻¹)
    Finset.univ fun j _ =>
      ((den_tendsto hf.tends (tendsto_const_nhds (x := y j))).rpow (hγ.const_mul 2)
        (Or.inl (dist_pos.mpr (hy j)).ne')).inv₀ (rpow_pos_of_pos (dist_pos.mpr (hy j)) _).ne'
  have h := (h₀.mul hh).const_add 1
  rw [zero_mul, add_zero] at h
  refine h.congr' ?_
  filter_upwards [hf.inside] with k hk
  rw [spikes, Fin.sum_univ_succ, prepend_first, mul_add, spike, mul_inv_cancel₀
    (rpow_pos_of_pos (den_pos hk (z k)) _).ne']
  simp only [prepend, Fin.cons_succ]

theorem Mark.smooth_limit (hz : Mark a p z v) (hf : Frame x a I p)
    (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hy : ∀ i, y i ≠ p) (c : ℝ) :
    Tendsto (fun k => smooth (m + 1) (a k) (I k) c (γ k) (prepend (z k) y))
      atTop (𝓝 (insertion m (1 / 2) * Sharp.P m (1 / 2) y)) := by
  have h := (hz.numerator hf hγ hy c).div (hz.denominator hf hγ hy) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [hf.inside] with k hk
  rw [Pi.div_apply, mul_div_mul_left _ _ (rpow_pos_of_pos (den_pos hk _) _).ne']
  rfl

end Thermal.Stability.Rate.Leading.Transition
