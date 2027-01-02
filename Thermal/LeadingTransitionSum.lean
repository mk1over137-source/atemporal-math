/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTransitionTest

@[expose] public section

/-!
# All marks have the same limiting contribution
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Transition

open Cap

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m n : ℕ} {p : Circle}
    {g c B C : ℝ} {a : ℂ} {I : Set Circle} {f : (Fin (m + 1) → Circle) → ℝ}

theorem relabel_integral (ν : Measure Circle) [ν.IsHaarMeasure]
    (σ : Equiv.Perm (Fin n)) (f : (Fin n → Circle) → ℝ) :
    (∫ z, f (z ∘ σ) ∂configBase ν n) = ∫ z, f z ∂configBase ν n := by
  let e := MeasurableEquiv.piCongrLeft (fun _ => Circle) σ
  have he (z : Fin n → Circle) : z ∘ σ = e.symm z := by
    funext j
    have hh := MeasurableEquiv.piCongrLeft_apply_apply σ (β := fun _ => Circle) (e.symm z) j
    change e (e.symm z) (σ j) = _ at hh
    rw [e.apply_symm_apply] at hh
    exact hh
  simp_rw [he]
  exact (MeasurePreserving.symm _ (measurePreserving_piCongrLeft
    (α := fun _ => Circle) (fun _ => ν) σ)).integral_comp' _

private theorem term_integral (ν : Measure Circle) [ν.IsHaarMeasure] (i : Fin (m + 1))
    (a : ℂ) (I : Set Circle) (c g : ℝ) (f : (Fin (m + 1) → Circle) → ℝ) :
    (∫ z, spike a g (z i) * smooth (m + 1) a I c g z * f z ∂configBase ν (m + 1)) =
      ∫ z, spike a g (z 0) * weighted i a I c g f z ∂configBase ν (m + 1) := by
  rw [← relabel_integral ν (Equiv.swap 0 i)
    (fun z => spike a g (z i) * smooth _ a I c g z * f z)]
  refine integral_congr_ae ?_
  filter_upwards with z
  rw [smooth_perm, Function.comp_apply, Equiv.swap_apply_right, weighted, mul_assoc]

private theorem singular_sum (ν : Measure Circle) [ν.IsHaarMeasure] (ha : ‖a‖ < 1)
    (hI : MeasurableSet I) (hg : 0 < g) (hc : 0 ≤ c)
    (hb : ∀ z, ‖smooth (m + 1) a I c g z‖ ≤ B)
    (hm : Measurable f) (hf : ∀ z, ‖f z‖ ≤ C) (A : ℝ) :
    (∫ z, singular (m + 1) a I c g z * f z ∂configBase ν (m + 1)) / A =
      ∑ i, (∫ z, spike a g (z 0) * weighted i a I c g f z ∂configBase ν (m + 1)) / A := by
  have hi : ∀ i ∈ Finset.univ, Integrable
      (fun z => spike a g (z i) * smooth (m + 1) a I c g z * f z) (configBase ν (m + 1)) := by
    intro i _
    have hh : Continuous (fun z : Fin (m + 1) → Circle => spike a g (z i)) :=
      (spike_cont ha g).comp (continuous_apply i)
    have hs := hh.integrable_of_hasCompactSupport (μ := configBase ν (m + 1))
      (HasCompactSupport.of_compactSpace _)
    exact (hs.mul_bdd (smooth_meas _ ha hI hc hg.le).aestronglyMeasurable
      (ae_of_all _ hb)).mul_bdd hm.aestronglyMeasurable (ae_of_all _ hf)
  simp_rw [split_singular ha I c g, Finset.sum_mul]
  rw [integral_finsetSum _ hi, Finset.sum_div]
  simp_rw [term_integral ν]

variable {x γ : ℕ → ℝ} {a : ℕ → ℂ} {I : ℕ → Set Circle}
    {f : ℕ → (Fin (m + 1) → Circle) → ℝ}

/-- The single logarithmic contribution is the same for all labels. -/
theorem singular_limit (hν : ν.real univ = 2 * π) (hf : Frame x a I p)
    (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hx : Tendsto x atTop atTop)
    (hc : 0 ≤ c) (h : Test a p f C) :
    Tendsto (fun k => (∫ z, singular (m + 1) (a k) (I k) c (γ k) z * f k z
      ∂configBase ν (m + 1)) / area (γ k) (width (x k)) π)
      atTop (𝓝 (((m + 1 : ℕ) : ℝ) * (2 * (insertion m (1 / 2) * C)))) := by
  have hh := tendsto_finsetSum (f := fun i k => (∫ z, spike (a k) (γ k) (z 0) *
      weighted i (a k) (I k) c (γ k) (f k) z ∂configBase ν (m + 1)) /
        area (γ k) (width (x k)) π)
    (a := fun _ => 2 * (insertion m (1 / 2) * C)) Finset.univ
    (fun i _ => spike_limit hν hf hγ hx (test_profile hf hγ hc h i))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  obtain ⟨_,_,hb⟩ := smooth_uniform m hf hc hγ
  obtain ⟨_,ht⟩ := h.bounded
  refine hh.congr' ?_
  filter_upwards [hf.inside, interior hγ, hb, h.meas, ht] with k ha hg hu hm hv
  exact (singular_sum ν ha (hf.measurable k) hg.1 hc hu hm hv _).symm

end Thermal.Stability.Rate.Leading.Transition
