/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTransitionIntegral

@[expose] public section

/-!
# Convergence in each oriented mark chart
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Transition

open Cap

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ}
    {p : Circle} {x γ : ℕ → ℝ} {a : ℕ → ℂ} {I : ℕ → Set Circle}
    {f : ℕ → (Fin (m + 1) → Circle) → ℝ} {s C : ℝ}

/-- The hypotheses needed for an ordinary dominated convergence argument. -/
structure Profile (a : ℕ → ℂ) (p : Circle) (f : ℕ → (Fin (m + 1) → Circle) → ℝ)
    (C : ℝ) : Prop where
  meas : ∀ᶠ k in atTop, Measurable (f k)
  bounded : ∃ B : ℝ, ∀ᶠ k in atTop, ∀ z, ‖f k z‖ ≤ B
  limit : ∀ {z : ℕ → Circle} {v : ℕ → ℝ} {y : Fin m → Circle}, Mark a p z v →
    (∀ i, y i ≠ p) → Tendsto (fun k => f k (prepend (z k) y))
      atTop (𝓝 (C * Sharp.P m (1 / 2) y))

private theorem quantiles (ν : Measure Circle) [ν.IsHaarMeasure] (m : ℕ) (p : Circle) :
    ∀ᵐ q ∂sampleBase ν m, q.1 ∈ Ioo (0 : ℝ) 1 ∧ ∀ i, q.2 i ≠ p := by
  have h : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1), u ∈ Ioo (0 : ℝ) 1 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  exact (Measure.quasiMeasurePreserving_fst.ae h).and
    (Measure.quasiMeasurePreserving_snd.ae (avoid_pole ν m p))

private theorem residual_integral (hν : ν.real univ = 2 * π) (m : ℕ) (C : ℝ) :
    (∫ q, C * Sharp.P m (1 / 2) q.2 ∂sampleBase ν m) = C := by
  rw [integral_const_mul, sampleBase, integral_fun_snd (Sharp.P m (1 / 2)), configBase,
    Sharp.P_mass ν hν m one_half_pos.le]
  simp [Measure.real]

private theorem draw_point (hf : Frame x a I p) (hs : s = 1 ∨ s = -1)
    (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hx : Tendsto x atTop atTop)
    (h : Profile a p f C) {q : ℝ × (Fin m → Circle)}
    (hq : q.1 ∈ Ioo (0 : ℝ) 1 ∧ ∀ i, q.2 i ≠ p) :
    Tendsto (fun k => draw (a k) p s (γ k) (width (x k)) (f k) q)
      atTop (𝓝 (C * Sharp.P m (1 / 2) q.2)) := by
  have hm := sample_mark hf hs hγ hx hq.1
  have he := (hm.ratio.rpow (hγ.const_mul 2) (Or.inl one_ne_zero)).mul (h.limit hm hq.2)
  rw [Real.one_rpow, one_mul] at he
  refine he.congr' ?_
  filter_upwards [hf.inside] with k hk
  exact (draw_eq hk p s _ (exp_pos _) _ q).symm

theorem draw_limit (hν : ν.real univ = 2 * π) (hf : Frame x a I p)
    (hs : s = 1 ∨ s = -1) (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hx : Tendsto x atTop atTop)
    (h : Profile a p f C) :
    Tendsto (fun k => ∫ q, draw (a k) p s (γ k) (width (x k)) (f k) q ∂sampleBase ν m)
      atTop (𝓝 C) := by
  obtain ⟨B,hb⟩ := h.bounded
  rw [← residual_integral hν m C]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 5 ^ 2 * B) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [hf.inside, h.meas] with k ha hm
    exact (draw_meas ha _ _ _ (exp_pos _) hm).aestronglyMeasurable
  · filter_upwards [hf.inside, hf.aligned, hf.depth, interior hγ, hb] with k ha hr he hg hh
    exact ae_of_all _ (draw_bound ha hr he hs hg.1 hg.2 (exp_pos _) hh)
  exact (quantiles ν m p).mono fun _ hq => draw_point hf hs hγ hx h hq

theorem spike_limit (hν : ν.real univ = 2 * π) (hf : Frame x a I p)
    (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hx : Tendsto x atTop atTop)
    (h : Profile a p f C) :
    Tendsto (fun k => (∫ z, spike (a k) (γ k) (z 0) * f k z ∂configBase ν (m + 1)) /
      area (γ k) (width (x k)) π) atTop (𝓝 (2 * C)) := by
  have he := (draw_limit hν hf (Or.inl rfl) hγ hx h).add (draw_limit hν hf (Or.inr rfl) hγ hx h)
  rw [← two_mul] at he
  obtain ⟨_,hb⟩ := h.bounded
  refine he.congr' ?_
  filter_upwards [hf.inside, hf.aligned, hf.depth, interior hγ, h.meas, hb]
    with k ha hr he hg hm hh
  exact (draw_integral hν ha hr he hg.1 hg.2 (exp_pos _) hm hh).symm

end Thermal.Stability.Rate.Leading.Transition
