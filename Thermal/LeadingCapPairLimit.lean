/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapPaired

@[expose] public section

/-!
# Dominated convergence with both transformed blocks
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap


variable {a : ℕ → ℂ} {I : ℕ → Set Circle} {γ : ℕ → ℝ} {g : ℝ} {l : ℕ}

theorem regular_tendsto (hs : Side (fun k => -a k) I (-1))
    (ht : Side a (fun k => (I k)ᶜ) 1) (hg : 0 < g) (hγ : Tendsto γ atTop (𝓝 g))
    {z : (Fin 2 → Circle) × (Fin l → Circle)} (hu : ∀ i, z.1 i ≠ -1)
    (hv : ∀ j, z.2 j ≠ 1) :
    Tendsto (fun k => regular l (a k) (I k) (γ k) z) atTop
      (𝓝 (Sharp.P l g z.2 * ∏ j, dist (z.2 j) 1 ^ (2 * g))) := by
  have hp := tendsto_finsetProd (f := fun j k => regularFactor (l + 1) (a k) (γ k) z.1 (z.2 j))
    (a := fun j => dist (z.2 j) 1 ^ (2 * g)) Finset.univ
    (fun j _ => regularFactor_tendsto (l + 1) hs ht hγ hu (hv j))
  refine ((sharp_tendsto hg hγ z.2).mul hp).congr' ?_
  filter_upwards [hs.eventually_allowed hu, ht.eventually_allowed hv] with k hu' hv'
  rw [regular, Set.indicator_of_mem (show z ∈ onSides l (a k) (I k) from ⟨hu', hv'⟩)]

theorem integral_paired (ν : Measure Circle) [ν.IsHaarMeasure] (l : ℕ)
    (hs : Side (fun k => -a k) I (-1)) (ht : Side a (fun k => (I k)ᶜ) 1)
    (hg : 0 < g) (hl : g < 1 / 2) (hγ : Tendsto γ atTop (𝓝 g)) :
    Tendsto (fun k => ∫ z, paired l (a k) (I k) (γ k) z ∂blocksBase ν 2 l)
      atTop (𝓝 (Morris.moment ν 2 g (-g) (-1) * Morris.moment ν l g g 1)) := by
  obtain ⟨B, hB, hbound⟩ :=
    singular_majorant ν 2 hs (show 0 ≤ ((l + 1 : ℕ) : ℝ) by positivity) hg hl hγ
  obtain ⟨C, hC⟩ := regular_bound l hs ht hg hl hγ
  have hj : Integrable (fun z : (Fin 2 → Circle) × (Fin l → Circle) => B z.1 * C)
      (blocksBase ν 2 l) := hB.mul_prod (integrable_const C)
  unfold Morris.moment
  rw [← integral_prod_mul]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hj ?_
  · filter_upwards [ht.inside, hγ.eventually (eventually_gt_nhds hg)] with k hi hk
    exact (paired_measurable l hi (hs.measurable k) hk).aestronglyMeasurable
  · filter_upwards [hbound, hC] with k hb hc
    have hu : ∀ᵐ z ∂blocksBase ν 2 l,
        ‖singular 2 (-a k) (I k) (l + 1 : ℕ) (γ k) z.1‖ ≤ B z.1 :=
      Measure.quasiMeasurePreserving_fst.ae hb
    filter_upwards [hu] with z hz
    rw [paired, norm_mul]
    exact mul_le_mul hz (hc z) (norm_nonneg _) ((norm_nonneg _).trans hz)
  · have hu : ∀ᵐ z ∂blocksBase ν 2 l, ∀ i, z.1 i ≠ -1 :=
      Measure.quasiMeasurePreserving_fst.ae (avoid_pole ν 2 (-1))
    have hv : ∀ᵐ z ∂blocksBase ν 2 l, ∀ j, z.2 j ≠ 1 :=
      Measure.quasiMeasurePreserving_snd.ae (avoid_pole ν l 1)
    filter_upwards [hu, hv] with z hz hw
    exact (singular_tendsto hs (l + 1 : ℕ) hg hγ hz).mul
      (regular_tendsto hs ht hg hγ (z := z) hz hw)

end Thermal.Stability.Rate.Leading.Cap
