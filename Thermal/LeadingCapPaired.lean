/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapRegular

@[expose] public section

/-!
# Bounded block of the two-label contribution
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap

/-- Both transformed blocks satisfy the count restriction. -/
def onSides (l : ℕ) (a : ℂ) (I : Set Circle) :=
  (allowed 2 (-a) I) ×ˢ (allowed l a Iᶜ)

/-- Contribution of the remaining l labels, with a shared cutoff. -/
def regular (l : ℕ) (a : ℂ) (I : Set Circle) (γ : ℝ) :=
  (onSides l a I).indicator fun z => Sharp.P l γ z.2 *
    ∏ j, regularFactor (l + 1) a γ z.1 (z.2 j)

/-- Product of the two-coordinate singular part and the regular part. -/
def paired (l : ℕ) (a : ℂ) (I : Set Circle) (γ : ℝ)
    (z : (Fin 2 → Circle) × (Fin l → Circle)) : ℝ :=
  singular 2 (-a) I (l + 1 : ℕ) γ z.1 * regular l a I γ z

variable {a : ℂ} {I : Set Circle} {γ : ℝ} {l : ℕ}

theorem regular_nonneg (ha : ‖a‖ < 1) (I : Set Circle) (γ : ℝ)
    (z : (Fin 2 → Circle) × (Fin l → Circle)) : 0 ≤ regular l a I γ z :=
  Set.indicator_nonneg (fun _ _ => mul_nonneg (Sharp.P_nonneg _ _ _)
    (Finset.prod_nonneg fun _ _ => regularFactor_nonneg _ ha _ _ _)) z

theorem regular_measurable (l : ℕ) (ha : ‖a‖ < 1) (hI : MeasurableSet I) (hγ : 0 < γ) :
    Measurable (regular l a I γ) := by
  apply Measurable.indicator _
    ((allowed_measurable 2 (-a) hI).prod (allowed_measurable l a hI.compl))
  refine ((Sharp.P_continuous l hγ.le).measurable.comp measurable_snd).mul
    (Finset.measurable_fun_prod _ fun j _ => ?_)
  have hm : Measurable (move (-a)) := (move_continuous _).measurable
  have hn : Measurable (move a) := (move_continuous _).measurable
  have ht := (correction_continuous ha (show 0 ≤ ((l + 1 : ℕ) : ℝ)⁻¹ by positivity) γ).measurable
  unfold regularFactor crossFactor
  fun_prop

theorem paired_measurable (l : ℕ) (ha : ‖a‖ < 1) (hI : MeasurableSet I) (hγ : 0 < γ) :
    Measurable (paired l a I γ) :=
  ((singular_measurable 2 (opposite ha) hI (by positivity) hγ.le).comp measurable_fst).mul
    (regular_measurable l ha hI hγ)

variable {a : ℕ → ℂ} {I : ℕ → Set Circle} {γ : ℕ → ℝ} {g : ℝ}

theorem regular_bound (l : ℕ) (hs : Side (fun k => -a k) I (-1))
    (ht : Side a (fun k => (I k)ᶜ) 1) (hg : 0 < g) (hl : g < 1 / 2)
    (hγ : Tendsto γ atTop (𝓝 g)) :
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ z, ‖regular l (a k) (I k) (γ k) z‖ ≤ B := by
  obtain ⟨C, hC, hQ⟩ := sharp_bound l hg hl hγ
  refine ⟨C * (2 * (64 * (1 + ((l + 1 : ℕ) : ℝ)⁻¹ * 64))) ^ l, ?_⟩
  filter_upwards [hQ, hs.away, ht.away, ht.inside, ht.aligned,
    hγ.eventually (eventually_gt_nhds hg), hγ.eventually (eventually_lt_nhds hl)]
    with k hq hu hv hi hr hk hk' z
  rw [Real.norm_eq_abs, abs_of_nonneg (regular_nonneg hi _ _ z), regular]
  by_cases hz : z ∈ onSides l (a k) (I k)
  · rw [Set.indicator_of_mem hz]
    refine mul_le_mul (hq _) ?_ (Finset.prod_nonneg fun _ _ =>
      regularFactor_nonneg _ hi _ _ _) hC.le
    have h := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun j _ => regularFactor_nonneg (l + 1) hi (γ k) z.1 (z.2 j)) fun j _ =>
        regularFactor_bound (l + 1) hi hr hk hk'.le (hu _ (hz.1 0)) (hv _ (hz.2 j))
    rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  · rw [Set.indicator_of_notMem hz]; positivity

end Thermal.Stability.Rate.Leading.Cap
