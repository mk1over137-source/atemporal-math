/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapAlign

@[expose] public section

/-!
# Splitting the two-label integral and transporting both groups
-/

open MeasureTheory Real Filter Set Topology Thermal.Mobius
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate.Leading.Cap

variable {l : ℕ} {a : ℂ} {γ : ℝ} {ν : Measure Circle} [ν.IsHaarMeasure]
  {I : Set Circle}

/-- Weight of one placement in canonical block order. -/
def pairTerm (ν : Measure Circle) (l : ℕ) (a : ℂ) (γ : ℝ) (I : Set Circle) :=
  (splitSet l I).indicator fun z => reference ν (l + 1) a γ (stack z.1 z.2)

theorem pairTerm_measurable (ν : Measure Circle) [ν.IsHaarMeasure] (l : ℕ)
    (ha : ‖a‖ < 1) (hγ : 0 < γ) (hI : MeasurableSet I) :
    Measurable (pairTerm ν l a γ I) := by
  have hn : 0 < Fintype.card (Label (l + 2) 2) := by
    rw [label_card]; exact Nat.choose_pos (by omega)
  obtain ⟨s⟩ := Fintype.card_pos_iff.mp hn
  rw [pairTerm, ← sector_stack (Nat.add_comm l 2) s]
  exact sector_measurable _ hI _ (reference_measurable ν _ ha hγ)

theorem two_cells (ν : Measure Circle) [ν.IsHaarMeasure] (l : ℕ)
    (ha : ‖a‖ < 1) (hγ : 0 < γ) (hg : γ ≤ 1) (hI : MeasurableSet I) :
    (∫ x in countSet (l + 2) 2 I, reference ν (l + 1) a γ x ∂configBase ν (l + 2)) =
      ((l + 2).choose 2 : ℝ) * ∫ z, pairTerm ν l a γ I z ∂blocksBase ν 2 l := by
  let Q := reference ν (l + 1) a γ
  have hi := reference_integrable ν (l + 1) ha hγ hg
  have he (s : Label (l + 2) 2) :
      (∫ x, (cell I s.val).indicator Q x ∂configBase ν (l + 2)) =
        ∫ z, pairTerm ν l a γ I z ∂blocksBase ν 2 l := by
    rw [← sector_integral ν (Nat.add_comm l 2), pairTerm, ← sector_stack (Nat.add_comm l 2) s]
  rw [← integral_indicator (measurable_countSet (l + 2) 2 hI)]
  have hs : (countSet (l + 2) 2 I).indicator Q = fun x =>
      ∑ s : Label (l + 2) 2, (cell I s.val).indicator Q x :=
    funext fun x => (sum_cell I 2 Q x).symm
  change (∫ x, (countSet (l + 2) 2 I).indicator Q x ∂configBase ν (l + 2)) = _
  rw [hs, integral_finsetSum _ (fun s _ => hi.indicator (measurable_cell hI s.val))]
  rw [Finset.sum_congr rfl (fun s _ => he s), Finset.sum_const, Finset.card_univ, label_card,
    nsmul_eq_mul]

theorem pair_change (ν : Measure Circle) [ν.IsHaarMeasure] (l : ℕ) (ha : ‖a‖ < 1) :
    Cayley.Jacobian (blocksBase ν 2 l) (blocksBase ν 2 l)
      (Prod.map (shifts (opposite ha)) (shifts ha))
      (fun z => jac (-a) z.1 * jac a z.2) := by
  have h₁ := configuration (n := 2) ν (opposite ha)
  have h₂ := configuration (n := l) ν ha
  refine ⟨h₁.forward.prodMap h₂.forward,
    (h₁.measurable.comp measurable_fst).mul (h₂.measurable.comp measurable_snd),
    fun z => mul_pos (h₁.positive z.1) (h₂.positive z.2), ?_⟩
  have he := Measure.map_prod_map
    ((configBase ν 2).withDensity fun z => ENNReal.ofReal (jac (-a) z))
    ((configBase ν l).withDensity fun z => ENNReal.ofReal (jac a z)) h₁.forward h₂.forward
  rw [h₁.map, h₂.map, prod_withDensity h₁.measurable.ennreal_ofReal
    h₂.measurable.ennreal_ofReal] at he
  simp_rw [ENNReal.ofReal_mul (jac_pos (opposite ha) _).le]
  exact he.symm

theorem pair_distinct (ν : Measure Circle) [ν.IsHaarMeasure] (l : ℕ) :
    ∀ᵐ z ∂blocksBase ν 2 l, Function.Injective z.1 ∧ Function.Injective z.2 := by
  let _ := Weighted.haar_nullSingleton ν
  exact (Measure.quasiMeasurePreserving_fst.ae (distinct_ae ν)).and
    (Measure.quasiMeasurePreserving_snd.ae (distinct_ae ν))

end Thermal.Stability.Rate.Leading.Cap
