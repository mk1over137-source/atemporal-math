/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
-/
import Thermal.Packet

/-!
# Entropy and energy of a sum of separated components
-/

open MeasureTheory Real Filter Set
open scoped ENNReal Topology

noncomputable section

namespace Thermal.Packet

variable {n : ℕ}

/-- At each point at most one term contributes. -/
theorem ent_sum {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (h : ∀ i j, i ≠ j → f i ≠ 0 → f j = 0) :
    (∑ i, f i) * log (∑ i, f i) = ∑ i, f i * log (f i) := by
  by_cases h0 : ∀ i, f i = 0
  · simp [h0]
  obtain ⟨i, hi⟩ := not_forall.mp h0
  have he : ∀ j, j ≠ i → f j = 0 := fun j hj => h i j hj.symm hi
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj => he j hj),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj => by rw [he j hj, zero_mul])]

theorem UnitLaw.moment {f : ℝ → ℝ} (h : UnitLaw f) :
    Integrable fun x => f x * log (1 + |x|) := by
  have hc := h.compact.isCompact
  have hl : Continuous (fun x : ℝ => log (1 + |x|)) := by
    exact Continuous.log (by fun_prop) (fun x => by positivity)
  have hi := (h.int.integrableOn.mul_continuousOn hl.continuousOn hc).integrable_indicator
    hc.measurableSet
  refine hi.congr <| ae_of_all _ fun x => ?_
  by_cases hx : f x = 0
  · simp [hx, Set.indicator]
  exact indicator_of_mem (subset_tsupport f hx) _

theorem total_energy {p : Fin n → ℝ → ℝ} (hc : ∀ i j, Integrable (cross (p i) (p j))) :
    let r := fun x => ∑ i, p i x
    (∫ x, ∫ y, r x * r y * -log |x - y|) = ∑ i, ∑ j, energy (p i) (p j) := by
  let F := fun i j => cross (p i) (p j)
  have hi (i) : Integrable (fun z => ∑ j, F i j z) :=
    integrable_finsetSum _ fun j _ => hc i j
  have ht := integrable_finsetSum _ fun i (_ : i ∈ Finset.univ) => hi i
  have he : (∫ z, ∑ i, ∑ j, F i j z) = ∑ i, ∑ j, energy (p i) (p j) := by
    rw [integral_finsetSum _ fun i _ => hi i]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hc i j
  rw [Measure.volume_eq_prod] at ht he
  rw [← he, integral_prod _ ht]
  simp only [F, cross, Finset.sum_mul, Finset.mul_sum]
  exact integral_congr_ae (ae_of_all _ fun _ => integral_congr_ae (ae_of_all _ fun _ =>
    Finset.sum_comm))

theorem marginal_data {p : Fin n → ℝ → ℝ} (h : ∀ i, UnitLaw (p i))
    (hd : ∀ i j, i ≠ j → ∀ x, p i x ≠ 0 → p j x = 0) :
    let r := fun x => ∑ i, p i x
    Measurable r ∧ (∀ x, 0 ≤ r x) ∧ Integrable (fun x => r x * log (1 + |x|)) ∧
      Integrable (fun x => r x * log⁺ (r x)) ∧ entropy r = ∑ i, entropy (p i) := by
  let r := fun x => ∑ i, p i x
  have he (x) : r x * log (r x) = ∑ i, p i x * log (p i x) :=
    ent_sum (fun i => p i x) fun i j hij => hd i j hij x
  have h0 (x) : 0 ≤ r x := Finset.sum_nonneg fun i _ => (h i).pos x
  have hi : Integrable fun x => r x * log (r x) := by
    simp_rw [he]
    exact integrable_finsetSum _ fun i _ => (h i).ent
  refine ⟨Finset.measurable_sum _ (fun i _ => (h i).meas), h0, ?_, ?_, ?_⟩
  · simp only [Finset.sum_mul]
    exact integrable_finsetSum _ fun i _ => (h i).moment
  · refine hi.pos_part.congr (ae_of_all _ fun x => ?_)
    change max (r x * log (r x)) 0 = r x * max 0 (log (r x))
    rw [mul_max_of_nonneg _ _ (h0 x), mul_zero, max_comm]
  · change (∫ x, r x * log (r x)) = _
    simp_rw [he]
    exact integral_finsetSum _ fun i _ => (h i).ent

end Thermal.Packet
