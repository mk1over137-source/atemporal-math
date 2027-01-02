/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateOccupationLaw

@[expose] public section

/-!
# Splitting the entropy and the energy of the summed density
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} {u : Circle → ℝ} {I : Set Circle}

theorem indicator_entropy [IsFiniteMeasure ν] (d : Profile ν u) (hI : MeasurableSet I) :
    ent ν u = ent ν (I.indicator u) + ent ν (Iᶜ.indicator u) := by
  unfold ent
  rw [← integral_add (d.indicator hI).ent (d.indicator hI.compl).ent]
  exact integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ I <;> simp [hx])

theorem indicator_energy [ν.IsHaarMeasure] (d : Profile ν u) (hI : MeasurableSet I) :
    pairing ν u u = pairing ν (I.indicator u) (I.indicator u) +
      pairing ν (Iᶜ.indicator u) (Iᶜ.indicator u) +
      2 * pairing ν (I.indicator u) (Iᶜ.indicator u) := by
  have a := d.indicator hI
  have b := d.indicator hI.compl
  have aux {v : Circle → ℝ} (e : Profile ν v) :
      pairing ν u v = pairing ν (I.indicator u) v + pairing ν (Iᶜ.indicator u) v := by
    unfold pairing
    rw [← integral_add (a.pair_integrable e) (b.pair_integrable e)]
    exact integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ I <;> simp [hx])
  rw [aux d, pairing_comm a d, pairing_comm b d, aux a, aux b, pairing_comm a b]
  ring
end Thermal.Stability.Rate
