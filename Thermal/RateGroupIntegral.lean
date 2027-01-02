/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateGroupScalar

@[expose] public section

/-!
# The entropy cost of pooling two groups

The identity for the observed profile holds almost everywhere.
No separation or disjointness of the component supports is needed.
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} {u f g r s : Circle → ℝ}

theorem relative_integrable (d : Profile ν u) (hr : Continuous r) (h : ∀ z, 0 < r z) :
    Integrable (fun z => u z * log (u z / r z)) ν := by
  have h₁ := reference_continuous hr h d.mass
  exact (relative_eq d.nn (ae_of_all _ h₁.support) d.ent h₁.cross).1

theorem relative_join (d : Profile ν u) (df : Profile ν f) (dg : Profile ν g)
    (he : ∀ᵐ z ∂ν, u z = f z + g z)
    (hr : Continuous r) (h : ∀ z, 0 < r z) (hs : Continuous s) (h' : ∀ z, 0 < s z) :
    relative ν u (fun z => r z + s z) ≤ relative ν f r + relative ν g s := by
  have hf := relative_integrable df hr h
  have hg := relative_integrable dg hs h'
  have ht : Continuous (fun z => r z + s z) := hr.add hs
  have hi := relative_integrable d ht (fun z => add_pos (h z) (h' z))
  unfold relative
  rw [← integral_add hf hg]
  apply integral_mono_ae hi (hf.add hg)
  filter_upwards [he] with z hz
  rw [hz]
  exact pair_log_sum (df.nn z) (dg.nn z) (h z) (h' z)

end Thermal.Stability.Rate
