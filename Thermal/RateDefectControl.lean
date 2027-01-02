/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateDefectLimit

@[expose] public section

/-!
# Empty strict tails at one particle or inverse temperature two
-/

open MeasureTheory Real Filter

noncomputable section

namespace Thermal.Stability.Rate

variable {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ : ℝ}

theorem empty_at_boundary (hν : ν.real Set.univ = 2 * π) (hn : 0 < n)
    (hγ : 0 < γ) (hg : γ ≤ 1) (hb : n = 1 ∨ γ = 1) (t : ℝ) :
    gaps ν n γ t = ∅ := by
  have he : threshold n γ = 0 := by
    rcases hb with rfl | rfl
    · exact threshold_single γ
    exact threshold_at_one hn
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro g ⟨P, ρ, ⟨d, -⟩, -, hp, rfl⟩
  have h := flowGap_bound ν hν hγ hg hn d.hρ d.h0 d.hP d.hp d.hm d.h1 d.hE d.hH d.hS one_pos
  rw [he] at hp
  exact (sub_pos.mp hp).not_ge (h.1.trans h.2)

end Thermal.Stability.Rate
