/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCommon

@[expose] public section

/-!
# Failure of a common lower bound near the upper endpoint

At each fixed cutoff the positive gaps are bounded by the splitting threshold.
It tends to zero while the comparison scale stays constant near one.
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

/-- A witness at a higher entropy cutoff also clears the prescribed cutoff. -/
theorem gaps_nonempty {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ : ℝ}
    (hν : ν.real univ = 2 * π) (hn : 2 ≤ n) (hγ : 0 < γ) (hg : γ < 1) (t : ℝ) :
    (gaps ν n γ t).Nonempty := by
  obtain ⟨_, _, T, _, _, h⟩ := endpoint_proved ν hν n γ hn hγ hg
  obtain ⟨g, P, ρ, ha, hk, hp, he⟩ := (h _ (le_max_left T t)).1
  exact ⟨g, P, ρ, ha, (le_max_right T t).trans hk, hp, he⟩

/-- Nonnegativity of the deficit bounds the supremum without assuming attainment. -/
theorem sup_le_threshold {ν : Measure Circle} [ν.IsHaarMeasure] {n : ℕ} {γ : ℝ}
    (hν : ν.real univ = 2 * π) (hn : 2 ≤ n) (hγ : 0 < γ) (hg : γ < 1) (t : ℝ) :
    sSup (gaps ν n γ t) ≤ threshold n γ := by
  apply csSup_le (gaps_nonempty hν hn hγ hg t)
  rintro g ⟨P, ρ, ha, _, _, rfl⟩
  exact sub_le_self _ (ha.1.nonneg hν hγ hg (by omega))

/-- A uniform positive lower multiple fails at any prescribed cutoff. -/
theorem no_common_lower (ν : Measure Circle) [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) (n : ℕ) (hn : 2 ≤ n) (c : ℝ) (hc : 0 < c) (t : ℝ) :
    ∀ᶠ γ : ℝ in 𝓝[<] 1, 0 < γ ∧
      (gaps ν n γ t).Nonempty ∧ BddAbove (gaps ν n γ t) ∧ sSup (gaps ν n γ t) < c * scale γ t := by
  have hn' : 0 < n := by omega
  have hlt : threshold n 1 < c * width t := by
    rw [threshold_at_one hn']
    exact mul_pos hc (exp_pos _)
  have hnear : ∀ᶠ γ : ℝ in 𝓝 1, threshold n γ < c * width t :=
    (threshold_continuousAt n zero_le_one).eventually_lt continuousAt_const hlt
  have hhalf : ∀ᶠ γ : ℝ in 𝓝 1, 1 / 2 < γ := Ioi_mem_nhds (by norm_num)
  filter_upwards [eventually_mem_nhdsWithin, hhalf.filter_mono nhdsWithin_le_nhds,
    hnear.filter_mono nhdsWithin_le_nhds] with γ hg hgt hbound
  have hγ : 0 < γ := (by norm_num : (0 : ℝ) < 1 / 2).trans hgt
  refine ⟨hγ, gaps_nonempty hν hn hγ hg t, gaps_bounded hν hn' hγ hg t, ?_⟩
  rw [scale, ite_eq_right hgt.not_gt, ite_eq_right hgt.ne']
  exact (sup_le_threshold hν hn hγ hg t).trans_lt hbound

end Thermal.Stability.Rate.Leading
