/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingTransfer
public import Thermal.LeadingFixed
public import Thermal.LeadingMoving
public import Thermal.LeadingSmall
public import Thermal.LeadingCount
public import Thermal.LeadingCritical
public import Thermal.LeadingLower
public import Thermal.LeadingMain

@[expose] public section

/-!
# Statement and boundary checks for the leading-term companion
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

example (ν : Measure Circle) [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) (n : ℕ) (hn : 2 ≤ n) (C : ℝ) (hc : 0 < C) (T : ℝ) :
    ∃ t : ℝ, T ≤ t ∧ ∀ᶠ γ : ℝ in 𝓝[≠] (1 / 2),
      γ ∈ Ioo (0 : ℝ) 1 ∧ ∃ g ∈ gaps ν n γ t, C * scale γ t < g :=
  no_common_upper ν hν n hn C hc T

example (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (N : ℕ) (a b : ℝ) (ha : 0 < a) (hb : b < 1)
    (upper : ∀ n : ℕ, 2 ≤ n → n ≤ N → fittedUpper ν n a b)
    (lower : ∀ n : ℕ, 2 ≤ n → n ≤ N → realizingTrials ν n a b) :
    compactLimit ν N a b :=
  from_width ν hν N a b ha hb upper lower

example (ν : Measure Circle) (n : ℕ) (hn : 2 ≤ n) (γ : ℝ)
    (hγ : 0 < γ) (hg : γ < 1) (h : compactLimit ν n γ γ) :
    fixedLimit ν n γ :=
  fixed_of_compact ν n hn γ hγ hg h

example (ν : Measure Circle) (n : ℕ) (hn : 2 ≤ n)
    (h : compactLimit ν n (1 / 4) (3 / 4)) : movingLimit ν n :=
  moving_of_compact ν n hn h

example (ν : Measure Circle) [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) (n : ℕ) (hn : 2 ≤ n) (c : ℝ) (hc : 0 < c) (t : ℝ) :
    ∀ᶠ γ : ℝ in 𝓝[<] 1, 0 < γ ∧
      (gaps ν n γ t).Nonempty ∧ BddAbove (gaps ν n γ t) ∧ sSup (gaps ν n γ t) < c * scale γ t :=
  no_common_lower ν hν n hn c hc t

example (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (γ : ℝ) (hγ : 0 < γ) (hg : γ < 1) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 0 < prediction n γ t ∧
      sSup (gaps ν n γ t) < prediction n γ t / 2 :=
  count_ceiling ν hν γ hγ hg t

example (ν : Measure Circle) [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) (n : ℕ) (hn : 2 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t : ℝ in atTop,
      let γ := 1 / (2 * t ^ 2)
      γ ∈ Ioo (0 : ℝ) 1 ∧ 0 < prediction n γ t ∧
        sSup (gaps ν n γ t) < (1 - ε) * prediction n γ t :=
  small_temperature_parameter ν hν n hn

-- At exactly zero log width the quotient cannot equal the nonzero continuous factor.
example (n : ℕ) : prediction n (1 / 2) (offset n (1 / 2)) /
    window n (1 / 2) (offset n (1 / 2)) ≠ 1 := by
  simp [window]

-- At the smallest allowed count, losing one lower contribution gives the wrong limit.
example : ¬ Tendsto (fun γ => (1 - 2 * γ) * (missing 2 γ + extra 2 γ)) (𝓝[≠] (1 / 2))
    (𝓝 (1 / π)) := by
  intro h
  have he := tendsto_nhds_unique (missing_add_extra_residue 2) h
  norm_num at he
  field_simp at he
  norm_num at he

-- A sign reversal of the expression above the transition cannot give the stated limit.
example : ¬ Tendsto (fun γ => (1 - 2 * γ) * belt 2 γ) (𝓝[≠] (1 / 2)) (𝓝 (2 / π)) := by
  intro h
  have h' : Tendsto (fun γ => (2 * γ - 1) * belt 2 γ) (𝓝[≠] (1 / 2)) (𝓝 (-(2 / π))) := by
    refine h.neg.congr' ?_
    filter_upwards with γ
    ring
  have he := tendsto_nhds_unique (belt_residue 2) h'
  norm_num at he
  field_simp at he
  norm_num at he

-- Countertests against removing the nonzero conditions in the algebraic helpers.
example : 2 * Gamma (0 + 1) ^ 2 / Gamma (2 * 0 + 1) ≠ 0 * (Gamma 0 ^ 2 / Gamma (2 * 0)) := by
  norm_num
example : (0 : ℝ) * 1 * (1 * (1 / 0)) ≠ 1 * 1 * 1 := by norm_num

-- Exactly at half the matched prediction and logarithmic window agree for all cutoffs.
example (n : ℕ) (t : ℝ) : prediction n (1 / 2) t = window n (1 / 2) t := by
  simp only [prediction, profile, window, lt_self_iff_false, ite_false, ite_true]
  ring

example (ν : Measure Circle) [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) (n : ℕ) (hn : 2 ≤ n) (C : ℝ) (hc : 0 < C) :
    ∀ᶠ γ : ℝ in 𝓝[≠] (1 / 2), γ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ C * scale γ t < sSup (gaps ν n γ t) :=
  critical_obstruction ν hν n hn C hc

-- Even a separate onset at each temperature cannot bound the whole punctured interval.
example (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (n : ℕ) (hn : 2 ≤ n) (C : ℝ) (hc : 0 < C) :
    ¬ ∃ᶠ γ : ℝ in 𝓝[≠] (1 / 2), γ ∉ Ioo (0 : ℝ) 1 ∨
      ∃ T : ℝ, ∀ t : ℝ, T ≤ t → sSup (gaps ν n γ t) ≤ C * scale γ t := by
  intro h
  obtain ⟨γ, h₁, h₂, h₃⟩ := (h.and_eventually (critical_obstruction ν hν n hn C hc)).exists
  rcases h₁ with h₁ | ⟨T, h⟩
  · exact h₁ h₂
  obtain ⟨t, ht, hg⟩ := h₃ T
  exact hg.not_ge (h t ht)

example (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (n : ℕ) (hn : 2 ≤ n) (a b : ℝ) (ha : 0 < a) (hb : b < 1) :
    realizingTrials ν n a b :=
  trial_input ν hν n hn a b ha hb

example (ν : Measure Circle) [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) (γ : ℝ) (hγ : 0 < γ) (hg : γ < 1)
    (C : ℝ) (hc : 0 < C) :
    ∃ n : ℕ, 2 ≤ n ∧ ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ C * scale γ t < sSup (gaps ν n γ t) :=
  count_obstruction ν hν γ hγ hg C hc

-- Allow a different starting time for every count.
example (ν : Measure Circle) [ν.IsHaarMeasure]
    (hν : ν.real univ = 2 * π) (γ : ℝ) (hγ : 0 < γ) (hg : γ < 1)
    (C : ℝ) (hc : 0 < C) :
    ¬ ∀ n : ℕ, 2 ≤ n → ∃ T : ℝ, ∀ t : ℝ, T ≤ t → sSup (gaps ν n γ t) ≤ C * scale γ t := by
  intro h
  obtain ⟨n, hn, h₁⟩ := count_obstruction ν hν γ hγ hg C hc
  obtain ⟨T, h₂⟩ := h n hn
  obtain ⟨t, ht, h₃⟩ := h₁ T
  exact h₃.not_ge (h₂ t ht)

-- Test both endpoints of the variable cutoff and the empty crowded event at count two.
open Cap

example (I : Set Circle) : crowded 2 I = ∅ := by
  ext z
  change 3 ≤ (occupants I z).card ↔ z ∈ ∅
  have hn := Finset.card_le_univ (occupants I z)
  rw [Fintype.card_fin] at hn
  exact iff_of_false (by omega) (notMem_empty _)

example (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (m : ℕ) (hm : 0 < m) (γ x t : ℕ → ℝ) (g : ℝ) (hg : 0 < g) (hl : g < 1 / 2)
    (hγ : Tendsto γ atTop (𝓝 g)) (hx : Tendsto x atTop atTop)
    (ht : ∀ᶠ k in atTop, t k ∈ Icc (3 / 4) (5 / 4))
    (ε : ℝ) (hε : 0 < ε)
    (hf : ∃ᶠ k in atTop, ε ≤ dist (capMass ν m (γ k) (x k) (t k) (balancedPool m (x k)) /
      profile (m + 1) (γ k) (x k)) 1) : False := by
  exact hf ((Metric.tendsto_nhds.mp (cap_below hν hm hg hl hγ hx ht) ε hε).mono
    fun _ hk => hk.not_ge)


example (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (m : ℕ) (hm : 0 < m) (γ x t : ℕ → ℝ)
    (hγ : Tendsto γ atTop (𝓝 (1 / 2))) (hx : Tendsto x atTop atTop)
    (ht : ∀ᶠ k in atTop, t k ∈ Icc (3 / 4) (5 / 4))
    (ε : ℝ) (hε : 0 < ε)
    (hf : ∃ᶠ k in atTop, ε ≤ dist (capMass ν m (γ k) (x k) (t k) (balancedPool m (x k)) /
      profile (m + 1) (γ k) (x k)) 1) : False := by
  exact hf ((Metric.tendsto_nhds.mp (cap_transition hν hm hγ hx ht) ε hε).mono
    fun _ hk => hk.not_ge)


example (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (n : ℕ) (hn : 2 ≤ n) (a b : ℝ) (ha : 0 < a) (hb : b < 1) :
    fittedUpper ν n a b :=
  upper_input ν hν n hn a b ha hb

example (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π) :
    (∀ (N : ℕ) (a b : ℝ), 0 < a → b < 1 → compactLimit ν N a b) ∧
    (∀ (n : ℕ) (γ : ℝ), 2 ≤ n → 0 < γ → γ < 1 → fixedLimit ν n γ) ∧
    (∀ n : ℕ, 2 ≤ n → movingLimit ν n) :=
  leading_term ν hν

-- A bad law cannot defeat every fitted coordinate along arbitrarily late cutoffs.
example (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (n : ℕ) (hn : 2 ≤ n) (a b : ℝ) (ha : 0 < a) (hb : b < 1) (η : ℝ) (hη : 0 < η)
    (bad : ∀ T : ℝ, ∃ γ ∈ Icc a b, ∃ (P : (Fin n → Circle) → ℝ) (ρ : Circle → ℝ),
      admissible ν P ρ ∧ T ≤ Stability.joint ν γ P ∧ deficit ν γ P ρ < threshold n γ ∧
      ∀ x : ℝ, Stability.joint ν γ P ≤ x + offset n γ + η →
        (1 + η) * profile n γ x < threshold n γ - deficit ν γ P ρ) : False := by
  obtain ⟨T, h⟩ := upper_input ν hν n hn a b ha hb η hη
  obtain ⟨γ, hγ, P, ρ, d, hk, hg, hf⟩ := bad T
  obtain ⟨x, hx, he⟩ := h γ hγ P ρ d hk hg
  exact (hf x hx).not_ge he

-- Count and temperature may both depend on the proposed cutoff.
example (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (N : ℕ) (a b : ℝ) (ha : 0 < a) (hb : b < 1) (ε : ℝ) (he : 0 < ε)
    (bad : ∀ T : ℝ, ∃ n : ℕ, 2 ≤ n ∧ n ≤ N ∧ ∃ γ ∈ Icc a b, ∃ t ≥ T,
      ε ≤ |sSup (gaps ν n γ t) / prediction n γ t - 1|) : False := by
  obtain ⟨T, h⟩ := (leading_term ν hν).1 N a b ha hb ε he
  obtain ⟨n, hn, hN, γ, hγ, t, ht, hf⟩ := bad T
  exact (h n hn hN γ hγ t ht).2.2.2.not_ge hf

-- The two-particle critical law includes the actual additive entropy offset.
example (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π) :
    Tendsto (fun t => sSup (gaps ν 2 (1 / 2) t) / scale (1 / 2) t)
      atTop (𝓝 (1 / π * exp (offset 2 (1 / 2) / 2))) := by
  have h := ((leading_term ν hν).2.1 2 (1 / 2) le_rfl one_half_pos (by norm_num)).2
  norm_num [leading] at h ⊢
  exact h

-- Permit infinitely many crossings of the critical parameter.
example (ν : Measure Circle) [ν.IsHaarMeasure] (hν : ν.real univ = 2 * π)
    (n : ℕ) (hn : 2 ≤ n) (γ t : ℕ → ℝ) (hq : ∀ i, γ i ∈ Ioo (0 : ℝ) 1)
    (hg : Tendsto γ atTop (𝓝 (1 / 2))) (ht : Tendsto t atTop atTop)
    (ε : ℝ) (he : 0 < ε)
    (bad : ∃ᶠ j in atTop, ε ≤ dist (sSup (gaps ν n (γ j) (t j)) / window n (γ j) (t j)) 1) :
    False := by
  have h := (leading_term ν hν).2.2 n hn γ t hq hg ht
  exact bad ((Metric.tendsto_nhds.mp h ε he).mono fun _ hj => hj.not_ge)

end Thermal.Stability.Rate.Leading
