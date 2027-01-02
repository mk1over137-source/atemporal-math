/-
Copyright (c) 2027 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.LeadingCapture

@[expose] public section

/-!
# A sequential criterion for the fitted upper bound
-/

open MeasureTheory Real Filter Set Topology

noncomputable section

namespace Thermal.Stability.Rate.Leading

variable {ν : Measure Circle} [ν.IsHaarMeasure] {m : ℕ} {a b : ℝ}

/-- Uniformity along every vanishing-error comparison sequence. -/
def windowUpper (ν : Measure Circle) (m : ℕ) : Prop :=
  ∀ (γ : ℕ → ℝ) (w : ℕ → Window m) (g c L : ℝ), 0 < g → g < 1 → 0 < c → 0 < L →
    Tendsto γ atTop (𝓝 g) → Tendsto (fun j => (w j).x) atTop atTop →
    (∀ j, Selected ν (γ j) c L (w j)) →
    Tendsto (fun j => poolError ν m (width (w j).x) (w j).ρ) atTop (𝓝 0) →
    ∀ P : ℕ → (Fin (m + 1) → Circle) → ℝ, ∀ ρ : ℕ → Circle → ℝ,
      (∀ j, admissible ν (P j) (ρ j)) →
      (∀ j, deficit ν (γ j) (P j) (ρ j) ≤ threshold (m + 1) (γ j)) →
      (∀ j, returnsFits ν (P j) (w j).P) →
      ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
        Stability.joint ν (γ j) (P j) ≤ (w j).x + offset (m + 1) (γ j) + η ∧
        (w j).gap ν (γ j) ≤ (1 + η) * profile (m + 1) (γ j) (w j).x

private theorem capture_sequence (hν : ν.real univ = 2 * π) (hm : 0 < m) (ha : 0 < a) (hb : b < 1)
    {g : ℝ} {γ : ℕ → ℝ} (hg : g ∈ Icc a b) (hγ : ∀ j, γ j ∈ Icc a b)
    (hl : Tendsto γ atTop (𝓝 g))
    {P : ℕ → (Fin (m + 1) → Circle) → ℝ} {ρ : ℕ → Circle → ℝ}
    (d : ∀ j, admissible ν (P j) (ρ j))
    (hf : ∀ j, deficit ν (γ j) (P j) (ρ j) ≤ threshold (m + 1) (γ j))
    (hj : Tendsto (fun j => Stability.joint ν (γ j) (P j)) atTop atTop) :
    ∃ (f : ℕ → ℕ) (w : ℕ → Window m) (c L : ℝ), 0 < c ∧ 0 < L ∧ Tendsto f atTop atTop ∧
      Tendsto (fun j => (w j).x) atTop atTop ∧
      (∀ j, Selected ν (γ (f j)) c L (w j)) ∧
      Tendsto (fun j => poolError ν m (width (w j).x) (w j).ρ) atTop (𝓝 0) ∧
      (∀ j, returnsFits ν (P (f j)) (w j).P) ∧
      (∀ j, deficit ν (γ (f j)) (w j).P (w j).ρ ≤ deficit ν (γ (f j)) (P (f j)) (ρ (f j))) := by
  obtain ⟨c, L, hc, hL, h⟩ := capture hν hm ha hb
  let ε (j : ℕ) := 1 / (j + 1 : ℝ)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose δ hp ht using fun j : ℕ =>
    h j (Nat.cast_nonneg j) (ε j) (by unfold ε; positivity)
  have test (j : ℕ) := split_moving hν hm (ha.trans_le hg.1) (hg.2.trans_lt hb) hl d hf hj (hp j)
  choose f hf' hs using fun j => ((eventually_ge_atTop j).and (test j)).exists
  choose w hw hx hh hr hq using fun j => ht j _ (hγ (f j)) _ _ (hf (f j)) (hs j)
  refine ⟨f, w, c, L, hc, hL, tendsto_atTop_mono hf' tendsto_id,
    tendsto_atTop_mono hx tendsto_natCast_atTop_atTop, hw, ?_, hr, hq⟩
  exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) hh he

theorem upper_of_windows (hν : ν.real univ = 2 * π) (hm : 0 < m)
    (ha : 0 < a) (hb : b < 1) (h : windowUpper ν m) : fittedUpper ν (m + 1) a b := by
  intro η hη
  by_contra! fail
  choose γ hγ P ρ d hk hf hn using fun j : ℕ => fail (j : ℝ)
  obtain ⟨g, hg, s, hs, hl⟩ := isCompact_Icc.tendsto_subseq hγ
  have ht := tendsto_atTop_mono hk tendsto_natCast_atTop_atTop
  obtain ⟨f, w, c, L, hc, hL, hu, hx, hw, hh, hr, hq⟩ :=
    capture_sequence (P := P ∘ s) (ρ := ρ ∘ s) hν hm ha hb hg (fun j => hγ (s j)) hl
      (fun j => d (s j)) (fun j => (hf (s j)).le) (ht.comp hs.tendsto_atTop)
  have hit := h ((γ ∘ s) ∘ f) w g c L (ha.trans_le hg.1) (hg.2.trans_lt hb) hc hL
    (hl.comp hu) hx hw hh ((P ∘ s) ∘ f) ((ρ ∘ s) ∘ f) (fun j => d (s (f j)))
    (fun j => (hf (s (f j))).le) hr η hη
  obtain ⟨j, hj, hcost⟩ := hit.exists
  exact (hn (s (f j)) _ hj).not_ge ((sub_le_sub_left (hq j) _).trans hcost)

end Thermal.Stability.Rate.Leading
