module

public import FccInterior
public import FccOverlap
public import FccCommon
public import FccPartition

/-! P30–P33. The two stress conclusions with one common radius and constant. -/

@[expose] public section

open scoped Classical

namespace Fcc

/-- The joint conclusion inside the stress statement, with all choices explicit.
There is no restriction on the finite selection of lattice vectors. -/
def stressOn (L C a : ℝ) (E : Point → Finset Edge) (c : Point → Edge → ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < min a (1 / 10) → ∀ X : Finset Point, X.Nonempty →
    separated α X → ∃ u : Point → Point → Point,
      (∀ x ∈ X, 2 ≤ chartRadius α L X x →
        chart α (40 * chartRadius α L X x) C X x (u x)) ∧
      shellBalance α L C X E c u ∧
      ∀ (κ : ℝ) (V : ℝ → ℝ), admissible κ α V →
        ∀ S : Finset Point, (S : Set Point) ⊆ lattice →
          (∑ x ∈ X, ∑ v ∈ S, if retained α L X x v then
            |bondError V E c (u x) x v| else 0) ≤ C * α ^ ((1 : ℝ) / 4) * strain α X

private theorem shellBalance_mono {L α A B : ℝ} {X : Finset Point} {E : Point → Finset Edge}
    {c : Point → Edge → ℝ} {u : Point → Point → Point}
    (h : shellBalance α L A X E c u) (hle : A ≤ B) : shellBalance α L B X E c u := by
  intro r S hr hS
  obtain ⟨he, ht⟩ := h r S hr hS
  exact ⟨he, ht.trans (by gcongr)⟩

/-- Choose the exclusion radius after any other fixed-radius requirements. -/
theorem stressAbove (hd : degreeClaim) (hc : chartClaim) (hb : bondStrainClaim) :
    ∃ L₀ C a : ℝ, ∃ E c, 16 < L₀ ∧ 0 < C ∧ 0 < a ∧ C * a < 1 / 10 ∧
      family C E c ∧ ∀ L : ℝ, L₀ ≤ L → stressOn L C a E c := by
  obtain ⟨L₀, t, A, hL, ht, hA, chooseCharts⟩ := chartsAbove hd hc
  obtain ⟨K, hK, E, c, hf⟩ := reconstructionProof
  let B := max A K
  have hB : 0 < B := hA.trans_le (le_max_left _ _)
  have hf' : family B E c := family_mono hf (le_max_right _ _)
  obtain ⟨b, D, hb', hD, hcost⟩ := retainedTaylor hb B hB
  obtain ⟨d, hd', hinterior⟩ := interiorOfOverlap overlapProof
  obtain ⟨s, F, hs, hF, hbound⟩ := boundaryOfInterior hd B hB
  let C := max B (max D F)
  have hBC : B ≤ C := le_max_left _ _
  have hC := hB.trans_le hBC
  let a := min (min t b) (min s (min (d / B) ((1 / 20) / C)))
  have ha : 0 < a := by unfold a; positivity
  have hcap : C * a < 1 / 10 := by
    have h : a ≤ (1 / 20) / C :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith [(le_div_iff₀ hC).mp h]
  refine ⟨L₀, C, a, E, c, hL, hC, ha, hcap, family_mono hf' hBC, ?_⟩
  intro L hL' α hα hsmall X hn hsep
  simp only [a, lt_min_iff] at hsmall
  obtain ⟨⟨⟨ht', hb₁⟩, hs', hd₁, -⟩, ha'⟩ := hsmall
  obtain ⟨hne, u, hu⟩ := chooseCharts L α hL' hα (lt_min ht' ha') X hn hsep
  have hu' (x) (hx : x ∈ X) (hr : 2 ≤ chartRadius α L X x) :=
    chart_mono (hu x hx hr) hα.le hA.le (show A ≤ B from le_max_left _ _)
  have hdeep := hinterior B E c hf' α L hα hB (by linarith [(lt_div_iff₀ hB).mp hd₁]) X hne u hu'
  have huF := hbound E c hf' α L hα (lt_min hs' ha') X hsep u hu' hdeep
  have hFC : F ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨u, fun x hx hr => chart_mono (hu' x hx hr) hα.le hB.le hBC,
    shellBalance_mono huF hFC, ?_⟩
  intro κ V hV S hS
  have hDC : D ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hq := strain_nonneg α X
  exact (hcost E c hf' α L hα (lt_min hb₁ ha') X hsep u hu' κ V hV S hS).trans (by gcongr)

/-- The frozen stress target requires just the degree, chart and local nonlinear bounds. -/
theorem stressOfChart (hd : degreeClaim) (hc : chartClaim) (hb : bondStrainClaim) :
    stressClaim := by
  obtain ⟨L, C, a, E, c, hL, hC, ha, hcap, hf, h⟩ := stressAbove hd hc hb
  refine ⟨L, C, E, c, hL, hC, hf, ?_⟩
  intro κ _
  refine ⟨a, ha, hcap, ?_⟩
  intro α hα hs X hn hsep
  obtain ⟨u, hu, hbal, ht⟩ := h L le_rfl α hα hs X hn hsep
  exact ⟨u, hu, hbal, ht κ⟩

end Fcc
