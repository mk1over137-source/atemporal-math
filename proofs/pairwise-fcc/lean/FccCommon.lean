module

public import FccCentres

/-! P23. Use a common collar by enlarging the cutoff in the good-site test. -/

public section

open scoped Classical

namespace Fcc

/-- Enlarging the exclusion radius can only remove good sites. -/
theorem good_antitone {L M : ℝ} (α : ℝ) (X : Finset Point) (h : L ≤ M) :
    good α M X ⊆ good α L X := by
  intro x hx
  obtain ⟨hx', hf⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hx', fun y hy => h.trans_lt (hf y hy)⟩

/-- The bad set grows. Hexagonal type itself is independent of the chosen radius. -/
theorem bad_mono {L M : ℝ} (α : ℝ) (X : Finset Point) (h : L ≤ M) :
    bad α L X ⊆ bad α M X := by
  intro x hx
  obtain ⟨hx', hf⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hx', hf.imp_left fun hn hg => hn (good_antitone α X h hg)⟩

/-- Active charts and a nonempty bad set simultaneously for every sufficiently large collar.
A larger collar only reduces the requested domain at a surviving centre. -/
theorem chartsAbove (hd : degreeClaim) (hc : chartClaim) :
    ∃ L₀ a B : ℝ, 16 < L₀ ∧ 0 < a ∧ 0 < B ∧
      ∀ L α : ℝ, L₀ ≤ L → 0 < α → α < min a (1 / 10) →
      ∀ X : Finset Point, X.Nonempty → separated α X →
        (bad α L X).Nonempty ∧
        ∃ u : Point → Point → Point, ∀ x ∈ X, 2 ≤ chartRadius α L X x →
          chart α (40 * chartRadius α L X x) B X x (u x) := by
  obtain ⟨L₀, a, B, hL, ha, hB, -, h⟩ := hc
  obtain ⟨b, hb, hx⟩ := exposureOfDegree hd
  refine ⟨L₀, min a b, B, hL, lt_min ha hb, hB, ?_⟩
  intro L α hLL hα hsmall X hn hs
  obtain ⟨ht, hten⟩ := lt_min_iff.mp hsmall
  obtain ⟨ha', hb'⟩ := lt_min_iff.mp ht
  have he := (hx α hα (lt_min hb' hten) X hn hs).2
  refine ⟨he.mono (deficient_subset_bad (by linarith : 0 ≤ L) X), ?_⟩
  have select (x : Point) (hx : x ∈ X) (hr : 2 ≤ chartRadius α L X x) :=
    h α hα ha' X hs x hx (40 * chartRadius α L X x) (by linarith)
      (fun y hy => by rw [dist_comm]; linarith [depth_le_dist (bad_mono α X hLL hy) x])
  choose! u hu using select
  exact ⟨u, hu⟩

/-- Enlarging the uniform constant does not change the coefficients or their support. -/
theorem family_mono {A B : ℝ} {E : Point → Finset Edge} {c : Point → Edge → ℝ}
    (hf : family A E c) (h : A ≤ B) : family B E c := by
  intro v hv hr
  obtain ⟨hs, hz, hl, hm, hd, he⟩ := hf v hv hr
  refine ⟨?_, hz, hl, hm.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)), hd, he⟩
  intro e he'
  obtain ⟨hu, ht, hc⟩ := hs e he'
  exact ⟨hu, ht, hc.trans h⟩

end Fcc
