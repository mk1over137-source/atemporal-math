module

public import FccInterfaces
public import FccCover

/-! P24. Restrict local edge formulas on a closed cover to successive pieces of the bond. -/

public section

namespace Fcc

/-- Each piece uses one covering interval for its coefficients and both endpoint evaluations.
Overlaps require no agreement of coefficient arrays because the interpolant is fixed. -/
theorem segmentedOfCover {ι : Type*} {K : ℝ} {v : Point} {E : Finset Edge}
    {u : (Point → Point) → Point → Point} (I : Finset ι) (a b : ι → ℝ) (c : ι → Edge → ℝ)
    (cover : ∀ s ∈ Set.Icc 0 ‖v‖, ∃ j ∈ I, s ∈ Set.Icc (a j) (b j))
    (hE : ∀ e ∈ E, unitBond e ∧ nearSegment v e)
    (hu : ∀ w, Set.EqOn (u w) w lattice ∧ ∀ P : Finset Point, unitCell P →
      (P : Set Point) ⊆ lattice → interpolates (u w) P)
    (hc : ∀ j ∈ I, (∑ e ∈ E, |c j e|) ≤ K ∧
      (∀ w, ∀ s ∈ Set.Icc (a j) (b j), ∀ t ∈ Set.Icc (a j) (b j),
        inner ℝ v (u w (along v s) - u w (along v t)) / ‖v‖ =
          (s - t) * ∑ e ∈ E, c j e * edgeForm w e) ∧
      ∀ e ∈ E, c j e ≠ 0 → ∀ x ∈ e, ∀ s ∈ Set.Icc (a j) (b j),
        dist x (along v s) ≤ Real.sqrt 2) :
    ∃ n t d, segmented K v n t E d u := by
  obtain ⟨n, t, h0, hn, hcut⟩ := partitionClosedIntervals I a b (norm_nonneg v) cover
  let d (i : ℕ) := if hi : i < n then c (hcut i hi).2.choose else 0
  refine ⟨n, t, d, h0, hn, hE, hu, ?_⟩
  intro i hi
  have hinc := (hcut i hi).1
  obtain ⟨hj, hsub⟩ := (hcut i hi).2.choose_spec
  obtain ⟨hmass, hdiff, htube⟩ := hc _ hj
  simp only [d, dite_eq_left hi]
  refine ⟨hinc, hmass, ?_, ?_⟩
  · intro w s hs
    exact hdiff w s (hsub hs) (t i) (hsub (Set.left_mem_Icc.mpr hinc.le))
  · intro e he hne x hx s hs
    exact htube e he hne x hx s (hsub hs)

end Fcc
