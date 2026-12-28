module

public import FccCellProof

/-! P25. Uniform mass for projected derivatives on a fixed cell and simplex. -/

public section

namespace Fcc

/-- Given a linear interpolation gradient reproducing rigid motions on a parent cell,
one choice of edge coefficients works for all fields, uniformly in the unit direction. -/
theorem cellDirections (P : Finset Point) (hP : unitCell P) (E : Finset Edge)
    (hE : ∀ i ∈ P, ∀ j ∈ P, dist i j = 1 → s(i, j) ∈ E)
    (D : (Point → Point) →ₗ[ℝ] (Point →ₗ[ℝ] Point))
    (ha : ∀ (w : Point → Point) (a : Point) (A : Point →ₗ[ℝ] Point),
      (∀ z, inner ℝ z (A z) = 0) → (∀ z ∈ P, w z = a + A z) → D w = A) :
    ∃ (K : ℝ) (c : Point → E → ℝ), 0 < K ∧
      (∀ n, ‖n‖ = 1 → (∑ e, |c n e|) ≤ K) ∧
      ∀ n w, inner ℝ n (D w n) = ∑ e : E, c n e * edgeForm w e.val := by
  obtain ⟨U, hu⟩ := cellFactor P hP E hE
  let f (n : Point) : (Point → Point) →ₗ[ℝ] ℝ :=
    { toFun := fun w => inner ℝ n (D w n)
      map_add' := by intros; simp [inner_add_right]
      map_smul' := by intros; simp [real_inner_smul_right] }
  let c (n : Point) (e : E) := f n (U e)
  have hcont : Continuous (fun n => ∑ e : E, |c n e|) := by
    refine continuous_finsetSum _ fun e _ => ?_
    exact (continuous_id.inner (𝕜 := ℝ) (D (U e)).continuous_of_finiteDimensional).abs
  obtain ⟨K, hK⟩ := (isCompact_sphere (0 : Point) 1).bddAbove_image hcont.continuousOn
  refine ⟨max 1 K, c, zero_lt_one.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro n hn
    exact (hK ⟨n, by simpa [Metric.mem_sphere] using hn, rfl⟩).trans (le_max_right _ _)
  · intro n
    apply (hu (f n) ?_).1
    intro w a A hA hw
    change inner ℝ n (D w n) = 0
    rw [ha w a A hA hw, hA]

end Fcc
