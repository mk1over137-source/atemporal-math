module

public import FccForce

/-! P33. Sum the boundary discrepancy only over complete reference shells. -/

public section

open scoped Classical

namespace Fcc

/-- Shell-by-shell domination of one signed sum. -/
private theorem byShell {S : Finset Point} {T : ℝ}
    (hS : (S : Set Point) = {v ∈ lattice | 1 < ‖v‖ ∧ ‖v‖ ≤ T}) (f : Point → ℝ)
    (g : ℝ → ℝ)
    (h : ∀ r : ℝ, 1 < r → ∀ A : Finset Point, A.Nonempty →
      (A : Set Point) = {v ∈ lattice | ‖v‖ = r} →
        |∑ v ∈ A, f v| ≤ A.card * g r) :
    |∑ v ∈ S, f v| ≤ ∑ v ∈ S, g ‖v‖ := by
  have hm (v : Point) (hv : v ∈ S) : ‖v‖ ∈ S.image (fun w => ‖w‖) :=
    Finset.mem_image_of_mem (fun w => ‖w‖) hv
  rw [← Finset.sum_fiberwise_of_maps_to hm f,
    ← Finset.sum_fiberwise_of_maps_to hm (fun v => g ‖v‖)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hr
  have hw' := ((Set.ext_iff.mp hS w).mp hw).2
  let A := S.filter fun v => ‖v‖ = ‖w‖
  have ha : (A : Set Point) = {v ∈ lattice | ‖v‖ = ‖w‖} := by
    ext v
    rw [Finset.mem_coe, Finset.mem_filter, ← Finset.mem_coe, hS]
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hw'⟩, h.2⟩⟩
  have he : (∑ v ∈ A, g ‖v‖) = A.card * g ‖w‖ := by
    rw [Finset.sum_congr rfl (show ∀ v ∈ A, g ‖v‖ = g ‖w‖ from
      fun v hv => congrArg g (Finset.mem_filter.mp hv).2), Finset.sum_const, nsmul_eq_mul]
  exact (h _ hw'.1 A ⟨w, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩ ha).trans_eq he.symm

/-- The linear discrepancy is bounded uniformly in the radial cutoff, including
shells for which not a single root was retained. -/
theorem totalLoss (B : ℝ) (hB : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ (α L κ : ℝ) (V : ℝ → ℝ), 0 < α → α < 1 / 10 →
      admissible κ α V → ∀ X : Finset Point, separated α X →
      ∀ (E : Point → Finset Edge) (c : Point → Edge → ℝ) (u : Point → Point → Point),
        family B E c →
        (∀ x ∈ X, 2 ≤ chartRadius α L X x →
          chart α (40 * chartRadius α L X x) B X x (u x)) →
        shellBalance α L B X E c u →
        ∀ (T : ℝ) (S : Finset Point),
        (S : Set Point) = {v ∈ lattice | 1 < ‖v‖ ∧ ‖v‖ ≤ T} →
        |∑ v ∈ S, slopeLoss V α L X E c u v| ≤ D * α * (bad α L X).card := by
  obtain ⟨K, hK, hp⟩ := shellSlope
  obtain ⟨F, hF, hsum⟩ := finiteShellSums 5 (by decide)
  refine ⟨K * B * F, by positivity, ?_⟩
  intro α L κ V hα ha hV X hs E c u hf hu hb T S hS
  let M := K * B * α * (bad α L X).card
  refine (byShell hS _ (fun r => M * (r ^ 5)⁻¹) ?_).trans ?_
  · intro r hr A hn hA
    obtain ⟨v, hv⟩ := hn
    obtain ⟨hl, hv'⟩ := (Set.ext_iff.mp hA v).mp hv
    apply shellLoss (K := K) hf hα hs hu hb V hr A hA
    have h := hp κ α hα ha V hV v hl (by rwa [hv'])
    rw [hv'] at h
    have h1 : α ^ ((1 : ℝ) / 4) ≤ 1 :=
      Real.rpow_le_one hα.le (by linarith) (by norm_num)
    have : 0 < r := by linarith
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK.le h1)
      (by positivity))
  · have ht := hsum S (fun v hv => ((Set.ext_iff.mp hS v).mp hv).1)
    rw [Finset.filter_true_of_mem (fun v hv => ((Set.ext_iff.mp hS v).mp hv).2.1)] at ht
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left ht (show 0 ≤ M by unfold M; positivity)).trans_eq
      (by unfold M; ring)

end Fcc
