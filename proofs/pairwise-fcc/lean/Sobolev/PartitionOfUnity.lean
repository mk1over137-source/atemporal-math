-- Modified for the FCC project. Lean 4.37 compatibility and proof or lint changes.
/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib

/-!
# A smooth partition of unity of an open set by compactly supported functions

For an open `Ω ⊆ ℝ^d` there are smooth `ψ j`, `j : ℕ`, and open `V j` with compact closure in `Ω`,
`tsupport (ψ j) ⊆ V j`, the family `V j` locally finite in `Ω`, and `∑ᶠ j, ψ j = 1` on `Ω`.
Used for the Meyers–Serrin approximation theorem.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

noncomputable section

open Set Filter Topology

namespace Sobolev

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A compact exhaustion of an open set `Ω`, starting with `K 0 = ∅`. -/
private lemma exists_compact_exhaustion_open {Ω : Set E} (hΩ : IsOpen Ω) :
    ∃ K : ℕ → Set E, (∀ n, IsCompact (K n)) ∧ K 0 = ∅ ∧ Monotone K ∧
      (∀ n, K n ⊆ interior (K (n + 1))) ∧ (∀ n, K n ⊆ Ω) ∧ (∀ x ∈ Ω, ∃ n, x ∈ K n) := by
  have : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  let C : CompactExhaustion Ω := (CompactExhaustion.choice Ω).shiftr
  refine ⟨fun n => Subtype.val '' C n, fun n => (C.isCompact n).image continuous_subtypeVal,
    by simp only [image_eq_empty]; rfl, fun m n h => image_mono (C.subset h),
    fun n => ?_, fun n => by rintro _ ⟨y, -, rfl⟩; exact y.2,
    fun x hx => ⟨C.find ⟨x, hx⟩, ⟨x, hx⟩, C.mem_find _, rfl⟩⟩
  refine (image_mono (C.subset_interior_succ n)).trans
    (interior_maximal (image_mono interior_subset) ?_)
  exact hΩ.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior

/-- A smooth cutoff `η ∈ [0,1]`, equal to `1` on the compact `K`, with `tsupport η ⊆ U`. -/
private lemma exists_smooth_cutoff_pou {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ η : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ (∀ x ∈ K, η x = 1) ∧ tsupport η ⊆ U := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨η, hη, -, hsupp, hone⟩ := exists_contMDiff_support_eq_eq_one_iff
    (I := modelWithCornersSelf ℝ E) (s := Metric.thickening δ K) (t := K)
    Metric.isOpen_thickening hK.isClosed (Metric.self_subset_thickening hδ K)
  refine ⟨η, contMDiff_iff_contDiff.mp hη, fun x hx => (hone x).1 hx, ?_⟩
  rw [tsupport, hsupp]
  exact (Metric.closure_thickening_subset_cthickening δ K).trans hδU

theorem exists_partitionOfUnity_open {Ω : Set E} (hΩ : IsOpen Ω) :
    ∃ (ψ : ℕ → E → ℝ) (V : ℕ → Set E),
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j)) ∧
      (∀ j, IsOpen (V j)) ∧ (∀ j, IsCompact (closure (V j))) ∧ (∀ j, closure (V j) ⊆ Ω) ∧
      (∀ j, tsupport (ψ j) ⊆ V j) ∧
      (∀ x ∈ Ω, ∃ U ∈ 𝓝 x, {j | (V j ∩ U).Nonempty}.Finite) ∧
      (∀ x ∈ Ω, ∑ᶠ j, ψ j x = 1) := by
  obtain ⟨K, hKc, hK0, hKmono, hKint, hKΩ, hKcov⟩ := exists_compact_exhaustion_open hΩ
  have hη := fun n => exists_smooth_cutoff_pou (hKc n) isOpen_interior (hKint n)
  choose η hηs hη1 hηsupp using hη
  -- `χ 0 = 0`, `χ n = η n` otherwise; `ψ j = χ (j+1) - χ j`.
  let χ : ℕ → E → ℝ := fun n => if n = 0 then 0 else η n
  have hχs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n) := fun n => by
    by_cases h : n = 0
    · simp only [χ, h, ite_true]; exact contDiff_const
    · simp [χ, h, hηs n]
  have hχ1 : ∀ n, ∀ x ∈ K n, χ n x = 1 := fun n x hx => by
    by_cases h : n = 0
    · subst h; simp [hK0] at hx
    · simp [χ, h, hη1 n x hx]
  have hχsupp : ∀ n, tsupport (χ n) ⊆ interior (K (n + 1)) := fun n => by
    by_cases h : n = 0
    · simp [χ, h]
    · simpa [χ, h] using hηsupp n
  have hint_mono : Monotone fun n => interior (K n) := fun m n h => interior_mono (hKmono h)
  refine ⟨fun j x => χ (j + 1) x - χ j x, fun j => interior (K (j + 2)) \ K (j - 1),
    fun j => (hχs _).sub (hχs _), fun j => isOpen_interior.sdiff (hKc _).isClosed,
    fun j => (hKc (j + 2)).of_isClosed_subset isClosed_closure
      ((closure_mono (sdiff_subset.trans interior_subset)).trans
        (hKc _).isClosed.closure_subset),
    fun j => (closure_mono (sdiff_subset.trans interior_subset)).trans
      ((hKc _).isClosed.closure_subset.trans (hKΩ _)), fun j => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · intro x hx
    refine ⟨?_, fun hxK => ?_⟩
    · rcases tsupport_sub _ _ hx with h | h
      · exact hχsupp _ h
      · exact hint_mono (by omega) (hχsupp _ h)
    · -- `ψ j` vanishes on the open set `interior (K j) ⊇ K (j - 1)`.
      have hW : x ∈ interior (K j) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp [hK0] at hxK
        · simpa [Nat.sub_add_cancel hj] using hKint (j - 1) hxK
      refine notMem_tsupport_iff_eventuallyEq.2
        (Filter.eventually_of_mem (isOpen_interior.mem_nhds hW) fun y hy => ?_) hx
      have hy' := interior_subset hy
      simp [hχ1 _ _ hy', hχ1 _ _ (hKmono (Nat.le_succ j) hy')]
  · obtain ⟨n, hn⟩ := hKcov x hx
    refine ⟨interior (K (n + 1)), isOpen_interior.mem_nhds (hKint n hn),
      (Finset.range (n + 2)).finite_toSet.subset fun j ⟨y, hyV, hyU⟩ => ?_⟩
    by_contra hj
    simp only [Finset.coe_range, mem_Iio, not_lt] at hj
    exact hyV.2 (hKmono (by omega) (interior_subset hyU))
  · obtain ⟨n, hn⟩ := hKcov x hx
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + 1)),
      Finset.sum_range_sub (fun j => χ j x)]
    · simp [hχ1 _ _ (hKmono (Nat.le_succ n) hn), χ]
    · intro j hj
      by_contra hj'
      simp only [Finset.coe_range, mem_Iio, not_lt] at hj'
      have hxj := hKmono (show n ≤ j by omega) hn
      exact hj (by simp [hχ1 _ _ hxj, hχ1 _ _ (hKmono (Nat.le_succ j) hxj)])

end Sobolev
