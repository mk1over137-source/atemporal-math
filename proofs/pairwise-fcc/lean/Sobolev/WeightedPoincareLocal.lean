/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Sobolev.WeightedPoincareBoundary

/-!
# Local weighted Poincaré estimates

Step 1 of the proof of Theorem 5.5 of Conti-Zwicknagl: for every `x ∈ closure Ω` there is
`α` with `∫_{Ω ∩ B_ρ(x)} |u - α|^p ≤ C ∫_Ω dist(·,∂Ω)^p |Du|^p`, using the box Poincaré
inequality away from the boundary and Lemma 5.7 (`weighted_poincare_boundary_dim`) near it.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

noncomputable section

open MeasureTheory Metric Set Function
open scoped ENNReal NNReal

namespace Sobolev

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A ball around a point of `Ω` not reaching `∂Ω` lies in `Ω`. -/
lemma ball_subset_of_le_infDist {Ω : Set E} (hΩ : IsOpen Ω) {x : E} (hxΩ : x ∈ Ω) {R : ℝ}
    (hR : R ≤ infDist x (frontier Ω)) : ball x R ⊆ Ω := by
  rcases le_or_gt R 0 with hR0 | hR0
  · rw [ball_eq_empty.2 hR0]; exact empty_subset _
  have hfr : ∀ y ∈ ball x R, y ∉ frontier Ω := fun y hy hyf => by
    have := infDist_le_dist_of_mem (x := x) hyf
    rw [mem_ball, dist_comm] at hy; linarith
  refine (convex_ball x R).isPreconnected.subset_left_of_subset_union (v := (closure Ω)ᶜ) hΩ
    isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_right (compl_subset_compl.2 subset_closure)) (fun y hy => ?_)
    ⟨x, mem_ball_self hR0, hxΩ⟩
  by_cases hyΩ : y ∈ Ω
  · exact Or.inl hyΩ
  · refine Or.inr fun hcl => hfr y hy ?_
    rw [hΩ.frontier_eq]; exact ⟨hcl, hyΩ⟩

/-- Sup-norm bound for the Euclidean norm in `ℝ^d`. -/
lemma norm_le_dim_mul {z : E} {s : ℝ} (hs : 0 ≤ s) (hz : ∀ i, |z i| ≤ s) :
    ‖z‖ ≤ (d : ℝ) * s := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  have h1 : ∀ i, ‖z i‖ ^ 2 ≤ s ^ 2 := fun i => by
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hz i) 2
  calc ∑ i, ‖z i‖ ^ 2 ≤ ∑ _i : Fin d, s ^ 2 := Finset.sum_le_sum fun i _ => h1 i
    _ = (d : ℝ) * s ^ 2 := by simp
    _ ≤ ((d : ℝ) * s) ^ 2 := by
        have : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
          rcases Nat.eq_zero_or_pos d with h | h
          · simp [h]
          · have : (1 : ℝ) ≤ d := by exact_mod_cast h
            nlinarith
        nlinarith [sq_nonneg s]

/-- Interior estimate: if `B_{(d+1)ρ}(x)` stays away from `∂Ω` (`x ∈ Ω`), then on `B_ρ(x)`
the function is close to a constant, via the box Poincaré inequality on the cube of
half-side `ρ` (where `dist(·,∂Ω) ≥ ρ`). -/
theorem weighted_poincare_interior {Ω : Set E} (hΩ : IsOpen Ω) {x : E} (hxΩ : x ∈ Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (hx : ((d : ℝ) + 1) * ρ ≤ infDist x (frontier Ω))
    {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ} (hu : ContDiffOn ℝ 1 u Ω) :
    ∃ α : ℝ, ∫⁻ y in Ω ∩ ball x ρ, ‖u y - α‖ₑ ^ p ≤ ENNReal.ofReal (2 * d) ^ p *
      ∫⁻ y in Ω, ENNReal.ofReal (infDist y (frontier Ω)) ^ p * ‖fderiv ℝ u y‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  set a : E := WithLp.toLp 2 fun i => x i - ρ
  set b : E := WithLp.toLp 2 fun i => x i + ρ
  have hab : ∀ i, a i < b i := fun i => by simp [a, b]; linarith
  have hBox : ∀ y ∈ Box a b, ‖y - x‖ ≤ d * ρ := fun y hy => norm_le_dim_mul hρ.le fun i => by
    have := hy i; simp only [a, b] at this
    rw [PiLp.sub_apply, abs_le]; constructor <;> linarith
  have hBΩ : Box a b ⊆ Ω := fun y hy => ball_subset_of_le_infDist hΩ hxΩ hx <| by
    rw [mem_ball, dist_eq_norm]; nlinarith [hBox y hy]
  have hball : ball x ρ ⊆ Box a b := fun y hy i => by
    have h1 := PiLp.norm_apply_le (y - x) i
    rw [mem_ball, dist_eq_norm] at hy
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
    have := (abs_lt.1 (h1.trans_lt hy))
    simp only [a, b]; constructor <;> linarith
  have hdist : ∀ y ∈ Box a b, ρ ≤ infDist y (frontier Ω) := fun y hy => by
    have := infDist_le_infDist_add_dist (s := frontier Ω) (x := x) (y := y)
    rw [dist_eq_norm, norm_sub_rev] at this
    nlinarith [hBox y hy]
  obtain ⟨α, hα⟩ := poincare_box_exists hab (hu.mono hBΩ) hp (L := 2 * ρ)
    (fun i => by simp [a, b]; linarith)
  refine ⟨α, (lintegral_mono_set (inter_subset_right.trans hball)).trans (hα.trans ?_)⟩
  have hsplit : ENNReal.ofReal (d * (2 * ρ)) ^ p =
      ENNReal.ofReal (2 * d) ^ p * ENNReal.ofReal ρ ^ p := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.ofReal_mul (by positivity)]; ring_nf
  rw [hsplit, mul_assoc, ← lintegral_const_mul' _ _ (by simp [hρ.not_ge])]
  gcongr ENNReal.ofReal (2 * d) ^ p * ?_
  refine (setLIntegral_mono' (measurableSet_Box a b) fun y hy => ?_).trans
    (lintegral_mono_set hBΩ)
  gcongr
  exact hdist y hy

/-- The constant of the local estimate. -/
def localConst (d : ℕ) (p : ℝ) (L : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * d) ^ p + boundaryConst (d - 1) p L

/-- Local estimate at an arbitrary point of `closure Ω`, at scale `ρ` with
`16 d L (d+2) ρ ≤ ε`. -/
theorem weighted_poincare_local [NeZero d] {Ω : Set E} (hΩ : IsOpen Ω) {L : ℝ≥0} (hL : 1 ≤ L)
    {ε : ℝ} (hc : LipschitzCharts L ε Ω) (hfr : (frontier Ω).Nonempty) {x : E} (hx : x ∈ closure Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (hρε : 16 * (d : ℝ) * L * (((d : ℝ) + 2) * ρ) ≤ ε)
    {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ} (hu : ContDiffOn ℝ 1 u Ω) :
    ∃ α : ℝ, ∫⁻ y in Ω ∩ ball x ρ, ‖u y - α‖ₑ ^ p ≤ localConst d p L *
      ∫⁻ y in Ω, ENNReal.ofReal (infDist y (frontier Ω)) ^ p * ‖fderiv ℝ u y‖ₑ ^ p := by
  by_cases hin : ((d : ℝ) + 1) * ρ ≤ infDist x (frontier Ω)
  · have hxΩ : x ∈ Ω := by
      rw [closure_eq_self_union_frontier] at hx
      rcases hx with h | h
      · exact h
      · have := infDist_zero_of_mem h
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    obtain ⟨α, hα⟩ := weighted_poincare_interior hΩ hxΩ hρ hin hp hu
    exact ⟨α, hα.trans (by gcongr; exact le_self_add)⟩
  · obtain ⟨z, hz, hxz⟩ := (infDist_lt_iff hfr).1 (not_le.1 hin)
    obtain ⟨ν, f, hν, hf, hinv, hch⟩ := hc z hz
    obtain ⟨α, hα⟩ := weighted_poincare_boundary_dim hΩ hL hz hν hf hinv hch hp
      (by positivity) hρε hu
    refine ⟨α, (lintegral_mono_set (inter_subset_inter_right _ fun y hy => ?_)).trans
      (hα.trans (by gcongr; exact le_add_self))⟩
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle y x z]

end Sobolev
