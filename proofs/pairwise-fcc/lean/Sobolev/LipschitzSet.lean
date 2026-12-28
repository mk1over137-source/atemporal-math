/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Mathlib

/-!
# Uniformly Lipschitz sets

Coordinate-free version of Definition 5.1 (`(L,R)`-Lipschitz sets) of the paper.

The paper asks, for every `x ∈ ∂Ω`, an isometry `A_x` and an `L`-Lipschitz `f_x : ℝ^{n-1} → ℝ`
with `B_ε(x) ∩ Ω = B_ε(x) ∩ A_x{y_n < f_x(y')}`.  Writing `ν = A_x e_n` (a unit vector) and
absorbing the rigid motion into the function, this is equivalent to: there are a unit vector `ν`
and an `L`-Lipschitz function `f : E → ℝ` which is invariant under translations along `ν`
(i.e. `f` is a function of the `ν^⊥`-coordinates only) such that
`B_ε(x) ∩ Ω = B_ε(x) ∩ {y | ⟪ν, y⟫ < f y}`.
(`f y = f_x(A_x^{-1}... )` composed with the orthogonal projection onto `ν^⊥`, shifted by the
translation part of `A_x`.)

Contents: the definition `IsLipschitzSet`, monotonicity, the segment `x - t ν ∈ Ω`, `R ≥ 1`,
boundedness, the distance estimate `eqdistfxn`, the lower measure bound (cone condition), and a
finite cover by balls centered in `closure Ω`.

The code was written by Claude Opus 5.5 and Claude Sonnet 5.5 (Anthropic), under the guidance
of the author.
-/

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal

namespace Sobolev

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The chart condition of Definition 5.1 at scale `ε`. -/
def LipschitzCharts (L : ℝ≥0) (ε : ℝ) (Ω : Set E) : Prop :=
  ∀ x ∈ frontier Ω, ∃ (ν : E) (f : E → ℝ), ‖ν‖ = 1 ∧ LipschitzWith L f ∧
      (∀ y (t : ℝ), f (y + t • ν) = f y) ∧
      ball x ε ∩ Ω = ball x ε ∩ {y | inner ℝ ν y < f y}

/-- `Ω` is an `(L,R)`-Lipschitz set (Definition 5.1): open, there is `ε > 0` with
`dist x y < R * ε` on `Ω`, and `LipschitzCharts L ε Ω`, i.e. at each boundary point `x`, in
`B_ε(x)` the set `Ω` is the subgraph `{⟪ν,y⟫ < f y}` of an `L`-Lipschitz function `f` constant
along the unit direction `ν`. For nonempty bounded `Ω` (and `d ≥ 1`) the definition forces `R > 0`
and `L > 0` (with `L = 0` all boundary components would be whole hyperplanes), so the constants are
positive in all cases of interest. -/
def IsLipschitzSet (L : ℝ≥0) (R : ℝ) (Ω : Set E) : Prop :=
  IsOpen Ω ∧ ∃ ε : ℝ, 0 < ε ∧ (∀ x ∈ Ω, ∀ y ∈ Ω, dist x y < R * ε) ∧ LipschitzCharts L ε Ω

lemma IsLipschitzSet.isOpen {L : ℝ≥0} {R : ℝ} {Ω : Set E} (h : IsLipschitzSet L R Ω) :
    IsOpen Ω := h.1

lemma IsLipschitzSet.mono {L L' : ℝ≥0} {R R' : ℝ} {Ω : Set E} (h : IsLipschitzSet L R Ω)
    (hL : L ≤ L') (hR : R ≤ R') : IsLipschitzSet L' R' Ω := by
  obtain ⟨ho, ε, hε, hd, hc⟩ := h
  refine ⟨ho, ε, hε, fun x hx y hy => ?_, fun x hx => ?_⟩
  · exact lt_of_lt_of_le (hd x hx y hy) (mul_le_mul_of_nonneg_right hR hε.le)
  · obtain ⟨ν, f, h1, h2, h3, h4⟩ := hc x hx
    exact ⟨ν, f, h1, h2.weaken hL, h3, h4⟩

lemma IsLipschitzSet.isBounded {L : ℝ≥0} {R : ℝ} {Ω : Set E} (h : IsLipschitzSet L R Ω) :
    Bornology.IsBounded Ω := by
  obtain ⟨-, ε, -, hd, -⟩ := h
  rw [Metric.isBounded_iff]
  exact ⟨R * ε, fun x hx y hy => (hd x hx y hy).le⟩

section chart

variable {Ω : Set (EuclideanSpace ℝ (Fin d))} {L : ℝ≥0} {x ν : EuclideanSpace ℝ (Fin d)}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ}

/-- On the frontier, inside the chart ball, `Ω` is the strict subgraph, so the frontier is the
graph: `⟪ν,y⟫ = f y`. -/
lemma chart_frontier_eq (hΩ : IsOpen Ω) (hf : LipschitzWith L f)
    (hch : ball x ε ∩ Ω = ball x ε ∩ {y | inner ℝ ν y < f y})
    {y : E} (hy : y ∈ frontier Ω) (hyb : y ∈ ball x ε) : inner ℝ ν y = f y := by
  rw [hΩ.frontier_eq] at hy
  obtain ⟨hcl, hnot⟩ := hy
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have hopen : IsOpen (ball x ε ∩ {z | f z < inner ℝ ν z}) :=
      isOpen_ball.inter (isOpen_lt hf.continuous (continuous_const.inner continuous_id))
    obtain ⟨z, ⟨hz1, hz2⟩, hzΩ⟩ := mem_closure_iff.1 hcl _ hopen ⟨hyb, hlt⟩
    have : z ∈ ball x ε ∩ {y | inner ℝ ν y < f y} := hch ▸ ⟨hz1, hzΩ⟩
    exact lt_irrefl _ (lt_trans (show inner ℝ ν z < f z from this.2) hz2)
  · by_contra hlt
    push Not at hlt
    exact hnot (by
      have : y ∈ ball x ε ∩ {y | inner ℝ ν y < f y} := ⟨hyb, hlt⟩
      rw [← hch] at this; exact this.2)

/-- Remark 5.2(3): the open segment from a boundary point in direction `-ν` of length `ε`
lies in `Ω`. -/
lemma chart_segment_mem (hΩ : IsOpen Ω) (hν : ‖ν‖ = 1) (hf : LipschitzWith L f)
    (hinv : ∀ y (t : ℝ), f (y + t • ν) = f y)
    (hch : ball x ε ∩ Ω = ball x ε ∩ {y | inner ℝ ν y < f y})
    (hx : x ∈ frontier Ω) {t : ℝ} (ht0 : 0 < t) (htε : t < ε) : x - t • ν ∈ Ω := by
  have hxb : x ∈ ball x ε := mem_ball_self (by linarith)
  have hxe := chart_frontier_eq hΩ hf hch hx hxb
  have hmem : x - t • ν ∈ ball x ε ∩ {y | inner ℝ ν y < f y} := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hν,
        Real.norm_eq_abs, abs_of_pos ht0]
      simpa using htε
    · have := hinv x (-t)
      simp only [neg_smul, ← sub_eq_add_neg] at this
      change inner ℝ ν (x - t • ν) < f (x - t • ν)
      rw [this, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hν, ← hxe]
      simp; linarith
  rw [← hch] at hmem
  exact hmem.2

/-- Remark 5.2(3): `R ≥ 1` as soon as the frontier is nonempty. -/
lemma IsLipschitzSet.one_le {L : ℝ≥0} {R : ℝ} {Ω : Set E} (h : IsLipschitzSet L R Ω)
    (hne : (frontier Ω).Nonempty) : 1 ≤ R := by
  obtain ⟨ho, ε, hε, hd, hc⟩ := h
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ν, f, hν, hf, hinv, hch⟩ := hc x hx
  by_contra hR
  push Not at hR
  set m := max R 0 with hm
  have hm1 : m < 1 := max_lt hR one_pos
  have hm0 : 0 ≤ m := le_max_right _ _
  have hRm : R ≤ m := le_max_left _ _
  set s := (1 - m) * ε / 4 with hs
  set t := s + m * ε + (1 - m) * ε / 4 with ht
  have hs0 : 0 < s := by positivity
  have hts : t < ε := by
    have : 0 < (1 - m) * ε := mul_pos (by linarith) hε
    rw [ht, hs]; nlinarith
  have hst : s < ε := by
    have : 0 < (1 - m) * ε := mul_pos (by linarith) hε
    rw [hs]; nlinarith
  have h1 := chart_segment_mem ho hν hf hinv hch hx hs0 hst
  have h2 := chart_segment_mem ho hν hf hinv hch hx (by positivity) hts
  have := hd _ h2 _ h1
  rw [dist_eq_norm, sub_sub_sub_cancel_left, ← sub_smul, norm_smul, hν, mul_one,
    Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by
      rw [ht]; nlinarith [mul_nonneg hm0 hε.le, mul_pos (show 0 < 1 - m by linarith) hε])] at this
  have : R * ε ≤ m * ε := mul_le_mul_of_nonneg_right hRm hε.le
  have hpos : 0 ≤ (1 - m) * ε / 4 := by positivity
  nlinarith

/-- Distance estimate (`eqdistfxn`): with `c_L = 1 + L`, for `z ∈ Ω` close to the boundary
point `x*` and with `f z - ⟪ν,z⟫ ≤ ε/4`, we have
`|f z - ⟪ν,z⟫| ≤ (1 + L) * dist(z, ∂Ω)`. -/
lemma chart_dist_estimate (hΩ : IsOpen Ω) (hf : LipschitzWith L f)
    (hch : ball x ε ∩ Ω = ball x ε ∩ {y | inner ℝ ν y < f y}) (hν : ‖ν‖ = 1)
    (hx : x ∈ frontier Ω) {z : E} (hzΩ : z ∈ Ω) (hz : dist z x < ε / 2)
    (hfz : f z - inner ℝ ν z ≤ ε / 4) :
    |f z - inner ℝ ν z| ≤ (1 + (L : ℝ)) * Metric.infDist z (frontier Ω) := by
  have hε : 0 < ε := by
    have := dist_nonneg (x := z) (y := x); linarith
  have hzb : z ∈ ball x ε := by rw [mem_ball]; linarith
  have hzlt : inner ℝ ν z < f z := by
    have : z ∈ ball x ε ∩ Ω := ⟨hzb, hzΩ⟩
    rw [hch] at this; exact this.2
  rw [abs_of_pos (by linarith)]
  have hL : (0 : ℝ) ≤ L := L.coe_nonneg
  have key : ∀ y ∈ frontier Ω, (f z - inner ℝ ν z) / (1 + L) ≤ dist z y := by
    intro y hy
    rw [div_le_iff₀ (by linarith)]
    by_cases hyb : y ∈ ball x ε
    · have hyeq := chart_frontier_eq hΩ hf hch hy hyb
      have h1 : f z - f y ≤ L * dist z y := by
        have := hf.dist_le_mul z y
        rw [Real.dist_eq] at this
        have := (le_abs_self _).trans this
        simpa using this
      have h2 : inner ℝ ν y - inner ℝ ν z ≤ dist z y := by
        rw [← inner_sub_right]
        calc _ ≤ ‖ν‖ * ‖y - z‖ := real_inner_le_norm _ _
          _ = dist z y := by rw [hν, one_mul, dist_comm, dist_eq_norm]
      nlinarith
    · rw [mem_ball, not_lt] at hyb
      have : ε / 2 ≤ dist z y := by
        have := dist_triangle_left x y z
        linarith [dist_comm y x]
      nlinarith [dist_nonneg (x := z) (y := y)]
  have := (Metric.le_infDist (x := z) ⟨x, hx⟩).2 key
  rw [div_le_iff₀ (by linarith)] at this
  linarith

/-- Cone condition: a ball of radius `r / (2 (2 + L))` inside `Ω ∩ B_r(x)`, for `x ∈ closure Ω`
and `0 < r ≤ ε`, given a chart at every boundary point with radius `ε`. -/
lemma exists_ball_subset_inter (ho : IsOpen Ω) (hε : 0 < ε) (hc : LipschitzCharts L ε Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) {r : ℝ} (hr : 0 < r) (hrε : r ≤ ε) :
    ∃ w, ball w (r / (2 * (2 + L))) ⊆ Ω ∩ ball x r := by
  have hL : (0 : ℝ) ≤ L := L.coe_nonneg
  have hρ : r / (2 * (2 + L)) ≤ r / 2 := by
    apply div_le_div_of_nonneg_left hr.le (by norm_num); nlinarith
  have hρpos : 0 < r / (2 * (2 + L)) := by positivity
  have hpre : IsPreconnected (ball x (r / 2)) := (convex_ball _ _).isPreconnected
  have hmeet : (ball x (r / 2) ∩ Ω).Nonempty := by
    obtain ⟨z, hz1, hz2⟩ :=
      mem_closure_iff.1 hx _ isOpen_ball (mem_ball_self (by linarith : 0 < r / 2))
    exact ⟨z, hz1, hz2⟩
  by_cases hsub : ball x (r / 2) ⊆ Ω
  · exact ⟨x, fun y hy => ⟨hsub (ball_subset_ball hρ hy),
      ball_subset_ball (by linarith) hy⟩⟩
  · have hout : (ball x (r / 2) ∩ Ωᶜ).Nonempty := by
      obtain ⟨y, hy, hy'⟩ := not_subset.1 hsub
      exact ⟨y, hy, hy'⟩
    obtain ⟨x', hx'b, hx'⟩ : (ball x (r / 2) ∩ frontier Ω).Nonempty := by
      by_contra hno
      rw [not_nonempty_iff_eq_empty] at hno
      obtain ⟨a, ha1, ha2⟩ := hmeet
      obtain ⟨b, hb1, hb2⟩ := hout
      have hbc : b ∈ (closure Ω)ᶜ := by
        intro hbcl
        have : b ∈ frontier Ω := by rw [ho.frontier_eq]; exact ⟨hbcl, hb2⟩
        exact (eq_empty_iff_forall_notMem.1 hno) b ⟨hb1, this⟩ |>.elim
      have hcov : ball x (r / 2) ⊆ Ω ∪ (closure Ω)ᶜ := by
        intro y hy
        by_cases hyΩ : y ∈ Ω
        · exact Or.inl hyΩ
        · refine Or.inr fun hcl => ?_
          have : y ∈ frontier Ω := by rw [ho.frontier_eq]; exact ⟨hcl, hyΩ⟩
          exact (eq_empty_iff_forall_notMem.1 hno) y ⟨hy, this⟩
      obtain ⟨c, -, hc1, hc2⟩ := hpre Ω (closure Ω)ᶜ ho isClosed_closure.isOpen_compl hcov
        ⟨a, ha1, ha2⟩ ⟨b, hb1, hbc⟩
      exact hc2 (subset_closure hc1)
    obtain ⟨ν, f, hν, hf, hinv, hch⟩ := hc x' hx'
    set ρ := r / (2 * (2 + L)) with hρdef
    have hρ' : ρ * (2 + L) = r / 2 := by rw [hρdef]; field_simp
    set w := x' - (ρ * (1 + L)) • ν with hw
    refine ⟨w, fun y hy => ?_⟩
    rw [mem_ball] at hy
    have hyw : ‖y - w‖ < ρ := by rwa [dist_eq_norm] at hy
    have hx'e : inner ℝ ν x' = f x' := chart_frontier_eq ho hf hch hx' (mem_ball_self hε)
    have hnorm : ‖w - x'‖ = ρ * (1 + L) := by
      rw [hw, sub_sub_cancel_left, norm_neg, norm_smul, hν, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    have hyx' : dist y x' < r / 2 := by
      calc dist y x' ≤ dist y w + dist w x' := dist_triangle _ _ _
        _ < ρ + ρ * (1 + L) := by
          apply add_lt_add_of_lt_of_le
          · exact hy
          · rw [dist_eq_norm, hnorm]
        _ = r / 2 := by rw [← hρ']; ring
    have hyε : y ∈ ball x' ε := by
      rw [mem_ball]; linarith
    refine ⟨?_, ?_⟩
    · have hfw : f w = f x' := by
        have := hinv x' (-(ρ * (1 + L)))
        simpa [hw, sub_eq_add_neg] using this
      have h1 : f w - f y ≤ L * ‖w - y‖ := by
        have := hf.dist_le_mul w y
        rw [Real.dist_eq, dist_eq_norm] at this
        exact (le_abs_self _).trans this
      have h2 : inner ℝ ν y - inner ℝ ν w ≤ ‖y - w‖ := by
        rw [← inner_sub_right]
        calc _ ≤ ‖ν‖ * ‖y - w‖ := real_inner_le_norm _ _
          _ = _ := by rw [hν, one_mul]
      have h3 : inner ℝ ν w = f x' - ρ * (1 + L) := by
        rw [hw, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hν, hx'e]; ring
      have hwy : ‖w - y‖ = ‖y - w‖ := norm_sub_rev _ _
      have : y ∈ ball x' ε ∩ {y | inner ℝ ν y < f y} := by
        refine ⟨hyε, ?_⟩
        change inner ℝ ν y < f y
        rw [hwy] at h1
        nlinarith [norm_nonneg (y - w)]
      rw [← hch] at this; exact this.2
    · rw [mem_ball]
      have : dist x x' < r / 2 := by rwa [mem_ball, dist_comm] at hx'b
      calc dist y x ≤ dist y x' + dist x' x := dist_triangle _ _ _
        _ < r / 2 + r / 2 := by rw [dist_comm x' x]; linarith
        _ = r := by ring

/-- Lower measure bound (cone condition): for `x ∈ closure Ω`, `0 < r ≤ ε`,
`vol(Ω ∩ B_r(x)) ≥ (r / (2 (2 + L)))^d * vol(B_1)`. The constant depends only on `d`, `L`. -/
lemma volume_inter_ball_ge [NeZero d] (ho : IsOpen Ω) (hε : 0 < ε) (hc : LipschitzCharts L ε Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) {r : ℝ} (hr : 0 < r) (hrε : r ≤ ε) :
    ENNReal.ofReal ((r / (2 * (2 + L))) ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      volume (Ω ∩ ball x r) := by
  obtain ⟨w, hw⟩ := exists_ball_subset_inter ho hε hc hx hr hrε
  have hρ : 0 ≤ r / (2 * (2 + (L : ℝ))) := by positivity
  calc _ = volume (ball w (r / (2 * (2 + L)))) := by
        rw [Measure.addHaar_ball volume w hρ, finrank_euclideanSpace_fin]
    _ ≤ _ := measure_mono hw

/-- Real-valued version of `volume_inter_ball_ge`. -/
lemma volume_inter_ball_ge_real [NeZero d] (ho : IsOpen Ω) (hε : 0 < ε) (hc : LipschitzCharts L ε Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) {r : ℝ} (hr : 0 < r) (hrε : r ≤ ε) :
    (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal * (r / (2 * (2 + L))) ^ d ≤
      (volume (Ω ∩ ball x r)).toReal := by
  have h := volume_inter_ball_ge ho hε hc hx hr hrε
  have hfin : volume (Ω ∩ ball x r) ≠ ∞ :=
    ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
  have := ENNReal.toReal_mono hfin h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm] at this

end chart

/-- Finite cover of `closure Ω` by balls of radius `s` centered in `closure Ω`, for bounded `Ω`. -/
lemma exists_finite_cover_closure {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded Ω) {s : ℝ} (hs : 0 < s) :
    ∃ t : Set (EuclideanSpace ℝ (Fin d)), t ⊆ closure Ω ∧ t.Finite ∧
      closure Ω ⊆ ⋃ x ∈ t, ball x s :=
  finite_cover_balls_of_compact hb.isCompact_closure hs


section covering

variable [NeZero d]

/-- Packing bound: an `s`-separated finite subset of `closure Ω`, where `Ω` has all pairwise
distances `< D`, has at most `(1 + 2 D / s)^d` points. -/
lemma card_separated_le {Ω : Set (EuclideanSpace ℝ (Fin d))} {D s : ℝ} (hs : 0 < s) (hD0 : 0 ≤ D)
    (hD : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y < D) (t : Finset (EuclideanSpace ℝ (Fin d)))
    (ht : (t : Set (EuclideanSpace ℝ (Fin d))) ⊆ closure Ω)
    (hsep : (t : Set (EuclideanSpace ℝ (Fin d))).Pairwise fun x y => s ≤ dist x y) :
    (t.card : ℝ) ≤ (1 + 2 * D / s) ^ d := by
  rcases t.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp only [Finset.card_empty, Nat.cast_zero]; positivity
  have hΩb : Bornology.IsBounded Ω := by
    rw [Metric.isBounded_iff]; exact ⟨D, fun x hx y hy => (hD x hx y hy).le⟩
  have hclD : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, dist x y ≤ D := by
    intro x hx y hy
    have h1 : Metric.diam (closure Ω) ≤ D := by
      rw [Metric.diam_closure]
      exact Metric.diam_le_of_forall_dist_le hD0 fun x hx y hy => (hD x hx y hy).le
    exact (Metric.dist_le_diam_of_mem hΩb.closure hx hy).trans h1
  have hdisj : (t : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint fun x => ball x (s / 2) := by
    intro x hx y hy hxy
    apply Metric.ball_disjoint_ball
    have := hsep hx hy hxy
    linarith
  have hsub : (⋃ x ∈ t, ball x (s / 2)) ⊆ ball x0 (D + s / 2) := by
    intro y hy
    simp only [mem_iUnion] at hy
    obtain ⟨x, hx, hyx⟩ := hy
    rw [mem_ball] at hyx ⊢
    have := hclD x (ht hx) x0 (ht hx0)
    linarith [dist_triangle y x x0]
  have hvol : (t.card : ℝ≥0∞) *
      (ENNReal.ofReal ((s / 2) ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ≤
      ENNReal.ofReal ((D + s / 2) ^ d) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    calc _ = ∑ x ∈ t, volume (ball x (s / 2)) := by
          rw [Finset.sum_congr rfl (fun x _ => by
            rw [Measure.addHaar_ball volume x (by positivity), finrank_euclideanSpace_fin])]
          simp
      _ = volume (⋃ x ∈ t, ball x (s / 2)) :=
          (measure_biUnion_finset hdisj fun _ _ => measurableSet_ball).symm
      _ ≤ volume (ball x0 (D + s / 2)) := measure_mono hsub
      _ = _ := by
          rw [Measure.addHaar_ball volume x0 (by positivity), finrank_euclideanSpace_fin]
  have hV0 : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
    (measure_ball_pos _ _ one_pos).ne'
  have hVt : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ∞ := measure_ball_lt_top.ne
  rw [← mul_assoc] at hvol
  have hvol2 := (ENNReal.mul_le_mul_iff_left hV0 hVt).1 hvol
  have : (t.card : ℝ≥0∞) * ENNReal.ofReal ((s / 2) ^ d) =
      ENNReal.ofReal (t.card * (s / 2) ^ d) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  rw [this, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol2
  have h2 : (1 + 2 * D / s) = (D + s / 2) / (s / 2) := by field_simp; ring
  rw [h2, div_pow, le_div_iff₀ (by positivity)]
  exact hvol2

/-- Finite cover of `closure Ω` by balls of radius `s` centered in `closure Ω`, with at most
`(1 + 2 D / s)^d` balls, where `D` bounds the pairwise distances in `Ω` (for the Lipschitz set
`D = R ε`). -/
lemma exists_finset_cover_closure {Ω : Set (EuclideanSpace ℝ (Fin d))} {D s : ℝ} (hs : 0 < s)
    (hD0 : 0 ≤ D) (hD : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y < D) :
    ∃ t : Finset (EuclideanSpace ℝ (Fin d)), (t : Set (EuclideanSpace ℝ (Fin d))) ⊆ closure Ω ∧
      closure Ω ⊆ ⋃ x ∈ t, ball x s ∧ (t.card : ℝ) ≤ (1 + 2 * D / s) ^ d := by
  classical
  set P : Finset (EuclideanSpace ℝ (Fin d)) → Prop := fun t =>
    (t : Set (EuclideanSpace ℝ (Fin d))) ⊆ closure Ω ∧
      (t : Set (EuclideanSpace ℝ (Fin d))).Pairwise fun x y => s ≤ dist x y with hP
  set S : Set ℕ := {n | ∃ t, P t ∧ t.card = n} with hS
  have hbdd : BddAbove S := by
    refine ⟨⌈(1 + 2 * D / s) ^ d⌉₊, ?_⟩
    rintro n ⟨t, ht, rfl⟩
    exact Nat.cast_le.1 ((card_separated_le hs hD0 hD t ht.1 ht.2).trans (Nat.le_ceil _))
  have hne : S.Nonempty := ⟨0, ∅, by simp [hP], rfl⟩
  obtain ⟨t, ht, htc⟩ := Nat.sSup_mem hne hbdd
  refine ⟨t, ht.1, ?_, card_separated_le hs hD0 hD t ht.1 ht.2⟩
  intro y hy
  by_contra hno
  simp only [mem_iUnion, not_exists, mem_ball, exists_prop] at hno
  have hno' : ∀ x ∈ t, s ≤ dist y x := fun x hx => not_lt.1 fun h => hno x ⟨hx, h⟩
  have hyt : y ∉ t := fun h => by simpa using (hno' y h).trans_lt' hs
  have hP' : P (insert y t) := by
    refine ⟨?_, ?_⟩
    · intro z hz
      rw [Finset.coe_insert] at hz
      rcases hz with rfl | hz
      · exact hy
      · exact ht.1 hz
    · rw [Finset.coe_insert]
      intro a ha b hb hab
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact hno' b hb
      · rw [dist_comm]; exact hno' a ha
      · exact ht.2 ha hb hab
  have hle : (insert y t).card ≤ sSup S := le_csSup hbdd ⟨_, hP', rfl⟩
  rw [Finset.card_insert_of_notMem hyt, htc] at hle
  omega

end covering

end Sobolev
