module

public import FccWord

/-! P32. Propagate the same change of coordinates over a complete patch. -/

public section

namespace Fcc

/-- A unit margin inside a lattice ball suffices for the full star. -/
theorem inner_of_margin {T : ℝ} {p : Point} (hp : p ∈ lattice) (ht : ‖p‖ + 1 < T) :
    innerSite T p := by
  refine ⟨⟨hp, by simpa using (show ‖p‖ < T by linarith)⟩, ?_⟩
  intro y hy
  refine ⟨hy.1, ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  have h := dist_triangle y p 0
  rw [hy.2, dist_zero_right, dist_zero_right] at h
  linarith

private theorem move_word {u w : Point → Point} {T U : ℝ} (R : OrthogonalMap)
    (step : ∀ p q, innerSite T p → innerSite U q → u p = w q → matchesStars u w p q R →
      ∀ s ∈ star lattice p, innerSite T s → innerSite U (q + R (s - p)) →
        matchesStars u w s (q + R (s - p)) R)
    (l : List Point) (hl : ∀ z ∈ l, z ∈ star lattice 0)
    (p q : Point) (hp : p ∈ lattice) (hq : q ∈ lattice)
    (ht : ‖p‖ + l.length + 1 < T) (hu : ‖q‖ + l.length + 1 < U)
    (he : u p = w q) (hm : matchesStars u w p q R) :
    u (p + l.sum) = w (q + R l.sum) := by
  induction l generalizing p q with
  | nil => simpa
  | cons y l ih =>
    have hy := hl y (List.mem_cons_self ..)
    have h1 : ‖y‖ = 1 := by simpa using hy.2
    have hS : p + y ∈ star lattice p :=
      ⟨add_mem_lattice hp hy.1, by simpa using h1⟩
    have hR : R y ∈ lattice := hm.1.subset (Set.mem_image_of_mem R hy.1)
    have hp' := add_mem_lattice hp hy.1
    have hq' := add_mem_lattice hq hR
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at ht hu
    have ht' : ‖p + y‖ + l.length + 1 < T := by
      linarith [norm_add_le p y]
    have hu' : ‖q + R y‖ + l.length + 1 < U := by
      linarith [norm_add_le q (R y), R.norm_map y]
    have he' : u (p + y) = w (q + R y) := by simpa using hm.2 _ hS
    have hs : matchesStars u w (p + y) (q + R y) R := by
      have hs₀ := step p q (inner_of_margin hp (by linarith)) (inner_of_margin hq
        (by linarith)) he hm _ hS (inner_of_margin hp' (by linarith))
      rw [add_sub_cancel_left] at hs₀
      exact hs₀ (inner_of_margin hq' (by linarith))
    rw [List.sum_cons, map_add, ← add_assoc, ← add_assoc]
    exact ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) _ _ hp' hq' ht' hu' he' hs

/-- P32. Overlap on the full support of a shell, after identifying its root. -/
theorem patchTransition (ho : overlapClaim) :
    ∃ a : ℝ, 0 < a ∧ ∀ (α T U C r : ℝ), 0 < α → 0 < C → C * α < a →
    1 < r → 40 * r ≤ T → 40 * r ≤ U →
    ∀ (X : Finset Point) (x y : Point) (u w : Point → Point), chart α T C X x u →
      chart α U C X y w → ∀ z ∈ lattice, ‖z‖ ≤ 6 * r → w z = x →
      ∃ R : OrthogonalMap, R '' lattice = lattice ∧
        ∀ p ∈ lattice, ‖p‖ ≤ 3 * r → u p = w (z + R p) := by
  obtain ⟨a, ha, h⟩ := ho
  refine ⟨a, ha, ?_⟩
  intro α T U C r hα hC hsmall hr ht hu X x y u w hc hc' z hz hzr he
  have hzero : (0 : Point) ∈ lattice := ⟨0, by simp, by ext; simp [grid]⟩
  have hx := hc.1.trans he.symm
  have hover := h α T U C hα hC hsmall X x y u w hc hc'
  obtain ⟨R, hR, -⟩ := (hover 0 z (inner_of_margin hzero (by rw [norm_zero]; linarith))
    (inner_of_margin hz (by linarith)) hx).1
  refine ⟨R, hR.1, ?_⟩
  intro p hp hp'
  obtain ⟨l, hl, hs, hlen⟩ := lattice_word hp
  have hlen' := hlen.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_iff.mpr (by norm_num : 0 ≤ (3 : ℝ) ∧ (6 : ℝ) ≤ 3 ^ 2)) (norm_nonneg _))
  have hstep := move_word (u := u) (w := w) (T := T) (U := U) R
    (fun _ _ hi hj hij => (hover _ _ hi hj hij).2 R) l hl 0 z hzero hz
    (by rw [norm_zero]; linarith) (by linarith) hx hR
  simpa only [hs, zero_add] using hstep

end Fcc
