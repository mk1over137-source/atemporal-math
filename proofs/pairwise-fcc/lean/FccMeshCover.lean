module

public import FccBrickCorners

/-! Closed cover of space by four corner simplices and the central tetrahedron
of each cube. When a defining inequality is tight either side is valid. -/

public section

open scoped Classical

namespace Fcc

private theorem firstCorner {x : Point} {z : Fin 3 → ℤ} {d : ℤ} {u : Fin 3 → ℝ}
    (hz : Even (∑ i, z i)) (hd : d = 1 ∨ d = -1) (hx : inBrick x z d u)
    (hm : u 0 ≤ 1) (h1 : 0 ≤ u 1) (h2 : 0 ≤ u 2)
    (h : u 1 + u 2 ≤ u 0) :
    ∃ S, meshSimplex S ∧ x ∈ convexHull ℝ (S : Set Point) := by
  refine ⟨_, cornerSimplex hz hd ![0, 0, 0] ![1, 1, 0] ![1, 0, 1] ![1, 0, 0]
    (by unfold cornerPair; decide), brickHull hx _ _ _ _
    (1 - u 0) (u 1) (u 2) (u 0 - u 1 - u 2) ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals try linarith
  intro i
  fin_cases i <;> norm_num

private theorem secondCorner {x : Point} {z : Fin 3 → ℤ} {d : ℤ} {u : Fin 3 → ℝ}
    (hz : Even (∑ i, z i)) (hd : d = 1 ∨ d = -1) (hx : inBrick x z d u)
    (hm : u 1 ≤ 1) (h0 : 0 ≤ u 0) (h2 : 0 ≤ u 2)
    (h : u 0 + u 2 ≤ u 1) :
    ∃ S, meshSimplex S ∧ x ∈ convexHull ℝ (S : Set Point) := by
  refine ⟨_, cornerSimplex hz hd ![0, 0, 0] ![1, 1, 0] ![0, 1, 1] ![0, 1, 0]
    (by unfold cornerPair; decide), brickHull hx _ _ _ _
    (1 - u 1) (u 0) (u 2) (u 1 - u 0 - u 2) ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals try linarith
  intro i
  fin_cases i <;> norm_num

private theorem thirdCorner {x : Point} {z : Fin 3 → ℤ} {d : ℤ} {u : Fin 3 → ℝ}
    (hz : Even (∑ i, z i)) (hd : d = 1 ∨ d = -1) (hx : inBrick x z d u)
    (hm : u 2 ≤ 1) (h0 : 0 ≤ u 0) (h1 : 0 ≤ u 1)
    (h : u 0 + u 1 ≤ u 2) :
    ∃ S, meshSimplex S ∧ x ∈ convexHull ℝ (S : Set Point) := by
  refine ⟨_, cornerSimplex hz hd ![0, 0, 0] ![1, 0, 1] ![0, 1, 1] ![0, 0, 1]
    (by unfold cornerPair; decide), brickHull hx _ _ _ _
    (1 - u 2) (u 0) (u 1) (u 2 - u 0 - u 1) ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals try linarith
  intro i
  fin_cases i <;> norm_num

private theorem lastCorner {x : Point} {z : Fin 3 → ℤ} {d : ℤ} {u : Fin 3 → ℝ}
    (hz : Even (∑ i, z i)) (hd : d = 1 ∨ d = -1) (hx : inBrick x z d u)
    (hm : ∀ i, u i ≤ 1) (h : 2 ≤ u 0 + u 1 + u 2) :
    ∃ S, meshSimplex S ∧ x ∈ convexHull ℝ (S : Set Point) := by
  refine ⟨_, cornerSimplex hz hd ![1, 1, 0] ![1, 0, 1] ![0, 1, 1] ![1, 1, 1]
    (by unfold cornerPair; decide), brickHull hx _ _ _ _
    (1 - u 2) (1 - u 1) (1 - u 0) (u 0 + u 1 + u 2 - 2) ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals try linarith [hm 0, hm 1, hm 2]
  intro i
  fin_cases i <;> norm_num <;> ring

private theorem centralTetra {x : Point} {z : Fin 3 → ℤ} {d : ℤ} {u : Fin 3 → ℝ}
    (hz : Even (∑ i, z i)) (hd : d = 1 ∨ d = -1) (hx : inBrick x z d u)
    (h : u 0 ≤ u 1 + u 2 ∧ u 1 ≤ u 0 + u 2 ∧ u 2 ≤ u 0 + u 1 ∧ u 0 + u 1 + u 2 ≤ 2) :
    ∃ S, meshSimplex S ∧ x ∈ convexHull ℝ (S : Set Point) := by
  refine ⟨_, cornerSimplex hz hd ![0, 0, 0] ![1, 1, 0] ![1, 0, 1] ![0, 1, 1]
    (by unfold cornerPair; decide), brickHull hx _ _ _ _
    (1 - (u 0 + u 1 + u 2) / 2) ((u 0 + u 1 - u 2) / 2) ((u 0 + u 2 - u 1) / 2)
    ((u 1 + u 2 - u 0) / 2) ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals try linarith
  intro i
  fin_cases i <;> norm_num <;> ring

/-- Every physical point lies in a closed mesh simplex. -/
theorem meshCover (x : Point) : ∃ S, meshSimplex S ∧ x ∈ convexHull ℝ (S : Set Point) := by
  obtain ⟨z, d, u, hz, hd, hu, hx⟩ := findBrick x
  rcases le_total (u 1 + u 2) (u 0) with h₀ | h₀
  · exact firstCorner hz hd hx (hu 0).2 (hu 1).1 (hu 2).1 h₀
  rcases le_total (u 0 + u 2) (u 1) with h₁ | h₁
  · exact secondCorner hz hd hx (hu 1).2 (hu 0).1 (hu 2).1 h₁
  rcases le_total (u 0 + u 1) (u 2) with h₂ | h₂
  · exact thirdCorner hz hd hx (hu 2).2 (hu 0).1 (hu 1).1 h₂
  rcases le_total 2 (u 0 + u 1 + u 2) with h₃ | h₃
  · exact lastCorner hz hd hx (fun i => (hu i).2) h₃
  exact centralTetra hz hd hx ⟨h₀, h₁, h₂, h₃⟩

end Fcc
