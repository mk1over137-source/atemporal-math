module

public import FccInterpolateCells

/-! Choose either orientation of a grid cube so that its origin belongs to FCC. -/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace Fcc

/-- A cube may be oriented from either of its two opposite corners. -/
def brickPoint (b : Fin 3 → ℤ) (d : ℤ) (u : Fin 3 → ℤ) : Point :=
  meshPoint (fun i => b i + d * u i)

theorem brickSite {b : Fin 3 → ℤ} {d : ℤ} (hb : Even (∑ i, b i)) (hd : d = 1 ∨ d = -1)
    (u : Fin 3 → ℤ) : brickPoint b d u ∈ lattice ↔ Even (u 0 + u 1 + u 2) := by
  rw [brickPoint, mesh_lattice_iff, sum_add_distrib, ← mul_sum, Int.even_add, Int.even_mul,
    Fin.sum_univ_three u]
  rcases hd with rfl | rfl <;> simp [hb]

theorem brickDist {d : ℤ} (hd : d = 1 ∨ d = -1) (b u v : Fin 3 → ℤ) :
    2 * dist (brickPoint b d u) (brickPoint b d v) ^ 2 =
      (((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 : ℤ) : ℝ) := by
  rw [brickPoint, brickPoint, dist_eq_norm, ← meshPoint_sub, meshPoint, twice_norm_sq_grid]
  congr 1
  rcases hd with rfl | rfl <;> simp only [Pi.sub_apply] <;> ring

/-- Coordinates in the chosen cube for the point being covered. -/
def inBrick (x : Point) (b : Fin 3 → ℤ) (d : ℤ) (u : Fin 3 → ℝ) : Prop :=
  ∀ i, Real.sqrt 2 * x i = b i + (d : ℝ) * u i

theorem findBrick (x : Point) :
    ∃ b d u, Even (∑ i, b i) ∧ (d = 1 ∨ d = -1) ∧ (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧
      inBrick x b d u := by
  let p (i : Fin 3) := Real.sqrt 2 * x i
  let a (i : Fin 3) := ⌊p i⌋
  have ha (i) : ↑(a i) ≤ p i := Int.floor_le (p i)
  have hb (i) : p i < a i + (1 : ℝ) := Int.lt_floor_add_one (p i)
  by_cases he : Even (∑ i, a i)
  · refine ⟨a, 1, fun i => p i - a i, he, Or.inl rfl, ?_, ?_⟩
    · intro i
      exact ⟨sub_nonneg.mpr (ha i), by linarith [hb i]⟩
    · intro i
      change p i = _
      push_cast
      ring
  refine ⟨fun i => a i + 1, -1, fun i => 1 + a i - p i, ?_, Or.inr rfl, ?_, ?_⟩
  · rw [sum_add_distrib, Int.even_add]
    norm_num [he, Int.odd_iff]
  · intro i
    exact ⟨by linarith [hb i], by linarith [ha i]⟩
  · intro i
    change p i = _
    push_cast
    ring

/-- Convert a barycentric certificate in the unit cube to one in the physical mesh. -/
theorem brickHull {x : Point} {b : Fin 3 → ℤ} {d : ℤ} {u : Fin 3 → ℝ}
    (h : inBrick x b d u) (p q r s : Fin 3 → ℤ) (a e f g : ℝ)
    (ha : 0 ≤ a) (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (hs : a + e + f + g = 1)
    (hu : ∀ i, a * p i + e * q i + f * r i + g * s i = u i) :
    x ∈ convexHull ℝ (({brickPoint b d p, brickPoint b d q, brickPoint b d r,
      brickPoint b d s} : Finset Point) : Set Point) := by
  let v := brickPoint b d
  refine mem_convexHull_of_exists_fintype ![a, e, f, g] ![v p, v q, v r, v s] ?_ ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp [ha, he, hf, hg]
  · simpa [Fin.sum_univ_succ, add_assoc] using hs
  · intro i
    fin_cases i <;> simp [v]
  · apply PiLp.ext
    intro i
    apply mul_left_cancel₀ (by positivity : Real.sqrt 2 ≠ 0)
    rw [h i]
    have hv (z : Fin 3 → ℤ) : Real.sqrt 2 * v z i = b i + (d : ℝ) * z i := by
      simp [v, brickPoint, meshPoint, grid, Real.sqrt_ne_zero'.mpr two_pos]
    rw [Fin.sum_univ_four]
    change Real.sqrt 2 * (a * v p i + e * v q i + f * v r i + g * v s i) = _
    linear_combination a * hv p + e * hv q + f * hv r + g * hv s +
      (b i : ℝ) * hs + (d : ℝ) * hu i

end Fcc
