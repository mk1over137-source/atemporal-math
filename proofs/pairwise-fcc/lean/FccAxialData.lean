module

public import FccAxial

/-! Axial coordinates in the same normalized lattice as the energy problem. -/

public section

namespace Fcc

theorem axial_lattice (n : ℕ) : axialSite n ∈ lattice := by
  rw [axialSite, mesh_lattice_iff]
  simp [Fin.sum_univ_three]

theorem axial_coord (n : ℕ) : axialSite n 0 = (n : ℝ) * Real.sqrt 2 := by
  simp [axialSite, meshPoint, grid]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem axial_norm (n : ℕ) : ‖axialSite n‖ = (n : ℝ) * Real.sqrt 2 := by
  have hp : 0 ≤ axialSite n 0 := by rw [axial_coord]; positivity
  rw [← axial_coord]
  apply (sq_eq_sq₀ (norm_nonneg _) hp).mp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [axialSite, meshPoint, grid, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

end Fcc
