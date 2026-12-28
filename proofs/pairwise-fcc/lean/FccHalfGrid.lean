module

public import FccGrid

/-! Halving vectors of squared length two gives precisely the nearest grid offsets.
The parity argument uses the three coordinates modulo four. -/

public section

namespace Fcc

theorem sumSqFour (z : Fin 3 → ℤ) (hz : ‖meshPoint z‖ = Real.sqrt 2) :
    ∀ i, Even (z i) := by
  have he := twice_norm_sq_grid z
  rw [← meshPoint, hz, Real.sq_sqrt two_pos.le] at he
  have hf : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = (4 : ℤ) := by
    norm_num at he
    exact_mod_cast he.symm
  have h₀ := Int.sq_emod_four (z 0)
  have h₁ := Int.sq_emod_four (z 1)
  have h₂ := Int.sq_emod_four (z 2)
  intro i
  rw [Int.even_iff]
  fin_cases i <;> simp only [Fin.isValue, Fin.reduceFinMk] <;> omega

theorem halfGrid {v : Point} (hv : v ∈ lattice) (hr : ‖v‖ = Real.sqrt 2) :
    (2 : ℝ)⁻¹ • v ∈ gridNodes := by
  obtain ⟨z, _, rfl⟩ := hv
  choose a ha using sumSqFour z hr
  have he : z = a + a := funext ha
  refine ⟨a, ?_⟩
  change meshPoint a = (2 : ℝ)⁻¹ • meshPoint z
  rw [he, meshPoint_add, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]

theorem doubleLattice {x : Point} (hx : x ∈ gridNodes) : (2 : ℝ) • x ∈ lattice := by
  obtain ⟨z, rfl⟩ := hx
  rw [two_smul, ← meshPoint_add, mesh_lattice_iff]
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  exact ⟨_, rfl⟩

theorem nearestOutside {x : Point} (hr : ‖x‖ ^ 2 = 1 / 2) : x ∉ lattice := by
  intro hx
  obtain ⟨n, hn⟩ := norm_sq_nat x hx
  have ht : (n : ℝ) * 2 = 1 := by linarith
  have he : n * 2 = 1 := by exact_mod_cast ht
  omega

theorem oddNodeAdd {x y : Point} (hx : x ∈ gridNodes) (hy : y ∈ gridNodes)
    (ho : x ∉ lattice) (ho' : y ∉ lattice) : x + y ∈ lattice := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [← meshPoint_add, mesh_lattice_iff]
  rw [mesh_lattice_iff] at ho ho'
  simp only [Pi.add_apply, Finset.sum_add_distrib, Int.even_add, ho, ho']

/-- The six second-shell offsets biject with the nearest neighbours of an odd vertex. -/
theorem sixAround {c : Point} (hc : c ∈ gridNodes) (ho : c ∉ lattice) :
    {x ∈ lattice | dist x c ^ 2 = 1 / 2}.ncard = 6 := by
  let f (v : Point) := c + (2 : ℝ)⁻¹ • v
  have hi : Function.Injective f := by
    intro x y he
    exact smul_right_injective Point (by norm_num : (2 : ℝ)⁻¹ ≠ 0) (add_left_cancel he)
  have he : {x ∈ lattice | dist x c ^ 2 = 1 / 2} =
      f '' {v ∈ lattice | ‖v‖ = Real.sqrt 2} := by
    ext x
    constructor
    · rintro ⟨hx, hd⟩
      refine ⟨(2 : ℝ) • (x - c), ⟨?_, ?_⟩, ?_⟩
      · rw [smul_sub]
        exact sub_mem_lattice (doubleLattice (lattice_nodes hx)) (doubleLattice hc)
      · rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
        apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
        rw [mul_pow, sq_abs, hd, Real.sq_sqrt two_pos.le]
        norm_num
      · dsimp only [f]
        rw [inv_smul_smul₀ two_ne_zero, add_sub_cancel]
    · rintro ⟨v, ⟨hv, hr⟩, rfl⟩
      have hd : ‖(2 : ℝ)⁻¹ • v‖ ^ 2 = 1 / 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hr, Real.sq_sqrt two_pos.le]
        norm_num
      exact ⟨oddNodeAdd hc (halfGrid hv hr) ho (nearestOutside hd),
        by simpa only [f, dist_eq_norm, add_sub_cancel_left] using hd⟩
  rw [he, Set.ncard_image_of_injective _ hi]
  exact shellCount.2.2.2.1

end Fcc
