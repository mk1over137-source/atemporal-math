module

public import FccEstimates

/-! Integer coordinates and exact low shell multiplicities in the unit FCC lattice. -/

public section

namespace Fcc

/-- The squared integer length is twice the squared physical length. -/
theorem twice_norm_sq_grid (z : Fin 3 → ℤ) :
    2 * ‖(Real.sqrt 2)⁻¹ • grid z‖ ^ 2 = ((z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 : ℤ) : ℝ) := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num),
    EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, grid, sq_abs, Real.norm_eq_abs]

private theorem even_grid (z : Fin 3 → ℤ) :
    Even (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ↔ Even (∑ i, z i) := by
  simp [Int.even_add, Int.even_pow, Fin.sum_univ_three]

/-- Every squared radius in the lattice is a natural number. -/
theorem norm_sq_nat (v : Point) (hv : v ∈ lattice) : ∃ n : ℕ, ‖v‖ ^ 2 = (n : ℝ) := by
  obtain ⟨z, hz, rfl⟩ := hv
  obtain ⟨k, hk⟩ := (even_grid z).mpr hz
  have h := twice_norm_sq_grid z
  rw [hk, Int.cast_add] at h
  have hk' : 0 ≤ k := by
    have : (0 : ℝ) ≤ k := by linarith [sq_nonneg ‖(Real.sqrt 2)⁻¹ • grid z‖]
    exact_mod_cast this
  use k.toNat
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hk']
  linarith

/-- Integer triples in a finite cube with squared length twice n. -/
private def triples (n B : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  let I := Finset.Icc (-(B : ℤ)) (B : ℤ)
  (I ×ˢ (I ×ˢ I)).filter fun p => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 2 * (n : ℤ)

/-- Map integer triples to physical coordinates. -/
private noncomputable def scaledPoint (p : ℤ × ℤ × ℤ) : Point :=
  (Real.sqrt 2)⁻¹ • grid ![p.1, p.2.1, p.2.2]

private theorem scaledPoint_injective : Function.Injective scaledPoint := by
  rintro ⟨a, b, c⟩ ⟨x, y, z⟩ h
  have h' := smul_right_injective Point (by positivity : (Real.sqrt 2)⁻¹ ≠ 0) h
  have e (i : Fin 3) := congrArg (fun v : Point => v i) h'
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  simp [grid] at e0 e1 e2
  simp [e0, e1, e2]

private theorem cube_mem {n B : ℕ} (hn : 2 * (n : ℤ) < ((B : ℤ) + 1) ^ 2)
    {x : ℤ} (hx : x ^ 2 ≤ 2 * (n : ℤ)) :
    x ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) := by
  have h := abs_lt_of_sq_lt_sq (hx.trans_lt hn) (by positivity)
  rw [Finset.mem_Icc, ← abs_le]
  omega

private theorem shell_eq {r : ℝ} {n B : ℕ} (hr : 0 ≤ r) (hs : r ^ 2 = (n : ℝ))
    (hn : 2 * (n : ℤ) < ((B : ℤ) + 1) ^ 2) :
    {v ∈ lattice | ‖v‖ = r} = scaledPoint '' (triples n B : Set (ℤ × ℤ × ℤ)) := by
  ext v
  constructor
  · rintro ⟨⟨z, _, rfl⟩, hv⟩
    have he := twice_norm_sq_grid z
    rw [hv, hs] at he
    have he' : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 2 * (n : ℤ) := by exact_mod_cast he.symm
    refine ⟨(z 0, z 1, z 2), ?_, ?_⟩
    · simp only [triples, Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨cube_mem hn ?_, cube_mem hn ?_, cube_mem hn ?_⟩, he'⟩
      all_goals linarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]
    · have hz : ![z 0, z 1, z 2] = z := by
        funext i
        fin_cases i <;> rfl
      simp [scaledPoint, hz]
  · rintro ⟨⟨a, b, c⟩, hp, rfl⟩
    have he := (Finset.mem_filter.mp hp).2
    change a ^ 2 + b ^ 2 + c ^ 2 = 2 * (n : ℤ) at he
    let z : Fin 3 → ℤ := ![a, b, c]
    have hz : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 2 * (n : ℤ) := he
    refine ⟨⟨z, (even_grid z).mp ?_, rfl⟩, (sq_eq_sq₀ (norm_nonneg _) hr).mp ?_⟩
    · rw [hz, two_mul]
      exact ⟨n, rfl⟩
    · have h := twice_norm_sq_grid z
      rw [hz, Int.cast_mul, Int.cast_two, Int.cast_natCast] at h
      change ‖(Real.sqrt 2)⁻¹ • grid z‖ ^ 2 = r ^ 2
      linarith

/-- Finiteness at every real radius, including negative and unrealized radii. -/
theorem shell_finite (r : ℝ) : {v ∈ lattice | ‖v‖ = r}.Finite := by
  by_cases h : {v ∈ lattice | ‖v‖ = r}.Nonempty
  · obtain ⟨v, hv, rfl⟩ := h
    obtain ⟨n, hs⟩ := norm_sq_nat v hv
    rw [shell_eq (B := n) (norm_nonneg _) hs (by nlinarith [sq_nonneg (n : ℤ)])]
    exact Set.Finite.image _ (Finset.finite_toSet _)
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact Set.finite_empty

/-- P04. Integral squared lengths, finite shells, and the first three nonzero multiplicities. -/
theorem shellCount : shellCountClaim := by
  refine ⟨norm_sq_nat, shell_finite, ?_, ?_, ?_⟩
  · rw [shell_eq (n := 1) (B := 2) (by norm_num) (by norm_num) (by norm_num),
      Set.ncard_image_of_injective _ scaledPoint_injective, Set.ncard_coe_finset]
    decide
  · rw [shell_eq (n := 2) (B := 2) (Real.sqrt_nonneg _)
      (by norm_num [Real.sq_sqrt]) (by norm_num),
      Set.ncard_image_of_injective _ scaledPoint_injective, Set.ncard_coe_finset]
    decide
  · rw [shell_eq (n := 3) (B := 2) (Real.sqrt_nonneg _)
      (by norm_num [Real.sq_sqrt]) (by norm_num),
      Set.ncard_image_of_injective _ scaledPoint_injective, Set.ncard_coe_finset]
    decide

end Fcc
