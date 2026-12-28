module

public import FccGrid

/-!
P39. In the FCC basis the box is a product of three half-open integer intervals.
A lost partner forces at least one coordinate into a strip. Counting the three strips
separately bounds the loss even for displacements wider than the box.
-/

public section

namespace Fcc

/-- Integer FCC basis coordinates in the physical mesh of P18. -/
@[expose] noncomputable def boxPoint (a : Fin 3 → ℤ) : Point :=
  meshPoint ![a 0 + a 1, a 0 + a 2, a 1 + a 2]

/-- Primitive coordinates determine one lattice point and can be recovered uniquely. -/
theorem boxPoint_injective : Function.Injective boxPoint := by
  intro a b h
  have he := meshPoint_injective h
  have h₀ := congrFun he 0
  have h₁ := congrFun he 1
  have h₂ := congrFun he 2
  simp at h₀ h₁ h₂
  funext i
  fin_cases i <;> simp <;> omega

/-- The basis map is additive. -/
theorem boxPoint_add (a b : Fin 3 → ℤ) :
    boxPoint (a + b) = boxPoint a + boxPoint b := by
  unfold boxPoint
  rw [← meshPoint_add]
  congr 1
  funext i
  fin_cases i <;> simp <;> ring

/-- Its image is contained in the parity lattice. -/
theorem boxPoint_mem (a : Fin 3 → ℤ) : boxPoint a ∈ lattice := by
  rw [boxPoint, mesh_lattice_iff, Fin.sum_univ_three]
  exact ⟨a 0 + a 1 + a 2, by simp; ring⟩

/-- The half-sum is integral by the even parity defining the FCC lattice. -/
theorem exists_boxPoint {v : Point} (hv : v ∈ lattice) :
    ∃ a : Fin 3 → ℤ, boxPoint a = v := by
  obtain ⟨z, hz, rfl⟩ := hv
  rw [Fin.sum_univ_three] at hz
  obtain ⟨k, hk⟩ := hz
  refine ⟨![k - z 2, k - z 1, k - z 0], ?_⟩
  rw [boxPoint, ← meshPoint]
  congr 1
  funext i
  fin_cases i <;> simp <;> omega

private theorem basisBox_image (n : ℕ) : basisBox n =
    (Fintype.piFinset fun _ : Fin 3 => Finset.Ico 0 (n : ℤ)).image boxPoint := by
  ext x
  rw [basisBox, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    refine ⟨fun k => ((i k).val : ℤ), Fintype.mem_piFinset.mpr fun k => ?_, rfl⟩
    exact Finset.mem_Ico.mpr ⟨by positivity, by exact_mod_cast (i k).isLt⟩
  · rintro ⟨a, ha, rfl⟩
    have h (k) := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp ha k)
    let i : Fin 3 → Fin n := fun k => ⟨(a k).toNat, by have := h k; omega⟩
    refine ⟨i, Finset.mem_univ _, ?_⟩
    change boxPoint (fun k => ((i k).val : ℤ)) = boxPoint a
    exact congrArg boxPoint (funext fun k => Int.toNat_of_nonneg (h k).1)

/-- The integer-coordinate boxes are nested, including the empty box. -/
theorem basisBox_mono {m n : ℕ} (h : m ≤ n) : basisBox m ⊆ basisBox n := by
  rw [basisBox_image, basisBox_image]
  apply Finset.image_subset_image
  exact Fintype.piFinset_subset _ _ fun _ => Finset.Ico_subset_Ico le_rfl (by exact_mod_cast h)

/-- Cauchy–Schwarz followed by the Gram identity in the FCC basis. -/
theorem boxPoint_length (a : Fin 3 → ℤ) :
    ((∑ i, (a i).natAbs : ℕ) : ℝ) ≤ Real.sqrt 6 * ‖boxPoint a‖ := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin 3 => (1 : ℝ)) (fun i => |(a i : ℝ)|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_ofNat, sq_abs] at cs
  have h := twice_norm_sq_grid ![a 0 + a 1, a 0 + a 2, a 1 + a 2]
  rw [← meshPoint, ← boxPoint] at h
  simp at h
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]
  have hcast (j : Fin 3) : ((a j).natAbs : ℝ) = |(a j : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  simp_rw [Nat.cast_sum, hcast]
  refine cs.trans ?_
  rw [Fin.sum_univ_three]
  linarith [sq_nonneg ((a 0 : ℝ) + a 1 + a 2)]

/-- The interval covering all exits, extended beyond the box if the shift is large. -/
private def exitInterval (n : ℕ) (d : ℤ) : Finset ℤ :=
  if 0 ≤ d then Finset.Ico ((n : ℤ) - d) n else Finset.Ico 0 (-d)

private theorem exitInterval_card (n : ℕ) (d : ℤ) :
    (exitInterval n d).card = d.natAbs := by
  unfold exitInterval
  split <;> rw [Int.card_Ico] <;> omega

/-- Strip orthogonal to the i-th coordinate axis in the parameter box. -/
private def exitStrip (n : ℕ) (a : Fin 3 → ℤ) (i : Fin 3) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun j => if j = i then exitInterval n (a i) else Finset.Ico 0 (n : ℤ)

private theorem exitStrip_card (n : ℕ) (a : Fin 3 → ℤ) (i : Fin 3) :
    (exitStrip n a i).card = n ^ 2 * (a i).natAbs := by
  rw [exitStrip, Fintype.card_piFinset, Fin.prod_univ_three]
  fin_cases i <;> simp [exitInterval_card, Int.card_Ico, sq, mul_comm, mul_assoc]

private theorem box_loss_cover (n : ℕ) (a : Fin 3 → ℤ) :
    (basisBox n).filter (fun x => x + boxPoint a ∉ basisBox n) ⊆
      Finset.univ.biUnion fun i => (exitStrip n a i).image boxPoint := by
  rw [basisBox_image]
  intro x hx
  obtain ⟨hx, hlost⟩ := Finset.mem_filter.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
  have h : ¬∀ i, b i + a i ∈ Finset.Ico 0 (n : ℤ) := by
    intro hall
    exact hlost (Finset.mem_image.mpr
      ⟨b + a, Fintype.mem_piFinset.mpr hall, boxPoint_add b a⟩)
  obtain ⟨i, hi⟩ := not_forall.mp h
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨b, ?_, rfl⟩⟩
  refine Fintype.mem_piFinset.mpr fun j => ?_
  have hj := Fintype.mem_piFinset.mp hb j
  by_cases hji : j = i
  · subst j
    simp only [ite_true, Finset.mem_Ico, exitInterval] at hj hi ⊢
    split <;> rw [Finset.mem_Ico] <;> omega
  · simpa [hji] using hj

private theorem box_loss_bound (n : ℕ) (a : Fin 3 → ℤ) :
    (((basisBox n).filter fun x => x + boxPoint a ∉ basisBox n).card : ℝ) ≤
      (n : ℝ) ^ 2 * Real.sqrt 6 * ‖boxPoint a‖ := by
  have h := (Finset.card_le_card (box_loss_cover n a)).trans Finset.card_biUnion_le
  have hc : ((basisBox n).filter fun x => x + boxPoint a ∉ basisBox n).card ≤
      n ^ 2 * ∑ i, (a i).natAbs := by
    rw [Finset.mul_sum]
    exact h.trans (Finset.sum_le_sum fun i _ =>
      Finset.card_image_le.trans_eq (exitStrip_card n a i))
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (boxPoint_length a) (by positivity))
  exact_mod_cast hc

/-- P39. The number of partners lost from the box in a fixed lattice direction. -/
theorem boxLossProof : boxLossClaim := by
  intro n _
  refine ⟨?_, ?_, ?_⟩
  · rw [basisBox_image, Finset.card_image_of_injective _ boxPoint_injective,
      Fintype.card_piFinset_const, Int.card_Ico]
    simp
  · rw [basisBox_image]
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact boxPoint_mem a
  · intro v hv
    obtain ⟨a, rfl⟩ := exists_boxPoint hv
    exact box_loss_bound n a

end Fcc
