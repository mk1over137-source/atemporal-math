module

public import FccSkew
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! P12. Infinitesimal rigidity of a tetrahedron with six unit edges. -/

public section

namespace Fcc

private theorem tetraBasis (e : Fin 3 → Point) (hn : ∀ i, ‖e i‖ = 1)
    (hd : ∀ i j, i ≠ j → ‖e i - e j‖ = 1) :
    ∃ b : Module.Basis (Fin 3) ℝ Point, ∀ i, b i = e i := by
  have gram (i j) : inner ℝ (e i) (e j) = if i = j then 1 else 1 / 2 := by
    by_cases h : i = j
    · subst j
      simp [hn]
    · rw [ite_eq_right h,
        real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
        hn i, hn j, hd i j h]
      norm_num
  have independent : LinearIndependent ℝ e := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro g hg i
    have row (j : Fin 3) := congrArg (inner ℝ (e j)) hg
    simp only [Fin.sum_univ_three, inner_add_right, real_inner_smul_right, gram,
      inner_zero_right] at row
    have h₀ := row 0
    have h₁ := row 1
    have h₂ := row 2
    norm_num at h₀ h₁ h₂
    fin_cases i <;> simp <;> linarith
  have hdim : Fintype.card (Fin 3) = Module.finrank ℝ Point := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' e independent hdim, fun i => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

/-- A velocity field preserving all six unit lengths to first order agrees at the
four vertices with a translation plus a skew linear map. -/
theorem tetraKernel (P : Finset Point) (hP : P.card = 4 ∧ unitClique P) (w : Point → Point)
    (hw : ∀ i ∈ P, ∀ j ∈ P, dist i j = 1 → inner ℝ (j - i) (w j - w i) = 0) :
    ∃ (b : Point) (A : Point →ₗ[ℝ] Point), (∀ z, inner ℝ z (A z) = 0) ∧
      ∀ z ∈ P, w z = b + A z := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < P.card by rw [hP.1]; decide)
  have hsize : (P.erase x).card = 3 := by rw [Finset.card_erase_of_mem hx, hP.1]
  let a := (Finset.equivFinOfCardEq hsize).symm
  let p := fun i => (a i).val
  have hp (i) : p i ≠ x ∧ p i ∈ P := Finset.mem_erase.mp (a i).property
  have hn (i) : ‖p i - x‖ = 1 := by
    rw [← dist_eq_norm, hP.2 _ (hp i).2 x hx (hp i).1]
  have hd (i j) (h : i ≠ j) : ‖(p i - x) - (p j - x)‖ = 1 := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
    exact hP.2 _ (hp i).2 _ (hp j).2 (fun he => h (a.injective (Subtype.ext he)))
  obtain ⟨b, hb⟩ := tetraBasis (fun i => p i - x) hn hd
  let v := fun i => w (p i) - w x
  have diag (i) : inner ℝ (b i) (v i) = 0 := by
    rw [hb i]
    exact hw x hx _ (hp i).2 (hP.2 x hx _ (hp i).2 (hp i).1.symm)
  have skew (i j) : inner ℝ (b i) (v j) + inner ℝ (b j) (v i) = 0 := by
    by_cases h : i = j
    · subst j
      rw [diag, zero_add]
    have cross : inner ℝ (b i - b j) (v i - v j) = 0 := by
      dsimp only [v]
      rw [hb i, hb j, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
      apply hw _ (hp j).2 _ (hp i).2
      rw [dist_comm, dist_eq_norm, ← sub_sub_sub_cancel_right _ _ x, hd i j h]
    rw [inner_sub_left, inner_sub_right _ (v i) (v j), inner_sub_right (b j) (v i) (v j),
      diag i, diag j] at cross
    linarith
  let A := b.constr ℝ v
  refine ⟨w x - A x, A, skewBasis b v skew, ?_⟩
  intro z hz
  by_cases h : z = x
  · rw [h, sub_add_cancel]
  obtain ⟨i, hi⟩ := a.surjective ⟨z, Finset.mem_erase.mpr ⟨h, hz⟩⟩
  have hzi : p i = z := congrArg Subtype.val hi
  have hv : A (z - x) = w z - w x := by
    rw [← hzi, ← hb i]
    exact b.constr_basis ℝ v i
  rw [map_sub] at hv
  rw [sub_add_eq_add_sub, add_sub_assoc, hv, add_sub_cancel]

end Fcc
