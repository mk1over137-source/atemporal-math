module

public import FccCancellation
public import FccGlue

/-! The grid obtained by adjoining the octahedral centres to the even lattice. -/

@[expose] public section

open scoped Classical
noncomputable section

namespace Fcc

/-- Integer coordinates in the mesh, in physical length units. -/
def meshPoint (z : Fin 3 → ℤ) : Point := (Real.sqrt 2)⁻¹ • grid z

/-- All vertices of the refined mesh, including the auxiliary ones. -/
def gridNodes : Set Point := Set.range meshPoint

theorem meshPoint_injective : Function.Injective meshPoint := by
  intro a b h
  have e := smul_right_injective Point (by positivity : (Real.sqrt 2)⁻¹ ≠ 0) h
  funext i
  simpa [grid] using congrArg (fun x : Point => x i) e

theorem meshPoint_add (a b : Fin 3 → ℤ) : meshPoint (a + b) = meshPoint a + meshPoint b := by
  rw [meshPoint, meshPoint, meshPoint, ← smul_add]
  congr 1
  exact PiLp.ext fun i => by simp [grid]

theorem meshPoint_sub (a b : Fin 3 → ℤ) : meshPoint (a - b) = meshPoint a - meshPoint b := by
  rw [meshPoint, meshPoint, meshPoint, ← smul_sub]
  congr 1
  exact PiLp.ext fun i => by simp [grid]

theorem mesh_lattice_iff (a : Fin 3 → ℤ) : meshPoint a ∈ lattice ↔ Even (∑ i, a i) := by
  refine ⟨?_, fun ha => ⟨a, ha, rfl⟩⟩
  rintro ⟨b, hb, he⟩
  exact meshPoint_injective he ▸ hb

theorem lattice_nodes : lattice ⊆ gridNodes := by
  rintro _ ⟨z, _, rfl⟩
  exact ⟨z, rfl⟩

/-- Differences of lattice points stay in the scaled even-sum grid. -/
theorem sub_mem_lattice {x y : Point} (hx : x ∈ lattice) (hy : y ∈ lattice) :
    x - y ∈ lattice := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  refine ⟨a - b, ?_, (meshPoint_sub a b).symm⟩
  simpa only [Pi.sub_apply, Finset.sum_sub_distrib] using ha.sub hb

theorem add_mem_lattice {x y : Point} (hx : x ∈ lattice) (hy : y ∈ lattice) :
    x + y ∈ lattice := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  refine ⟨a + b, ?_, (meshPoint_add a b).symm⟩
  simpa only [Pi.add_apply, Finset.sum_add_distrib] using ha.add hb

theorem nodeDistance {x y : Point} (hx : x ∈ gridNodes) (hy : y ∈ gridNodes) (hne : x ≠ y) :
    1 / 2 ≤ dist x y ^ 2 := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  have he := twice_norm_sq_grid (a - b)
  rw [← meshPoint, meshPoint_sub, ← dist_eq_norm] at he
  let n := (a - b) 0 ^ 2 + (a - b) 1 ^ 2 + (a - b) 2 ^ 2
  have hp : (0 : ℝ) < (n : ℝ) := he ▸ mul_pos two_pos (sq_pos_of_pos (dist_pos.mpr hne))
  have hn : 1 ≤ n := Int.add_one_le_of_lt (by exact_mod_cast hp : (0 : ℤ) < n)
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [← he] at hn'
  linarith

/-- Half the unit squared distance for ordinary sites, zero at auxiliary centres. -/
def nodeWeight (x : Point) : ℝ := if x ∈ lattice then 1 / 2 else 0

theorem nodeWeight_nonneg (x : Point) : 0 ≤ nodeWeight x := by
  unfold nodeWeight
  split <;> norm_num

theorem gridReduced {x y : Point} (hx : x ∈ gridNodes) (hy : y ∈ gridNodes) (hne : x ≠ y) :
    0 ≤ reducedDist nodeWeight x y := by
  have h := nodeDistance hx hy hne
  unfold reducedDist nodeWeight
  split <;> split
  · rename_i hx' hy'
    have hu : 1 ≤ dist x y := by
      rw [dist_eq_norm]
      exact norm_vec_ge_one ⟨x - y, sub_mem_lattice hx' hy', sub_ne_zero.mpr hne⟩
    nlinarith
  all_goals linarith

end Fcc
