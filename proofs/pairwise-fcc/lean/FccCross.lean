module

public import FccHalfGrid
public import FccCharts

/-! The six sites adjacent to an odd grid point form one octahedral parent.
Central inversion gives its mean and the parallelogram law gives its edges. -/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace Fcc

/-- Squared circumradius one half for an octahedron. -/
def around (c : Point) : Set Point := {x ∈ lattice | dist x c ^ 2 = 1 / 2}

/-- The octahedral parent at an auxiliary vertex. -/
def crossCell (c : Point) : Finset Point :=
  if h : (around c).Finite then h.toFinset else ∅

theorem crossSpec {c : Point} (hc : c ∈ gridNodes) (ho : c ∉ lattice) :
    (crossCell c).card = 6 ∧ ∀ x, x ∈ crossCell c ↔ x ∈ lattice ∧ dist x c ^ 2 = 1 / 2 := by
  have hn : (around c).ncard = 6 := sixAround hc ho
  have hf := Set.finite_of_ncard_ne_zero (by rw [hn]; decide : (around c).ncard ≠ 0)
  rw [crossCell, dite_eq_left hf]
  exact ⟨by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hn],
    fun x => hf.mem_toFinset⟩

private theorem crossOpposite {c : Point} (hc : c ∈ gridNodes) (ho : c ∉ lattice)
    (x : Point) (hx : x ∈ crossCell c) :
    (2 : ℝ) • c - x ∈ crossCell c ∧ dist x ((2 : ℝ) • c - x) = Real.sqrt 2 := by
  have hm := (crossSpec hc ho).2
  obtain ⟨hl, hr⟩ := (hm x).mp hx
  rw [dist_eq_norm] at hr
  refine ⟨(hm _).mpr ⟨sub_mem_lattice (doubleLattice hc) hl, ?_⟩, ?_⟩
  · rw [dist_eq_norm, two_smul, show c + c - x - c = -(x - c) by abel, norm_neg, hr]
  · rw [dist_eq_norm, show x - ((2 : ℝ) • c - x) = (2 : ℝ) • (x - c) by
      simp only [two_smul]; abel]
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hr, Real.sq_sqrt two_pos.le]
    norm_num

theorem crossMean {c : Point} (hc : c ∈ gridNodes) (ho : c ∉ lattice) :
    (6 : ℝ)⁻¹ • ∑ z ∈ crossCell c, z = c := by
  let f (x : Point) := (2 : ℝ) • c - x
  have hm (x : Point) (hx : x ∈ crossCell c) : f x ∈ crossCell c := (crossOpposite hc ho x hx).1
  have hi (x : Point) (_ : x ∈ crossCell c) : f (f x) = x := sub_sub_cancel _ _
  have he : ∑ x ∈ crossCell c, f x = ∑ x ∈ crossCell c, x :=
    sum_nbij' f f hm hm hi hi fun _ _ => rfl
  dsimp only [f] at he
  rw [sum_sub_distrib, sum_const, (crossSpec hc ho).1] at he
  rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, ← mul_smul] at he
  have hh := sub_eq_iff_eq_add.mp he
  rw [← two_smul ℝ] at hh
  have hg := congrArg (fun x : Point => (2 : ℝ)⁻¹ • x) hh
  rw [inv_smul_smul₀ two_ne_zero, ← mul_smul, show (2 : ℝ)⁻¹ * (6 * 2) = 6 by norm_num] at hg
  rw [← hg, inv_smul_smul₀ (by norm_num : (6 : ℝ) ≠ 0)]

theorem crossUnit {c : Point} (hc : c ∈ gridNodes) (ho : c ∉ lattice) :
    unitCell (crossCell c) := by
  obtain ⟨hn, hm⟩ := crossSpec hc ho
  refine Or.inr ⟨hn, ?_⟩
  intro x hx
  obtain ⟨hy, hxy⟩ := crossOpposite hc ho x hx
  refine ⟨_, hy, hxy, ?_⟩
  intro z hz hzx hzy
  have hp := parallelogram_law_with_norm ℝ (z - c) (x - c)
  rw [show z - c + (x - c) = z - ((2 : ℝ) • c - x) by rw [two_smul]; abel,
    sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
    ((hm z).mp hz).2, ((hm x).mp hx).2] at hp
  have hlo (u : Point) (hu : u ∈ crossCell c) (hne : z ≠ u) : 1 ≤ dist z u := by
    rw [dist_eq_norm]
    exact norm_vec_ge_one
      ⟨z - u, sub_mem_lattice ((hm z).mp hz).1 ((hm u).mp hu).1, sub_ne_zero.mpr hne⟩
  rw [dist_comm]
  nlinarith [hlo x hx hzx, hlo _ hy hzy]

end Fcc
