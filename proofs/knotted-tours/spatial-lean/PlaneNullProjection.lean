/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import PlaneNull

/-! # General position for the coordinate projection

A new vertex avoids each vertical plane through a prescribed abscissa or
over a prescribed line in the projection. For every fixed finite sample this
excludes all endpoint coincidences and all parallel disjoint edges at once. -/

namespace PlaneNull
open MeasureTheory

noncomputable section

/-- Slope in the first two coordinates. -/
def slope (e : Point × Point) := (e.2 1 - e.1 1) / (e.2 0 - e.1 0)

/-- A vertex avoids the finitely many projected lines determined by the old sample. -/
private def avoids {n : ℕ} (q : Point) (x : Fin n → Point) : Prop :=
  (∀ i, q 0 ≠ x i 0) ∧
  ∀ i j k, q 1 ≠ slope (x i,x j) * (q 0 - x k 0) + x k 1

theorem coord_measurable (i : Fin 3) : Measurable (fun x : Point => x i) :=
  (EuclideanSpace.proj i).continuous.measurable

private theorem measurable_avoids (n : ℕ) :
    MeasurableSet {z : Point × (Fin n → Point) | avoids z.1 z.2} := by
  have hm (i : Fin n) (j : Fin 3) :
      Measurable (fun z : Point × (Fin n → Point) => z.2 i j) :=
    (coord_measurable j).comp ((measurable_pi_apply i).comp measurable_snd)
  have hq (j : Fin 3) : Measurable (fun z : Point × (Fin n → Point) => z.1 j) :=
    (coord_measurable j).comp measurable_fst
  unfold avoids
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurableSet_eq_fun (hq 0) (hm i 0)).compl
  · simp_rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun k => ?_
    have hs := ((hm j 1).sub (hm i 1)).div ((hm j 0).sub (hm i 0))
    exact (measurableSet_eq_fun (hq 1)
      ((hs.mul ((hq 0).sub (hm k 0))).add (hm k 1))).compl

variable {μ : Measure Point}

private theorem avoid_x (h : PlanesNull μ) (p : Point) :
    ∀ᵐ q ∂μ, q 0 ≠ p 0 := by
  let f : Point →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0
  have hf : f ≠ 0 := by
    intro e
    have hv : f (WithLp.toLp 2 ![1,0,0]) = 1 := rfl
    simp [e] at hv
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact h f hf _

private theorem avoid_line (h : PlanesNull μ) (p : Point) (m : ℝ) :
    ∀ᵐ q ∂μ, q 1 ≠ m * (q 0 - p 0) + p 1 := by
  let f : Point →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 1 - m • EuclideanSpace.projₗ 0
  have hf : f ≠ 0 := by
    intro e
    have hv : f (WithLp.toLp 2 ![0,1,0]) = 1 := by
      change (1 : ℝ) - m * 0 = 1
      ring
    simp [e] at hv
  rw [ae_iff]
  simp only [ne_eq, not_not]
  apply measure_mono_null _ (h f hf (f p))
  intro q hq
  change q 1 = _ at hq
  change q 1 - m * q 0 = p 1 - m * p 0
  rw [hq]
  ring

private theorem avoids_all [SigmaFinite μ] (h : PlanesNull μ) (n : ℕ) :
    ∀ᵐ z ∂μ.prod (Measure.pi (fun _ : Fin n => μ)), avoids z.1 z.2 := by
  apply (Measure.ae_prod_iff_ae_ae (measurable_avoids n)).mpr
  apply (Measure.ae_ae_comm (p := avoids) (measurable_avoids n)).mpr
  apply ae_of_all
  intro x
  apply Filter.Eventually.and
  · exact ae_all_iff.mpr fun i => avoid_x h (x i)
  · exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      ae_all_iff.mpr fun k => avoid_line h (x k) _

/-- Genericity in the given projection, including nonparallel disjoint edges. -/
structure Projected {m : ℕ} (x : Fin m → Point) : Prop where
  /-- No two vertices have equal first coordinate. -/
  distinct : Function.Injective (fun i => x i 0)
  /-- Avoid the line of slope ij through k, also when k is i. -/
  off : ∀ i j k l, l ≠ i → l ≠ j → l ≠ k →
    x l 1 ≠ slope (x i,x j) * (x l 0 - x k 0) + x k 1

theorem Projected.noncollinear {m : ℕ} {x : Fin m → Point} (h : Projected x)
    (i j k : Fin m) (hijk : [i,j,k].Nodup) :
    x k 1 ≠ ((x j 1 - x i 1)/(x j 0 - x i 0)) * (x k 0 - x i 0) + x i 1 := by
  simp at hijk
  exact h.off i j i k (by grind) (by grind) (by grind)

theorem Projected.nonparallel {m : ℕ} {x : Fin m → Point} (h : Projected x)
    (i j k l : Fin m) (hijkl : [i,j,k,l].Nodup) : slope (x i,x j) ≠ slope (x k,x l) := by
  simp at hijkl
  have hk : x l 0 ≠ x k 0 := h.distinct.ne (by grind)
  intro e
  apply h.off i j k l (by grind) (by grind) (by grind)
  rw [e, slope, div_mul_cancel₀ _ (sub_ne_zero.mpr hk)]
  simp

private theorem project_succ {n : ℕ} (x : Fin (n+1) → Point)
    (h : ∀ i, avoids (x i) (x ∘ i.succAbove)) : Projected x := by
  constructor
  · intro i j e
    by_contra ne
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm ne)
    exact (h i).1 k e
  · intro i j k l hi hj hk
    obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hi.symm
    obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq hj.symm
    obtain ⟨w,rfl⟩ := Fin.exists_succAbove_eq hk.symm
    exact (h l).2 u v w

/-- Almost surely the fixed coordinate projection already avoids the indicated
degeneracies. No random rotation of the sample is needed. -/
theorem PlanesNull.ae_projected [SigmaFinite μ] (h : PlanesNull μ) (m : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin m => μ), Projected x := by
  cases m with
  | zero => exact ae_of_all _ fun _ => ⟨fun i => i.elim0,fun i => i.elim0⟩
  | succ n =>
    have hu : ∀ᵐ x ∂Measure.pi (fun _ : Fin (n+1) => μ),
        ∀ i, avoids (x i) (x ∘ i.succAbove) := by
      apply ae_all_iff.mpr
      intro i
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i).quasiMeasurePreserving.ae
        (avoids_all h n)
    exact hu.mono project_succ

end
end PlaneNull
