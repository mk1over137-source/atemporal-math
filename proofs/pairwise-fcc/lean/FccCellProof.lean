module

public import FccOctaKernel
public import FccOpposites
public import FccAxes
public import FccTetra
public import FccFactor

/-! P12 and P25. Unit-cell infinitesimal rigidity and factorization of cell observables.
The cell argument follows Goel, Lemma 2.2. -/

public section

open scoped Classical

namespace Fcc

/-- Infinitesimal part of P12 for either cell, with no chosen indexing or frame. -/
theorem cellKernel (P : Finset Point) (hP : unitCell P) (w : Point → Point)
    (hw : ∀ i ∈ P, ∀ j ∈ P, dist i j = 1 → inner ℝ (j - i) (w j - w i) = 0) :
    ∃ (a : Point) (A : Point →ₗ[ℝ] Point), (∀ z, inner ℝ z (A z) = 0) ∧
      ∀ z ∈ P, w z = a + A z := by
  rcases hP with ht | ho
  · exact tetraKernel P ht w hw
  obtain ⟨p, q, hset, hd, he⟩ := octaPairs P ho
  obtain ⟨o, b, hb⟩ := octaAxes p q hd he
  exact octaInFrame P p q hset he o b hb w hw

/-- Collect actual edge variations. Interpolation points never supply additional rows. -/
noncomputable def variations (E : Finset Edge) : (Point → Point) →ₗ[ℝ] (E → ℝ) where
  toFun w e := edgeForm w e.val
  map_add' w u := by
    funext e
    change edgeForm (w + u) e.val = edgeForm w e.val + edgeForm u e.val
    refine Sym2.inductionOn e.val ?_
    intro x y
    simp only [edgeForm, Sym2.lift_mk, Pi.add_apply, add_sub_add_comm, inner_add_right]
  map_smul' r w := by
    funext e
    change edgeForm (r • w) e.val = r * edgeForm w e.val
    refine Sym2.inductionOn e.val ?_
    intro x y
    simp only [edgeForm, Sym2.lift_mk, Pi.smul_apply, ← smul_sub, real_inner_smul_right]

/-- Test fields depend on the edge list alone. Evaluate any observable that vanishes on
restrictions of rigid motions on these fields to obtain its edge coefficients. -/
theorem cellFactor (P : Finset Point) (hP : unitCell P) (E : Finset Edge)
    (hE : ∀ i ∈ P, ∀ j ∈ P, dist i j = 1 → s(i, j) ∈ E) :
    ∃ U : E → Point → Point, ∀ f : (Point → Point) →ₗ[ℝ] ℝ,
      (∀ (w : Point → Point) (a : Point) (A : Point →ₗ[ℝ] Point),
        (∀ z, inner ℝ z (A z) = 0) → (∀ z ∈ P, w z = a + A z) → f w = 0) →
      (∀ w, f w = ∑ e : E, f (U e) * edgeForm w e.val) ∧
        ∀ B : ℝ, (∀ e, |f (U e)| ≤ B) → (∑ e : E, |f (U e)|) ≤ E.card * B := by
  obtain ⟨U, hu⟩ := fixedConstraintTests (variations E)
  refine ⟨U, ?_⟩
  intro f hf
  have hk : (variations E).ker ≤ f.ker := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    have he (i) (hi : i ∈ P) (j) (hj : j ∈ P) (h : dist i j = 1) :
        inner ℝ (j - i) (w j - w i) = 0 :=
      congrFun hw ⟨s(i,j), hE i hi j hj h⟩
    obtain ⟨a, A, ha, hfit⟩ := cellKernel P hP w he
    exact hf w a A ha hfit
  obtain ⟨hr, hb⟩ := hu f hk
  exact ⟨hr, by simpa using hb⟩

end Fcc
