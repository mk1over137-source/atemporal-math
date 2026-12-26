/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ObservableCamera

/-! # Separating the depth coordinates without moving a vertex in the base plane -/

open PlaneNull LinkParity
namespace TourObservable
noncomputable section
variable {n : ℕ}

/-- A preliminary depth shear. It fixes the two projected coordinates. -/
def depth (a b : ℝ) : Point →ₗ[ℝ] Point where
  toFun p := WithLp.toLp 2 ![p 0, p 1, p 2 + a*p 0 + b*p 1]
  map_add' := by
    intro p q
    ext i
    fin_cases i <;> simp; ring
  map_smul' := by
    intro c p
    ext i
    fin_cases i <;> simp; ring

theorem depth_inverse (a b : ℝ) :
    Function.LeftInverse (depth (-a) (-b)) (depth a b) := by
  intro p
  ext i
  fin_cases i <;> simp [depth]; ring

theorem depth_general {x : Fin n → Point} (h : GeneralPosition x) (a b : ℝ) :
    GeneralPosition (depth a b ∘ x) := by
  intro k hk e he
  exact (h k hk e he).map' (depth a b).toAffineMap (depth_inverse a b).injective

private def cycleAxis (p : Point) : Point := WithLp.toLp 2 ![p 2,p 0,p 1]

private theorem cycleAxis_inj : Function.Injective cycleAxis := by
  intro p q h
  have he (i : Fin 3) := congrArg (fun v : Point => v i) h
  ext i
  fin_cases i
  · exact he 1
  · exact he 2
  · exact he 0

theorem separate_depth {x : Fin n → Point} (h : GeneralPosition x) :
    ∃ a b : ℝ, Function.Injective fun i => depth a b (x i) 2 := by
  let y := cycleAxis ∘ x
  obtain ⟨F,hF⟩ := Frame.exists_good (Set.range y) (Set.finite_range y)
  refine ⟨F.a,F.b,?_⟩
  intro i j he
  exact h.injective (cycleAxis_inj (hF.1 (Set.mem_range_self i) (Set.mem_range_self j) he))

end
end TourObservable
