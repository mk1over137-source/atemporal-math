/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-! # Cyclic concatenation of simple arcs

The disjoint union of the closed unit intervals maps onto an additive circle.
Two points have the same image exactly when their representatives on half-open
intervals agree. This gives a circle embedding from any collection of continuous
arcs satisfying only the endpoint and half-open injectivity conditions. -/

namespace PetalAmbient
open Topology
noncomputable section

variable {m : ℕ}

private def phase (m : ℕ) :
    C(Fin (m+1) × unitInterval, AddCircle ((m+1 : ℕ) : ℝ)) where
  toFun x := ((x.1.val : ℝ) + x.2.val : ℝ)
  continuous_toFun := by
    apply (AddCircle.continuous_mk' _).comp
    apply continuous_prod_of_discrete_left.mpr
    intro i
    change Continuous (fun t : unitInterval => (i.val : ℝ) + t.val)
    fun_prop

private theorem phase_end (i : Fin (m+1)) : phase m (i,1) = phase m (i+1,0) := by
  change (((i.val : ℝ) + 1 : ℝ) : AddCircle ((m+1 : ℕ) : ℝ)) =
    (((↑(i+1).val : ℝ) + 0 : ℝ) : AddCircle ((m+1 : ℕ) : ℝ))
  rw [add_zero, Fin.val_add_one]
  split
  · subst i
    rw [Fin.val_last, ← Nat.cast_add_one, AddCircle.coe_period]
    simp
  · rw [Nat.cast_add_one i.val]

private theorem phase_surj (m : ℕ) : Function.Surjective (phase m) := by
  have : Fact (0 < ((m+1 : ℕ) : ℝ)) := ⟨by positivity⟩
  intro z
  let x := AddCircle.equivIco ((m+1 : ℕ) : ℝ) 0 z
  have hx : 0 ≤ x.val := x.property.1
  have hm : ⌊x.val⌋₊ < m + 1 :=
    (Nat.floor_lt hx).mpr (by simpa only [zero_add] using x.property.2)
  let t : unitInterval := ⟨x.val - ⌊x.val⌋₊, sub_nonneg.mpr (Nat.floor_le hx),
    by linarith [Nat.lt_floor_add_one x.val]⟩
  refine ⟨(⟨_, hm⟩, t), ?_⟩
  change (((↑⌊x.val⌋₊ : ℝ) + (x.val - ⌊x.val⌋₊) : ℝ) : AddCircle ((m+1 : ℕ) : ℝ)) = z
  rw [add_sub_cancel]
  exact AddCircle.coe_equivIco

private theorem phase_inj {x y : Fin (m+1) × unitInterval}
    (hx : x.2.val < 1) (hy : y.2.val < 1) (h : phase m x = phase m y) : x = y := by
  have : Fact (0 < ((m+1 : ℕ) : ℝ)) := ⟨by positivity⟩
  have mem (i : Fin (m+1)) (t : unitInterval) (ht : t.val < 1) :
      (i.val : ℝ) + t.val ∈ Set.Ico 0 (0 + ((m+1 : ℕ) : ℝ)) := by
    have hl : (i.val : ℝ) + 1 ≤ ((m+1 : ℕ) : ℝ) := by exact_mod_cast i.isLt
    exact ⟨add_nonneg (by positivity) t.property.1, by linarith⟩
  have eq := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (mem x.1 x.2 hx) (mem y.1 y.2 hy)).mp h
  have fl (i : Fin (m+1)) (t : unitInterval) (ht : t.val < 1) :
      ⌊(i.val : ℝ) + t.val⌋₊ = i.val :=
    (Nat.floor_eq_iff (add_nonneg (by positivity) t.property.1)).mpr
      ⟨le_add_of_nonneg_right t.property.1, add_lt_add_right ht _⟩
  have he : x.1.val = y.1.val := by rw [← fl x.1 x.2 hx, eq, fl y.1 y.2 hy]
  rw [he] at eq
  exact Prod.ext (Fin.ext he) (Subtype.ext (add_left_cancel eq))

variable {X : Type*} [TopologicalSpace X] {f : C(Fin (m+1) × unitInterval, X)}

private theorem representative (he : ∀ i, f (i,1) = f (i+1,0)) (x : Fin (m+1) × unitInterval) :
    ∃ y : Fin (m+1) × unitInterval,
      y.2.val < 1 ∧ phase m x = phase m y ∧ f x = f y := by
  rcases lt_or_eq_of_le x.2.property.2 with h | h
  · exact ⟨x, h, rfl, rfl⟩
  obtain ⟨i,t⟩ := x
  have ht : t = 1 := Subtype.ext h
  subst t
  exact ⟨(i+1,0), zero_lt_one, phase_end i, he i⟩

/-- Gluing a cyclic sequence of closed arcs to obtain a topological circle.
Injectivity is required on the union of the half-open pieces. -/
theorem circle_of_arcs [T2Space X] (he : ∀ i, f (i,1) = f (i+1,0))
    (hi : ∀ x y, x.2.val < 1 → y.2.val < 1 → f x = f y → x = y) :
    ∃ g : Circle → X, IsEmbedding g ∧ Set.range g = Set.range f := by
  have hiff (x y) : phase m x = phase m y ↔ f x = f y := by
    obtain ⟨x', hx, h₁, h₂⟩ := representative he x
    obtain ⟨y', hy, h₃, h₄⟩ := representative he y
    rw [h₁, h₂, h₃, h₄]
    exact ⟨fun h => congrArg f (phase_inj hx hy h), fun h =>
      congrArg (phase m) (hi x' y' hx hy h)⟩
  have hq := (phase m).continuous.isClosedMap.isQuotientMap
    (phase m).continuous (phase_surj m)
  have hf : Function.FactorsThrough f (phase m) := fun _ _ => (hiff _ _).mp
  let g := hq.lift f hf
  have hgf (x) : g (phase m x) = f x := DFunLike.congr_fun (hq.lift_comp f hf) x
  have hg : Function.Injective g := by
    intro x y
    obtain ⟨u, rfl⟩ := phase_surj m x
    obtain ⟨v, rfl⟩ := phase_surj m y
    rw [hgf, hgf]
    exact (hiff _ _).mpr
  let e := (AddCircle.homeomorphCircle (T := ((m+1 : ℕ) : ℝ)) (by positivity)).symm
  refine ⟨g ∘ e, ((g.continuous.comp e.continuous).isClosedEmbedding
    (hg.comp e.injective)).isEmbedding, ?_⟩
  rw [e.surjective.range_comp, ← (phase_surj m).range_comp g]
  exact congrArg Set.range (funext hgf)

end
end PetalAmbient
