/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import CassonGauss

/-! # Packing alternating trials into disjoint quartic differences -/

namespace CassonGauss
open Finset Function PassageAtoms
noncomputable section

variable {m : ℕ}

/-- First and second members of trial i lie m blocks apart. -/
def lo (i : Fin m) : Fin (2*m) := ⟨i.val,by omega⟩

/-- The later block of the same trial. -/
def hi (i : Fin m) : Fin (2*m) := ⟨m+i.val,by omega⟩

private def interlace (i j : Fin m) (h : i < j) : Quad (Fin (2*m)) :=
  OrderEmbedding.ofStrictMono ![lo i,lo j,hi i,hi j] (by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro u
    fin_cases u <;> simp [lo,hi] <;> omega)

private theorem apart {i j k l : Fin m} (h : i < j) (g : k < l) (u : j < k) :
    Disjoint (slots (interlace i j h)) (slots (interlace k l g)) := by
  change Disjoint ({lo i,lo j,hi i,hi j} : Finset _) {lo k,lo l,hi k,hi l}
  simp only [disjoint_left,mem_insert,mem_singleton,lo,hi]
  intro a ha hb
  simp only [Fin.ext_iff] at ha hb
  omega

variable {A : Finset (Fin (2*m)) → ℝ} {R : Exchange.Cube (Fin (2*m))}
    {X Y : Fin (2*m) → Fin (2*m) → Bool → Bool → ℝ}

private theorem nonzero (hR : Short R) (e : A = (R + ordered X Y) ∘ state)
    {i j : Fin m} (h : i < j) (hx : mixed (X (lo i) (hi i)) ≠ 0)
    (hy : mixed (Y (lo j) (hi j)) ≠ 0) :
    MixedWalsh.diff A (slots (interlace i j h)) ∅ ≠ 0 := by
  rw [alternating hR e]
  exact mul_ne_zero hx hy

/-- Take consecutive successful trials in pairs. They alternate along
the traversal even if there are unsuccessful trials between them. -/
theorem faces (hR : Short R) (e : A = (R + ordered X Y) ∘ state) (S : Finset (Fin m))
    (hs : ∀ i ∈ S, mixed (X (lo i) (hi i)) ≠ 0 ∧ mixed (Y (lo i) (hi i)) ≠ 0) :
    MixedWalsh.Faces A #S := by
  let f := S.orderEmbOfFin rfl
  let a (i : Fin (#S/2)) : Fin #S := ⟨2*i.val,by omega⟩
  let b (i : Fin (#S/2)) : Fin #S := ⟨2*i.val+1,by omega⟩
  have lt (i : Fin (#S/2)) : f (a i) < f (b i) := f.strictMono (by change 2*i.val < 2*i.val+1; omega)
  have between {i j : Fin (#S/2)} (h : i < j) : f (b i) < f (a j) :=
    f.strictMono (by change 2*i.val+1 < 2*j.val; omega)
  refine ⟨fifth hR e,fun i => slots (interlace _ _ (lt i)),?_,fun _ => card_slots _,?_⟩
  · intro i j hij
    rcases hij.lt_or_gt with h|h
    · exact apart _ _ (between h)
    · exact (apart _ _ (between h)).symm
  · intro i
    exact ⟨∅,nonzero hR e (lt i) (hs _ (S.orderEmbOfFin_mem rfl (a i))).1
      (hs _ (S.orderEmbOfFin_mem rfl (b i))).2⟩

end
end CassonGauss
