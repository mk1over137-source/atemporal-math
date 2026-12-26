/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleRelabel
import CassonGaussFour

/-! # Acting on a tour by whole blocks and by internal transpositions -/
namespace ShuffleCS
open Function Equiv CassonGauss EightTrials PassageAtoms
noncomputable section
variable {n b : ℕ}

/-- Embed the first 4b positions, keeping the remaining vertices fixed. -/
def locate (hb : b = 2*(n/8)) : Fin b × Fin 4 ↪ Fin n where
  toFun x := ⟨4*x.1.val+x.2.val, by omega⟩
  inj' := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have hh := congrArg Fin.val h
    dsimp only at hh
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

variable (hb : b = 2*(n/8))

/-- Permute the first blocks of four as units. -/
def whole (σ : Perm (Fin b)) : Perm (Perm (Fin n)) :=
  Equiv.mulRight (Perm.viaEmbedding (σ.prodCongr (Equiv.refl (Fin 4))) (locate hb))

theorem whole_apply (σ : Perm (Fin b)) (ω : Perm (Fin n)) (i : Fin b) (j : Fin 4) :
    whole hb σ ω (locate hb (i,j)) = ω (locate hb (σ i,j)) := by
  exact congrArg ω (Perm.viaEmbedding_apply (σ.prodCongr (Equiv.refl (Fin 4))) (locate hb) (i,j))

/-- Independently exchange the middle two vertices of each block with a false bit. -/
def flips (x : Fin b → Bool) : Perm (Perm (Fin n)) :=
  CassonGauss.shuffle (Finset.univ.filter fun i : Block n => x (Fin.cast hb.symm i) = false)

/-- Arrow data for two four-vertex subpaths. -/
def arrows (C : Cross (Fin n)) (ω : Perm (Fin n)) : PairData b :=
  fun i j a d => (path (path C (fun u => ω (locate hb (i,u))) a)
    (fun u => ω (locate hb (j,u))) d : ℤ)

theorem arrows_apply (σ : Perm (Fin b)) (ω : Perm (Fin n)) (C : Cross (Fin n)) :
    arrows hb C (whole hb σ ω) = fun i j => arrows hb C ω (σ i) (σ j) := by
  funext i j a d
  simp only [arrows,whole_apply]

theorem expansion_blocks (σ : Perm (Fin b)) (ω : Perm (Fin n)) (C : Cross (Fin n))
    (tie : Tie n) :
    ∃ R : Exchange.Cube (Fin b), Short R ∧ ∀ x,
      tourSum C tie (flips hb x (whole hb σ ω)) =
        (R + ordered (fun i j => arrows hb (transpose C) ω (σ i) (σ j))
          (fun i j => arrows hb C ω (σ i) (σ j))) x := by
  subst b
  obtain ⟨R,hR,h⟩ := expansion C tie (whole rfl σ ω)
  refine ⟨R, hR, ?_⟩
  intro x
  rw [← arrows_apply rfl σ ω (transpose C), ← arrows_apply rfl σ ω C]
  let S := Finset.univ.filter fun i => x i = false
  have hS : state S = x := by
    funext i
    simp [S,state]
  have he := congrFun h S
  rw [comp_apply,hS] at he
  exact he

end
end ShuffleCS
