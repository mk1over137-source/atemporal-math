/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import MinorBound
import EightTrialsSpatial

/-! # Injective minor witnesses for a polygonal spatial graph

A single projection and orientation choice work simultaneously for
all pools of vertices and all sizes of minors.
-/

namespace ExchangeMinor

open Finset LinkParity EightTrials PlaneNull

variable {n : ℕ}

/-- The sampled-minor construction viewed as an ordered injection into
a fixed vertex pool. -/
def Witnesses (B : Cross (Fin n)) : Prop :=
  ∀ (S : Finset (Fin n)) (r : ℕ), 28*r + 3 ≤ #S →
    ∃ y : (Fin r × Fin 4 × Fin 4) ↪ S,
      ¬ (2 : ℤ) ^ (9*r+1) ∣ (exchangeMatrix B (fun i j k => (y (i,j,k)).val)).det

theorem witnesses {D : Fin n → Fin n → ZMod 2} {W : Finset (Fin n) → Fin n → ZMod 2}
    {C : TriangleRank.Link (Fin n)} {B : Cross (Fin n)}
    (hd : Diagram D W C) (h : Signed B C) : Witnesses B := by
  intro S r hs
  obtain ⟨x,hx,hm⟩ := odd_minor hd h r hs
  let y : Fin r × Fin 4 × Fin 4 → S := fun z =>
    ⟨x z.1 z.2.1 z.2.2,hx.inside _ _ _⟩
  have hy : Function.Injective y := by
    rintro ⟨i,j,k⟩ ⟨u,v,w⟩ e
    obtain ⟨rfl,rfl,rfl⟩ := hx.unique i j k u v w (congrArg Subtype.val e)
    rfl
  exact ⟨⟨y,hy⟩,hm⟩

theorem spatial_minor (v : Fin n → Point) (g : Finset (Fin n) → List Side)
    (hv : Function.Injective v)
    (hp : ∀ i j, i ≠ j → Route (g {i,j}) (v i) (v j))
    (hd : ∀ i j k l, [i,j,k,l].Nodup → ∀ e ∈ g {i,j}, ∀ f ∈ g {k,l},
      Disjoint e.image f.image) :
    ∃ F J, Realizes v g F J ∧ Witnesses (pathCross J) := by
  obtain ⟨F,J,_,_,_,hf,hD,hS,_⟩ := spatial_input v g hv hp hd
  exact ⟨F,J,hf,witnesses hD hS⟩

end ExchangeMinor
