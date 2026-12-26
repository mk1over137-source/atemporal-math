/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import EightTrialsPath
import LinkParityDraw

/-! # Signed exchange estimates in spatial polygonal graphs

A common projection is chosen for the complete graph. Each edge is
traversed with opposite signs in its two directions. The trial estimate
then applies to every order of revealing the prescribed paired blocks.
-/

open Finset LinkParity PlaneNull TriangleRank

namespace EightTrials

variable {n : ℕ} (v : Fin n → Point) (g : Finset (Fin n) → List Side)

/-- Realization of the signed data by one frame with no vertical sides. -/
structure Realizes (F : LinkParity.Frame) (J : Fin n → Fin n → Eval) : Prop where
  horizontal : ∀ T, ∀ e ∈ g T, F.X e.p ≠ F.X e.q
  regular : ∀ i j k l, [i,j,k,l].Nodup → ∀ e ∈ g {i,j}, ∀ f ∈ g {k,l},
    (F.render e).Regular (F.render f)
  oriented : Network (fun i => vertex (F.apply (v i))) (fun T => (g T).map F.render) J

variable (hv : Function.Injective v)
  (hp : ∀ i j, i ≠ j → Route (g {i,j}) (v i) (v j))
  (hd : ∀ i j k l, [i,j,k,l].Nodup → ∀ e ∈ g {i,j}, ∀ f ∈ g {k,l},
    Disjoint e.image f.image)

include hv hp hd

/-- Polygonal spatial drawings with independent edges disjoint supply
all three signed-trial inputs in the same regular projection. -/
theorem spatial_input :
    ∃ F J D W C, Realizes v g F J ∧ Diagram D W C ∧
      Signed (pathCross J) C ∧ Reciprocal (pathCross J) := by
  let E := ⋃ T, {e | e ∈ g T}
  have hE : E.Finite := Set.finite_iUnion fun T => (g T).finite_toSet
  obtain ⟨F,hF⟩ := LinkParity.Frame.exists_good _
    ((Set.finite_range v).union ((hE.image Side.p).union (hE.image Side.q)))
  have he (T) (e) (h : e ∈ g T) :
      e.On (Set.range v ∪ (Side.p '' E ∪ Side.q '' E)) := by
    have hu : e ∈ E := Set.mem_iUnion.mpr ⟨T,h⟩
    exact ⟨.inr (.inl ⟨e,hu,rfl⟩),.inr (.inr ⟨e,hu,rfl⟩)⟩
  have hr i j k l (h : [i,j,k,l].Nodup) e (h₁ : e ∈ g {i,j}) f (h₂ : f ∈ g {k,l}) :=
    LinkParity.Frame.regular_pair hF (he _ e h₁) (he _ f h₂) (hd i j k l h e h₁ f h₂)
  have hx : Function.Injective (fun i => F.X (v i)) := fun i j h =>
    hv (hF.1 (.inl (Set.mem_range_self i)) (.inl (Set.mem_range_self j)) h)
  obtain ⟨J,D,W,hJ,h₁,h₂,h₃⟩ := polygon_input
    (fun i => vertex (F.apply (v i))) (fun T => (g T).map F.render) hx
    (fun i j hij => (hp i j hij).project hF (he _)) (by
      intro i j k l hn e' ha f' hb
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hb
      exact hr i j k l hn e he f hf)
  exact ⟨F,J,D,W,_,⟨fun T e hm => hF.1.ne (he T e hm).1 (he T e hm).2 e.ne,
    hr,hJ⟩,h₁,h₂,h₃⟩

/-- Both the 6400-out-of-40320 local bound and the conditional trial
bound hold for one and the same signed crossing table. -/
theorem spatial_trials :
    ∃ F J, Realizes v g F J ∧ Reciprocal (pathCross J) ∧
      (∀ e : Fin 8 ↪ Fin n,
        6400 ≤ #{σ : Equiv.Perm (Fin 8) | exchange (pathCross J) (σ.toEmbedding.trans e) ≠ 0}) ∧
      FiniteAtoms.Trials (count (fun e => decide (exchange (pathCross J) e ≠ 0)))
        (n/8) FiniteAtoms.rate := by
  obtain ⟨F,J,_,_,_,h,ha,hb,hc⟩ := spatial_input v g hv hp hd
  exact ⟨F,J,h,hc,facebound ha hb,signed_trials ha hb⟩

end EightTrials
