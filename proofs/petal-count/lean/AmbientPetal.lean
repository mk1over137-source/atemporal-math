/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof.
-/
import AmbientCollapse
import AmbientSphere
import AmbientSquare
import PetalGrid

/-! # Arc presentations of petal permutations on the Euclidean three-sphere

Binding marks encode heights. Page directions follow the star order
proved in PetalGrid.star_step. From size three onwards a destabilization
always leaves at least two distinct pages.
-/

namespace PetalAmbient
open PetalGrid PetalArc PetalCyclic Finset

variable {n : ℕ}

/-- A certified polygon with at least two pages admits a motion to the plane. -/
theorem reduce {m : ℕ} {S : Finset (Fin (m+1))} {r q : Fin (m+1) → ℕ}
    {P : Fin (m+1) → Fin (m+1) → Prop}
    (hr : Function.Injective r) (hq : Function.Injective q)
    (v : Valid S q P) (u : Simple r S P) (hs : 2 ≤ S.card) :
    Moves (carrier (polygon r q S)) standard := by
  refine polygon_induction hr hq v u (fun k E => 2 ≤ k → Moves (carrier E) standard)
    (fun _ _ h => by omega) (fun a b p q hab hpq _ => square a b p q hab hpq)
    ?_ hs
  intro k a b p q E hk hab hpq clean fresh gap ih _
  exact (collapse hab hpq clean fresh gap).trans (ih (by omega))

/-- The closed petal polygon, with the usual one-entry convention. -/
def knot (w : Equiv.Perm (Fin (2*n+1))) : Set Sphere :=
  if n = 0 then greatCircle else onSphere (carrier (petal w))

theorem certified_unknot {w : Equiv.Perm (Fin (2*n+1))} (h : Certified w) :
    AmbientIsotopic (knot w) greatCircle := by
  unfold knot
  split
  · exact ⟨fun _ => Homeomorph.refl _, continuous_snd, continuous_snd,
      fun _ => rfl, Set.image_id _⟩
  · apply Moves.toGreatCircle
    apply reduce (ranks_injective w true) (page_injective n) (page_valid n) h
    rw [card_univ, Fintype.card_fin]
    omega

/-- A cancellation certificate gives an ambient isotopy to the reference unknot. -/
theorem unknot {w : Equiv.Perm (Fin (2*n+1))} (h : Cancellable w) :
    AmbientIsotopic (knot w) greatCircle :=
  certified_unknot (certificate h)

theorem probability_unknot (n : ℕ) :
    (F (2*n+1) : ℝ) / (2*n+1).factorial ≤
      probability (2*n+1) (fun w => AmbientIsotopic (knot w) greatCircle) :=
  probability_lower _ _ (fun _ h => certified_unknot h)

end PetalAmbient
