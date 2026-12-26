/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import CassonGaussSupport

/-! # The ordered two-arrow statistic and its local terms -/

namespace CassonGauss
open Finset Equiv Function PassageAtoms EightTrials
open scoped Classical
noncomputable section

variable {n : ℕ}

/-- Cyclic successor, including the closing edge. -/
def successor (p : Fin n) : Fin n := if h : p.val+1 < n then ⟨_,h⟩ else ⟨0,by omega⟩

/-- Labels of an oriented edge of the tour. -/
def edge (ω : Perm (Fin n)) (p : Fin n) : Fin n × Fin n := (ω p,ω (successor p))

theorem next_place (i : Block n) (j : Fin 3) :
    successor (place i j.castSucc) = place i j.succ := by
  have h : (place i j.castSucc).val+1 < n := by simp only [place,Fin.val_castSucc]; omega
  rw [successor,dite_eq_left h]
  rfl

private theorem local_edge (ω : Perm (Fin n)) (p : Tuple n) (a : Fin 4)
    (x y : Finset (Block n)) (h : ∀ i ∈ visible p, state x i = state y i) :
    edge (shuffle x ω) (p a) = edge (shuffle y ω) (p a) := by
  by_cases ha : active (p a)
  · let i : Block n := ⟨_,ha.1⟩
    let j : Fin 3 := ⟨_,ha.2⟩
    have e : p a = place i j.castSucc := Fin.ext (Nat.div_add_mod _ _).symm
    have hi : i ∈ visible p := (mem_visible p i).2 ⟨a,ha,rfl⟩
    rw [e,edge,edge,next_place,read,read,read,read,h i hi]
  · unfold active at ha
    have fix (r : Fin n) (hr : r = p a ∨ r = successor (p a)) :
        2*(n/8) ≤ r.val/4 ∨ r.val % 4 = 0 ∨ r.val % 4 = 3 := by
      rcases hr with rfl|rfl
      · omega
      · unfold successor
        split
        · change 2*(n/8) ≤ ((p a).val+1)/4 ∨ ((p a).val+1)%4 = 0 ∨ ((p a).val+1)%4 = 3
          omega
        · exact .inr (.inl rfl)
    rw [edge,edge,fixed x ω _ (fix _ (.inl rfl)),fixed y ω _ (fix _ (.inl rfl)),
      fixed x ω _ (fix _ (.inr rfl)),fixed y ω _ (fix _ (.inr rfl))]

/-- The tie rule only receives the four edges whose visits must be ordered. -/
abbrev Tie (n : ℕ) := Tuple n → (Fin 4 → Fin n × Fin n) → ℤ

/-- With four distinct edges the first visit passes under the third,
and the second passes over the fourth. -/
def score (C : Cross (Fin n)) (tie : Tie n) (p : Tuple n) (e : Fin 4 → Fin n × Fin n) : ℝ :=
  if StrictMono p then
    (C (e 2).1 (e 2).2 (e 0).1 (e 0).2 : ℝ) * (C (e 1).1 (e 1).2 (e 3).1 (e 3).2 : ℝ)
  else tie p e

/-- Ordered two-arrow statistic with an arbitrary rule for ties. -/
def tourSum (C : Cross (Fin n)) (tie : Tie n) (ω : Perm (Fin n)) : ℝ :=
  ∑ p : Tuple n with Monotone p, score C tie p (edge ω ∘ p)

/-- Terms that touch at most three variable blocks. -/
def remainder (C : Cross (Fin n)) (tie : Tie n) (ω : Perm (Fin n)) : ℝ :=
  ∑ p ∈ univ.filter (fun p : Tuple n => Monotone p) with #(visible p) ≤ 3,
    score C tie p (edge ω ∘ p)

theorem short_remainder (C : Cross (Fin n)) (tie : Tie n) (ω : Perm (Fin n)) :
    ∃ R, Short R ∧ (fun x => remainder C tie (shuffle x ω)) = R ∘ state := by
  let bits (z : Block n → Bool) := univ.filter (fun i => z i = false)
  have inv (x : Finset (Block n)) : bits (state x) = x := by ext; simp [bits,state]
  let F (x) (p : Tuple n) := score C tie p (edge (shuffle x ω) ∘ p)
  let B := (univ.filter (fun p : Tuple n => Monotone p)).filter (fun p => #(visible p) ≤ 3)
  let w (S : Finset (Block n)) (z) := ∑ p ∈ B with visible p = S, F (bits z) p
  refine ⟨_, ⟨w, ?_, rfl⟩, ?_⟩
  · intro S x y h
    apply sum_congr rfl
    intro p hp
    apply congrArg (score C tie p)
    funext a
    refine local_edge ω p a _ _ fun i hi => ?_
    rw [(mem_filter.mp hp).2] at hi
    simp [state, bits, h i hi]
  · funext x
    rw [comp_apply, Finset.sum_apply]
    simp only [w,inv]
    exact (sum_fiberwise_of_maps_to (s := B) (g := visible)
      (t := univ.filter (fun S => #S ≤ 3))
      (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩) (F x)).symm

end
end CassonGauss
