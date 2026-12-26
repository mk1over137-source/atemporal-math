/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import RunCountCenters

/-! # Uniform quartic bound on nonisolated occurrence vectors -/

namespace StraightTour
open Finset CassonGauss Function
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- One of the three local choices: stay put, advance or go back. -/
def shift (x : Fin n) (u : Fin 3) : Fin n :=
  if u = 0 then x else if u = 1 then successor x
  else ⟨if x.val = 0 then n-1 else x.val-1,by split <;> omega⟩

theorem Near.shift_exists {x y : Fin n} (h : Near x y) : ∃ u, shift x u = y := by
  rcases h with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · refine ⟨2,Fin.ext ?_⟩
    simp only [shift,show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,
      ↓reduceIte,successor]
    split <;> dsimp only <;> split <;> omega

/-- For each marked visit give the chosen center and two local moves. -/
abbrev Route := Visits → Fin 4 × Fin 3 × Fin 3

/-- Read a possibly repeated list of occurrences from four positions
and one fixed-size routing table. -/
def decode (z : (Fin 4 → Fin n) × Route) (i : Visits) : Fin n :=
  let r := z.2 i
  shift (shift (z.1 r.1) r.2.1) r.2.2

theorem code_exists (hn : 0 < n) {p : Visits → Fin n} (hp : ¬∃ i, Isolated p i) :
    ∃ z, decode z = p := by
  obtain ⟨s,hs,hh⟩ := centers hp
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card s ≤ Fintype.card (Fin 4) by simpa using hs)
  let f : Fin 4 → Fin n := extend e (fun j => p j.1) (fun _ => ⟨0,hn⟩)
  have hr (i : Visits) : ∃ r : Fin 4 × Fin 3 × Fin 3,
      shift (shift (f r.1) r.2.1) r.2.2 = p i := by
    obtain ⟨j,hj,k,hjk,hki⟩ := hh i
    obtain ⟨a,ha⟩ := hjk.shift_exists
    obtain ⟨b,hb⟩ := hki.shift_exists
    refine ⟨(e ⟨j,hj⟩,a,b),?_⟩
    have hf : f (e ⟨j,hj⟩) = p j := e.injective.extend_apply _ _ _
    dsimp only
    rw [hf,ha,hb]
  choose r hr using hr
  exact ⟨(f,r),funext hr⟩

/-- Cyclic adjacency at either boundary and repeated positions are
included. The bound holds even for tours of length at most eight. -/
theorem count :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 0 < n →
      (#{p : Bool × Fin 4 → Fin n | ¬∃ i, Isolated p i} : ℝ) ≤ C * (n:ℝ)^4 := by
  refine ⟨Fintype.card Route,by positivity,?_⟩
  intro n hn
  have hsub : univ.filter (fun p : Visits → Fin n => ¬∃ i, Isolated p i) ⊆
      univ.image (decode (n := n)) := by
    intro p hp
    obtain ⟨z,hz⟩ := code_exists hn (mem_filter.mp hp).2
    exact mem_image.mpr ⟨z,mem_univ _,hz⟩
  have hcard := (card_le_card hsub).trans card_image_le
  rw [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    mul_comm] at hcard
  exact_mod_cast hcard

end
end StraightTour
