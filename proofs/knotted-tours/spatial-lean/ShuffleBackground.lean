/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import CassonGaussBound

/-! # Fourth differences away from the all-positive corner -/
open Finset Function PassageAtoms Exchange
namespace CassonGauss
noncomputable section
variable {ι : Type*} [LinearOrder ι]

private theorem independent (l : List ι) (f : Cube ι) (i : ι) (hi : i ∈ l) (x : ι → Bool)
    (b : Bool) : diff l f (update x i b) = diff l f x := by
  induction l generalizing f with
  | nil => simp at hi
  | cons j l ih =>
    by_cases hj : i ∈ l
    · exact ih _ hj
    have h : i = j := (List.mem_cons.mp hi).resolve_right hj
    subst j
    have aux (u : List ι) (g : Cube ι) (hg : ∀ y c, g (update y i c) = g y)
        (hu : i ∉ u) (y : ι → Bool) : diff u g (update y i b) = diff u g y := by
      induction u generalizing g with
      | nil => exact hg _ _
      | cons k u ihu =>
        simp only [List.mem_cons,not_or] at hu
        refine ihu (delta k g) ?_ hu.2
        intro z c
        change g _ - g _ = g _ - g _
        rw [update_comm hu.1,update_comm hu.1,hg,hg]
    refine aux l (delta i f) ?_ hj x
    intro z c
    simp [delta]

theorem erase_choices (l : List ι) (f : Cube ι) (x : ι → Bool) :
    diff l f (fun i => if i ∈ l.toFinset then true else x i) = diff l f x := by
  suffices ∀ s : Finset ι, s ⊆ l.toFinset →
      diff l f (fun i => if i ∈ s then true else x i) = diff l f x from this _ le_rfl
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro hs
    rw [insert_subset_iff] at hs
    refine Eq.trans ?_ (ih hs.2)
    refine Eq.trans ?_ (independent l f i (List.mem_toFinset.mp hs.1) _ true)
    apply congrArg (diff l f)
    funext j
    by_cases hj : j = i <;> simp [hj]

variable [Fintype ι]

theorem fourth_any {R : Cube ι} {X Y : ι → ι → Bool → Bool → ℝ} (hR : Short R)
    (q : Quad ι) (l : List ι) (hn : l.Nodup) (he : l.toFinset = slots q)
    (x : ι → Bool) :
    diff l (R + ordered X Y) x =
      mixed (X (q 0) (q 2)) * mixed (Y (q 1) (q 3)) := by
  let y := univ.filter fun i => i ∉ l.toFinset ∧ x i = false
  have hd : Disjoint y l.toFinset :=
    disjoint_left.mpr fun _ h => (mem_filter.mp h).2.1
  have hy : state y = (fun i => if i ∈ l.toFinset then true else x i) := by
    ext i
    cases h : x i <;> by_cases hi : i ∈ l <;> simp [state,y,hi,h]
  let F := (R + ordered X Y) ∘ state
  have hdg : SignWalsh.Degree F 4 :=
    MixedWalsh.degree_test (fifth hR rfl)
  rw [← erase_choices l, ← hy,convert_diff _ _ hn _ hd,
    ← alternating (X := X) (Y := Y) hR (A := F) rfl q]
  rw [he] at hd ⊢
  rw [MixedWalsh.top_diff hdg (card_slots q),MixedWalsh.top_diff hdg (card_slots q)]
  simp [SignWalsh.chi,disjoint_iff_inter_eq_empty.mp hd.symm]

end
end CassonGauss
