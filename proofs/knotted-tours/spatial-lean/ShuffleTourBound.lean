/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleTourOrder

/-! # Order bound for the two-arrow tour with an arbitrary local tie rule -/

open Equiv EightTrials CassonGauss Finset Trigap
open scoped BigOperators
namespace ShuffleCS
noncomputable section

variable {n : ℕ} {C : Cross (Fin n)} (hr : Reciprocal C) (ω : Perm (Fin n))
include hr

theorem links_comm (i j : Fin (3*(n/16))) :
    links C ω i j = links C ω j i := by
  rw [← active_links C ω hr]
  exact arrows_symm rfl ω (C := transpose C) (fun e => (hr e).symm) _ _

theorem tour_opposites (tie : Tie n) (L : ℕ)
    (z : Perm (Fin (3*(n/16))) × Unused (orderSlots (n/16) L)) :
    Opposites (orderSlots (n/16) L) z.1 (links C ω) (linksV C ω)
      (fun x => scoreTour le_rfl ω C tie (experiment (orderSlots (n/16) L) z x)) := by
  rw [← active_links C ω hr, ← active_final C ω]
  exact (arrow_tour le_rfl ω C tie).opposites (slots_fit _ L) z

theorem two_arrow_order {L : ℕ} (hL : 0 < L) (hN : L ≤ n/16) (tie : Tie n)
    (r : ℝ) {η : ℝ} (hη : 0 < η) :
    ‖𝔼 y, phase (r * scoreTour le_rfl ω C tie y)‖ ^ 64 ≤
      (exceptional η (cutoff (n/16/L)) (pairTensor (links C ω) (linksV C ω) r)).dens +
      2 * Real.exp (-rate η (η^2/(8*36^2)) * L) :=
  order_entries hL hN _ r _ _ (links_comm hr ω) hη (tour_opposites hr ω tie L)

omit hr in
theorem tour_rows {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ {m L : ℕ}, 0 < L → L ≤ m/16 →
      ∀ {A : Cross (Fin m)}, Reciprocal A → ∀ (tie : Tie m) (v : Perm (Fin m)) (r : ℝ),
      ‖𝔼 y, phase (r * scoreTour le_rfl v A tie y)‖ ^ 64 ≤
        (univ.filter (fun d => 1 - η ≤
          ((smallRows (cutoff (m/16/L)) (pairTensor (links A v) (linksV A v) r d)).dens : ℝ))).dens +
        2 * Real.exp (-c * L) := by
  obtain ⟨c,hc,h⟩ := order_rows hη
  refine ⟨c,hc,?_⟩
  intro m L hL hN A hA tie v r
  exact h hL hN _ r _ _ (links_comm hA v) (tour_opposites hA v tie L)

end
end ShuffleCS
