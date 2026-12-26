/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import DyadicBridgeRows
import ShuffleTourOrder

/-! # Dyadic packing of exceptional frequencies for the two-arrow order bound -/

namespace DyadicBridge

open EightTrials (Cross)
open Equiv Finset ExchangeMinor DyadicPack Real
open ShuffleCS (links linksV pairTensor)
open scoped BigOperators
noncomputable section

variable {n : ℕ} (B : Cross (Fin n)) (x : Perm (Fin n)) (M : ℕ) (η δ t : ℝ)

/-- The final-list event in the shuffle bound, compared to a density threshold. -/
def event : Prop :=
  δ ≤ ((ShuffleCS.exceptional η M (pairTensor (links B x) (linksV B x) t)).dens : ℝ)

theorem phase_eq (d : Trigap.Bits (Fin (n/16))) (z : Row (n/16)) :
    Trigap.lin (fun j => t*entries B x z j) d =
      pairTensor (links B x) (linksV B x) t d (z 0) (z 1) (z 2) := by
  simp only [Trigap.lin,entries,pairTensor,links,linksV,Int.cast_mul,Int.cast_sub,
    Int.cast_ofNat,mul_sum,mul_assoc]

private theorem mark_eq (d : Trigap.Bits (Fin (n/16))) (z : Row (n/16)) :
    flag (¬ test (entries B x) M t d z) =
      ShuffleCS.score M (pairTensor (links B x) (linksV B x) t d) z := by
  simp only [flag,test,phase_eq,not_le,ShuffleCS.score]

theorem event_eq (hn : 0 < n/16) :
    exceptional (rows (n/16) hn) (entries B x) M η δ t ↔ event B x M η δ t := by
  have h : good (rows (n/16) hn) (entries B x) M η t =
      ShuffleCS.exceptional η M (pairTensor (links B x) (linksV B x) t) := by
    ext d
    simp only [good,ShuffleCS.exceptional,mem_filter,rows_avg,mark_eq]
  simp only [exceptional,h,event,Finset.dens_eq_card_div_card,NNRat.cast_div,NNRat.cast_natCast]

/-- Apply the packing lemma at height 9r on any permutation having the
specified conditional minor success probability. The constants are
independent of the number of vertices and of all crossing data. -/
theorem packing (r : ℕ) (α : ℝ) (hr : 0 < r) (ha : 0 < α) :
    ∃ η A : ℝ, 0 < η ∧ 0 < A ∧
      ∀ {n : ℕ} (B : Cross (Fin n)) (x : Perm (Fin n)),
        0 < n/16 → α ≤ ExchangeMinor.frequency B r x →
        ∀ (K M : ℕ) (δ : ℝ), 2 ≤ M → 0 < δ → δ ≤ 1 →
        A * √(log (2/δ)/(n/16 : ℕ)) ≤ δ^((1:ℝ)/r) →
        A * (1+(2:ℝ)^K * log (2/δ)/(n/16 : ℕ)) ≤ δ^((2:ℝ)/r)*M →
        (#(grid (event B x M η δ) K) : ℝ) ≤
          A * (δ^(-(1:ℝ)/r) + δ^(-(4:ℝ)/r)*(2^K)^2*log (2/δ)/((n/16 : ℕ)*M^2)) := by
  obtain ⟨η,A,hη,hA,h⟩ := dyadic_packing.{0} r (9*r) α hr ha
  refine ⟨η,A,hη,hA,?_⟩
  intro n B x hn hp K M δ hm hd hd' hu hv
  rw [← frequency_eq B x r hn] at hp
  have he := h (rows _ hn) (entries B x) hn hp K M δ hm hd hd' hu hv
  have heq : exceptional (rows _ hn) (entries B x) M η δ = event B x M η δ :=
    funext fun t => propext (event_eq B x M η δ t hn)
  rw [heq] at he
  exact he

end
end DyadicBridge
