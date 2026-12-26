/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import DyadicPackBands

/-! # Dyadic packing conditional on simultaneous witness extraction

The only combinatorial input is a common minor and its two witness sets
for each pair of exceptional numerators at a given reduced denominator.
The parameters and numerical constants are independent of matrix entries.
-/

namespace DyadicPack

open Finset

/-- Packing at all dyadic scales. With D proportional to δ^(1/r) and X
proportional to sqrt(log(2/δ)/N), this has the two powers in the lemma. -/
theorem total_bound {bad : ℝ → Prop} {r h M K : ℕ} {D X : ℝ}
    (hr : 0 < r) (hm : 0 < M) (hd : 0 < D) (hd' : D ≤ 1)
    (hx : 4 * (2 * 2^h + 1) * X ≤ D)
    (hs : 2*(1+64*2^K*X^2)*(20*2^h) ≤ D^2 * M)
    (hc : ∀ k, 0 < k → k ≤ K → ∃ T W : ℕ,
      (D*M)^r ≤ W ∧ (T:ℝ) ≤ 2^k * X ∧ Common (layer bad k) r h M T W) :
    (#(grid bad K) : ℝ) ≤ 2*(2*(2*2^h+1)/D) +
      2*(3 * (160*2^h*X/(D^2*M))^2) * ((2:ℝ)^K)^2 := by
  refine sum_layers bad (by positivity) (by positivity) ?_
  intro k hk
  by_cases hz : k = 0
  · left
    rw [hz,pow_zero,le_div_iff₀ hd]
    linarith [pow_pos (by norm_num : (0:ℝ) < 2) h]
  obtain ⟨T,W,hw,ht,he⟩ := hc k (Nat.pos_of_ne_zero hz) hk
  have hu : ∀ p ∈ layer bad k, IsUnit p := fun _ hp => (mem_layer.mp hp).1
  by_cases em : (layer bad k).Nonempty
  · rcases le_or_gt (2^k) M with hq | hq
    · exact Or.inl (small_denominator hr hd hq hw ht hx hu he em)
    have hk' : (2:ℝ)^k ≤ 2^K := pow_le_pow_right₀ (by norm_num) hk
    have hs' : 2*(1+64*2^k*X^2)*(20*2^h) ≤ D^2 * M := by
      refine le_trans ?_ hs
      gcongr
    exact Or.inr (large_denominator hr hd hm hq hw ht hs' hu he)
  right
  rw [not_nonempty_iff_eq_empty.mp em,card_empty,Nat.cast_zero]
  positivity

end DyadicPack
