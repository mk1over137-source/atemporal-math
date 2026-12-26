/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import DyadicPackPair
import DyadicPackShort

/-! # Deterministic packing at one dyadic denominator

The common integer minor and the two pools of simultaneous Fourier
witnesses may vary with the pair of frequencies.
-/

namespace DyadicPack

open Finset

variable {r h k M T W L : ℕ} {P : Finset (ZMod (2^k))}

/-- An eligible minor for each pair, with at least W witnesses on each side. -/
def Common (P : Finset (ZMod (2^k))) (r h M T W : ℕ) : Prop :=
  ∀ p ∈ P, ∀ p' ∈ P, ∃ (A : Matrix (Fin r) (Fin r) ℤ) (U V : Finset (Fin r → ℤ)),
    (¬ (2:ℤ)^(h+1) ∣ A.det) ∧ W ≤ #U ∧ W ≤ #V ∧ Pool p A M T U ∧ Pool p' A M T V

theorem denominator_bound (hu : ∀ p ∈ P, IsUnit p) (hc : Common P r h M T W)
    (hp : P.Nonempty) : W ≤ ((2*T+1) * (2^h * (2*M) / 2^k + 1)) ^ r := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨_,_,_,hd,h,_,hb,_⟩ := hc p hp p hp
  exact h.trans (single_bound (hu p hp) hd hb)

theorem common_size (hr : 0 < r) (hm : M < 2^k) (hc : Common P r h M T W)
    (hl : ((4*M+1)*L*(4*2^h))^r ≤ W^2) {p p' : ZMod (2^k)}
    (hp : p ∈ P) (hp' : p' ∈ P) : L ≤ #(joint p p' (2*T)) := by
  obtain ⟨_,_,_,hd,h₁,h₂,hu,hv⟩ := hc p hp p' hp'
  rw [sq] at hl
  have he := hl.trans ((Nat.mul_le_mul h₁ h₂).trans (large_bound hd hu hv hm))
  have hg := (Nat.pow_le_pow_iff_left hr.ne').mp he
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4*M+1)
  exact Nat.le_of_mul_le_mul_right hg (by positivity)

/-- Large-denominator cardinality bound with an explicit threshold L on the
number of common small residues. The case of equal numerators is included. -/
theorem packing_bound (hr : 0 < r) (hm : M < 2^k) (hu : ∀ p ∈ P, IsUnit p)
    (hc : Common P r h M T W) (hl : ((4*M+1)*L*(4*2^h))^r ≤ W^2)
    (ha : 2 * (2^k + 16*(2*T)^2) ≤ L*2^k) :
    #P ≤ 3 * (4*(2*T)/L)^2 := by
  by_cases he : P.Nonempty
  · obtain ⟨p,hp⟩ := he
    exact numerator_count (hu p hp) P (fun _ hp' =>
      short_pair (hu p hp) ha (common_size hr hm hc hl hp hp'))
  rw [not_nonempty_iff_eq_empty.mp he,card_empty]
  exact Nat.zero_le _

end DyadicPack
