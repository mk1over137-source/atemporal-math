/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import DyadicPackScale

/-! # Decomposing a dyadic grid into reduced denominators -/

namespace DyadicPack

open Finset

noncomputable section

/-- Representatives of dyadic frequencies on the indicated grid. -/
def frequency {k : ℕ} (p : ZMod (2^k)) : ℝ := p.val / (2:ℝ)^k

open scoped Classical in
/-- The exceptional numerators at one reduced denominator. Denominator one
accounts for the frequency zero. -/
def layer (bad : ℝ → Prop) (k : ℕ) : Finset (ZMod (2^k)) :=
  univ.filter fun p => IsUnit p ∧ bad (frequency p)

open scoped Classical in
/-- The exceptional numerators on the full grid, including unreduced ones. -/
def grid (bad : ℝ → Prop) (K : ℕ) : Finset ℕ :=
  (range (2^K)).filter fun a => bad ((a:ℝ)/2^K)

theorem mem_layer {bad : ℝ → Prop} {k : ℕ} {p : ZMod (2^k)} :
    p ∈ layer bad k ↔ IsUnit p ∧ bad (frequency p) := by simp [layer]

private theorem reduced {K a : ℕ} (ha : a < 2^K) :
    ∃ k ≤ K, ∃ p : ZMod (2^k), IsUnit p ∧ frequency p = (a:ℝ) / 2^K := by
  induction K generalizing a with
  | zero =>
    refine ⟨0, le_rfl,(a : ZMod (2^0)),?_,by rw [frequency,ZMod.val_natCast_of_lt ha]⟩
    rw [ZMod.isUnit_iff_coprime]
    simp
  | succ K ih =>
    by_cases h : 2 ∣ a
    · obtain ⟨b,rfl⟩ := h
      rw [pow_succ'] at ha
      obtain ⟨k,hk,p,hp,he⟩ := ih (Nat.lt_of_mul_lt_mul_left ha)
      refine ⟨k,hk.trans (Nat.le_succ _),p,hp,?_⟩
      rw [he,Nat.cast_mul,Nat.cast_ofNat,pow_succ']
      field_simp
    refine ⟨K+1,le_rfl,(a : ZMod (2^(K+1))),?_,by rw [frequency,ZMod.val_natCast_of_lt ha]⟩
    rw [ZMod.isUnit_iff_coprime]
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr h).symm).pow_right _

theorem grid_card (bad : ℝ → Prop) (K : ℕ) :
    #(grid bad K) ≤ ∑ k ∈ range (K+1), #(layer bad k) := by
  classical
  let U (k : ℕ) := (layer bad k).image frequency
  have h : Set.MapsTo (fun a : ℕ => (a:ℝ)/2^K) (grid bad K)
      ↑((range (K+1)).biUnion U) := by
    intro a ha
    rw [coe_biUnion]
    obtain ⟨hn,hb⟩ := mem_filter.mp ha
    obtain ⟨k,hk,p,hp,he⟩ := reduced (mem_range.mp hn)
    apply Set.mem_iUnion₂.mpr
    refine ⟨k,mem_range.mpr (Nat.lt_succ_of_le hk),mem_image.mpr ⟨p,?_,he⟩⟩
    exact mem_layer.mpr ⟨hp,by rwa [he]⟩
  have hi : Set.InjOn (fun a : ℕ => (a:ℝ)/2^K) (grid bad K) := by
    intro a _ b _ he
    exact Nat.cast_injective ((div_left_inj₀ (by positivity : (2:ℝ)^K ≠ 0)).mp he)
  refine (card_le_card_of_injOn _ h hi).trans (card_biUnion_le.trans ?_)
  exact sum_le_sum fun _ _ => card_image_le

private theorem geom_aux (bad : ℝ → Prop) {K : ℕ} {A B : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ k ≤ K, (2:ℝ)^k ≤ A ∨ (#(layer bad k) : ℝ) ≤ B * ((2:ℝ)^k)^2) :
    (∑ k ∈ range (K+1), (#(layer bad k) : ℝ)) ≤
      2 * min ((2:ℝ)^K) A + 2*B*((2:ℝ)^K)^2 := by
  have hl (k : ℕ) : (#(layer bad k) : ℝ) ≤ (2:ℝ)^k := by
    have hh := card_le_univ (layer bad k)
    rw [ZMod.card] at hh
    exact_mod_cast hh
  induction K with
  | zero =>
    rw [sum_range_one]
    rcases h 0 le_rfl with hu | hu
    · rw [min_eq_left hu]
      linarith [hl 0]
    · have := le_min (by norm_num : (0:ℝ) ≤ 2^0) ha
      linarith
  | succ K ih =>
    specialize ih (fun k hk => h k (Nat.le_succ_of_le hk))
    rw [sum_range_succ]
    have hc : 0 ≤ B*((2:ℝ)^K)^2 := by positivity
    have h2 : (2:ℝ)^K ≤ 2^(K+1) := by rw [pow_succ]; linarith [pow_pos (by norm_num : (0:ℝ)<2) K]
    rcases h (K+1) le_rfl with hu | hu
    · rw [min_eq_left hu]
      rw [min_eq_left (h2.trans hu)] at ih
      linarith [hl (K+1),pow_succ (2:ℝ) K,
        show B*((2:ℝ)^(K+1))^2 = 4*(B*(2^K)^2) by rw [pow_succ]; ring]
    have hm := min_le_min h2 (le_rfl : A ≤ A)
    linarith [show B*((2:ℝ)^(K+1))^2 = 4*(B*(2^K)^2) by rw [pow_succ]; ring]

theorem sum_layers (bad : ℝ → Prop) {K : ℕ} {A B : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ k ≤ K, (2:ℝ)^k ≤ A ∨ (#(layer bad k) : ℝ) ≤ B * ((2:ℝ)^k)^2) :
    (#(grid bad K) : ℝ) ≤ 2*A + 2*B*((2:ℝ)^K)^2 := by
  have he := Nat.cast_le (α := ℝ) |>.mpr (grid_card bad K)
  rw [Nat.cast_sum] at he
  exact (he.trans (geom_aux bad ha hb h)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) _)

end
end DyadicPack
