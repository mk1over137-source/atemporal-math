/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import DyadicPackBound
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-! # Real parameters in the denominator count

D is the available lower bound on the r-th root of the normalized
witness count. X controls the relative short-residue radius T/q.
-/

namespace DyadicPack

open Finset

variable {r h k M T W : ℕ} {P : Finset (ZMod (2^k))} {D X : ℝ}

private theorem cast_div (a b : ℕ) : ((a/b : ℕ) : ℝ) * b ≤ a := by
  exact_mod_cast Nat.div_mul_le_self a b

private theorem small_root (hr : 0 < r) (hm : 0 < M)
    (hq : 2^k ≤ M) (hw : (D*M)^r ≤ W)
    (hc : W ≤ ((2*T+1)*(2^h * (2*M) / 2^k + 1))^r) :
    D * 2^k ≤ (2*T+1) * ((2:ℝ)*2^h+1) := by
  have he : (D*M)^r ≤ (((2*T+1 : ℕ) : ℝ) * ((2^h * (2*M) / 2^k + 1 : ℕ) : ℝ))^r :=
    hw.trans (by exact_mod_cast hc)
  have hg := le_of_pow_le_pow_left₀ hr.ne' (by positivity) he
  have hl := cast_div (2^h * (2*M)) (2^k)
  have ht : (2:ℝ)^k ≤ M := by exact_mod_cast hq
  push_cast at hl hg
  have hp := mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ (2:ℝ)^k)
  have hu := mul_le_mul_of_nonneg_left (add_le_add hl ht)
    (by positivity : 0 ≤ 2*(T:ℝ)+1)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < M)
  linarith

theorem small_denominator (hr : 0 < r) (hd : 0 < D)
    (hq : 2^k ≤ M) (hw : (D*M)^r ≤ W)
    (ht : (T:ℝ) ≤ 2^k * X) (hx : 4 * (2 * 2^h + 1) * X ≤ D)
    (hu : ∀ p ∈ P, IsUnit p) (hc : Common P r h M T W) (hp : P.Nonempty) :
    (2:ℝ)^k ≤ 2*(2*2^h+1)/D := by
  have hm : 0 < M := (by positivity : 0 < 2^k).trans_le hq
  have hg := small_root hr hm hq hw (denominator_bound hu hc hp)
  have hs := mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ 2*2^h+1)
  rw [le_div_iff₀ hd]
  linarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (2:ℝ)^k)]

private theorem large_root (hr : 0 < r) (hd : 0 < D) (hm : 0 < M)
    (hw : (D*M)^r ≤ W) {L : ℕ} (hc : W^2 ≤ ((4*M+1)*L*(4*2^h))^r) :
    D^2 * M ≤ 20 * 2^h * L := by
  have hh : ((D*M)^2)^r ≤ (((4*M+1)*L*(4*2^h) : ℕ) : ℝ)^r := by
    rw [← pow_mul,mul_comm 2 r,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hw _).trans (by exact_mod_cast hc)
  have hg := le_of_pow_le_pow_left₀ hr.ne' (by positivity) hh
  have ht : (1:ℝ) ≤ M := by exact_mod_cast hm
  push_cast at hg
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < M)
  linarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (L:ℝ)*2^h)]

private theorem absorb_area {L : ℕ}
    (ht : (T:ℝ) ≤ 2^k * X)
    (hs : 2*(1+64*2^k*X^2)*(20*2^h) ≤ D^2 * M)
    (hl : D^2 * M ≤ 20 * 2^h * L) :
    2*(2^k+16*(2*T)^2) ≤ L*2^k := by
  have he : 2*(1+64*2^k*X^2) ≤ L :=
    le_of_mul_le_mul_right (by linarith) (by positivity : (0:ℝ) < 20*2^h)
  have hh := mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ 2^k)
  have hh' : 2*((2:ℝ)^k+16*(2*T)^2) ≤ L*2^k := by
    linarith [pow_le_pow_left₀ (by positivity) ht 2]
  exact_mod_cast hh'

private theorem short_radius {L : ℕ} (hd : 0 < D) (hm : 0 < M)
    (ht : (T:ℝ) ≤ 2^k * X) (hl : D^2 * M ≤ 20 * 2^h * L) :
    ((4*(2*T)/L : ℕ) : ℝ) ≤ (160*2^h*X/(D^2*M)) * 2^k := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < D^2*M)]
  refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
  have hf := cast_div (4*(2*T)) L
  push_cast at hf
  exact (by linarith [mul_le_mul_of_nonneg_left (hf.trans
    (by linarith : 4*(2*(T:ℝ)) ≤ 8*(2^k*X))) (by positivity : 0 ≤ (2:ℝ)^h)])

theorem large_denominator (hr : 0 < r) (hd : 0 < D)
    (hm : 0 < M) (hq : M < 2^k) (hw : (D*M)^r ≤ W)
    (ht : (T:ℝ) ≤ 2^k * X)
    (hs : 2*(1+64*2^k*X^2)*(20*2^h) ≤ D^2 * M)
    (hu : ∀ p ∈ P, IsUnit p) (hc : Common P r h M T W) :
    (#P : ℝ) ≤ 3 * (160*2^h*X/(D^2*M))^2 * (2^k)^2 := by
  let R := (160*2^h*X/(D^2*M))
  by_cases hem : P.Nonempty
  · obtain ⟨p,hp⟩ := hem
    have he (q : ZMod (2^k)) (hqp : q ∈ P) : Short p q ⌊R*2^k⌋₊ := by
      obtain ⟨_,_,_,ha,hb,hd',he,hf⟩ := hc p hp q hqp
      have hl := large_root hr hd hm hw ((sq W).le.trans ((Nat.mul_le_mul hb hd').trans
        (large_bound ha he hf hq)))
      obtain ⟨z,hz,⟨a,h₁,h₂⟩,b,h₃,h₄⟩ :=
        short_pair (hu p hp) (absorb_area ht hs hl) (le_rfl : #(joint p q (2*T)) ≤ _)
      have hb' := Nat.le_floor (short_radius hd hm ht hl)
      exact ⟨z,hz,⟨a,h₁.trans (Int.ofNat_le.mpr hb'),h₂⟩,
        b,h₃.trans (Int.ofNat_le.mpr hb'),h₄⟩
    have ht' : (0:ℝ) ≤ X := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans ht)
      (by positivity)
    have hh : (#P : ℝ) ≤ 3 * (⌊R*2^k⌋₊:ℝ)^2 := by exact_mod_cast numerator_count (hu p hp) P he
    refine hh.trans ?_
    rw [mul_assoc,← mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le
      (by unfold R; positivity : 0 ≤ R*2^k)) 2
  rw [not_nonempty_iff_eq_empty.mp hem,card_empty,Nat.cast_zero]
  positivity

end DyadicPack
