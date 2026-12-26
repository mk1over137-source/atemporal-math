/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import TrigapFactor
import Mathlib.Analysis.Fourier.ZMod

/-! # Finite character inversion for the uniform law on a sample space -/

namespace SharpTour

open Finset Trigap
open scoped BigOperators
noncomputable section

variable {Q : ℕ} {Ω : Type*} [Fintype Ω]

private theorem residue_sum (hQ : 0 < Q) (z u : ℤ) :
    (∑ a ∈ range Q, phase ((a:ℝ)/Q * (-u)) * phase ((a:ℝ)/Q * z)) =
      (Q:ℂ) * (if z ≡ u [ZMOD (Q : ℤ)] then (1:ℝ) else 0) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have h := AddChar.sum_mulShift ((z : ZMod Q) - (u : ZMod Q))
    (ZMod.isPrimitive_stdAddChar Q)
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_bij' (fun a _ => (a : ZMod Q)) (fun j _ => j.val) (fun _ _ => mem_univ _)
      (fun j _ => mem_range.mpr (ZMod.val_lt j))
      (fun _ ha => ZMod.val_natCast_of_lt (mem_range.mp ha))
      (fun j _ => ZMod.natCast_zmod_val j) ?_
    intro a _
    rw [phase,phase,← Complex.exp_add,
      show (a : ZMod Q) * ((z : ZMod Q) - u) = ↑((a : ℤ) * (z-u)) by push_cast; rfl,
      ZMod.stdAddChar_coe]
    push_cast
    congr 1
    ring
  simp only [ZMod.card,sub_eq_zero,ZMod.intCast_eq_intCast_iff]
  split <;> simp

/-- An exact finite inversion formula at an arbitrary integer residue. -/
theorem residue_identity (f : Ω → ℤ) (u : ℤ) (hQ : 0 < Q) :
    (∑ a ∈ range Q, phase ((a:ℝ)/Q * (-u)) * (𝔼 x, phase ((a:ℝ)/Q * f x))) =
      (Q:ℂ) * (𝔼 x, if f x ≡ u [ZMOD (Q:ℤ)] then (1:ℝ) else 0) := by
  simp only [Complex.ofReal_expect,mul_expect]
  rw [← expect_sum_comm]
  exact expect_congr rfl (fun x _ => residue_sum hQ (f x) u)

/-- A congruence class is controlled by the mean modulus on the grid. -/
theorem residue_grid (f : Ω → ℤ) (u : ℤ) (hQ : 0 < Q) :
    (𝔼 x, if f x ≡ u [ZMOD (Q:ℤ)] then (1:ℝ) else 0) ≤
      (∑ a ∈ range Q, ‖𝔼 x, phase ((a:ℝ)/Q * f x)‖) / Q := by
  have hh := norm_sum_le (range Q) (fun a => phase ((a:ℝ)/Q * (-u)) *
    (𝔼 x, phase ((a:ℝ)/Q * f x)))
  rw [residue_identity f u hQ] at hh
  have hz : 0 ≤ 𝔼 x, if f x ≡ u [ZMOD (Q:ℤ)] then (1:ℝ) else 0 :=
    expect_nonneg fun _ _ => by split <;> simp
  have hn (s : ℝ) : ‖phase s‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [le_div_iff₀ (Nat.cast_pos.mpr hQ),mul_comm]
  simpa only [norm_mul,hn,one_mul,Complex.norm_natCast,Complex.norm_real,
    Real.norm_of_nonneg hz] using hh

/-- The same estimate controls a single atom, including targets outside
the integer image. No bound on the support diameter is needed. -/
theorem atom_grid [Nonempty Ω] (f : Ω → ℝ) (hf : ∀ x, ∃ z : ℤ, f x = z) (u : ℝ)
    {Q : ℕ} (hQ : 0 < Q) :
    (𝔼 x, if f x = u then (1:ℝ) else 0) ≤
      (∑ a ∈ range Q, ‖𝔼 x, phase (a/(Q:ℝ)*f x)‖) / Q := by
  choose g hg using hf
  by_cases h : ∃ v, f v = u
  · obtain ⟨v,rfl⟩ := h
    simp only [hg]
    apply le_trans _ (residue_grid g (g v) hQ)
    apply expect_le_expect
    intro x _
    split
    · next hx =>
      have : g x = g v := by exact_mod_cast hx
      simp [this]
    split <;> simp
  push Not at h
  simp only [h,↓reduceIte,Fintype.expect_const]
  exact div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)

end
end SharpTour
