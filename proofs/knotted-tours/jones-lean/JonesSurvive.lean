/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this formalization for the Hamiltonian knots manuscript.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# The integral survival lemma

On an odd-determinant linking minor, a singular integral error cannot hide
the scalar coefficient of the leading term modulo a power of two. Clearing
the old determinant in the Schur complement is done in the paper.
-/

open Matrix Finset

namespace JonesBounds

/-- A matrix with even determinant cannot agree with an odd multiple of an invertible
binary matrix modulo two. -/
theorem even_coefficient {I : Type*} [Fintype I] [DecidableEq I]
    {L E : Matrix I I ℤ} {c : ℤ} (hL : ¬ (2 : ℤ) ∣ L.det) (hE : (2 : ℤ) ∣ E.det)
    (h : ∀ i j, (2 : ℤ) ∣ c * L i j + E i j) : (2 : ℤ) ∣ c := by
  let f := Int.castRingHom (ZMod 2)
  have hmod (z : ℤ) : f z = 0 ↔ (2 : ℤ) ∣ z := by
    simpa using ZMod.intCast_zmod_eq_zero_iff_dvd z 2
  have he : f.mapMatrix (c • L) = f.mapMatrix (-E) := by
    ext i j
    change f (c * L i j) = f (-E i j)
    rw [map_neg, eq_neg_iff_add_eq_zero, ← map_add]
    exact (hmod _).mpr (h i j)
  have hd := congrArg Matrix.det he
  rw [← RingHom.map_det, ← RingHom.map_det, det_smul, det_neg, map_mul, map_pow,
    map_mul, (hmod _).mpr hE, mul_zero] at hd
  by_contra hc
  exact mul_ne_zero (pow_ne_zero _ (mt (hmod _).mp hc)) (mt (hmod _).mp hL) hd

/-- Divisibility by a power of two descends from all entries to the scalar.
At a successor step both the scalar and the singular term can be halved. -/
theorem dyadic_coefficient {I : Type*} [Fintype I] [DecidableEq I]
    {L E : Matrix I I ℤ} {c : ℤ} {k : ℕ} (hL : ¬ (2 : ℤ) ∣ L.det) (hE : E.det = 0)
    (h : ∀ i j, (2 : ℤ) ^ k ∣ c * L i j + E i j) : (2 : ℤ) ^ k ∣ c := by
  induction k generalizing c E with
  | zero => simp
  | succ k ih =>
    have hh (i j : I) : (2 : ℤ) ∣ c * L i j + E i j :=
      (dvd_pow_self _ (Nat.succ_ne_zero k)).trans (h i j)
    obtain ⟨d, rfl⟩ := even_coefficient hL (by rw [hE]; exact dvd_zero _) hh
    have he (i j : I) : (2 : ℤ) ∣ E i j := by
      simpa using dvd_sub (hh i j) (dvd_mul_of_dvd_left (dvd_mul_right 2 d) (L i j))
    choose A hA using he
    have hfac : E = (2 : ℤ) • Matrix.of A := by
      ext i j
      exact hA i j
    rw [hfac, det_smul] at hE
    have hdet := (mul_eq_zero.mp hE).resolve_left (pow_ne_zero _ (by decide))
    rw [pow_succ', mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)]
    apply ih hdet
    intro i j
    have hd := h i j
    rw [pow_succ', hA i j, mul_assoc, ← mul_add,
      mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)] at hd
    exact hd

/-- Integral survival under the two triangle expansions. The factor sixteen
costs four powers of two. All three choices on each side may carry signs. -/
theorem survive {I : Type*} [Fintype I] [DecidableEq I] {L E : Matrix I I ℤ}
    {c : ℤ} {t : ℕ} {Q : I → I → Fin 3 → Fin 3 → ℤ}
    (hL : ¬ (2 : ℤ) ∣ L.det) (hE : E.det = 0) (hc : ¬ (2 : ℤ) ^ (t + 1) ∣ c)
    (hQ : ∀ i j, (∑ a, ∑ b, Q i j a b) = 16 * (c * L i j + E i j)) :
    ∃ i j a b, ¬ (2 : ℤ) ^ (t + 4 + 1) ∣ Q i j a b := by
  by_contra! hall
  apply hc
  apply dyadic_coefficient hL hE
  intro i j
  have hd : (2 : ℤ) ^ (t + 4 + 1) ∣ ∑ a, ∑ b, Q i j a b :=
    dvd_sum (fun a _ => dvd_sum (fun b _ => hall i j a b))
  rw [hQ i j, show t + 4 + 1 = 4 + (t + 1) by omega, pow_add,
    show (2 : ℤ) ^ 4 = 16 by decide, mul_dvd_mul_iff_left (by decide : (16 : ℤ) ≠ 0)] at hd
  exact hd
end JonesBounds
