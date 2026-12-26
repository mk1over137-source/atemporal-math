/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this proof for the Hamiltonian knots manuscript.
-/
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Tactic.Positivity

/-!
# Determinant growth along successful choices of pairs

Each score is integral. Within row `r` the partial responses include the
factor `P r`, so the last score is the next determinant.
-/

namespace JonesBounds

/-- A successful path of role choices. Each step raises the allowed
two-adic valuation by at most four. The signed star coefficient initializes
each row, and the final score closes it. -/
def PathCertificate (m R : ℕ) (det : ℤ) : Prop :=
  ∃ (P : ℕ → ℤ) (A : ℕ → ℕ → ℤ), P 0 = 1 ∧ P R = det ∧
    (∀ r, r < R → A r 0 = P r * ((-1) ^ m * 3 * 2 ^ (2 * m - 3))) ∧
    (∀ r, r < R → A r m = P (r + 1)) ∧
    ∀ r, r < R → ∀ j, j < m → ∀ t : ℕ, ¬ (2 : ℤ) ^ (t + 1) ∣ A r j →
      ¬ (2 : ℤ) ^ (t + 4 + 1) ∣ A r (j + 1)

private lemma star_bound {x : ℤ} {t : ℕ} (hx : ¬ (2 : ℤ) ^ (t + 1) ∣ x) (m : ℕ) :
    ¬ (2 : ℤ) ^ (t + (2 * m - 3) + 1) ∣ x * ((-1) ^ m * 3 * 2 ^ (2 * m - 3)) := by
  have hodd : ¬ (2 : ℤ) ∣ (-1) ^ m * 3 := by
    intro h
    rcases Int.prime_two.dvd_or_dvd h with h | h
    · exact (by decide : ¬ (2 : ℤ) ∣ -1) (Int.prime_two.dvd_of_dvd_pow h)
    · exact (by decide : ¬ (2 : ℤ) ∣ 3) h
  intro h
  rw [Nat.add_right_comm, pow_add, ← mul_assoc, mul_dvd_mul_iff_right (by positivity)] at h
  exact hx (Int.prime_two.pow_dvd_of_dvd_mul_right _ hodd h)

/-- Each row costs the exact star exponent plus at most four per step. -/
theorem path_det_sharp {m R : ℕ} {det : ℤ} (hp : PathCertificate m R det) :
    ¬ (2 : ℤ) ^ (((2 * m - 3) + 4 * m) * R + 1) ∣ det := by
  let d := (2 * m - 3) + 4 * m
  obtain ⟨P, A, h0, hR, hstart, hend, hstep⟩ := hp
  rw [← hR]
  suffices ∀ r, r ≤ R → ¬ (2 : ℤ) ^ (d * r + 1) ∣ P r from this R le_rfl
  intro r hr
  induction r with
  | zero => simp [h0, Int.prime_two.not_dvd_one]
  | succ r ih =>
    have row (j : ℕ) (hj : j ≤ m) :
        ¬ (2 : ℤ) ^ (d * r + (2 * m - 3) + 4 * j + 1) ∣ A r j := by
      induction j with
      | zero =>
        rw [hstart r hr, Nat.mul_zero, Nat.add_zero]
        exact star_bound (ih (Nat.le_of_succ_le hr)) m
      | succ j ihj =>
        rw [Nat.mul_succ, ← Nat.add_assoc]
        exact hstep r hr j hj _ (ihj (Nat.le_of_succ_le hj))
    rw [← hend r hr, Nat.mul_succ, show d * r + d =
        d * r + (2 * m - 3) + 4 * m by rw [Nat.add_assoc]]
    exact row m le_rfl

/-- The rounded bound used by the dyadic fibre estimate. -/
theorem path_det {m R : ℕ} {det : ℤ} (hp : PathCertificate m R det) :
    ¬ (2 : ℤ) ^ (6 * m * R + 1) ∣ det := by
  have h := Nat.mul_le_mul_right R (show (2 * m - 3) + 4 * m ≤ 6 * m by omega)
  exact fun hdiv => path_det_sharp hp ((pow_dvd_pow _ (Nat.succ_le_succ h)).trans hdiv)

/-- With positive row and step counts the final bound alone admits an
abstract path. The auxiliary powers of two need not be scores of any trial. -/
theorem path_iff_bound {m R : ℕ} (hm : 0 < m) (hR : 0 < R) {det : ℤ} :
    PathCertificate m R det ↔ ¬ (2 : ℤ) ^ (((2 * m - 3) + 4 * m) * R + 1) ∣ det := by
  refine ⟨path_det_sharp, ?_⟩
  intro hb
  let d := (2 * m - 3) + 4 * m
  let P (r : ℕ) := if r = R then det else (2 : ℤ) ^ (d * r)
  let star : ℤ := (-1) ^ m * 3 * 2 ^ (2 * m - 3)
  let A (r j : ℕ) := if j = m then P (r + 1) else P r * star * 2 ^ (4 * j)
  refine ⟨P, A, by simp [P, hR.ne], by simp [P], ?_, ?_, ?_⟩
  · intro r _
    simp [A, hm.ne, star]
  · intro r _
    exact ite_eq_left rfl
  intro r hr j hj t ht
  rw [show A r j = P r * star * 2 ^ (4 * j) from ite_eq_right hj.ne] at ht
  by_cases h : j + 1 = m
  · have hd : (2 : ℤ) ^ (d * r + (2 * m - 3) + 4 * j) ∣ P r * star * 2 ^ (4 * j) := by
      rw [pow_add, pow_add, show P r = 2 ^ (d * r) from ite_eq_right hr.ne]
      exact mul_dvd_mul (mul_dvd_mul (dvd_refl _) (dvd_mul_left _ _)) (dvd_refl _)
    have hl : d * r + (2 * m - 3) + 4 * j ≤ t := by
      by_contra! hlt
      exact ht ((pow_dvd_pow _ hlt).trans hd)
    have hu : ¬ (2 : ℤ) ^ (d * (r + 1) + 1) ∣ P (r + 1) := by
      unfold P
      split
      · next he => exact he ▸ hb
      · rw [pow_dvd_pow_iff (by decide) Int.prime_two.not_isUnit]
        omega
    rw [h, show A r m = P (r + 1) from ite_eq_left rfl]
    have he : d * (r + 1) ≤ t + 4 := by
      rw [Nat.mul_succ]
      exact (show d * r + d = d * r + (2 * m - 3) + 4 * j + 4 by
        unfold d
        omega).le.trans (Nat.add_le_add_right hl _)
    exact fun hz => hu ((pow_dvd_pow _ (Nat.succ_le_succ he)).trans hz)
  · unfold A
    rw [ite_eq_right h, Nat.mul_succ, pow_add (2 : ℤ) (4 * j) 4,
      ← mul_assoc (P r * star) _ _, Nat.add_right_comm t 4 1,
      pow_add, mul_dvd_mul_iff_right (by positivity)]
    exact ht

end JonesBounds
