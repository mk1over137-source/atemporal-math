/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this proof for the Hamiltonian knots manuscript.
-/
import JonesTrials
import JonesSurvive
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Expect

/-!
# Finite hypotheses for the ordered selection of blocks

Each trial admits a fixed list of reorderings. A parity minor and a
rank-deficient correction provide one successful reordering for each input.
The auxiliary bits and the base experiment are identified with a product
by a bijection, independently of the test function.
-/

open Finset Matrix
open scoped BigOperators

noncomputable section

namespace JonesBounds

/-- A reversible encoding with an extra uniform coordinate preserves means. -/
theorem balanced {Ω U V W : Type*} [Fintype Ω] [Fintype U] [Fintype V]
    [Fintype W] [Nonempty W] (e : U × V ≃ Ω × W) (g : Ω → ℂ) :
    (𝔼 ω, g ω) = 𝔼 b, 𝔼 x, g (e (b, x)).1 := by
  have h := Fintype.expect_equiv e (fun p => g (e p).1) (fun p => g p.1) (fun _ => rfl)
  rw [← univ_product_univ, expect_product, ← univ_product_univ, expect_product] at h
  simpa only [Fintype.expect_const] using h.symm

/-- The linking minor has odd determinant and the error minor is singular.
Each candidate score specifies a reordering which terminates the present
search whenever the score passes the divisibility test. -/
def MinorTrials {Ω : Type*} (n m R : ℕ) (bad : Ω → Prop) : Prop :=
  ∃ H : Fin (m * R) → ℕ → Finset Ω,
    (∀ i t, t < n / (8 * m * R) / 2 → H i (t + 1) ⊆ H i t ∧
      ∃ σ : (Fin 8 → Fin (12 * (2 * m + R) + 24)) → Equiv.Perm Ω,
      ∀ x ∈ H i t, ∃ (k v : ℕ) (c : ℤ) (L E : Matrix (Fin k) (Fin k) ℤ)
        (Q : Fin k → Fin k → Fin 3 → Fin 3 → ℤ)
        (pos : Fin k → Fin k → Fin 3 → Fin 3 → Fin 8 → Fin (12 * (2 * m + R) + 24)),
        (¬ (2 : ℤ) ∣ L.det) ∧ E.det = 0 ∧ (¬ (2 : ℤ) ^ (v + 1) ∣ c) ∧
        (∀ u w, (∑ a, ∑ b, Q u w a b) = 16 * (c * L u w + E u w)) ∧
        ∀ u w a b, ¬ (2 : ℤ) ^ (v + 4 + 1) ∣ Q u w a b →
          σ (pos u w a b) x ∈ H i t ∧ σ (pos u w a b) x ∉ H i (t + 1)) ∧
    ∀ ω, bad ω → ∃ i, ω ∈ H i (n / (8 * m * R) / 2)

/-- At least one of the positions supplied by the minor is a successful switch. -/
theorem minor_switches {Ω : Type*} {n m R : ℕ} {bad : Ω → Prop}
    (h : MinorTrials n m R bad) : Switches n m R bad := by
  obtain ⟨H, hs, hbad⟩ := h
  refine ⟨H, ?_, hbad⟩
  intro i t ht
  obtain ⟨hsub, σ, hσ⟩ := hs i t ht
  refine ⟨hsub, σ, ?_⟩
  intro x hx
  obtain ⟨k, v, c, L, E, Q, pos, hL, hE, hc, hQ, hit⟩ := hσ x hx
  obtain ⟨u, w, a, b, hg⟩ := survive hL hE hc hQ
  exact ⟨pos u w a b, hit u w a b hg⟩

/-- Without a specified score function the minor data can encode an arbitrary
successful switch. One nonzero candidate and a one-by-one minor suffice. -/
theorem minor_iff_switches {Ω : Type*} {n m R : ℕ} {bad : Ω → Prop} :
    MinorTrials n m R bad ↔ Switches n m R bad := by
  refine ⟨minor_switches, ?_⟩
  rintro ⟨H, hs, hbad⟩
  refine ⟨H, ?_, hbad⟩
  intro i t ht
  obtain ⟨hsub, σ, hσ⟩ := hs i t ht
  refine ⟨hsub, σ, ?_⟩
  intro x hx
  obtain ⟨y, hy⟩ := hσ x hx
  refine ⟨1, 0, 1, 1, 0, fun _ _ a b => if a = 0 then if b = 0 then 16 else 0 else 0,
    fun _ _ _ _ => y, ?_, ?_, ?_, ?_, fun _ _ _ _ _ => hy⟩
  · rw [Matrix.det_one]
    decide
  · simp
  · decide
  · intro u w
    simp [Matrix.one_apply, Subsingleton.elim u w]

/-- No hypothesis on counts of successful choices is needed. -/
theorem minor_history {Ω : Type*} {n m R : ℕ} {bad : Ω → Prop}
    (h : MinorTrials n m R bad) : WindowHistory n m R bad :=
  switches_history (minor_switches h)

end JonesBounds
