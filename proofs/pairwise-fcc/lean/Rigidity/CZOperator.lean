/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Rigidity.CZOffDiag

/-!
# Calderón–Zygmund: the abstract Helmholtz projection

`IsHelmholtz P` collects the properties of the `L²` (Helmholtz) projection
`P f = ` orthogonal projection of `f` onto the closure of `{∇φ : φ ∈ C_c^∞(ℝⁿ)}` that the
Calderón–Zygmund argument uses (`isHelmholtz_helm` in `Rigidity/CZProjection.lean` provides an
instance).
`P` acts on bare vector fields `Fin n → E n → ℝ`; it is only meaningful on `L²` fields and only
up to null sets.

The code was written by Claude Opus 5.5 (Anthropic), under the guidance of the author.
-/

open MeasureTheory Set Filter

noncomputable section

namespace Rigidity
namespace CZ

variable {n : ℕ}

local notation "𝔼" => E n

/-- Vector fields with all components in `L²`. -/
def IsL2 (f : Fin n → 𝔼 → ℝ) : Prop := ∀ i, MemLp (f i) 2

/-- The properties of the Helmholtz projection used in the Calderón–Zygmund argument. -/
structure IsHelmholtz (P : (Fin n → 𝔼 → ℝ) → (Fin n → 𝔼 → ℝ)) : Prop where
  memLp : ∀ f, IsL2 f → IsL2 (P f)
  norm_le : ∀ f, IsL2 f → ∫ x, ∑ i, P f i x ^ 2 ≤ ∫ x, ∑ i, f i x ^ 2
  add : ∀ f g, IsL2 f → IsL2 g → ∀ i, P (f + g) i =ᵐ[volume] P f i + P g i
  smul : ∀ (c : ℝ) f, IsL2 f → ∀ i, P (c • f) i =ᵐ[volume] c • P f i
  symm : ∀ f g, IsL2 f → IsL2 g →
    ∫ x, ∑ i, P f i x * g i x = ∫ x, ∑ i, f i x * P g i x
  curlFree : ∀ f, IsL2 f → CurlFree univ (P f)
  divFree : ∀ f, IsL2 f → DivFree univ (fun i x => P f i x - f i x)

namespace IsHelmholtz

variable {P : (Fin n → E n → ℝ) → (Fin n → E n → ℝ)}

lemma isL2_zero : IsL2 (0 : Fin n → 𝔼 → ℝ) := fun _ => MemLp.zero

lemma isL2_add {f g : Fin n → 𝔼 → ℝ} (hf : IsL2 f) (hg : IsL2 g) : IsL2 (f + g) :=
  fun i => (hf i).add (hg i)

lemma isL2_sum {ι : Type*} (s : Finset ι) {F : ι → Fin n → 𝔼 → ℝ} (hF : ∀ p ∈ s, IsL2 (F p)) :
    IsL2 (∑ p ∈ s, F p) := by
  intro i
  have : (∑ p ∈ s, F p) i = ∑ p ∈ s, F p i := Finset.sum_apply i s F
  rw [this]
  exact memLp_finsetSum' s fun p hp => hF p hp i

/-- `P 0 = 0` a.e. -/
lemma zero_ae (hP : IsHelmholtz P) (i : Fin n) : P 0 i =ᵐ[volume] 0 := by
  have h := hP.add 0 0 isL2_zero isL2_zero i
  simp only [add_zero] at h
  filter_upwards [h] with x hx
  simp only [Pi.add_apply] at hx
  simpa using hx

/-- `P` commutes with finite sums (a.e.). -/
lemma sum_ae (hP : IsHelmholtz P) {ι : Type*} (s : Finset ι) {F : ι → Fin n → 𝔼 → ℝ}
    (hF : ∀ p ∈ s, IsL2 (F p)) (i : Fin n) :
    P (∑ p ∈ s, F p) i =ᵐ[volume] fun x => ∑ p ∈ s, P (F p) i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [hP.zero_ae i] with x hx
    simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hs : ∀ p ∈ s, IsL2 (F p) := fun p hp => hF p (Finset.mem_insert_of_mem hp)
    filter_upwards [hP.add (F a) (∑ p ∈ s, F p) (hF a (Finset.mem_insert_self a s))
      (isL2_sum s hs) i, ih hs] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-- `B = P b` satisfies the duality hypothesis of the off-diagonal estimate. -/
lemma dualHyp (hP : IsHelmholtz P) {b : Fin n → 𝔼 → ℝ} (hb : IsL2 b) : DualHyp b (P b) :=
  fun g hg => ⟨P g, hP.memLp g hg, hP.norm_le g hg, hP.curlFree g hg, hP.divFree g hg,
    hP.symm b g hb hg⟩

end IsHelmholtz

end CZ
end Rigidity
