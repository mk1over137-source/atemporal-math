/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import ShuffleBlocks

/-! # Signed exchange values for arbitrary pairs of shuffled blocks -/

namespace ShuffleCS
open Function Equiv CassonGauss EightTrials
noncomputable section
variable {n b : ℕ} (hb : b = 2*(n/8)) (ω : Perm (Fin n))

/-- The eight labels of two distinct blocks in their internal order. -/
def arrowLabels {i j : Fin b} (h : i ≠ j) : Fin 8 ↪ Fin n :=
  let tag : Fin 4 ⊕ Fin 4 ↪ Fin b × Fin 4 :=
    ⟨Sum.elim (fun a => (i,a)) (fun a => (j,a)),by
      rintro (a | a) (b | b) <;> simp [h,h.symm]⟩
  (finSumFinEquiv.symm.toEmbedding.trans tag).trans ((locate hb).trans ω.toEmbedding)

/-- Restrict the crossing table to these eight labels. On the identity
tour of size eight the paired-block formula applies verbatim. -/
theorem arrows_exchange (C : Cross (Fin n)) {i j : Fin b} (h : i ≠ j) :
    CassonGauss.mixed (arrows hb C ω i j) =
      (exchange C (arrowLabels hb ω h) : ℝ) := by
  let e := arrowLabels hb ω h
  let X : Cross (Fin 8) := fun a b c d => C (e a) (e b) (e c) (e d)
  exact mixed_pair X 1 0

/-- Reversing the block arguments and exchanging over and under produce
the same signed sum, for arbitrary internal orientations. -/
theorem arrows_transpose (C : Cross (Fin n)) (i j : Fin b) (a d : Bool) :
    arrows hb (transpose C) ω i j a d = arrows hb C ω j i d a := by
  unfold arrows
  apply congrArg (Int.cast (R := ℝ))
  cases a <;> cases d <;> simp [path,transpose] <;> abel

theorem arrows_mixed_transpose (C : Cross (Fin n)) (i j : Fin b) :
    CassonGauss.mixed (arrows hb (transpose C) ω i j) =
      CassonGauss.mixed (arrows hb C ω j i) := by
  simp only [CassonGauss.mixed,arrows_transpose]
  abel

/-- Reciprocity for the directed eight-label test gives the symmetry
needed by the two list switches. -/
theorem arrows_symm {C : Cross (Fin n)} (hr : Reciprocal C) (i j : Fin b) :
    CassonGauss.mixed (arrows hb C ω i j) = CassonGauss.mixed (arrows hb C ω j i) := by
  by_cases h : i = j
  · rw [h]
  rw [← arrows_mixed_transpose hb ω C i j,arrows_exchange hb ω C h,
    arrows_exchange hb ω (transpose C) h,hr]

end
end ShuffleCS
