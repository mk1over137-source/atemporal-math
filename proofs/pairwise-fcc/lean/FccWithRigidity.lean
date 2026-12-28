import FccBallChart
import FccExtendPieces
import FccSquaredBall
import FccTransferBall
import FccWithKissing

/-! Uniform rigidity and the resulting single geometric input to crystallization. -/

namespace Fcc

/-- The squared rigidity estimate, uniform over all balls and finite affine covers. -/
theorem rigidityProof : geometricRigidity := by
  obtain ⟨C, hC, h⟩ := squaredBallEstimate
  refine ⟨max 1 (3 * C), le_max_left _ _, ?_⟩
  intro a t u g ht hu hg hw
  obtain ⟨D, v, hv, he⟩ := extendPieces ht hu
  obtain ⟨Q, hQ, hb⟩ := h a t ht (uniformBallChart a ht) v D hv
  exact transferBallEstimate hC hv he hg hw hQ hb

/-- Pairwise crystallization assuming the twelve-contact classification at every site. -/
theorem mainOfHales (hh : Goel.Hales12) : mainClaim := mainOfTwoInputs hh rigidityProof

end Fcc
