/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import Mathlib

/-!
# Discrimination of several quantum states and of pairs of them: definitions

`A i` are positive semidefinite matrices, the states multiplied by their prior probabilities.
-/

open Matrix
open scoped ComplexOrder MatrixOrder

namespace PairErrors

variable {ι d 𝕜 : Type*} [Fintype ι] [Fintype d] [DecidableEq d] [RCLike 𝕜]

/-- The real part of the trace. -/
noncomputable def rtr (Z : Matrix d d 𝕜) : ℝ := RCLike.re Z.trace

/-- A test between two states: `0 ≤ M ≤ 1`. `M` is the effect of the outcome "first state". -/
def IsTest (M : Matrix d d 𝕜) : Prop := M.PosSemidef ∧ (1 - M).PosSemidef

/-- Error of the test `M` between the weighted states `A` and `B`. -/
noncomputable def testError (A B M : Matrix d d 𝕜) : ℝ :=
  rtr (A * (1 - M)) + rtr (B * (1 - (1 - M)))

/-- The least error of a test between the weighted states `A` and `B`. -/
noncomputable def pairError (A B : Matrix d d 𝕜) : ℝ :=
  sInf {r | ∃ M : Matrix d d 𝕜, IsTest M ∧ r = testError A B M}

/-- A measurement with outcomes in `ι`. -/
structure IsMeasurement (E : ι → Matrix d d 𝕜) : Prop where
  posSemidef : ∀ i, (E i).PosSemidef
  sum_eq_one : ∑ i, E i = 1

/-- Error of the measurement `E` for the weighted states `A i`. -/
noncomputable def measError (A E : ι → Matrix d d 𝕜) : ℝ :=
  ∑ i, rtr (A i * (1 - E i))

/-- The least error of a measurement for the weighted states `A i`. -/
noncomputable def optError (A : ι → Matrix d d 𝕜) : ℝ :=
  sInf {r | ∃ E : ι → Matrix d d 𝕜, IsMeasurement E ∧ r = measError A E}

end PairErrors
