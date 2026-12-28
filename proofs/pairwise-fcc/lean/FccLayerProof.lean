module

public import FccStack
import Mathlib.Tactic.Ring

/-! P15. The local stacking identity uses the flux sign of Goel, section 4.1. -/

public section

namespace Fcc

/-- The six central neighbours and two adjacent triples give the flux correction
to twice the central value. -/
theorem layer : layerClaim := by
  intro N H x a b hcard hsum
  rw [flux, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, hsum]
  ring

end Fcc
