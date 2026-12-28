module

public import FccAxialLower
public import FccAxialUpper

/-! Section 12.1. Exact cost on the coordinate axis. -/

public section

namespace Fcc

/-- The sharp axial mass and the smallest uniform coefficient bound at that mass. -/
theorem axialOptimal : axialLower ∧ axialUpper :=
  ⟨axialLowerProof, axialUpperProof⟩

end Fcc
