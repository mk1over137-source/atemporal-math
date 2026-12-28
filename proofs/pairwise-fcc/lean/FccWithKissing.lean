module

public import FccResult
public import FccKissing

public section

namespace Fcc

theorem mainOfTwoInputs (hh : Goel.Hales12) (hf : geometricRigidity) : mainClaim :=
  mainOfThreeInputs Kissing3D.kissingBound3 hh hf

end Fcc
