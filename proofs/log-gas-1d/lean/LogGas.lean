import LogGas.Static
import LogGas.Comparison
import LogGas.Comonotone
import LogGas.PhaseShift
import LogGas.Average
import LogGas.Law
import LogGas.Reduction
import LogGas.CircleLaw
import LogGas.Density
import LogGas.Lintegral
import LogGas.General
import LogGas.Circle
import LogGas.Line
import LogGas.Sharp
import LogGas.SharpLine
import LogGas.LineLaw
import LogGas.Discriminant

/-!
# A sharp inequality for the one-dimensional logarithmic gas

Final statements:

* `LogGas.theoremL_line`, `LogGas.theoremL_circle`: Theorem L for arbitrary densities;
* `LogGas.theoremL_line_sharp`, `LogGas.theoremL_circle_sharp`: equality for every `N ≥ 1`;
* `LogGas.log_HLS_line`: the case `N = 1`;
* `LogGas.comonotone_le_energy_line`: any law costs at least as much as the comonotone law;
* `LogGas.IsInverseCDF.phase_shift_inequality`: the inequality `P_α` for one phase shift;
* `LogGas.circle_doublyStochastic`, `LogGas.line_doublyStochastic`, `LogGas.circle_static_bound`,
  `LogGas.line_static_bound`: the static lemma;
* `LogGas.le_liouville`: the comparison lemma;
* `LogGas.discriminant_inequality_line`, `LogGas.discriminant_inequality_circle`.
-/
