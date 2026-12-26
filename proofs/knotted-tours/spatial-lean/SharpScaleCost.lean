/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import SharpScaleSize

/-! # Real costs of the two packing hypotheses and the resulting count -/

namespace SharpTour
open Real
variable {A n L N M Q x : ℝ}

theorem first_cost (hA : 0 < A) (hL : 1 ≤ L) (hN : 0 < N)
    (hx : x ≤ 1025*L) (hn : n ≤ 32*N) (hs : 32800*A^2*L^7 ≤ n) :
    A * √(x/N) ≤ 1/L := by
  have hp := zero_lt_one.trans_le hL
  rw [← le_div_iff₀' hA,sqrt_le_left (by positivity)]
  field_simp
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 3 ≤ 7))
    (show 0 ≤ 32800*A^2 by positivity)
  have ht := mul_le_mul_of_nonneg_right hx (show 0 ≤ A^2*L^2 by positivity)
  linarith only [ht,hu,hn,hs]

private theorem scaled_log (hn : 0 < n) (hL : 1 ≤ L) (hN : 0 < N)
    (hx0 : 0 ≤ x) (hx : x ≤ 1025*L) (h : n ≤ 32*N) (hQ : Q ≤ 2*n^2) :
    Q*x/N ≤ 65600*n*L := by
  rw [div_le_iff₀ hN]
  calc
    Q*x ≤ 2*n^2*(1025*L) := mul_le_mul hQ hx hx0 (by positivity)
    _ = (2050*n*L)*n := by ring
    _ ≤ (2050*n*L)*(32*N) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem second_cost (hA : 0 < A) (hL : 1 ≤ L) (hn : 1 ≤ n)
    (hN : 0 < N) (hm : 0 ≤ M) (hx0 : 0 ≤ x) (hx : x ≤ 1025*L)
    (h : n ≤ 32*N) (hQ : Q ≤ 2*n^2) (hM : n^3 ≤ 1048576*L^3*M^2)
    (hs : 1048576 * (65601*A)^2 * L^7 ≤ n) :
    A * (1 + Q*x/N) ≤ 1/L*M := by
  have hp := zero_lt_one.trans_le hL
  have hb := scaled_log (zero_lt_one.trans_le hn) hL hN hx0 hx h hQ
  have ht : A * (1 + Q*x/N) ≤ 65601*A*n*L :=
    calc
      _ ≤ A * (n*L + 65600*n*L) := mul_le_mul_of_nonneg_left
        (add_le_add (one_le_mul_of_one_le_of_one_le hn hL) hb) hA.le
      _ = _ := by ring
  refine ht.trans ?_
  rw [one_div,inv_mul_eq_div,le_div_iff₀ hp]
  refine le_of_sq_le_sq (le_of_mul_le_mul_left ?_ (by positivity : 0 < 1048576*L^3)) hm
  calc
    _ = 1048576 * (65601*A)^2 * L^7 * n^2 := by ring
    _ ≤ n*n^2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    _ = n^3 := by ring
    _ ≤ _ := hM

private theorem count_term {z : ℝ} (hL : 1 ≤ L) (hN : 0 < N) (hm : 0 < M)
    (hx0 : 0 ≤ x) (hx : x ≤ 1025*L) (hz : z ≤ L) (hn : 0 ≤ n)
    (h : n ≤ 32*N) (hQ0 : 0 ≤ Q) (hQ : Q ≤ 2*n^2) (hM : n^3 ≤ 1048576*L^3*M^2) :
    z*Q^2*x/(N*M^2) ≤ (131200*1048576)*L^5 := by
  rw [div_le_iff₀ (by positivity)]
  calc
    z*Q^2*x ≤ L*(2*n^2)^2*(1025*L) := by
      exact mul_le_mul (mul_le_mul hz (pow_le_pow_left₀ hQ0 hQ 2) (sq_nonneg _) (by positivity))
        hx hx0 (by positivity)
    _ = 4100*L^2*(n*n^3) := by ring
    _ ≤ 4100*L^2*((32*N)*(1048576*L^3*M^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h hM (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

theorem count_cost {y z : ℝ} (hA : 0 < A) (hL : 1 ≤ L) (hN : 0 < N)
    (hm : 0 < M) (hx0 : 0 ≤ x) (hx : x ≤ 1025*L) (hy : y ≤ L) (hz : z ≤ L)
    (hn : 0 ≤ n) (h : n ≤ 32*N) (hQ0 : 0 ≤ Q) (hQ : Q ≤ 2*n^2)
    (hM : n^3 ≤ 1048576*L^3*M^2) :
    A * (y + z*Q^2*x/(N*M^2)) ≤ A*(1+131200*1048576)*L^5 := by
  have hc := count_term hL hN hm hx0 hx hz hn h hQ0 hQ hM
  have hy' : y ≤ L^5 := hy.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ 5))
  exact (mul_le_mul_of_nonneg_left (add_le_add hy' hc) hA.le).trans_eq (by ring)

end SharpTour
