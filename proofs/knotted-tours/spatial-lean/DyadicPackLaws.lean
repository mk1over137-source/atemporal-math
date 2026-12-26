/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import DyadicPackSelect
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Uniform parameter choices for dyadic packing -/

namespace DyadicPack

open Finset Real

variable {I : Type*} [Fintype I] {N r M K h : ℕ} {η θ X D δ α : ℝ}

/-- Explicit two-scale bound with the auxiliary Fourier thresholds visible. -/
theorem parameter_bound (K : ℕ) (hr : 0 < r) (hm : 0 < M) (hN : 0 < N)
    (hη : 0 ≤ η) (hα : 8*r*η < α/2) (hx : 0 < X) (hθ : 0 < θ)
    (hl : -Real.log θ ≤ 4 * X^2 * (η*N))
    (hw : 2*D^r ≤ θ) (hδ : 16*θ*(6*r)^r ≤ δ)
    (hd : 0 < D) (hd' : D ≤ 1)
    (hx' : 4 * (2 * 2^h + 1) * X ≤ D)
    (hs : 2*(1+64*2^K*X^2)*(20*2^h) ≤ D^2 * M)
    {w : Law I} {C : I → Fin N → ℤ} (hC : α ≤ (w.iid r).avg (score C h)) :
    (#(grid (exceptional w C M η δ) K) : ℝ) ≤ 2*(2*(2*2^h+1)/D) +
      2*(3 * (160*2^h*X/(D^2*M))^2) * ((2:ℝ)^K)^2 :=
  total_bound hr hm hd hd' hx' hs (fun k _ _ =>
    ⟨_,_,Nat.le_ceil _,Nat.floor_le (by positivity),extract k hr hm hN hη hα hx hθ hl hw hδ hC⟩)

/-- The Fourier window and retention costs are absorbed into this factor. -/
noncomputable def overhead (r : ℕ) : ℝ := 32 * (6*r)

theorem overhead_ge (hr : 0 < r) : 1 ≤ overhead r := by
  unfold overhead
  have : (1:ℝ) ≤ r := by exact_mod_cast hr
  linarith

theorem overhead_cost (hr : 0 < r) {d : ℝ} (hd : 0 < d) :
    16 * (2 * (d/overhead r)^r) * (6*r)^r ≤ d^r := by
  have he : (32:ℝ) ≤ 32^r := le_self_pow₀ (by norm_num) hr.ne'
  have hp := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ d^r)
  unfold overhead
  rw [div_pow,mul_pow]
  have hu : 0 < (r:ℝ) := by exact_mod_cast hr
  field_simp
  linarith

/-- Relative tolerance multiplier for the column Markov estimate. -/
noncomputable def spread (r : ℕ) (η : ℝ) : ℝ :=
  √((1 + r * log (overhead r) / log 2) / (4*η))

theorem spread_pos (hr : 0 < r) (hη : 0 < η) : 0 < spread r η := by
  have := log_nonneg (overhead_ge hr)
  have := log_pos (by norm_num : (1:ℝ) < 2)
  unfold spread
  positivity

theorem log_budget (hr : 0 < r) (hη : 0 < η) (hN : 0 < N)
    {d : ℝ} (hd : 0 < d) (hδ : d^r = δ) (hδ' : δ ≤ 1) :
    -log (2*(d/overhead r)^r) ≤
      4 * (spread r η * √(log (2/δ)/N))^2 * (η*N) := by
  have hp : 0 < δ := hδ ▸ pow_pos hd _
  have ha := log_nonneg (overhead_ge hr)
  have hc : 0 < overhead r := by linarith [overhead_ge hr]
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have he : log 2 ≤ log (2/δ) :=
    log_le_log (by norm_num) ((le_div_iff₀ hp).mpr (by linarith))
  have ht := mul_le_mul_of_nonneg_left he (by positivity :
    (0:ℝ) ≤ r * log (overhead r) / log 2)
  rw [div_mul_cancel₀ _ hl.ne'] at ht
  have hg : 0 ≤ log (2/δ)/N := div_nonneg (hl.le.trans he) (by positivity)
  unfold spread
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt hg]
  have hh : 4 * ((1 + r*log (overhead r)/log 2)/(4*η) * (log (2/δ)/N)) * (η*N) =
      (1 + r*log (overhead r)/log 2)*log (2/δ) := by field_simp
  rw [hh,log_mul (by norm_num) (by positivity),div_pow,hδ,log_div hp.ne' (by positivity),
    log_pow,add_mul,one_mul]
  linarith [log_div (by norm_num : (2:ℝ) ≠ 0) hp.ne']

/-- Four costs of a single packing constant, two in the assumptions and
two in the resulting bound. -/
structure Costs (c e : ℝ) (h : ℕ) (A : ℝ) : Prop where
  positive : 0 < A
  small : 4 * (2*2^h + 1) * e * c ≤ A
  large : 40 * 2^h * (1+64*e^2) * c^2 ≤ A
  linear : 4 * (2*2^h + 1) * c ≤ A
  quadratic : 6 * (160*2^h*e*c^2)^2 ≤ A

theorem costs_exist (c e : ℝ) (h : ℕ) : ∃ A, Costs c e h A := by
  let a := 4 * (2*2^h + 1) * e * c
  let b := 40 * 2^h * (1+64*e^2) * c^2
  let d := 4 * (2*2^h + 1) * c
  let f := 6 * (160*2^h*e*c^2)^2
  exact ⟨max (max 1 a) (max b (max d f)),
    (by constructor <;> first | positivity | simp [a,b,d,f,le_max_iff])⟩

variable {c e A Q d x : ℝ}

theorem Costs.enough_small (hc : 0 < c) (ha : Costs c e h A)
    (hx : 0 ≤ x) (hu : A*x ≤ d) :
    4 * (2*2^h + 1) * (e*x) ≤ d/c := by
  rw [le_div_iff₀ hc]
  linarith [mul_le_mul_of_nonneg_right ha.small hx]

theorem Costs.enough_large (hc : 0 < c) (ha : Costs c e h A)
    (hq : 0 ≤ Q) (hu : A*(1+Q*x^2) ≤ d^2*M) :
    2 * (1+64*Q*(e*x)^2) * (20*2^h) ≤ (d/c)^2 * M := by
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < c^2)]
  have hh := mul_le_mul_of_nonneg_right ha.large
    (by positivity : 0 ≤ 1+Q*x^2)
  have h₁ : 0 ≤ (2:ℝ)^h * c^2 * e^2 := by positivity
  have h₂ : 0 ≤ (2:ℝ)^h * c^2 * Q * x^2 := by positivity
  linarith

theorem Costs.conclusion (hc : 0 < c) (ha : Costs c e h A)
    (hd : 0 < d) (hm : 0 < M) (Q x : ℝ) :
    2*(2*(2*2^h+1)/(d/c)) + 2*(3 * (160*2^h*(e*x)/((d/c)^2*M))^2) * Q^2 ≤
      A * (d⁻¹ + (d^4)⁻¹ * Q^2*x^2/M^2) := by
  rw [mul_add A]
  apply add_le_add
  · rw [← div_eq_mul_inv,le_div_iff₀ hd]
    convert ha.linear using 1
    field_simp
    norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha.quadratic (by positivity))
  apply le_of_eq
  field_simp
  ring

end DyadicPack
