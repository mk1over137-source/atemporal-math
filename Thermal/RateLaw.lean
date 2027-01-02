/-
Copyright (c) 2026 Mohan Kolli.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.RateStatement

@[expose] public section

/-!
# The logarithmic energy pairing on the finite entropy class

Polarize the archived Abel argument at positive time, when the moments of
one density multiply an absolutely summable sequence for the other. Use
the uniform potential bound to pass each pairing to the boundary.
-/

open MeasureTheory Real Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace Thermal.Stability.Rate

variable {n : ℕ} {ν : Measure Circle} {u v : Circle → ℝ}

/-- Nonnegative, finite mass and finite entropy, with no fixed mass. -/
structure Profile (ν : Measure Circle) (u : Circle → ℝ) : Prop where
  meas : Measurable u
  nn : ∀ z, 0 ≤ u z
  mass : Integrable u ν
  ent : Integrable (fun z => u z * log (u z)) ν

theorem profile_of_law (hn : 0 < n) {P : (Fin n → Circle) → ℝ}
    (d : CircleData ν P u) : Profile ν u :=
  ⟨d.hρ, d.h0, d.density_integrable hn, d.hS⟩

/-- Pairing with the full log potential. The diagonal uses no factor of one half. -/
def pairing (ν : Measure Circle) (u v : Circle → ℝ) : ℝ :=
  ∫ z, u z * circlePotential ν v z ∂ν

/-- Energy of a signed difference written with one cross term. -/
def differenceEnergy (ν : Measure Circle) (u v : Circle → ℝ) : ℝ :=
  pairing ν u u + pairing ν v v - 2 * pairing ν u v

variable [ν.IsHaarMeasure]

theorem Profile.pair_integrable (a : Profile ν u) (b : Profile ν v) :
    Integrable (fun z => u z * circlePotential ν v z) ν := by
  obtain ⟨_, -, h⟩ := Poisson.V_bounded b.mass b.nn b.ent
  exact a.mass.mul_bdd (Poisson.measurable_circlePotential ν b.meas).aestronglyMeasurable
    (ae_of_all _ fun z => (norm_eq_abs _).trans_le (h z))

private def term (ν : Measure Circle) (u v : Circle → ℝ) (s : ℝ) (k : ℕ) : ℝ :=
  (abelMode (circleModes ν v) s k * (((k : ℝ) + 1) • conj (circleModes ν u k))).re

private theorem summable_term (b : Profile ν v) (u : Circle → ℝ) {s : ℝ} (hs : 0 < s) :
    Summable (term ν u v s) := by
  have hb := summable_abelMode (Poisson.finite b.mass b.nn b.ent) hs
  refine Summable.of_norm_bounded (hb.mul_right (∫ z, ‖u z‖ ∂ν)) fun k => ?_
  rw [term, circle_moment, Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one, Complex.norm_real]
    using norm_integral_le_integral_norm (μ := ν)
      (fun x => (u x : ℂ) * (x : ℂ) ^ (k + 1))

private theorem series_limit (a : Profile ν u) (b : Profile ν v) :
    Tendsto (fun s => ∑' k, term ν u v s k) (𝓝[>] 0) (𝓝 (pairing ν u v)) := by
  have ht := Poisson.finite b.mass b.nn b.ent
  obtain ⟨A, h, -⟩ := Poisson.V_bounded b.mass b.nn b.ent
  let f (s : ℝ) (z : Circle) := u z * Poisson.V (circleModes ν v) s z
  have hf (s : ℝ) : AEStronglyMeasurable (f s) ν :=
    a.mass.aestronglyMeasurable.mul (Poisson.V_continuous ht s).aestronglyMeasurable
  have hb (s : ℝ) (z : Circle) : ‖f s z‖ ≤ ‖u z‖ * A := by
    unfold f
    rw [norm_mul, Real.norm_eq_abs (Poisson.V _ _ _)]
    exact mul_le_mul_of_nonneg_left (h s z) (norm_nonneg _)
  have hl : Tendsto (fun s => ∫ z, f s z ∂ν) (𝓝[>] 0) (𝓝 (pairing ν u v)) :=
    tendsto_integral_filter_of_dominated_convergence (fun z => ‖u z‖ * A)
      (.of_forall hf) (.of_forall fun s => ae_of_all _ (hb s)) (a.mass.norm.mul_const _)
      (ae_of_all _ fun z => tendsto_const_nhds.mul (Poisson.V_tendsto b.mass b.nn b.ent z))
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  have he := integral_of_mode_expansion (U := fun x => -Poisson.V (circleModes ν v) s x)
    a.mass Circle.measurable_coe Circle.norm_coe (summable_abelMode ht hs)
    (fun x => by rw [Poisson.V, ite_eq_left hs]) (circle_moment ν u)
  simp_rw [mul_neg, integral_neg] at he
  exact neg_inj.mp he

private theorem term_eq (ν : Measure Circle) (u v : Circle → ℝ) (s : ℝ) (k : ℕ) :
    term ν u v s k = exp (-((k : ℝ) + 1) * s) * (k + 1 : ℝ) *
      ((circleModes ν u k).re * (circleModes ν v k).re +
        (circleModes ν u k).im * (circleModes ν v k).im) := by
  simp only [term, abelMode, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

theorem pairing_comm (a : Profile ν u) (b : Profile ν v) :
    pairing ν u v = pairing ν v u := by
  refine tendsto_nhds_unique ((series_limit a b).congr' ?_) (series_limit b a)
  exact .of_forall fun s => tsum_congr fun k => by rw [term_eq, term_eq]; ring

private theorem term_bound (ν : Measure Circle) (u v : Circle → ℝ) (s : ℝ) (k : ℕ) :
    term ν u v s k + term ν u v s k ≤ term ν u u s k + term ν v v s k := by
  rw [term_eq, term_eq, term_eq, ← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [sq_nonneg ((circleModes ν u k).re - (circleModes ν v k).re),
    sq_nonneg ((circleModes ν u k).im - (circleModes ν v k).im)]

/-- Nonnegativity follows by passing the damped square inequality to the limit.
Only the two nonnegative densities need finite entropy. -/
theorem differenceEnergy_nonneg (a : Profile ν u) (b : Profile ν v) :
    0 ≤ differenceEnergy ν u v := by
  rw [differenceEnergy, sub_nonneg, two_mul]
  apply le_of_tendsto_of_tendsto ((series_limit a b).add (series_limit a b))
    ((series_limit a a).add (series_limit b b))
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  have h := summable_term b u hs
  rw [← h.tsum_add h, ← (summable_term a u hs).tsum_add (summable_term b v hs)]
  exact (h.add h).tsum_le_tsum (term_bound ν u v s)
    ((summable_term a u hs).add (summable_term b v hs))

end Thermal.Stability.Rate
