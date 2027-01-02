/-
Copyright (c) 2026 Mohan Kolli. Released under the Apache License 2.0.
Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Developed with OpenAI Codex.
Modified for the Lean module system with OpenAI Codex in 2027.
-/
module

public import Thermal.StabCompactKernel

@[expose] public section

/-!
# Logarithmic energy outside the diagonal

We replace the kernel by a continuous truncation. The error is bounded by
a multiple of the entropy depending only on the cutoff radius and the mass
in short arcs. The estimate requires no uniform entropy bound.
-/

open MeasureTheory Real Set Filter Topology

noncomputable section

namespace Thermal.Stability.Cutoff

open Poisson

variable {ν : Measure Circle} [ν.IsHaarMeasure] {ρ : Circle → ℝ} {b c r : ℝ}

/-- Mass on the circle within chord distance r of x. -/
def localMass (ν : Measure Circle) (ρ : Circle → ℝ) (r : ℝ) (x : Circle) : ℝ :=
  ∫ y, if dist x y < r then ρ y else 0 ∂ν

omit [ν.IsHaarMeasure] in
theorem local_integrable (hi : Integrable ρ ν) (r : ℝ) (x : Circle) :
    Integrable (fun y => if dist x y < r then ρ y else 0) ν :=
  hi.indicator (s := {y | dist x y < r}) (measurableSet_lt (by fun_prop) measurable_const)

private def major (c r : ℝ) (ρ : Circle → ℝ) (z : Circle × Circle) :=
  cover c r (ρ z.1) (ρ z.2) (dist z.1 z.2)

private theorem row (hi : Integrable ρ ν) (x : Circle) (c r : ℝ) :
    Integrable (fun y => major c r ρ (x,y)) ν ∧
      (∫ y, major c r ρ (x,y) ∂ν) =
        phi c (ρ x) * (16 * c * √r * chordMass ν + 2 * localMass ν ρ r x) := by
  have hs := (singular_integrable ν x).const_mul (16 * c * √r)
  have ht := (local_integrable hi r x).const_mul 2
  refine ⟨(hs.add ht).const_mul (phi c (ρ x)), ?_⟩
  simp only [major, cover, integral_const_mul, integral_add hs ht, integral_singular,
    chordMass, localMass]

private theorem major_measurable (hρ : Measurable ρ) (c r : ℝ) :
    Measurable (major c r ρ) := by
  have h1 : Measurable (fun z : Circle × Circle => ρ z.1) := hρ.comp measurable_fst
  have h2 : Measurable (fun z : Circle × Circle => ρ z.2) := hρ.comp measurable_snd
  have hd : Measurable (fun z : Circle × Circle => dist z.1 z.2) := by fun_prop
  exact (((h1.mul (h1.div_const c).log).sub h1).add_const c).mul
    (((hd.pow_const (-(1 / 2 : ℝ))).const_mul (16 * c * √r)).add
      ((h2.ite (measurableSet_lt hd measurable_const) measurable_const).const_mul 2))

private theorem major_estimate (hi : Integrable ρ ν) (hρ : Measurable ρ)
    (hc : 0 < c) (h0 : ∀ x, 0 ≤ ρ x) (hg : Integrable (fun x => phi c (ρ x)) ν)
    (hb : ∀ x, localMass ν ρ r x ≤ b) :
    Integrable (major c r ρ) (ν.prod ν) ∧
      (∫ z, major c r ρ z ∂ν.prod ν) ≤
      (∫ x, phi c (ρ x) ∂ν) * (16 * c * √r * chordMass ν + 2 * b) := by
  let f := major c r ρ
  have hf : Measurable f := major_measurable hρ c r
  have hle (x) : (∫ y, f (x,y) ∂ν) ≤
      phi c (ρ x) * (16 * c * √r * chordMass ν + 2 * b) := by
    rw [(row hi x c r).2]
    gcongr
    · exact phi_nonneg (h0 _) hc
    · exact hb x
  have hj := hg.mul_const (16 * c * √r * chordMass ν + 2 * b)
  have hfi : Integrable f (ν.prod ν) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun x => (row hi x c r).1, ?_⟩
    have hm : StronglyMeasurable (fun x => ∫ y, ‖f (x,y)‖ ∂ν) :=
      hf.norm.stronglyMeasurable.integral_prod_right
    apply hj.mono' hm.aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    have hn (y) : 0 ≤ f (x,y) := cover_nonneg hc (h0 x) (h0 y) dist_nonneg
    simp_rw [Real.norm_of_nonneg (hn _), Real.norm_of_nonneg (integral_nonneg hn)]
    exact hle x
  refine ⟨hfi, ?_⟩
  rw [integral_prod _ hfi, ← integral_mul_const]
  exact integral_mono hfi.integral_prod_left hj hle

/-- Kernel with the singularity cut off at chord distance r. -/
def trimmed (r : ℝ) (z : Circle × Circle) := -log (max r (dist z.1 z.2))

theorem continuous_trimmed (hr : 0 < r) : Continuous (trimmed r) := by
  unfold trimmed
  exact ((continuous_const.max (continuous_fst.dist continuous_snd)).log
    fun _ => (lt_of_lt_of_le hr (le_max_left _ _)).ne').neg

private theorem trimmed_integrable (hi : Integrable ρ ν) (c : ℝ) (hr : 0 < r) :
    Integrable (fun z : Circle × Circle => (ρ z.1 - c) * (ρ z.2 - c) * trimmed r z)
      (ν.prod ν) := by
  have h := continuous_trimmed hr
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  have hw := hi.sub (integrable_const c)
  exact (hw.mul_prod hw).mul_bdd h.aestronglyMeasurable
    (ae_of_all _ fun z => hC z (mem_univ _))

private theorem dist_pos_ae (ν : Measure Circle) [ν.IsHaarMeasure] :
    ∀ᵐ z ∂ν.prod ν, 0 < dist z.1 z.2 := by
  let _ := Weighted.haar_nullSingleton ν
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const (by fun_prop))).mpr
  exact ae_of_all _ fun x => (ν.ae_ne x).mono fun _ hy => dist_pos.mpr (Ne.symm hy)

/-- Error of the continuous truncation in terms of the entropy and the
largest mass in a radius r arc. -/
theorem energy_bound (hρ : Measurable ρ) (hi : Integrable ρ ν) (h0 : ∀ z, 0 ≤ ρ z)
    (hS : Integrable (fun z => ρ z * log (ρ z)) ν) (hc : 0 < c) (hr : 0 < r)
    (hg : Integrable (fun x => phi c (ρ x)) ν) (hb : ∀ x, localMass ν ρ r x ≤ b) :
    |(∫ x, ρ x * circlePotential ν ρ x ∂ν) -
      (∫ x, ∫ y, (ρ x - c) * (ρ y - c) * trimmed r (x,y) ∂ν ∂ν)| ≤
      2 * ((∫ x, phi c (ρ x) ∂ν) * (16 * c * √r * chordMass ν + 2 * b)) := by
  let R (z : Circle × Circle) := (ρ z.1 - c) * (ρ z.2 - c) * -log (dist z.1 z.2)
  let T (z : Circle × Circle) := (ρ z.1 - c) * (ρ z.2 - c) * trimmed r z
  let H := major c r ρ
  obtain ⟨hiH, hH⟩ := major_estimate hi hρ hc h0 hg hb
  have hiT : Integrable T (ν.prod ν) := trimmed_integrable hi c hr
  have hiH' : Integrable (fun z => H z + H z.swap) (ν.prod ν) := hiH.add hiH.swap
  have hae : ∀ᵐ z ∂ν.prod ν, ‖R z - T z‖ ≤ H z + H z.swap := by
    filter_upwards [dist_pos_ae ν] with z hz
    simp only [R, T, H, major, trimmed, ← mul_sub, norm_mul, Real.norm_eq_abs, Prod.fst_swap,
      Prod.snd_swap, dist_comm z.2 z.1]
    exact log_split (h0 _) (h0 _) hc hz
  have hR : Integrable R (ν.prod ν) := by
    have hRm : Measurable R := by unfold R; fun_prop
    have hRT := hiH'.mono' (hRm.aestronglyMeasurable.sub hiT.aestronglyMeasurable) hae
    simpa only [sub_add_cancel] using hRT.add hiT
  rw [centred_energy hρ hi h0 hS c, ← integral_prod R hR, ← integral_prod T hiT,
    ← integral_sub hR hiT, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hiH' hae).trans ?_
  have hs : Integrable (fun z => H z.swap) (ν.prod ν) := hiH.swap
  rw [integral_add hiH hs, integral_prod_swap, two_mul]
  exact add_le_add hH hH

end Thermal.Stability.Cutoff
