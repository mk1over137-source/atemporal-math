/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LatticeResidueFourier
import Mathlib.Analysis.SumIntegralComparisons

/-! # Summing a stretched exponential over the nonzero characters -/

open MeasureTheory Filter Topology Finset
open scoped Real
namespace LatticeLimit
noncomputable section

variable {a c C T : ℝ} {q : ℕ} [NeZero q]

/-- Summability on the signed frequency lattice follows from the same
continuous envelope as the local limit theorem. -/
theorem summable_residue (ha : 0 < a) (hc : 0 < c) :
    Summable (fun j : ℤ => Real.exp (-c * ‖(j : ℝ)‖ ^ a)) := by
  let f (x : ℝ) := Real.exp (-c * ‖x‖ ^ a)
  have hi : Integrable f := by simpa [f] using integrable_envelope ha hc 1 0
  have hm : AntitoneOn f (Set.Ici 0) := by
    intro x hx y hy h
    have hxy : ‖x‖ ≤ ‖y‖ := by
      rwa [Real.norm_of_nonneg hx,Real.norm_of_nonneg hy]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (Real.rpow_le_rpow (norm_nonneg _) hxy ha.le) (neg_nonpos.mpr hc.le))
  have hs := hm.summable_of_integrableOn_Ioi_zero hi.integrableOn
    (fun _ _ => (Real.exp_pos _).le)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa only [Int.cast_natCast,Int.cast_neg,norm_neg] using hs

theorem Decay.constant_nonneg {μ : ProbabilityMeasure ℤ}
    (hd : Decay μ T a c C) (hT : 0 ≤ T) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hd 0 (by rw [abs_zero]; positivity)))
    (Real.exp_pos _)

private theorem split_frequency {d j : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hd : 1 ≤ d) (hj : 1 ≤ |j|) :
    Real.exp (-c * ‖j * d‖ ^ a) ≤
      Real.exp (-(c/2) * d ^ a) * Real.exp (-(c/2) * ‖j‖ ^ a) := by
  have hd' := zero_le_one.trans hd
  rw [←Real.exp_add,Real.exp_le_exp,norm_mul,Real.norm_of_nonneg hd',Real.norm_eq_abs]
  have h₁ := Real.rpow_le_rpow hd' (le_mul_of_one_le_left hd' hj) ha
  have h₂ := Real.rpow_le_rpow (abs_nonneg j) (le_mul_of_one_le_right (abs_nonneg j) hd) ha
  linarith only [mul_le_mul_of_nonneg_left h₁ hc,mul_le_mul_of_nonneg_left h₂ hc]

/-- The prefactor depends only on the decay data, uniformly in the
integer law, scale, modulus and chosen residue. -/
def residueCost (a c C : ℝ) : ℝ := C * ∑' j : ℤ, Real.exp (-(c/2) * ‖(j : ℝ)‖ ^ a)

/-- Relative error bound of the residues paragraph, for every positive
modulus up to T. This does not require convergence of the integer laws. -/
theorem Decay.residue {μ : ProbabilityMeasure ℤ}
    (hd : Decay μ T a c C) (ha : 0 < a) (hc : 0 < c) (hq : (q : ℝ) ≤ T) (u : ℤ) :
    |(q : ℝ) * (μ : Measure ℤ).real {k | u ≡ k [ZMOD (q : ℤ)]} - 1| ≤
      residueCost a c C * Real.exp (-(c/2) * (T / q) ^ a) := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hT := hq'.trans_le hq
  have hC := hd.constant_nonneg hT.le
  let e (j : ℤ) := Real.exp (-(c/2) * ‖(j:ℝ)‖ ^ a)
  let E := Real.exp (-(c/2) * (T / q) ^ a)
  let s := (univ : Finset (ZMod q)).erase 0
  have hi : ∑ j ∈ s, e j.valMinAbs ≤ ∑' i, e i := by
    rw [←sum_image ZMod.injective_valMinAbs.injOn]
    exact (summable_residue ha (half_pos hc)).sum_le_tsum _ (fun _ _ => (Real.exp_pos _).le)
  apply (residue_error μ T u).trans
  calc
    _ ≤ ∑ j ∈ s, C * E * e j.valMinAbs := by
      refine sum_le_sum fun j hj => (hd _ (residueFreq_le hT.le j)).trans ?_
      have hm := (ZMod.valMinAbs_eq_zero j).not.mpr (mem_erase.mp hj).1
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (split_frequency ha.le hc.le
        ((one_le_div hq').mpr hq) (by exact_mod_cast Int.one_le_abs hm)) hC
    _ = C * E * ∑ j ∈ s, e j.valMinAbs := (mul_sum _ _ _).symm
    _ ≤ C * E * ∑' i, e i := mul_le_mul_of_nonneg_left hi (by unfold E; positivity)
    _ = _ := by unfold e E residueCost; ring

/-- Uniform relative error tends to zero whenever q/T tends to zero through
positive ratios. Indexing by an arbitrary filter allows moving laws and
subsequences. -/
theorem subcritical {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure ℤ}
    {T : ι → ℝ} {q : ι → ℕ} (ha : 0 < a) (hc : 0 < c)
    (hd : ∀ᶠ i in l, Decay (μ i) (T i) a c C)
    (hr : Tendsto (fun i => (q i : ℝ) / T i) l (𝓝[>] 0)) :
    TendstoUniformly
      (fun i u => (q i : ℝ) * (μ i : Measure ℤ).real {k | u ≡ k [ZMOD (q i : ℤ)]})
      (fun _ : ℤ => (1 : ℝ)) l := by
  have h : Tendsto (fun i => T i / (q i : ℝ)) l atTop := by
    exact hr.inv_tendsto_nhdsGT_zero.congr' (Eventually.of_forall fun i => inv_div _ _)
  have hl : Tendsto (fun i => residueCost a c C *
      Real.exp (-(c/2) * (T i / q i) ^ a)) l (𝓝 0) := by
    have hx := ((tendsto_rpow_atTop ha).comp h).const_mul_atTop_of_neg
      (neg_neg_of_pos (half_pos hc))
    simpa only [Function.comp_def,mul_zero] using
      (Real.tendsto_exp_atBot.comp hx).const_mul (residueCost a c C)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hd,h.eventually (eventually_ge_atTop 1),hl.eventually (gt_mem_nhds hε)]
    with i hi hm hb u
  have : NeZero (q i) := ⟨fun hz => by norm_num [hz] at hm⟩
  have ht := (one_le_div (Nat.cast_pos.mpr (NeZero.pos (q i)))).mp hm
  rw [Real.dist_eq,abs_sub_comm]
  exact (hi.residue ha hc ht u).trans_lt hb

end
end LatticeLimit
