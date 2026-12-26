/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this part of the Lean proof for the petal count manuscript.
-/
import StretchAiryLower
import StretchAiryTest
import StretchAiryUpper
import StretchAltSharp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The exact constant of the stretched exponential

The number `F (2n+1)` of cancellable permutations of `2n+1` entries satisfies
`log (F (2n+1) / (27^n n!)) ~ K a n^{1/3}`, where `a` is the largest zero of the Airy function and
`K = 3 (3/16)^{1/3}` is `airyScale`. The proof first treats the stage sum `stageCount 0 1 n`.
Supersolutions built from the Airy function bound it from above with every rate `lam < -a`, and
subsolutions bound it from below with every rate `lam > -a`. The numbers `L n` and `F (2n+1)`
agree with the stage sum up to a power of `2n+1`, which does not change the limit.
-/

namespace Stretched

open Filter Topology PetalCyclic PetalUpper Real

/-! ## Limits on the scale `n^{1/3}` -/

/-- The scale `n^{1/3}` is unbounded. -/
theorem tendsto_cbrt : Tendsto (fun n : ℕ => (n:ℝ)^((1:ℝ)/3)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

/-- A power of `2n+1` is invisible on the scale `exp (n^{1/3})`. -/
theorem tendsto_log_div_cbrt :
    Tendsto (fun n : ℕ => log (2*n+1) / (n:ℝ)^((1:ℝ)/3)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => log 3 / (n:ℝ)^((1:ℝ)/3)) atTop (𝓝 0) :=
    tendsto_cbrt.const_div_atTop _
  have h₂ : Tendsto (fun n : ℕ => log n / (n:ℝ)^((1:ℝ)/3)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have h₃ := h₁.add h₂
  rw [add_zero] at h₃
  refine squeeze_zero' (.of_forall fun n => ?_) ?_ h₃
  · exact div_nonneg (log_nonneg (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [← add_div, ← log_mul (by norm_num) (by positivity)]
    gcongr
    linarith

/-- Two sequences that agree up to a power of `2n+1` have the same stretched exponential rate. -/
theorem tendsto_of_agree {X Y : ℕ → ℝ} {l β γ : ℝ} (hX : ∀ n, 0 < X n)
    (h₁ : ∀ n : ℕ, (2*n+1 : ℝ)^β * X n ≤ Y n) (h₂ : ∀ n : ℕ, Y n ≤ (2*n+1 : ℝ)^γ * X n)
    (h : Tendsto (fun n : ℕ => log (X n / (27^n * n.factorial)) / (n:ℝ)^((1:ℝ)/3))
      atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => log (Y n / (27^n * n.factorial)) / (n:ℝ)^((1:ℝ)/3)) atTop (𝓝 l) := by
  have shift (b : ℝ) : Tendsto (fun n : ℕ => log ((2*n+1 : ℝ)^b * X n / (27^n * n.factorial)) /
      (n:ℝ)^((1:ℝ)/3)) atTop (𝓝 l) := by
    have := (tendsto_log_div_cbrt.const_mul b).add h
    rw [mul_zero, zero_add] at this
    refine this.congr fun n => ?_
    have hN : (0:ℝ) < 2*n+1 := by positivity
    have hq : X n / (27^n * n.factorial) ≠ 0 := (div_pos (hX n) (by positivity)).ne'
    rw [mul_div_assoc (_ ^ b), log_mul (rpow_pos_of_pos hN b).ne' hq, log_rpow hN, add_div,
      mul_div_assoc]
  have pos (b : ℝ) (n : ℕ) : 0 < (2*n+1 : ℝ)^b * X n := mul_pos (by positivity) (hX n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (shift β) (shift γ) (fun n => ?_) fun n => ?_
  · have := pos β n
    dsimp only
    gcongr
    exact h₁ n
  · have := (pos β n).trans_le (h₁ n)
    dsimp only
    gcongr
    exact h₂ n

/-! ## The stage sum -/

/-- The stage sum is positive. -/
theorem stageCount_pos (n : ℕ) : (0:ℝ) < stageCount 0 1 n :=
  lt_of_lt_of_le (by positivity) (StretchLower.stageCount_lower_explicit n)

/-- A supersolution for the rate `lam` bounds the rate of the stage sum from above. -/
theorem eventually_lt_of_super {lam b : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ} (hf : Super lam f)
    (hb : -lam * airyScale < b) :
    ∀ᶠ n : ℕ in atTop, log (stageCount 0 1 n / (27^n * n.factorial)) / (n:ℝ)^((1:ℝ)/3) < b := by
  obtain ⟨C, hC, h⟩ := upper_of_super hlam hf
  have lim : Tendsto (fun n : ℕ => log C / (n:ℝ)^((1:ℝ)/3)) atTop (𝓝 0) :=
    tendsto_cbrt.const_div_atTop _
  filter_upwards [lim.eventually_lt_const (sub_pos.mpr hb), eventually_gt_atTop 0] with n hn h0
  have hx : (0:ℝ) < (n:ℝ)^((1:ℝ)/3) := rpow_pos_of_pos (by exact_mod_cast h0) _
  rw [div_lt_iff₀ hx] at hn ⊢
  calc
    _ ≤ log (C * exp (-lam * airyScale * (n:ℝ)^((1:ℝ)/3))) := by
      refine log_le_log (div_pos (stageCount_pos n) (by positivity)) ?_
      rw [div_le_iff₀ (by positivity)]
      linarith [h n]
    _ = log C + -lam * airyScale * (n:ℝ)^((1:ℝ)/3) := by
      rw [log_mul hC.ne' (exp_pos _).ne', log_exp]
    _ < _ := by linarith

/-- A subsolution for the rate `lam` bounds the rate of the stage sum from below. -/
theorem eventually_gt_of_sub {lam b : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ} (hg : Sub lam g)
    (hb : b < -lam * airyScale) :
    ∀ᶠ n : ℕ in atTop, b < log (stageCount 0 1 n / (27^n * n.factorial)) / (n:ℝ)^((1:ℝ)/3) := by
  have hK := Lower.airyScale_pos
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (-lam * airyScale - b) / (2 * airyScale) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ div_pos (by linarith) (by positivity)
  have hεb : b < -(lam + ε) * airyScale := by
    have : ε * airyScale = (-lam * airyScale - b) / 2 := by rw [hε]; field_simp
    linarith
  obtain ⟨c, hc, h⟩ := lower_of_sub hlam hg hε0
  have lim : Tendsto (fun n : ℕ => log c / (n:ℝ)^((1:ℝ)/3)) atTop (𝓝 0) :=
    tendsto_cbrt.const_div_atTop _
  filter_upwards [lim.eventually_const_lt (sub_neg.mpr hεb), eventually_gt_atTop 0] with n hn h0
  have hx : (0:ℝ) < (n:ℝ)^((1:ℝ)/3) := rpow_pos_of_pos (by exact_mod_cast h0) _
  rw [lt_div_iff₀ hx] at hn ⊢
  calc
    _ < log c + -(lam + ε) * airyScale * (n:ℝ)^((1:ℝ)/3) := by linarith
    _ = log (c * exp (-(lam + ε) * airyScale * (n:ℝ)^((1:ℝ)/3))) := by
      rw [log_mul hc.ne' (exp_pos _).ne', log_exp]
    _ ≤ _ := by
      refine log_le_log (by positivity) ?_
      rw [le_div_iff₀ (by positivity)]
      linarith [h n]

/-- The constant of the stretched exponential for the stage sum. -/
theorem airy_limit_stageCount {A : ℝ → ℝ} {a : ℝ} (h : IsAiry A a) :
    Tendsto (fun n : ℕ => Real.log ((stageCount 0 1 n : ℝ) / (27^n * n.factorial)) /
      (n:ℝ)^((1:ℝ)/3)) atTop (𝓝 (airyScale * a)) := by
  have hK := Lower.airyScale_pos
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨lam, h₁, h₂⟩ := exists_between (show -a < -b / airyScale by
      rw [lt_div_iff₀ hK]; linarith)
    rw [lt_div_iff₀ hK] at h₂
    obtain ⟨g, hg⟩ := sub_of_airy h h₁
    exact eventually_gt_of_sub ((neg_pos.mpr h.neg).trans h₁) hg (by linarith)
  · obtain ⟨lam, h₁, h₂⟩ := exists_between (show max 0 (-b / airyScale) < -a by
      rw [max_lt_iff, div_lt_iff₀ hK]; exact ⟨neg_pos.mpr h.neg, by linarith⟩)
    obtain ⟨h0, h₁⟩ := max_lt_iff.mp h₁
    rw [div_lt_iff₀ hK] at h₁
    obtain ⟨f, hf⟩ := super_of_airy h h0 h₂
    exact eventually_lt_of_super h0 hf (by linarith)

/-! ## Words and permutations -/

/-- The constant of the stretched exponential for the number `L n` of cancellable linear words
with `2n` entries. -/
theorem airy_limit_words {A : ℝ → ℝ} {a : ℝ} (h : IsAiry A a) :
    Tendsto (fun n : ℕ => Real.log ((L n : ℝ) / (27^n * n.factorial)) / (n:ℝ)^((1:ℝ)/3))
      atTop (𝓝 (airyScale * a)) :=
  tendsto_of_agree (γ := 0) stageCount_pos (fun n => (StretchAlt.counts_agree n).1.1)
    (fun n => by simpa using (StretchAlt.counts_agree n).1.2) (airy_limit_stageCount h)

/-- **The constant of the stretched exponential.** Let `a` be the zero in `IsAiry A a`, that is,
the largest zero of the Airy function. Mathlib does not define this function, see `isAiry_iff` and
`airy_unique`. The number `F (2n+1)` of cancellable permutations of `2n+1` entries satisfies
`log (F (2n+1) / (27^n n!)) / n^{1/3} → 3 (3/16)^{1/3} a`. -/
theorem airy_limit {A : ℝ → ℝ} {a : ℝ} (h : IsAiry A a) :
    Tendsto (fun n : ℕ => Real.log ((PetalCyclic.F (2*n+1) : ℝ) / (27^n * n.factorial)) /
      (n:ℝ)^((1:ℝ)/3)) atTop (𝓝 (airyScale * a)) :=
  tendsto_of_agree (γ := 2) stageCount_pos (fun n => (StretchAlt.counts_agree n).2.1)
    (fun n => by simpa using (StretchAlt.counts_agree n).2.2) (airy_limit_stageCount h)

/-- The factor `3 (3/16)^{1/3}` is `1.7170...`, because its cube is `81/16`. -/
theorem airyScale_bounds : 1.71707 < airyScale ∧ airyScale < 1.71708 := by
  have h : airyScale ^ 3 = 81/16 := by
    rw [airyScale, mul_pow, StretchLower.cube_rpow (by norm_num)]
    norm_num
  constructor
  · exact lt_of_pow_lt_pow_left₀ 3 Lower.airyScale_pos.le (by rw [h]; norm_num)
  · exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [h]; norm_num)

/-- The limit `3 (3/16)^{1/3} a` is `-4.0147`, rounded to four decimals. -/
theorem airy_constant_bounds {A : ℝ → ℝ} {a : ℝ} (h : IsAiry A a) :
    -4.01473 < airyScale * a ∧ airyScale * a < -4.01468 := by
  obtain ⟨h₁, h₂⟩ := airy_zero_bounds h
  obtain ⟨k₁, k₂⟩ := airyScale_bounds
  constructor <;> nlinarith

/-- The stretched exponential without hypotheses. Airy's equation has a solution `A` with a zero
`a = -2.3381...` that is positive and bounded to the right of `a`, and
`log (F (2n+1) / (27^n n!)) / n^{1/3}` tends to `3 (3/16)^{1/3} a`. By `airy_unique` the number
`a` does not depend on `A`. -/
theorem stretched_exponential : ∃ (A : ℝ → ℝ) (a : ℝ), IsAiry A a ∧
    -2.33811 < a ∧ a < -2.3381 ∧
    Tendsto (fun n : ℕ => Real.log ((PetalCyclic.F (2*n+1) : ℝ) / (27^n * n.factorial)) /
      (n:ℝ)^((1:ℝ)/3)) atTop (𝓝 (airyScale * a)) := by
  obtain ⟨A, a, h, -⟩ := exists_airy
  obtain ⟨h₁, h₂⟩ := airy_zero_bounds h
  exact ⟨A, a, h, h₁, h₂, airy_limit h⟩

end Stretched
