/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this part of the Lean proof for the petal count manuscript.
-/
import StretchAiryUpperStep
import StretchAiryUpperWalk
import StretchLower

/-!
# Every supersolution bounds the stage sum

The main result is `upper_of_super`: if `f` is a strict positive supersolution of `f'' - x f` for
the growth rate `lam`, then `PetalUpper.stageCount 0 1 n` is at most a constant times
`27 ^ n * n! * exp (-lam * airyScale * n ^ (1 / 3))`. A state with `t` pairs, `j` of them in the
current stage, and `p` open slots after `s` decisions has the potential
`exp (3 / 4 * lam * L) * f ((j + p) / L) * exp (-(j * p) / (4 * (t + 1)))`, where
`L = (4 * (s + 1)) ^ (1 / 3)`. The last factor turns the weight of a step, which depends on `j`,
into its average over a stage, which depends only on `j + p`.
-/

namespace Stretched.AiryUpper

open Real

/-! ## The length scale -/

/-- The length scale `(4 * (s + 1)) ^ (1 / 3)` of the queue width after `s` decisions. -/
noncomputable def scale (s : ℕ) : ℝ := (4 * ((s : ℝ) + 1)) ^ ((1 : ℝ) / 3)

theorem scale_cube (s : ℕ) : scale s ^ 3 = 4 * ((s : ℝ) + 1) :=
  StretchLower.cube_rpow (by positivity)

theorem scale_pos (s : ℕ) : 0 < scale s := by
  unfold scale
  positivity

theorem scale_mono {s t : ℕ} (h : s ≤ t) : scale s ≤ scale t := by
  unfold scale
  gcongr

/-- The length scale is unbounded. -/
theorem exists_le_scale (K : ℝ) : ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → K ≤ scale s := by
  obtain ⟨s₀, h⟩ := exists_nat_ge (|K| ^ 3)
  refine ⟨s₀, fun s hs => (le_abs_self K).trans ?_⟩
  refine le_of_pow_le_pow_left₀ (three_ne_zero) (scale_pos s).le ?_
  rw [scale_cube]
  have : (s₀ : ℝ) ≤ s := by exact_mod_cast hs
  linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]

/-- Over `v` steps the length scale grows by at most `(4 * v) ^ (1 / 3)`, which is small against
`v` up to a constant. -/
theorem scale_add_le {b : ℝ} (hb : 0 ≤ b) (s v : ℕ) :
    b * scale (s + v) ≤ b * scale s + v / 5 + b * (20 * b + 1) := by
  obtain ⟨d, hd⟩ : ∃ d, d = scale (s + v) - scale s := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := hd ▸ sub_nonneg.mpr (scale_mono (Nat.le_add_right s v))
  have hs := scale_pos s
  have h1 := scale_cube s
  have h2 := scale_cube (s + v)
  have e : scale (s + v) = scale s + d := by linarith
  rw [e] at h2 ⊢
  push_cast at h2
  have h3 : d ^ 3 ≤ 4 * v := by
    have : 0 ≤ 3 * scale s * d * (scale s + d) := by positivity
    linarith
  have h4 : b * d ≤ d ^ 3 / 20 + b * (20 * b + 1) := by
    rcases le_total d (20 * b + 1) with h5 | h5
    · have : 0 ≤ d ^ 3 / 20 := by positivity
      linarith [mul_le_mul_of_nonneg_left h5 hb]
    · have h6 : 20 * b ≤ d ^ 2 := by nlinarith
      have h7 : 0 ≤ b * (20 * b + 1) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h6 hd0]
  linarith

/-- The length scale after all `3 * n + 1` decisions gives the constant `airyScale`. -/
theorem airyScale_le (n : ℕ) :
    airyScale * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ 3 / 4 * scale (3 * n + 1) := by
  have h : airyScale * (n : ℝ) ^ ((1 : ℝ) / 3) = 3 / 4 * (12 * (n : ℝ)) ^ ((1 : ℝ) / 3) := by
    have h64 : (64 : ℝ) ^ ((1 : ℝ) / 3) = 4 := by
      rw [show (64 : ℝ) = 4 ^ (3 : ℝ) by norm_num, ← rpow_mul (by norm_num)]
      norm_num
    rw [airyScale, mul_assoc, ← mul_rpow (by norm_num) (Nat.cast_nonneg n),
      show 12 * (n : ℝ) = 64 * (3 / 16 * n) by ring,
      mul_rpow (x := 64) (by norm_num) (by positivity), h64]
    ring
  rw [h]
  refine mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) ?_ (by norm_num)) (by norm_num)
  push_cast
  linarith

/-! ## The potential -/

/-- The potential of a state after `s` decisions with `t` pairs, of which `j` are in the current
stage, and `p` open slots. -/
noncomputable def potential (lam : ℝ) (f : ℝ → ℝ) (s t j p : ℕ) : ℝ :=
  exp (3 / 4 * lam * scale s) *
    (f (((j : ℝ) + p) / scale s) * exp (-((j : ℝ) * p / (4 * ((t : ℝ) + 1)))))

/-- The mean of the potential after one step is the mean of `f` with the corrected weights. -/
theorem potential_mean (lam : ℝ) (f : ℝ → ℝ) (s t j p : ℕ) :
    2 / 3 * potential lam f (s + 1) t j p + 1 / 3 * ((1 - ((j : ℝ) + 1) / (2 * ((t : ℝ) + 1))) *
        potential lam f (s + 1) (t + 1) (j + 1) (p + 2)) =
      exp (3 / 4 * lam * scale s) * exp (-((j : ℝ) * (p + 1 : ℝ) / (4 * ((t : ℝ) + 1)))) *
        (exp (3 / 4 * lam * (scale (s + 1) - scale s)) *
          mean f (scale (s + 1)) j (p + 1) (t + 1)) := by
  have hT : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have e1 : exp (-((j : ℝ) * p / (4 * ((t : ℝ) + 1)))) =
      exp (-((j : ℝ) * (p + 1 : ℝ) / (4 * ((t : ℝ) + 1)))) * exp (j / (4 * ((t : ℝ) + 1))) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  have e2 : exp (-(((j : ℝ) + 1) * (p + 2) / (4 * ((t : ℝ) + 1 + 1)))) =
      exp (-((j : ℝ) * (p + 1 : ℝ) / (4 * ((t : ℝ) + 1)))) *
        exp (-rise j (p + 1) ((t : ℝ) + 1)) := by
    rw [← exp_add, rise_eq hT]
    congr 1
    ring
  have e3 : exp (3 / 4 * lam * scale (s + 1)) =
      exp (3 / 4 * lam * scale s) * exp (3 / 4 * lam * (scale (s + 1) - scale s)) := by
    rw [← exp_add]
    congr 1
    ring
  unfold potential mean
  push_cast
  rw [e1, e2, e3, show (j : ℝ) + (p + 1) - 1 = j + p by ring,
    show (j : ℝ) + 1 + (p + 2) = j + (p + 1) + 2 by ring]
  ring

/-- The potential at the end of the walk pays for the factor `(2/3) ^ v` of the last state. -/
theorem potential_end {lam m : ℝ} (hlam : 0 < lam) (hm : 0 < m) {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, 0 ≤ x → m ≤ f x) {n s j p : ℕ} (h : s + (j + p) = 3 * n + 1) :
    (2 / 3 : ℝ) ^ (j + p) * (m * exp (3 / 4 * lam * scale (3 * n + 1)) *
      exp (-(3 / 4 * lam * (20 * (3 / 4 * lam) + 1)))) ≤ potential lam f s n j p := by
  obtain ⟨v, hv⟩ : ∃ v, v = j + p := ⟨_, rfl⟩
  have hvr : (v : ℝ) = j + p := by rw [hv]; push_cast; ring
  have h1 : (2 / 3 : ℝ) ^ v ≤ exp (-(2 / 5) * v) := by
    rw [mul_comm, exp_natCast_mul]
    gcongr
    rw [exp_neg, ← inv_div]
    apply inv_anti₀ (exp_pos _)
    have h2 := exp_bound' (x := 2 / 5) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h2
    linarith
  have h2 := scale_add_le (b := 3 / 4 * lam) (by positivity) s v
  rw [hv, h, ← hv] at h2
  have h3 : (j : ℝ) * p / (4 * ((n : ℝ) + 1)) ≤ 3 / 16 * v := by
    rw [div_le_iff₀ (by positivity)]
    have h4 : (j : ℝ) * p ≤ (v : ℝ) ^ 2 / 4 := by rw [hvr]; nlinarith [sq_nonneg ((j : ℝ) - p)]
    have h5 : (v : ℝ) ≤ 3 * (n + 1) := by
      have : v ≤ 3 * (n + 1) := by omega
      exact_mod_cast this
    nlinarith [mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) v)]
  have hf' : m ≤ f (((j : ℝ) + p) / scale s) := hf _ (div_nonneg (by positivity) (scale_pos s).le)
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  rw [← hv]
  calc _ ≤ exp (-(2 / 5) * v) * (m * exp (3 / 4 * lam * scale (3 * n + 1)) *
        exp (-(3 / 4 * lam * (20 * (3 / 4 * lam) + 1)))) := by gcongr
    _ = m * exp (-(2 / 5) * v + 3 / 4 * lam * scale (3 * n + 1) +
        -(3 / 4 * lam * (20 * (3 / 4 * lam) + 1))) := by
        rw [exp_add, exp_add]
        ring
    _ ≤ m * exp (3 / 4 * lam * scale s + -((j : ℝ) * p / (4 * ((n : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hm.le
    _ = exp (3 / 4 * lam * scale s) * (m * exp (-((j : ℝ) * p / (4 * ((n : ℝ) + 1))))) := by
        rw [exp_add]
        ring
    _ ≤ _ := by
        unfold potential
        gcongr

end Stretched.AiryUpper

/-! ## The conclusion -/

namespace Stretched

open Real AiryUpper

/-- **Upper bound from a supersolution.** If `f` is a strict positive supersolution for the growth
rate `lam`, then the weighted number of stage encodings of `n` pairs is at most a constant times
`27 ^ n * n! * exp (-lam * airyScale * n ^ (1 / 3))`, for every `n`. -/
theorem upper_of_super {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ} (h : Super lam f) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (PetalUpper.stageCount 0 1 n : ℝ) ≤
      C * 27 ^ n * n.factorial * Real.exp (-lam * airyScale * (n : ℝ) ^ ((1 : ℝ) / 3)) := by
  obtain ⟨m, -, -, M, hm, -, -, hf, -⟩ := super_constants h
  have hM : 0 < M := hm.trans_le ((hf 0 le_rfl).1.trans (hf 0 le_rfl).2)
  obtain ⟨K, hK⟩ := super_step hlam h
  obtain ⟨s₀, hs₀⟩ := exists_le_scale K
  -- before step `s₀` the potential is replaced by the constant `B`
  obtain ⟨B, hB⟩ : ∃ B, B = exp (3 / 4 * lam * scale s₀) * M := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  have hx (s j p : ℕ) : 0 ≤ ((j : ℝ) + p) / scale s :=
    div_nonneg (by positivity) (scale_pos s).le
  have hpot0 (s t j p : ℕ) : 0 ≤ potential lam f s t j p :=
    mul_nonneg (exp_pos _).le (mul_nonneg (hm.le.trans (hf _ (hx s j p)).1) (exp_pos _).le)
  have hpotB {s : ℕ} (hs : s ≤ s₀) (t j p : ℕ) : potential lam f s t j p ≤ B := by
    have h1 : exp (-((j : ℝ) * p / (4 * ((t : ℝ) + 1)))) ≤ 1 := by
      rw [exp_le_one_iff, neg_nonpos]
      positivity
    have h2 := (hf _ (hx s j p)).2
    calc _ ≤ exp (3 / 4 * lam * scale s₀) * (M * 1) := by
          unfold potential
          gcongr
          · exact mul_nonneg (hm.le.trans (hf _ (hx s j p)).1) (exp_pos _).le
          · exact scale_mono hs
      _ = B := by rw [hB, mul_one]
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = exp (-(3 / 4 * lam * (20 * (3 / 4 * lam) + 1))) := ⟨_, rfl⟩
  have hc0 : 0 < c₁ := hc₁ ▸ exp_pos _
  refine ⟨3 / 2 * B / (m * c₁), by positivity, fun n => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A, A = exp (3 / 4 * lam * scale (3 * n + 1)) := ⟨_, rfl⟩
  have hA0 : 0 < A := hA ▸ exp_pos _
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℕ → ℕ → ℕ → ℝ,
      Φ = fun s t j p => if s < s₀ then B else potential lam f s t j p := ⟨_, rfl⟩
  have hΦB {s : ℕ} (hs : s ≤ s₀) (t j p : ℕ) : Φ s t j p ≤ B := by
    rw [hΦ]
    dsimp only
    split_ifs
    exacts [le_rfl, hpotB hs t j p]
  have hΦp (s t j p : ℕ) : potential lam f s t j p ≤ Φ s t j p := by
    rw [hΦ]
    dsimp only
    split_ifs with hs
    exacts [hpotB hs.le t j p, le_rfl]
  have hstep (s t j p : ℕ) (e : s + (j + (p + 1)) = 3 * t + 1) (hj : j ≤ t) :
      2 / 3 * Φ (s + 1) t j p + 1 / 3 * ((1 - ((j : ℝ) + 1) / (2 * ((t : ℝ) + 1))) *
        Φ (s + 1) (t + 1) (j + 1) (p + 2)) ≤ Φ s t j (p + 1) := by
    have hj' : (j : ℝ) + 1 ≤ t + 1 := by exact_mod_cast Nat.succ_le_succ hj
    rcases lt_or_ge s s₀ with hs | hs
    · have e1 : Φ s t j (p + 1) = B := by rw [hΦ]; exact ite_eq_left hs
      have w0 : 0 ≤ ((j : ℝ) + 1) / (2 * ((t : ℝ) + 1)) := by positivity
      have w1 : ((j : ℝ) + 1) / (2 * ((t : ℝ) + 1)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have b1 := hΦB (Nat.succ_le_of_lt hs) t j p
      have b2 := mul_le_mul_of_nonneg_left (hΦB (Nat.succ_le_of_lt hs) (t + 1) (j + 1) (p + 2))
        (sub_nonneg.mpr w1)
      rw [e1]
      nlinarith [mul_nonneg w0 hB0.le]
    · have e1 (t j p : ℕ) : Φ (s + 1) t j p = potential lam f (s + 1) t j p := by
        rw [hΦ]
        exact ite_eq_right (by omega)
      have e2 : Φ s t j (p + 1) = potential lam f s t j (p + 1) := by
        rw [hΦ]
        exact ite_eq_right (by omega)
      have hsv : (s : ℝ) + (j + (p + 1)) = 3 * t + 1 := by exact_mod_cast e
      have key := hK (scale s) (scale (s + 1)) j (p + 1) (t + 1) (hs₀ s hs)
        (scale_mono (Nat.le_succ s)) (by rw [scale_cube, scale_cube]; push_cast; ring)
        (Nat.cast_nonneg j) (by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]) hj'
        (by rw [scale_cube]; push_cast; linarith)
      rw [e1, e1, e2, potential_mean]
      calc _ ≤ exp (3 / 4 * lam * scale s) *
            exp (-((j : ℝ) * (p + 1 : ℝ) / (4 * ((t : ℝ) + 1)))) *
              f (((j : ℝ) + (p + 1)) / scale s) := by gcongr
        _ = _ := by
            unfold potential
            push_cast
            ring
  have main := refined_le_of_super (n := n) (Ψ := fun s t j p => Φ s t j p / (m * A * c₁))
    (fun s t j p => div_nonneg ((hpot0 s t j p).trans (hΦp s t j p)) (by positivity))
    (fun s t j => by
      have : potential lam f s t 0 j = potential lam f s t j 0 := by simp [potential]
      simp only [hΦ, this])
    (fun s j p e => by
      rw [le_div_iff₀ (by positivity), hA, hc₁]
      exact (potential_end hlam hm (fun x hx => (hf x hx).1) e).trans (hΦp s n j p))
    (fun s t j p e hj => by
      refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right (hstep s t j p e hj)
        (show 0 ≤ m * A * c₁ by positivity))
      ring)
    0 0 1 n 0 (by omega) (by omega)
  rw [StretchLower.refined_start] at main
  have hexp : A⁻¹ ≤ exp (-lam * airyScale * (n : ℝ) ^ ((1 : ℝ) / 3)) := by
    rw [hA, ← exp_neg]
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left (airyScale_le n) hlam.le]
  calc _ ≤ 27 ^ n * ((n.factorial : ℝ) / (0 + 0 : ℕ).factorial) * (3 / 2) ^ (0 + 1) *
        (Φ 0 (0 + 0) 0 1 / (m * A * c₁)) := main
    _ ≤ 27 ^ n * ((n.factorial : ℝ) / (0 + 0 : ℕ).factorial) * (3 / 2) ^ (0 + 1) *
        (B / (m * A * c₁)) := by
        gcongr
        exact hΦB (Nat.zero_le _) _ _ _
    _ = 3 / 2 * B / (m * c₁) * 27 ^ n * n.factorial * A⁻¹ := by
        norm_num [Nat.factorial]
        field_simp
    _ ≤ _ := by gcongr

end Stretched
