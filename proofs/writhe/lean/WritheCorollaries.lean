import WritheTheorems

/-!
# The laws of single invariants

Corollary 2 and the limit in Theorem 10. In a statement about `linkProb`, the three bound
variables stand for `M`, `ξ` and `λ`. The signature is `σ = ξ - λ` by `signature_eq`, the
statistic `S` is `4M - 6ξ` by `score_eq`, and seven times the prediction of Cerf and Stasiak is
`4M - 6ξ + 14λ` by `predicted_eq`.
-/

namespace Writhe

open Filter Topology

/-- `S = 7M + 3D`, seven times the predicted writhe averaged over orientations. -/
def score (w : Word) (s : Bool) : ℤ := 7 * selfSum w s + 3 * imbalance w

/-- `7 PWr = 7w + 3(W - B)`, where `w` is the writhe, the sum of all signs, and `W` and `B`
count the white and the black faces. -/
def predicted (w : Word) (s : Bool) : ℤ :=
  7 * ((crossings w s).map Crossing.sign).sum + 3 * ((whiteFaces w : ℤ) - blackFaces w)

theorem predicted_sum (w : Word) (s : Bool) :
    predicted w s = 7 * (selfSum w s + mixedSum w s) + 3 * imbalance w := by
  rw [predicted, faces_eq, writhe_sum]

theorem score_eq (w : Word) (s : Bool) (h : TwoComponents w) :
    score w s = 4 * selfSum w s - 6 * average w := by
  have := two_mul_average w s h
  rw [score]; linarith

theorem predicted_eq (w : Word) (s : Bool) (h : TwoComponents w) :
    predicted w s = 4 * selfSum w s - 6 * average w + 14 * linking w s := by
  have h1 := two_mul_average w s h
  have h2 := two_mul_linking w s h
  rw [predicted_sum]; linarith

/-- `S` is the average of the two predictions. -/
theorem score_average (w : Word) (h : TwoComponents w) (s : Bool) :
    2 * score w s = predicted w true + predicted w false := by
  have h1 := mixedSum_flip w h true
  rw [Bool.not_true] at h1
  rw [score, predicted_sum, predicted_sum, selfSum_flip w h s true, selfSum_flip w h false true, h1]
  ring

/-- In terms of the writhe and the signature, `7 PWr = 4w - 6σ`. -/
theorem predicted_signature (w : Word) (s : Bool) :
    predicted w s = 4 * (selfSum w s + mixedSum w s) - 6 * signature w s := by
  have h1 := two_mul_signature w s
  rw [predicted_sum]; linarith

/-- Corollary 2 for the signature. -/
theorem signature_local_limit (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ c ≥ N, ∀ s : ℤ, Odd s →
    |linkProb (fun _ X Λ => X - Λ = s) c
      - √(2 / (Real.pi * c)) * Real.exp (-s ^ 2 / (2 * c))| ≤ ε / √(c : ℝ) := by
  have hQ : (⟨0, 1 / 2, -1 / 2⟩ : Param).Q = 1 / 4 := by simp [Param.Q]; norm_num
  obtain ⟨N, hN⟩ := line_links 0 (1 / 2) (-1 / 2) 1 one_pos (fun r => by
      rw [one_mul, Param.gap]
      simp only
      rw [show 2 * (r * (-1 / 2)) = -r by ring, cis_sub_one_neg]
      linarith [norm_nonneg (cis (2 * (r * 0)) - 1),
        norm_nonneg (cis (r * (1 / 2) + r * (-1 / 2)) - 1)]) (by rw [hQ]; norm_num)
    (fun _ => {s : ℤ | Odd s}) (fun s _ X Λ => X - Λ = s) (fun s => (s : ℝ) / 2)
    (fun s _ X Λ => (X - Λ - s) / 2) (by
      intro c _ s hs M X Λ _ h2
      obtain ⟨k, rfl⟩ : Odd s := hs
      rw [Int.ModEq] at h2
      refine ⟨?_, by constructor <;> intro h <;> omega⟩
      have : 2 * ((X - Λ - (2 * k + 1)) / 2) = X - Λ - (2 * k + 1) := by omega
      have : (2 : ℝ) * ((X - Λ - (2 * k + 1)) / 2 : ℤ) = X - Λ - (2 * k + 1) := by
        exact_mod_cast this
      push_cast
      linarith) ε hε
  refine ⟨max N 1, fun c hc s hs => ?_⟩
  have h := hN c (le_of_max_le_left hc) s hs
  have hc0 : (0 : ℝ) < c := by
    exact_mod_cast (lt_of_lt_of_le one_pos (le_of_max_le_right hc) : 0 < c)
  have hπ := Real.pi_pos
  rw [hQ] at h
  convert h using 4
  · rw [one_div, ← Real.sqrt_inv]; congr 1; field_simp; norm_num
  · congr 1; field_simp; ring

/-- The signature takes only odd values. -/
theorem signature_odd (w : Word) (s : Bool) (h : TwoComponents w) : Odd (signature w s) := by
  have h1 := signature_eq w s h
  have h2 := linking_parity w s h
  rw [Int.ModEq] at h2
  rw [Int.odd_iff]; omega

/-- Corollary 2 for the linking number. -/
theorem linking_local_limit (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ c ≥ N, ∀ l : ℤ,
    |linkProb (fun _ _ Λ => Λ = l) c
      - √(3 / (4 * Real.pi * c)) * Real.exp (-(3 * l ^ 2) / (4 * c))| ≤ ε / √(c : ℝ) := by
  have hQ : (⟨0, 0, 1⟩ : Param).Q = 2 / 3 := by simp [Param.Q]
  obtain ⟨N, hN⟩ := line_links 0 0 1 1 one_pos (fun r => by
      rw [one_mul, Param.gap]
      simp only
      rw [show r * 0 + r * 1 = r by ring]
      linarith [norm_nonneg (cis (2 * (r * 0)) - 1), norm_nonneg (cis (2 * (r * 1)) - 1)])
    (by rw [hQ]; norm_num)
    (fun _ => Set.univ) (fun l _ _ Λ => Λ = l) (fun l : ℤ => (l : ℝ))
    (fun l _ _ Λ => Λ - l) (by
      intro c _ l _ M X Λ _ _
      exact ⟨by push_cast; ring, sub_eq_zero⟩) ε hε
  refine ⟨max N 1, fun c hc l => ?_⟩
  have h := hN c (le_of_max_le_left hc) l (Set.mem_univ _)
  have hc0 : (0 : ℝ) < c := by
    exact_mod_cast (lt_of_lt_of_le one_pos (le_of_max_le_right hc) : 0 < c)
  have hπ := Real.pi_pos
  rw [hQ] at h
  convert h using 4
  · rw [one_div, ← Real.sqrt_inv]; congr 1; field_simp; norm_num
  · congr 1; field_simp; ring

/-- Corollary 2 for the average signature. -/
theorem average_local_limit (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ c ≥ N, ∀ x : ℤ,
    |linkProb (fun _ X _ => X = x) c
      - √(3 / (2 * Real.pi * c)) * Real.exp (-(3 * x ^ 2) / (2 * c))| ≤ ε / √(c : ℝ) := by
  have hQ : (⟨0, 1, 0⟩ : Param).Q = 1 / 3 := by simp [Param.Q]
  obtain ⟨N, hN⟩ := line_links 0 1 0 1 one_pos (fun r => by
      rw [one_mul, Param.gap]
      simp only
      rw [show r * 1 + r * 0 = r by ring]
      linarith [norm_nonneg (cis (2 * (r * 0)) - 1)])
    (by rw [hQ]; norm_num)
    (fun _ => Set.univ) (fun x _ X _ => X = x) (fun x : ℤ => (x : ℝ))
    (fun x _ X _ => X - x) (by
      intro c _ l _ M X Λ _ _
      exact ⟨by push_cast; ring, sub_eq_zero⟩) ε hε
  refine ⟨max N 1, fun c hc x => ?_⟩
  have h := hN c (le_of_max_le_left hc) x (Set.mem_univ _)
  have hc0 : (0 : ℝ) < c := by
    exact_mod_cast (lt_of_lt_of_le one_pos (le_of_max_le_right hc) : 0 < c)
  have hπ := Real.pi_pos
  rw [hQ] at h
  convert h using 4
  · rw [one_div, ← Real.sqrt_inv]; congr 1; field_simp
  · congr 1; field_simp

/-- The local limit in Theorem 10, for `S = 4M - 6ξ`. -/
theorem score_local_limit (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ c ≥ N, ∀ j : ℤ,
    |linkProb (fun M X _ => 4 * M - 6 * X = 2 * j) c
      - 1 / √(22 * Real.pi * c) * Real.exp (-j ^ 2 / (22 * c))| ≤ ε / √(c : ℝ) := by
  have hQ : (⟨2, -3, 0⟩ : Param).Q = 11 := by simp [Param.Q]; norm_num
  obtain ⟨N, hN⟩ := line_links 2 (-3) 0 1 one_pos (fun r => by
      rw [one_mul, Param.gap]
      simp only
      have := cis_sub_one_add (2 * (r * 2)) (r * (-3) + r * 0)
      rw [show 2 * (r * 2) + (r * (-3) + r * 0) = r by ring] at this
      linarith [norm_nonneg (cis (2 * (r * 0)) - 1)])
    (by rw [hQ]; norm_num)
    (fun _ => Set.univ) (fun j M X _ => 4 * M - 6 * X = 2 * j) (fun j : ℤ => (j : ℝ))
    (fun j M X _ => 2 * M - 3 * X - j) (by
      intro c _ l _ M X Λ _ _
      exact ⟨by push_cast; ring, by constructor <;> intro h <;> omega⟩) ε hε
  refine ⟨max N 1, fun c hc j => ?_⟩
  have h := hN c (le_of_max_le_left hc) j (Set.mem_univ _)
  rw [hQ] at h
  convert h using 4
  · congr 2; ring
  · congr 1; ring

/-- A local limit theorem for the prediction itself, with a uniform relative orientation. Half
of `7 PWr = 4M - 6ξ + 14λ` is always odd. -/
theorem predicted_local_limit (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ c ≥ N, ∀ j : ℤ, Odd j →
    |linkProb (fun M X Λ => 4 * M - 6 * X + 14 * Λ = 2 * j) c
      - √(6 / (131 * Real.pi * c)) * Real.exp (-(3 * j ^ 2) / (262 * c))| ≤ ε / √(c : ℝ) := by
  have hQ : (⟨1, -3 / 2, 7 / 2⟩ : Param).Q = 131 / 12 := by simp [Param.Q]; norm_num
  obtain ⟨N, hN⟩ := line_links 1 (-3 / 2) (7 / 2) 3 (by norm_num) (fun r => by
      rw [Param.gap]
      simp only
      have h1 := cis_sub_one_nat (2 * (r * 1)) 3
      have h2 := cis_sub_one_add (2 * (r * (7 / 2))) (-(((3 : ℕ) : ℝ) * (2 * (r * 1))))
      rw [cis_sub_one_neg, show 2 * (r * (7 / 2)) + -(((3 : ℕ) : ℝ) * (2 * (r * 1))) = r by
        push_cast; ring] at h2
      push_cast at h1 h2
      linarith [norm_nonneg (cis (r * (-3 / 2) + r * (7 / 2)) - 1),
        norm_nonneg (cis (2 * (r * (7 / 2))) - 1)]) (by rw [hQ]; norm_num)
    (fun _ => {j : ℤ | Odd j}) (fun j M X Λ => 4 * M - 6 * X + 14 * Λ = 2 * j)
    (fun j => (j : ℝ) / 2) (fun j M X Λ => (2 * M - 3 * X + 7 * Λ - j) / 2) (by
      intro c _ j hj M X Λ _ h2
      obtain ⟨k, rfl⟩ : Odd j := hj
      rw [Int.ModEq] at h2
      refine ⟨?_, by constructor <;> intro h <;> omega⟩
      have : 2 * ((2 * M - 3 * X + 7 * Λ - (2 * k + 1)) / 2)
          = 2 * M - 3 * X + 7 * Λ - (2 * k + 1) := by omega
      have : (2 : ℝ) * ((2 * M - 3 * X + 7 * Λ - (2 * k + 1)) / 2 : ℤ)
          = 2 * M - 3 * X + 7 * Λ - (2 * k + 1) := by exact_mod_cast this
      push_cast
      linarith) ε hε
  refine ⟨max N 1, fun c hc j hj => ?_⟩
  have h := hN c (le_of_max_le_left hc) j hj
  have hc0 : (0 : ℝ) < c := by
    exact_mod_cast (lt_of_lt_of_le one_pos (le_of_max_le_right hc) : 0 < c)
  have hπ := Real.pi_pos
  rw [hQ] at h
  convert h using 4
  · rw [one_div, ← Real.sqrt_inv]; congr 1; field_simp; norm_num
  · congr 1; field_simp; ring

theorem ratio_tendsto (P A : ℕ → ℝ) (K : ℝ) (hK : 0 < K) (hA : ∀ c ≥ 1, A c = K / √(c : ℝ))
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ c ≥ N, |P c - A c| ≤ ε / √(c : ℝ)) :
    Tendsto (fun c => P c / A c) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2 * K) (by positivity)
  refine ⟨max N 1, fun c hc => ?_⟩
  have h1 := hN c (le_of_max_le_left hc)
  have hc0 : (0 : ℝ) < c := by
    exact_mod_cast (lt_of_lt_of_le one_pos (le_of_max_le_right hc) : 0 < c)
  have hs : 0 < √(c : ℝ) := Real.sqrt_pos.2 hc0
  have h2 : 0 < A c := by rw [hA c (le_of_max_le_right hc)]; positivity
  rw [Real.dist_eq, div_sub_one h2.ne', abs_div, abs_of_pos h2, div_lt_iff₀ h2]
  calc _ ≤ _ := h1
    _ = ε / 2 * A c := by rw [hA c (le_of_max_le_right hc)]; ring
    _ < ε * A c := by nlinarith

/-- The probability that the linking number vanishes is asymptotic to `√(3 / (4πc))`. -/
theorem linking_zero : Tendsto (fun c : ℕ => linkProb (fun _ _ Λ => Λ = 0) c
    / √(3 / (4 * Real.pi * c))) atTop (𝓝 1) := by
  have hπ := Real.pi_pos
  refine ratio_tendsto _ _ (√(3 / (4 * Real.pi))) (Real.sqrt_pos.2 (by positivity)) (fun c _ => ?_)
    fun ε hε => ?_
  · rw [← Real.sqrt_div (by positivity)]; congr 1; field_simp
  · obtain ⟨N, hN⟩ := linking_local_limit ε hε
    exact ⟨N, fun c hc => by simpa using hN c hc 0⟩

/-- The probability of exact cancellation is asymptotic to `1 / √(22πc)`. -/
theorem score_zero : Tendsto (fun c : ℕ => linkProb (fun M X _ => 4 * M - 6 * X = 0) c
    / (1 / √(22 * Real.pi * c))) atTop (𝓝 1) := by
  have hπ := Real.pi_pos
  refine ratio_tendsto _ _ (1 / √(22 * Real.pi)) (by positivity) (fun c _ => ?_) fun ε hε => ?_
  · rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 22 * Real.pi), div_div]
  · obtain ⟨N, hN⟩ := score_local_limit ε hε
    exact ⟨N, fun c hc => by simpa using hN c hc 0⟩

end Writhe
