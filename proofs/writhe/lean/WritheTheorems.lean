import WritheFamilies
import WritheLinks

/-!
# The limit theorems

Theorem 1, Corollary 2 and the limit in Theorem 10, for uniform links and for uniform words.
-/

namespace Writhe

open Filter Topology

/-- The error of replacing words by links is smaller than every power of `c`. -/
theorem small_error (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ c ≥ N, √(c : ℝ) ^ k * (24 * (1 / 2) ^ (c / 2)) ≤ ε := by
  have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one k (r := (1 / 2 : ℝ))
    (by rw [abs_lt]; norm_num)
  have h2 := (h1.const_mul (3 ^ k * 24)).comp (Nat.tendsto_div_const_atTop (n := 2) (by norm_num))
  rw [mul_zero] at h2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h2.eventually_le_const hε)
  refine ⟨max N 2, fun c hc => le_trans ?_ (hN c (le_of_max_le_left hc))⟩
  have hc2 : 2 ≤ c := le_of_max_le_right hc
  simp only [Function.comp_apply]
  have h3 : √(c : ℝ) ≤ 3 * ((c / 2 : ℕ) : ℝ) := by
    have e1 : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
    have e2 : (c : ℝ) ≤ 3 * ((c / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : c ≤ 3 * (c / 2))
    exact (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩).trans e2
  calc _ ≤ (3 * ((c / 2 : ℕ) : ℝ)) ^ k * (24 * (1 / 2) ^ (c / 2)) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- A local limit for words gives the same local limit for links. -/
theorem transfer (d : ℕ) {ι : Type*} (S : ℕ → Set ι)
    (P : ι → ℤ → ℤ → ℤ → Prop) [∀ i m x l, Decidable (P i m x l)] (G : ℕ → ι → ℝ)
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ c ≥ N, ∀ i ∈ S c,
      |√(c : ℝ) ^ d * wordProb (P i) c - G c i| ≤ ε) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ c ≥ N, ∀ i ∈ S c, |√(c : ℝ) ^ d * linkProb (P i) c - G c i| ≤ ε := by
  obtain ⟨N₁, h₁⟩ := h (ε / 2) (by linarith)
  obtain ⟨N₂, h₂⟩ := small_error d (ε / 2) (by linarith)
  refine ⟨max N₁ N₂, fun c hc i hi => ?_⟩
  have a1 := h₁ c (le_of_max_le_left hc) i hi
  have a2 := h₂ c (le_of_max_le_right hc)
  have a3 := linkProb_close (P i) c
  have a4 : |√(c : ℝ) ^ d * linkProb (P i) c - √(c : ℝ) ^ d * wordProb (P i) c| ≤ ε / 2 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left a3 (by positivity)).trans a2
  calc _ ≤ _ := abs_sub_le _ (√(c : ℝ) ^ d * wordProb (P i) c) _
    _ ≤ ε / 2 + ε / 2 := add_le_add a4 a1
    _ = ε := by ring

theorem count_eq (n : ℕ) (P : ℤ → ℤ → ℤ → Prop) [∀ m x l, Decidable (P m x l)]
    (Q : Word → Bool → Prop) [∀ w s, Decidable (Q w s)]
    (h : ∀ w ∈ W n, ∀ s, Q w s ↔ P (selfSum w s) (average w) (linking w s)) :
    count n Q = ∑ w ∈ W n, orientations P w := by
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [orientations]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h w hw s]

/-! ### The joint law -/

/-- The three invariants have given values. -/
abbrev Joint (k : ℤ × ℤ × ℤ) (M X Λ : ℤ) : Prop := M = k.1 ∧ X = k.2.1 ∧ Λ = k.2.2

/-- The attainable values. -/
def lattice (c : ℕ) : Set (ℤ × ℤ × ℤ) := {k | k.1 ≡ c [ZMOD 2] ∧ k.2.2 ≡ k.2.1 + 1 [ZMOD 2]}

theorem length_parity {c : ℕ} (hc : 2 ≤ c) {w : Word} (hw : w ∈ W (c - 2)) (s : Bool) :
    selfSum w s ≡ c [ZMOD 2] := by
  have h := mem_W.1 hw
  have h1 := selfSum_parity w s h.2
  rw [h.1] at h1
  rw [Int.ModEq] at h1 ⊢
  omega

theorem joint_words (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ c ≥ N, ∀ k ∈ lattice c,
    |√(c : ℝ) ^ 3 * wordProb (Joint k) c - 6 * √3 / √(2 * Real.pi) ^ 3 *
      Real.exp (-(6 * k.2.1 ^ 2 + 3 * k.2.2 ^ 2 + 3 * (k.1 + k.2.1) ^ 2) / (4 * c))| ≤ ε := by
  obtain ⟨N, hN⟩ := joint.local_limit _ joint_gaussian ε hε
  refine ⟨max N 2, fun c hc k hk => ?_⟩
  obtain ⟨m, x, l⟩ := k
  obtain ⟨hm, hl⟩ : m ≡ c [ZMOD 2] ∧ l ≡ x + 1 [ZMOD 2] := hk
  have hc2 : 2 ≤ c := le_of_max_le_right hc
  have par : ∀ w ∈ W (c - 2), ∀ s, (selfSum w s - m) % 2 = 0 ∧
      ((linking w s - average w) - (l - x)) % 2 = 0 := by
    intro w hw s
    have h1 := length_parity hc2 hw s
    have h2 := linking_parity w s (mem_W.1 hw).2
    rw [Int.ModEq] at h1 h2 hm hl
    omega
  have h := hN c (le_of_max_le_left hc) ![m / 2, x, (l - x) / 2]
    (fun w s => ![(selfSum w s - m) / 2, average w - x,
      ((linking w s - average w) - (l - x)) / 2]) (by
    intro w hw s θ
    obtain ⟨h1, h2⟩ := par w hw s
    have e1 : (2 : ℝ) * ((selfSum w s - m) / 2 : ℤ) = selfSum w s - m := by
      exact_mod_cast (by omega : 2 * ((selfSum w s - m) / 2) = selfSum w s - m)
    have e2 : (2 : ℝ) * (((linking w s - average w) - (l - x)) / 2 : ℤ)
        = (linking w s - average w) - (l - x) := by
      exact_mod_cast (by omega : 2 * (((linking w s - average w) - (l - x)) / 2)
        = (linking w s - average w) - (l - x))
    simp only [Param.pair, joint, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    push_cast at e1 e2 ⊢
    linear_combination (-θ 0 / 2) * e1 + (-θ 2 / 2) * e2)
  rw [count_eq (c - 2) (Joint (m, x, l)) _ (fun w hw s => by
    obtain ⟨h1, h2⟩ := par w hw s
    constructor
    · intro hh
      have a0 : (selfSum w s - m) / 2 = 0 := congrFun hh 0
      have a1 : average w - x = 0 := congrFun hh 1
      have a2 : ((linking w s - average w) - (l - x)) / 2 = 0 := congrFun hh 2
      exact ⟨(by omega : selfSum w s = m), (by omega : average w = x),
        (by omega : linking w s = l)⟩
    · rintro ⟨e1, e2, e3⟩
      have e1 : selfSum w s = m := e1
      have e2 : average w = x := e2
      have e3 : linking w s = l := e3
      simp [e1, e2, e3])] at h
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hs := Real.sq_sqrt hc0.le
  refine le_of_eq_of_le ?_ h
  rw [wordProb]
  congr 4
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h0 : (1 / √(c : ℝ)) ^ 2 = 1 / c := by rw [div_pow, hs, one_pow]
  linear_combination (norm := (field_simp; ring))
    (6 * (x : ℝ) ^ 2 + 3 * l ^ 2 + 3 * (m + x) ^ 2) / 4 * h0

theorem unscale {s A B B' ε : ℝ} (hs : 0 < s) (h : |s * A - B| ≤ ε) (hB : s * B' = B) :
    |A - B'| ≤ ε / s := by
  rw [le_div_iff₀ hs]
  calc |A - B'| * s = |A - B'| * |s| := by rw [abs_of_pos hs]
    _ = |s * A - B| := by rw [← abs_mul, ← hB]; congr 1; ring
    _ ≤ ε := h

theorem rpow_three_halves (x : ℝ) (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = √x ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- Theorem 1. For a uniform link in `L_c` and a uniform relative orientation, the joint law of
`(M, ξ, λ)` satisfies a local limit theorem, uniformly over all attainable values. -/
theorem joint_local_limit (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ c ≥ N, ∀ m x l : ℤ,
    m ≡ c [ZMOD 2] → l ≡ x + 1 [ZMOD 2] →
    |linkProb (fun M X Λ => M = m ∧ X = x ∧ Λ = l) c
      - 6 * √3 / (2 * Real.pi * c) ^ (3 / 2 : ℝ) *
        Real.exp (-(6 * x ^ 2 + 3 * l ^ 2 + 3 * (m + x) ^ 2) / (4 * c))|
      ≤ ε / (c : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨N, hN⟩ := transfer 3 lattice Joint _ joint_words ε hε
  refine ⟨max N 1, fun c hc m x l hm hl => ?_⟩
  have h := hN c (le_of_max_le_left hc) (m, x, l) ⟨hm, hl⟩
  have hc0 : (0 : ℝ) < c := by
    exact_mod_cast (lt_of_lt_of_le one_pos (le_of_max_le_right hc) : 0 < c)
  have hπ := Real.pi_pos
  have hs : 0 < √(c : ℝ) := Real.sqrt_pos.2 hc0
  have hs2 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  rw [rpow_three_halves _ hc0.le, rpow_three_halves _ (by positivity),
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  refine unscale (by positivity) h ?_
  field_simp

/-- No other values occur. -/
theorem joint_support (c : ℕ) (hc : 2 ≤ c) (m x l : ℤ)
    (h : ¬(m ≡ c [ZMOD 2] ∧ l ≡ x + 1 [ZMOD 2])) :
    linkProb (fun M X Λ => M = m ∧ X = x ∧ Λ = l) c = 0 := by
  have h0 : ∀ L ∈ (Finset.univ : Finset (TwoBridgeLink c)),
      TwoBridgeLink.orientations (fun M X Λ => M = m ∧ X = x ∧ Λ = l) L = 0 := ?_
  · rw [linkProb, Finset.sum_eq_zero h0, Nat.cast_zero, zero_div]
  intro L _
  induction L using Quotient.inductionOn with
  | h w =>
  change orientations (fun M X Λ => M = m ∧ X = x ∧ Λ = l) w.1 = 0
  rw [orientations, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro s _ ⟨h1, h2, h3⟩
  apply h
  have a1 := length_parity hc w.2 s
  have a2 := linking_parity w.1 s (mem_W.1 w.2).2
  rw [h1] at a1
  rw [h2, h3] at a2
  exact ⟨a1, a2⟩

/-! ### Laws of one combination -/

theorem line_words {ι : Type*} (a b g K : ℝ) (hK : 0 < K)
    (h : ∀ r : ℝ, ‖cis r - 1‖ ≤ K * (⟨r * a, r * b, r * g⟩ : Param).gap)
    (hq : 0 < (⟨a, b, g⟩ : Param).Q)
    (S : ℕ → Set ι) (P : ι → ℤ → ℤ → ℤ → Prop) [∀ i m x l, Decidable (P i m x l)]
    (y : ι → ℝ) (z : ι → ℤ → ℤ → ℤ → ℤ)
    (hz : ∀ c ≥ 2, ∀ i ∈ S c, ∀ M X Λ : ℤ, M ≡ c [ZMOD 2] → Λ ≡ X + 1 [ZMOD 2] →
      a * M + b * X + g * Λ = y i + z i M X Λ ∧ (z i M X Λ = 0 ↔ P i M X Λ))
    (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ c ≥ N, ∀ i ∈ S c,
    |√(c : ℝ) ^ 1 * wordProb (P i) c - 1 / √(2 * Real.pi * (⟨a, b, g⟩ : Param).Q) *
      Real.exp (-(y i) ^ 2 / (2 * (⟨a, b, g⟩ : Param).Q * c))| ≤ ε := by
  obtain ⟨N, hN⟩ := (line a b g K hK h).local_limit _ (line_gaussian a b g K hK h hq) ε hε
  refine ⟨max N 2, fun c hc i hi => ?_⟩
  have hc2 : 2 ≤ c := le_of_max_le_right hc
  have key := fun w (hw : w ∈ W (c - 2)) s => hz c hc2 i hi _ _ _ (length_parity hc2 hw s)
    (linking_parity w s (mem_W.1 hw).2)
  have h := hN c (le_of_max_le_left hc) (fun _ => y i)
    (fun w s _ => z i (selfSum w s) (average w) (linking w s)) (by
    intro w hw s θ
    simp only [Param.pair, line, Fin.sum_univ_one]
    linear_combination θ 0 * (key w hw s).1)
  rw [count_eq (c - 2) (P i) _ (fun w hw s => by
    rw [← (key w hw s).2, funext_iff]; simp)] at h
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  refine le_of_eq_of_le ?_ h
  rw [wordProb]
  congr 4
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_pow, div_pow, Real.sq_sqrt hc0.le]
  field_simp

/-- A local limit theorem for links and one combination. -/
theorem line_links {ι : Type*} (a b g K : ℝ) (hK : 0 < K)
    (h : ∀ r : ℝ, ‖cis r - 1‖ ≤ K * (⟨r * a, r * b, r * g⟩ : Param).gap)
    (hq : 0 < (⟨a, b, g⟩ : Param).Q)
    (S : ℕ → Set ι) (P : ι → ℤ → ℤ → ℤ → Prop) [∀ i m x l, Decidable (P i m x l)]
    (y : ι → ℝ) (z : ι → ℤ → ℤ → ℤ → ℤ)
    (hz : ∀ c ≥ 2, ∀ i ∈ S c, ∀ M X Λ : ℤ, M ≡ c [ZMOD 2] → Λ ≡ X + 1 [ZMOD 2] →
      a * M + b * X + g * Λ = y i + z i M X Λ ∧ (z i M X Λ = 0 ↔ P i M X Λ))
    (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ c ≥ N, ∀ i ∈ S c,
    |linkProb (P i) c - 1 / √(2 * Real.pi * (⟨a, b, g⟩ : Param).Q * c) *
      Real.exp (-(y i) ^ 2 / (2 * (⟨a, b, g⟩ : Param).Q * c))| ≤ ε / √(c : ℝ) := by
  obtain ⟨N, hN⟩ := transfer 1 S P _ (line_words a b g K hK h hq S P y z hz) ε hε
  refine ⟨max N 1, fun c hc i hi => ?_⟩
  have h := hN c (le_of_max_le_left hc) i hi
  have hc0 : (0 : ℝ) < c := by
    exact_mod_cast (lt_of_lt_of_le one_pos (le_of_max_le_right hc) : 0 < c)
  have hs : 0 < √(c : ℝ) := Real.sqrt_pos.2 hc0
  have hπ := Real.pi_pos
  have hs2 : 0 < √(2 * Real.pi * (⟨a, b, g⟩ : Param).Q) := Real.sqrt_pos.2 (by positivity)
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (⟨a, b, g⟩ : Param).Q)]
  rw [pow_one] at h
  refine unscale hs h ?_
  field_simp

end Writhe
