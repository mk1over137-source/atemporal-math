module

public import FccCharts

/-!
P14. Low shells of a rooted Barlow packing. We count sites by their triangular
coordinates and layer, following the integer shell method of Dave Goel
(Crystal.Geo.Shells) and the finite image argument in FccShellProof.
-/

public section

open Finset

namespace Fcc

/-- Nine times the squared distance to the root, using the letter of layer k. -/
private def layerForm (t : Fin 3) (k i j : ℤ) : ℤ :=
  let p := 3 * i + (t.val : ℤ)
  let q := 3 * j + (t.val : ℤ)
  p ^ 2 + p * q + q ^ 2 + 6 * k ^ 2

private theorem layerNorm (σ : ℤ → Fin 3) (k i j : ℤ) :
    9 * ‖layerPoint σ k i j‖ ^ 2 = (layerForm (σ k) k i j : ℝ) := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, layerPoint, layerForm, Real.norm_eq_abs,
    sq_abs, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

/-- All three integer coordinates lie in the same interval below the next shell. -/
private theorem layerBound {t : Fin 3} {k i j : ℤ} (h : layerForm t k i j < 33) :
    k ∈ Icc (-2 : ℤ) 2 ∧ i ∈ Icc (-2 : ℤ) 2 ∧ j ∈ Icc (-2 : ℤ) 2 := by
  let p := 3 * i + (t.val : ℤ)
  let q := 3 * j + (t.val : ℤ)
  change p ^ 2 + p * q + q ^ 2 + 6 * k ^ 2 < 33 at h
  have hk : k ^ 2 < 3 ^ 2 := by linarith [sq_nonneg (p + q), sq_nonneg p, sq_nonneg q]
  have hp : p ^ 2 < 7 ^ 2 := by linarith [sq_nonneg (p + 2 * q), sq_nonneg k]
  have hq : q ^ 2 < 7 ^ 2 := by linarith [sq_nonneg (2 * p + q), sq_nonneg k]
  have := abs_lt.mp (abs_lt_of_sq_lt_sq hk (by norm_num))
  have := abs_lt.mp (abs_lt_of_sq_lt_sq hp (by norm_num))
  have := abs_lt.mp (abs_lt_of_sq_lt_sq hq (by norm_num))
  simp only [mem_Icc]
  omega

private theorem layerInjective (σ : ℤ → Fin 3) :
    Function.Injective (fun p : ℤ × ℤ × ℤ => layerPoint σ p.1 p.2.1 p.2.2) := by
  rintro ⟨k, i, j⟩ ⟨l, x, y⟩ h
  have e (m : Fin 3) := congrArg (fun z : Point => z m) h
  have e₂ := e 2
  simp [layerPoint] at e₂
  subst l
  have e₁ := e 1
  simp [layerPoint] at e₁
  subst y
  have e₀ := e 0
  simp [layerPoint] at e₀
  simp [e₀]

/-- The two layers at a fixed offset, reduced to one when the offset is zero. -/
private def layerSites (a : ℕ) (b c : Fin 3) (n : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  let I := Icc (-2 : ℤ) 2
  ({(a : ℤ), -(a : ℤ)} ×ˢ (I ×ˢ I)).filter fun p =>
    layerForm (if p.1 < 0 then b else c) p.1 p.2.1 p.2.2 = n

private theorem layerMem (σ : ℤ → Fin 3) (a : ℕ) {n : ℤ} (hn : n < 33) (k i j : ℤ) :
    (k, i, j) ∈ layerSites a (σ (-a)) (σ a) n ↔
      k.natAbs = a ∧ layerForm (σ k) k i j = n := by
  simp only [layerSites, mem_filter, mem_product, mem_insert, mem_singleton, Int.natAbs_eq_iff]
  have hs (hk : k = a ∨ k = -(a : ℤ)) : (if k < 0 then σ (-a) else σ a) = σ k := by
    split <;> congr 1 <;> omega
  constructor
  · rintro ⟨⟨hk, _⟩, h⟩
    rw [hs hk] at h
    exact ⟨hk, h⟩
  · rintro ⟨hk, h⟩
    rw [hs hk]
    exact ⟨⟨hk, (layerBound (h.trans_lt hn)).2⟩, h⟩

private theorem layerCard (σ : ℤ → Fin 3) (a : ℕ) {s : ℝ} {n : ℤ}
    (hs : 9 * s = n) (hn : n < 33) :
    layerCount σ a s = #(layerSites a (σ (-a)) (σ a) n) := by
  unfold layerCount
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (layerInjective σ)]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨k, i, j, hk, rfl⟩, h⟩
    refine ⟨(k, i, j), (layerMem σ a hn k i j).mpr ⟨hk, ?_⟩, rfl⟩
    have he := layerNorm σ k i j
    rw [h, hs] at he
    exact_mod_cast he.symm
  · rintro ⟨⟨k, i, j⟩, h, rfl⟩
    obtain ⟨hk, he⟩ := (layerMem σ a hn k i j).mp h
    refine ⟨⟨k, i, j, hk, rfl⟩, ?_⟩
    have hnorm := layerNorm σ k i j
    rw [he, ← hs] at hnorm
    exact mul_left_cancel₀ (by norm_num : (9 : ℝ) ≠ 0) hnorm

private def layerRow (a : ℕ) (b c : Fin 3) : ℕ × ℕ × ℕ :=
  (#(layerSites a b c 18), #(layerSites a b c 24), #(layerSites a b c 27))

private theorem layerCounts (σ : ℤ → Fin 3) (a : ℕ) :
    (layerCount σ a 2, layerCount σ a (8 / 3), layerCount σ a 3) =
      layerRow a (σ (-a)) (σ a) := by
  rw [layerCard σ a (n := 18) (by norm_num) (by norm_num),
    layerCard σ a (n := 24) (by norm_num) (by norm_num),
    layerCard σ a (n := 27) (by norm_num) (by norm_num)]
  rfl

private theorem layerAdjacent : ∀ b c : Fin 3, b ≠ 0 → c ≠ 0 → layerRow 1 b c = (6, 0, 12) := by
  decide

private theorem layerTwo : ∀ b c : Fin 3,
    let m : ℕ := (if b = 0 then 1 else 0) + (if 0 = c then 1 else 0)
    layerRow 2 b c = (0, m, 6 - 3 * m) := by
  decide

private theorem layerCheck (t : Fin 3) (k i j : ℤ)
    (h₀ : k = 0 → t = 0) (h₁ : k = -1 ∨ k = 1 → t ≠ 0)
    (hgt : 9 < layerForm t k i j) (hlt : layerForm t k i j < 33) :
    layerForm t k i j = 18 ∨ layerForm t k i j = 24 ∨ layerForm t k i j = 27 := by
  have check : ∀ t : Fin 3, ∀ k ∈ Icc (-2 : ℤ) 2, ∀ i ∈ Icc (-2 : ℤ) 2, ∀ j ∈ Icc (-2 : ℤ) 2,
      (k = 0 → t = 0) → (k = -1 ∨ k = 1 → t ≠ 0) →
      9 < layerForm t k i j → layerForm t k i j < 33 →
      layerForm t k i j = 18 ∨ layerForm t k i j = 24 ∨ layerForm t k i j = 27 := by
    decide
  obtain ⟨hk, hi, hj⟩ := layerBound hlt
  exact check t k hk i hi j hj h₀ h₁ hgt hlt

private theorem layerGap (σ : ℤ → Fin 3) (h₀ : σ 0 = 0)
    (h₁ : σ (-1) ≠ 0) (h₂ : σ 1 ≠ 0) (z : Point) (hz : z ∈ barlow σ) (hr : 1 < ‖z‖) :
    ‖z‖ ^ 2 = 2 ∨ ‖z‖ ^ 2 = 8 / 3 ∨ ‖z‖ ^ 2 = 3 ∨ 11 / 3 ≤ ‖z‖ ^ 2 := by
  rcases le_or_gt (11 / 3) (‖z‖ ^ 2) with h | h
  · exact Or.inr (Or.inr (Or.inr h))
  obtain ⟨k, i, j, rfl⟩ := hz
  have he := layerNorm σ k i j
  have hlt : layerForm (σ k) k i j < 33 := by
    exact_mod_cast (show (layerForm (σ k) k i j : ℝ) < 33 by linarith)
  have hgt : 9 < layerForm (σ k) k i j := by
    exact_mod_cast (show 9 < (layerForm (σ k) k i j : ℝ) by nlinarith)
  have hzero : k = 0 → σ k = 0 := by
    rintro rfl
    exact h₀
  have hne : k = -1 ∨ k = 1 → σ k ≠ 0 := by
    rintro (rfl | rfl)
    · exact h₁
    · exact h₂
  rcases layerCheck _ k i j hzero hne hgt hlt with hn | hn | hn <;>
    rw [hn] at he <;> norm_num at he
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))

/-- P14. Exact low-shell multiplicities and the gap to the next squared radius. -/
theorem layerShellProof : layerShellClaim := by
  rintro σ ⟨h₀, hadj⟩
  have h₁ : σ (-1) ≠ 0 := by simpa [h₀] using hadj (-1)
  have h₂ : σ 1 ≠ 0 := by simpa [h₀] using (hadj 0).symm
  refine ⟨?_, ?_, ?_, layerGap σ h₀ h₁ h₂⟩
  · simp only [layerCounts]
    norm_num [h₀]
    decide
  · simp only [layerCounts]
    exact layerAdjacent _ _ h₁ h₂
  · simp only [layerCounts]
    norm_num [layerH, h₀]
    exact layerTwo _ _

end Fcc
