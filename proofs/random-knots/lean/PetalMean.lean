import PetalTheorem

/-!
# Exact means

In the petal model the mean of an invariant of finite type and order at most `m` is a polynomial of
degree at most `m` in `n` (Proposition 8 of the paper). The coefficients in the binomial basis are
the means of the alternating sums over the first loops.
-/

namespace Petal

open Finset MeasureTheory

variable {m : ℕ} {K : ℝ} {φ : Finset ℕ → (ℕ → ℝ) → ℝ}

theorem exists_strictMono_image_range (S : Finset ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (range S.card).image f = S := by
  let p : ℕ → Prop := fun a ↦ a ∈ S ∨ S.sup id < a
  classical
  have hp : (Set.ofPred p).Infinite :=
    (Set.Ioi_infinite (S.sup id)).mono fun a ha ↦ Or.inr ha
  have hf := Nat.nth_strictMono hp
  refine ⟨Nat.nth p, hf, (eq_of_subset_of_card_le (fun a ha ↦ ?_) ?_).symm⟩
  · refine mem_image.2 ⟨Nat.count p a, mem_range.2 ?_, Nat.nth_count (.inl ha)⟩
    rw [Nat.count_eq_card_filter_range]
    refine card_lt_card ⟨fun b hb ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨hba, hb | hb⟩ := mem_filter.1 hb
      · exact hb
      · have h1 : a ≤ S.sup id := le_sup (f := id) ha
        have h2 := mem_range.1 hba
        omega
    · simpa using h ha
  · rw [card_image_of_injective _ hf.injective, card_range]

namespace IsKernel

/-- The mean of a kernel depends only on the number of loops. -/
theorem integral_eq (h : IsKernel m K φ) (S : Finset ℕ) :
    ∫ ω, φ S ω ∂law = ∫ ω, φ (range S.card) ω ∂law := by
  obtain ⟨f, hf, hS⟩ := exists_strictMono_image_range S
  conv_lhs => rw [← hS]
  simp only [h.image hf]
  rw [← integral_map (φ := fun ω ↦ ω ∘ lift f) (measurable_comp _).aemeasurable
    (h.measurable _).aestronglyMeasurable, law_map_comp (lift_strictMono hf).injective]

/-- The mean of a kernel is zero if there are more than `m` loops. -/
theorem integral_eq_zero (h : IsKernel m K φ) {S : Finset ℕ} (hS : m < S.card) :
    ∫ ω, φ S ω ∂law = 0 := by
  have key : ∑ U ∈ S.powerset, ∫ ω, φ S (Petal.swap U ω) ∂law = 0 := by
    rw [← integral_finsetSum]
    · simp [h.swap Subset.rfl (by omega : 2 * m < S.card + S.card)]
    · exact fun U _ ↦ .of_bound ((h.measurable S).comp (measurable_swap U)).aestronglyMeasurable K
        (.of_forall fun ω ↦ h.bound S _)
  simp only [integral_swap _ (h.measurable S), sum_const, smul_eq_zero] at key
  exact key.resolve_left (card_pos.2 (powerset_nonempty S)).ne'

/-- The mean of the full sum. -/
theorem integral_total (h : IsKernel m K φ) (n : ℕ) :
    ∫ ω, total φ n ω ∂law
      = ∑ s ∈ range (m + 1), n.choose s * ∫ ω, φ (range s) ω ∂law := by
  unfold total
  rw [integral_finsetSum _ fun S _ ↦ h.integrable S, sum_congr rfl fun S _ ↦ h.integral_eq S,
    sum_powerset_apply_card fun s ↦ ∫ ω, φ (range s) ω ∂law, card_range]
  simp only [nsmul_eq_mul]
  have zero (s) (hs : m < s) : ∫ ω, φ (range s) ω ∂law = 0 :=
    h.integral_eq_zero (by rwa [card_range])
  rcases le_total n m with hnm | hnm
  · refine sum_subset (range_mono (by omega)) fun s _ hs ↦ ?_
    rw [Nat.choose_eq_zero_of_lt (by simpa using hs), Nat.cast_zero, zero_mul]
  · refine (sum_subset (range_mono (by omega)) fun s _ hs ↦ ?_).symm
    rw [zero s (by simpa using hs), mul_zero]

end IsKernel

variable {V : ∀ n, Choice (2 * n + 1) → ℝ}

/-- **Proposition 8.** The mean of an invariant of finite type and order at most `m` over all petal
diagrams with `2 n + 1` petals is a polynomial in `n` of degree at most `m`. -/
theorem IsFiniteType.mean_eq (hV : IsFiniteType m V) (n : ℕ) :
    mean n (V n) = ∑ s ∈ range (m + 1), n.choose s * ∫ ω, loopSum V (range s) ω ∂law :=
  (hV.mean_petal id).trans (hV.isOrderKernel.integral_total n)

/-- All moments are polynomials in `n`. -/
theorem IsFiniteType.moment_eq (hV : IsFiniteType m V) (k n : ℕ) :
    mean n (fun c ↦ V n c ^ k) = ∑ s ∈ range (k * m + 1),
      n.choose s * ∫ ω, loopSum (fun n c ↦ V n c ^ k) (range s) ω ∂law :=
  (hV.pow k).mean_eq n

end Petal
