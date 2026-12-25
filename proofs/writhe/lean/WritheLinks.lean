import WritheWords

/-!
# Uniform links

The two-component two-bridge links with `c` crossings are the closures of the words in
`W (c - 2)`, up to Schubert's condition on `(p, q)`. The laws of the invariants for a uniform
link and for a uniform word differ by at most the proportion of palindromes.
-/

namespace Writhe

/-- Two words are related if Schubert's theorem makes their closures isotopic. -/
instance schubertSetoid (n : ℕ) : Setoid {w // w ∈ W n} where
  r w w' := Schubert (twoBridge w) (twoBridge w')
  iseqv := by
    simp only [schubert_iff]
    refine ⟨fun w => Or.inl rfl, fun {w w'} h => ?_, fun {w w' w''} h h' => ?_⟩
    · rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, List.reverse_reverse])
    · rcases h with h | h <;> rcases h' with h' | h' <;> rw [h', h]
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (List.reverse_reverse _)

instance schubertDecidableRel (n : ℕ) : DecidableRel (schubertSetoid n).r := fun w w' =>
  inferInstanceAs (Decidable (Schubert (twoBridge w) (twoBridge w')))

/-- `L_c`, the unoriented two-component two-bridge links with crossing number `c ≥ 2`. By
Schubert's theorem these are the classes of the links `S(p, q)`. By the theorem of Kauffman,
Murasugi and Thistlethwaite the crossing number is that of the reduced alternating diagram. -/
abbrev TwoBridgeLink (c : ℕ) : Type := Quotient (schubertSetoid (c - 2))

instance (c : ℕ) : Fintype (TwoBridgeLink c) :=
  @Quotient.fintype _ _ (schubertSetoid (c - 2))
    (inferInstanceAs (DecidableRel (schubertSetoid _).r))

instance (c : ℕ) : DecidableEq (TwoBridgeLink c) :=
  @Quotient.decidableEq _ (schubertSetoid (c - 2))
    (inferInstanceAs (DecidableRel (schubertSetoid _).r))

/-- The number of relative orientations for which `(M, ξ, λ)` satisfies a condition. -/
def orientations (P : ℤ → ℤ → ℤ → Prop) [∀ m x l, Decidable (P m x l)] (w : Word) : ℕ :=
  (Finset.univ.filter fun s => P (selfSum w s) (average w) (linking w s)).card

variable (P : ℤ → ℤ → ℤ → Prop) [∀ m x l, Decidable (P m x l)]

theorem orientations_reverse (w : Word) (h : TwoComponents w) :
    orientations P w.reverse = orientations P w := by
  symm
  refine Finset.card_nbij' (turn w) (turn w.reverse) ?_ ?_ ?_ ?_
  · intro s hs
    simpa [selfSum_reverse w h, average_reverse w h, linking_reverse w h] using hs
  · intro s hs
    have h' := twoComponents_reverse w h
    have e1 := selfSum_reverse _ h' s
    have e2 := average_reverse w h
    have e3 := linking_reverse _ h' s
    rw [List.reverse_reverse] at e1 e3
    simpa [e1, e2, e3] using hs
  · intro s _; exact turn_reverse w h s
  · intro s _
    have := turn_reverse _ (twoComponents_reverse w h) s
    rwa [List.reverse_reverse] at this

/-- The number of orientations depends only on the link. -/
def TwoBridgeLink.orientations {c : ℕ} (L : TwoBridgeLink c) : ℕ :=
  Quotient.lift (fun w : {w // w ∈ W (c - 2)} => Writhe.orientations P w) (by
    intro w w' h
    have h' : Schubert (twoBridge w) (twoBridge w') := h
    rcases (schubert_iff _ _).1 h' with h1 | h1
    · simp only [h1]
    · simp only [h1, orientations_reverse P w (mem_W.1 w.2).2]) L

/-- The probability that `(M, ξ, λ)` satisfies a condition, for a uniform word in `W (c - 2)`
and one of the two relative orientations of its closure. -/
noncomputable def wordProb (c : ℕ) : ℝ :=
  (∑ w ∈ W (c - 2), orientations P w : ℕ) / (2 * (W (c - 2)).card : ℕ)

/-- The probability that `(M, ξ, λ)` satisfies a condition, for a uniform link in `L_c` and one
of its two relative orientations. -/
noncomputable def linkProb (c : ℕ) : ℝ :=
  (∑ L : TwoBridgeLink c, L.orientations P : ℕ) / (2 * Fintype.card (TwoBridgeLink c) : ℕ)

/-- A link comes from two words, or from one palindrome. -/
theorem sum_links {M : Type*} [AddCommMonoid M] (c : ℕ) (F : TwoBridgeLink c → M) :
    2 • ∑ L, F L = ∑ w : {w // w ∈ W (c - 2)}, F ⟦w⟧
      + ∑ w : {w // w ∈ W (c - 2)}, if w.1.reverse = w.1 then F ⟦w⟧ else 0 := by
  have key : ∀ L : TwoBridgeLink c,
      ∑ w ∈ (Finset.univ.filter fun w : {w // w ∈ W (c - 2)} => (⟦w⟧ : TwoBridgeLink c) = L),
        (F ⟦w⟧ + if w.1.reverse = w.1 then F ⟦w⟧ else 0) = 2 • F L := by
    intro L
    induction L using Quotient.inductionOn with
    | h w =>
    have hr : w.1.reverse ∈ W (c - 2) := by
      have := mem_W.1 w.2
      exact mem_W.2 ⟨by simpa using this.1, twoComponents_reverse _ this.2⟩
    have hf : (Finset.univ.filter fun v : {w // w ∈ W (c - 2)} => (⟦v⟧ : TwoBridgeLink c) = ⟦w⟧)
        = {w, ⟨w.1.reverse, hr⟩} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [eq_comm, Quotient.eq]
      change Schubert _ _ ↔ _
      rw [schubert_iff, Subtype.ext_iff, Subtype.ext_iff]
    have hq : (⟦⟨w.1.reverse, hr⟩⟧ : TwoBridgeLink c) = ⟦w⟧ := by
      have : (⟨w.1.reverse, hr⟩ : {w // w ∈ W (c - 2)}) ∈
          (Finset.univ.filter fun v : {w // w ∈ W (c - 2)} => (⟦v⟧ : TwoBridgeLink c) = ⟦w⟧) := by
        rw [hf]; simp
      exact (Finset.mem_filter.1 this).2
    rw [hf]
    by_cases hp : w.1.reverse = w.1
    · have : (⟨w.1.reverse, hr⟩ : {w // w ∈ W (c - 2)}) = w := Subtype.ext hp
      rw [this, Finset.pair_eq_singleton, Finset.sum_singleton, if_pos hp, two_nsmul]
    · rw [Finset.sum_pair, hq, if_neg hp, if_neg, add_zero, two_nsmul]
      · rw [List.reverse_reverse]; exact fun h => hp h.symm
      · intro h; exact hp (congrArg Subtype.val h).symm
  rw [← Finset.sum_add_distrib, ← Finset.sum_fiberwise Finset.univ
    (fun w : {w // w ∈ W (c - 2)} => (⟦w⟧ : TwoBridgeLink c)), Finset.smul_sum]
  exact Finset.sum_congr rfl fun L _ => (key L).symm

/-- Sums over links of a function that comes from words. -/
theorem sum_links_words {M : Type*} [AddCommMonoid M] (c : ℕ) (F : TwoBridgeLink c → M)
    (f : Word → M) (h : ∀ w : {w // w ∈ W (c - 2)}, F ⟦w⟧ = f w) :
    2 • ∑ L, F L = ∑ w ∈ W (c - 2), f w + ∑ w ∈ palindromes (c - 2), f w := by
  rw [sum_links, palindromes, Finset.sum_filter, ← Finset.sum_coe_sort (W (c - 2)),
    ← Finset.sum_coe_sort (W (c - 2)) fun w => if w.reverse = w then f w else 0]
  simp only [h]

theorem two_mul_card (c : ℕ) :
    2 * Fintype.card (TwoBridgeLink c) = (W (c - 2)).card + (palindromes (c - 2)).card := by
  have := sum_links_words c (fun _ => (1 : ℕ)) (fun _ => 1) fun _ => rfl
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] using this

theorem orientations_le (w : Word) : orientations P w ≤ 2 :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- There are many words. -/
theorem two_pow_le_card {c : ℕ} (hc : c ≠ 3) : (2 : ℝ) ^ (c - 2) ≤ 6 * (W (c - 2)).card := by
  rcases Nat.lt_or_ge c 3 with h | h
  · rw [Nat.sub_eq_zero_of_le (by omega : c ≤ 2), show (W 0).card = 1 by decide]; norm_num
  have h5 : 3 * ((W (c - 2)).card : ℝ) = 2 ^ (c - 2) + 2 * (-1) ^ (c - 2) := by
    exact_mod_cast card_W (c - 2)
  have h6 : (4 : ℝ) ≤ 2 ^ (c - 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  rcases neg_one_pow_eq_or ℝ (c - 2) with h | h <;> rw [h] at h5 <;> linarith

/-- Palindromes are rare. -/
theorem palindromes_le {c : ℕ} (hc : c ≠ 3) :
    ((palindromes (c - 2)).card : ℝ) ≤ 12 * (1 / 2) ^ (c / 2) * (W (c - 2)).card := by
  rcases Nat.lt_or_ge c 3 with h | h
  · rw [Nat.sub_eq_zero_of_le (by omega : c ≤ 2), show (W 0).card = 1 by decide,
      show (palindromes 0).card = 1 by decide]
    interval_cases c <;> norm_num
  have e1 : ((palindromes (c - 2)).card : ℝ) ≤ 2 ^ ((c - 2 + 1) / 2) := by
    exact_mod_cast card_palindromes (c - 2)
  have e2 : (2 : ℝ) ^ ((c - 2 + 1) / 2) = 2 * (1 / 2) ^ (c / 2) * 2 ^ (c - 2) := by
    have : c - 2 + 1 = (c - 2 + 1) / 2 + c / 2 := by omega
    have e3 : (2 : ℝ) * 2 ^ (c - 2) = 2 ^ ((c - 2 + 1) / 2) * 2 ^ (c / 2) := by
      rw [← pow_add, ← this, pow_succ]; ring
    rw [show (2 : ℝ) * (1 / 2) ^ (c / 2) * 2 ^ (c - 2)
      = (1 / 2) ^ (c / 2) * (2 * 2 ^ (c - 2)) by ring, e3, one_div, inv_pow]
    field_simp
  calc _ ≤ _ := e1
    _ = _ := e2
    _ ≤ 2 * (1 / 2) ^ (c / 2) * (6 * (W (c - 2)).card) := by
        gcongr; exact two_pow_le_card hc
    _ = _ := by ring

theorem abs_sum_le_card {ι : Type*} (s : Finset ι) (f : ι → ℝ) (B : ℝ) (h : ∀ i ∈ s, |f i| ≤ B) :
    |∑ i ∈ s, f i| ≤ s.card * B := by
  calc _ ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, B := Finset.sum_le_sum h
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- A small number `q` of further terms changes an average of `w` terms by at most `2Bq/w`. -/
theorem quotient_close {A a w q B : ℝ} (w0 : 0 < w) (q0 : 0 ≤ q) (hA : |A| ≤ w * B)
    (ha : |a| ≤ q * B) : |(A + a) / (w + q) - A / w| ≤ 2 * B * (q / w) := by
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_right ((abs_nonneg A).trans hA) w0
  have e1 : (A + a) / (w + q) - A / w = (w * a - q * A) / (w * (w + q)) := by
    field_simp; ring
  rw [e1, abs_div, abs_of_pos (by positivity : 0 < w * (w + q)), div_le_iff₀ (by positivity)]
  calc _ ≤ |w * a| + |q * A| := abs_sub _ _
    _ ≤ w * (q * B) + q * (w * B) := by
        rw [abs_mul, abs_mul, abs_of_pos w0, abs_of_nonneg q0]; gcongr
    _ = 2 * B * (q / w) * (w * w) := by field_simp; ring
    _ ≤ _ := by gcongr; linarith

/-- An average over links, compared with the average over words. -/
theorem average_close (c : ℕ) (hc : c ≠ 3) (F : TwoBridgeLink c → ℝ) (f : Word → ℝ)
    (h : ∀ w : {w // w ∈ W (c - 2)}, F ⟦w⟧ = f w) (B : ℝ) (h0 : ∀ w ∈ W (c - 2), |f w| ≤ B) :
    |(∑ L, F L) / Fintype.card (TwoBridgeLink c) - (∑ w ∈ W (c - 2), f w) / (W (c - 2)).card|
      ≤ 24 * B * (1 / 2) ^ (c / 2) := by
  have w0 : (0 : ℝ) < (W (c - 2)).card := by
    have := two_pow_le_card hc
    have : (0 : ℝ) < 2 ^ (c - 2) := by positivity
    linarith
  have a1 := abs_sum_le_card _ f B h0
  have a2 := abs_sum_le_card (palindromes (c - 2)) f B
    fun w hw => h0 w (Finset.mem_filter.1 hw).1
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans a1) w0
  have h1 := sum_links_words c F f h
  have h5 : (2 : ℝ) * ∑ L, F L
      = ∑ w ∈ W (c - 2), f w + ∑ w ∈ palindromes (c - 2), f w := by rw [← h1]; simp
  have h6 : (2 : ℝ) * Fintype.card (TwoBridgeLink c)
      = (W (c - 2)).card + (palindromes (c - 2)).card := by exact_mod_cast two_mul_card c
  rw [← mul_div_mul_left _ _ (two_ne_zero (α := ℝ)), h5, h6]
  refine (quotient_close w0 (Nat.cast_nonneg _) a1 a2).trans ?_
  calc 2 * B * (((palindromes (c - 2)).card : ℝ) / (W (c - 2)).card)
      ≤ 2 * B * (12 * (1 / 2) ^ (c / 2)) := by
        gcongr
        rw [div_le_iff₀ w0]
        exact palindromes_le hc
    _ = _ := by ring

/-- The laws for words and for links are exponentially close. -/
theorem linkProb_close (c : ℕ) : |linkProb P c - wordProb P c| ≤ 24 * (1 / 2) ^ (c / 2) := by
  by_cases hc : c = 3
  · subst hc
    have h1 : W (3 - 2) = ∅ := by decide
    have h2 := two_mul_card 3
    rw [h1, palindromes, h1, Finset.filter_empty, Finset.card_empty] at h2
    have h3 : Fintype.card (TwoBridgeLink 3) = 0 := by omega
    rw [linkProb, wordProb, h1, h3]
    simp
  have h := average_close c hc (fun L => (L.orientations P : ℝ) / 2)
    (fun w => (orientations P w : ℝ) / 2) (fun _ => rfl) 1 (fun w _ => by
      have : (orientations P w : ℝ) ≤ 2 := by exact_mod_cast orientations_le P w
      rw [abs_of_nonneg (by positivity)]; linarith)
  rw [mul_one, ← Finset.sum_div, ← Finset.sum_div, div_div, div_div] at h
  simpa [linkProb, wordProb] using h

end Writhe
