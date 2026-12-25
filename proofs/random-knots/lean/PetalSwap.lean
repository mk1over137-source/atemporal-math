import PetalStar

/-!
# The degree bound and the reversal identity

The two inputs of the probabilistic part. `mobius_value_eq_zero` says that the alternating sum
over more than `2 m` loops vanishes (Lemma 6). `sum_mobius_swap` says that symmetrizing one place
costs as much as one more loop (Lemma 7).
-/

namespace Petal

open Finset

variable {V : ∀ n, Choice (2 * n + 1) → ℝ} {m : ℕ} {h : ℕ → ℝ}

/-- Keep the heights of the loops in `T` and move all other loops to trivial places below. -/
noncomputable def hide (T : Finset ℕ) (h : ℕ → ℝ) (a : ℕ) : ℝ :=
  if a = 0 ∨ (a - 1) / 2 ∈ T then h a else -1 - a

theorem hide_cases (T : Finset ℕ) (h : ℕ → ℝ) (a : ℕ) :
    ((a = 0 ∨ (a - 1) / 2 ∈ T) ∧ hide T h a = h a) ∨
      (¬(a = 0 ∨ (a - 1) / 2 ∈ T) ∧ hide T h a = -1 - a) := by
  unfold hide
  split_ifs with H
  · exact .inl ⟨H, rfl⟩
  · exact .inr ⟨H, rfl⟩

theorem hide_injOn (hlow : ∀ a, -1 ≤ h a) {T : Finset ℕ} (hinj : Set.InjOn h (strands T)) :
    Function.Injective (hide T h) := by
  intro a b hab
  have pos {c : ℕ} (hc : ¬(c = 0 ∨ (c - 1) / 2 ∈ T)) : (1 : ℝ) ≤ c := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 fun e ↦ hc (.inl e)
  have mem {c : ℕ} (hc : c = 0 ∨ (c - 1) / 2 ∈ T) : c ∈ strands T := by
    rw [mem_strands]; tauto
  rcases hide_cases T h a with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
    rcases hide_cases T h b with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;> rw [e1, e2] at hab
  · exact hinj (mem h1) (mem h2) hab
  · linarith [hlow a, pos h2]
  · linarith [hlow b, pos h1]
  · exact_mod_cast (by linarith : (a : ℝ) = b)

/-- A hidden loop can be removed. -/
theorem IsFiniteType.value_hide_insert (hV : IsFiniteType m V) (hlow : ∀ a, -1 ≤ h a)
    {T S : Finset ℕ} (hinj : Set.InjOn h (strands T)) {k : ℕ} (hkT : k ∉ T) (hkS : k ∉ S) :
    value V (strands (insert k S)) (hide T h) = value V (strands S) (hide T h) := by
  have ha : hide T h (2 * k + 1) = -1 - (2 * k + 1 : ℕ) := by
    refine if_neg ?_
    rintro (h | h)
    · omega
    · exact hkT (by convert h using 1; omega)
  have hb : hide T h (2 * k + 2) = -1 - (2 * k + 2 : ℕ) := by
    refine if_neg ?_
    rintro (h | h)
    · omega
    · exact hkT (by convert h using 1; omega)
  have hS (c) (hc : c ∈ strands S) : c < 2 * k + 1 ∨ 2 * k + 2 < c := by
    rcases mem_strands.1 hc with h | ⟨h, h1⟩
    · omega
    · have : (c - 1) / 2 ≠ k := fun e ↦ hkS (e ▸ h1)
      omega
  rw [strands_insert]
  refine hV.value_remove (card_strands S) (by omega) (fun h ↦ ?_) (fun h ↦ ?_) hS
    (hide_injOn hlow hinj).injOn fun c hc ↦ ?_
  · have := hS _ h; omega
  · have := hS _ h; omega
  · rw [ha, hb]
    push_cast
    rcases hide_cases T h c with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · have := hlow c
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      constructor <;> rintro ⟨h1, h2⟩ <;> linarith
    · rcases hS c hc with h1 | h1
      · have : (c : ℝ) < 2 * k + 1 := by exact_mod_cast h1
        constructor <;> rintro ⟨h1, h2⟩ <;> linarith
      · have : (2 * k + 2 : ℝ) < c := by exact_mod_cast h1
        constructor <;> rintro ⟨h1, h2⟩ <;> linarith

theorem IsFiniteType.value_hide (hV : IsFiniteType m V) (hlow : ∀ a, -1 ≤ h a) {T S : Finset ℕ}
    (hinj : Set.InjOn h (strands T)) (hTS : T ⊆ S) :
    value V (strands S) (hide T h) = value V (strands T) h := by
  have key (F : Finset ℕ) (hF : Disjoint T F) :
      value V (strands (T ∪ F)) (hide T h) = value V (strands T) h := by
    induction F using Finset.induction_on with
    | empty =>
      rw [union_empty]
      refine value_congr fun a ha b hb ↦ ?_
      have e {c} (hc : c ∈ strands T) : hide T h c = h c :=
        if_pos (by rw [mem_strands] at hc; tauto)
      rw [e ha, e hb]
    | insert k F hk ih =>
      rw [disjoint_insert_right] at hF
      rw [union_insert, hV.value_hide_insert hlow hinj hF.1 (by simp [hF.1, hk]), ih hF.2]
  simpa [union_sdiff_of_subset hTS] using key (S \ T) disjoint_sdiff

/-- The loop of a strand. -/
def loopOf (a : ℕ) : Finset ℕ := if a = 0 then ∅ else {(a - 1) / 2}

theorem card_loopOf (a : ℕ) : (loopOf a).card ≤ 1 := by
  unfold loopOf
  split_ifs <;> simp

theorem hide_insert {T : Finset ℕ} {k a : ℕ} (hk : k ∉ loopOf a) :
    hide (insert k T) h a = hide T h a := by
  unfold hide
  have : (a = 0 ∨ (a - 1) / 2 ∈ insert k T) ↔ (a = 0 ∨ (a - 1) / 2 ∈ T) := by
    by_cases ha : a = 0
    · simp [ha]
    · have : (a - 1) / 2 ≠ k := fun e ↦ hk (by simp [loopOf, ha, e])
      simp [ha, this]
  simp only [this]

/-- The hypothesis on alternating sums in terms of `mobius`. -/
theorem IsFiniteType.mobius_flip (hV : IsFiniteType m V) (n : ℕ) (c : Choice (2 * n + 1))
    (E F : Finset (Crossing (2 * n + 1))) (hF : F.card = m + 1) :
    mobius (fun T ↦ V n (flip c (E ∪ T))) F = 0 := by
  by_cases hEF : Disjoint E F
  · have := hV.alternating n (flip c E) F hF
    rw [mobius, ← mul_zero ((-1) ^ F.card), ← this, mul_sum]
    refine sum_congr rfl fun T hT ↦ ?_
    have hET : Disjoint E T := hEF.mono_right (mem_powerset.1 hT)
    rw [flip_flip, hET.symmDiff_eq_sup, sup_eq_union, pow_add, mul_assoc]
  · obtain ⟨x, hxE, hxF⟩ := not_disjoint_iff.1 hEF
    exact mobius_eq_zero hxF fun T _ ↦ by rw [union_insert, insert_eq_of_mem (by simp [hxE])]

/-- **Lemma 6, first part.** The alternating sum over more than `2 m` loops is zero. -/
theorem IsFiniteType.mobius_value_eq_zero (hV : IsFiniteType m V) (hlow : ∀ a, -1 ≤ h a)
    {S : Finset ℕ} (hinj : Set.InjOn h (strands S)) (hS : 2 * m < S.card) :
    mobius (fun T ↦ value V (strands T) h) S = 0 := by
  let e := (strands S).orderEmbOfFin (card_strands S)
  let c (T : Finset ℕ) : Choice (2 * S.card + 1) := ofHeights (hide T h ∘ e)
  let D (T : Finset ℕ) : Finset (Crossing (2 * S.card + 1)) := {p | c T p ≠ c ∅ p}
  have hD (T) : flip (c ∅) (D T) = c T := by
    funext p
    by_cases hp : c T p = c ∅ p
    · simp [flip, D, hp]
    · simp only [flip, D, mem_filter, mem_univ, true_and, ne_eq, hp, not_false_eq_true, if_true]
      revert hp
      cases c T p <;> cases c ∅ p <;> simp
  have e1 (T) (hT : T ⊆ S) : value V (strands T) h = V S.card (flip (c ∅) (D T)) := by
    rw [hD, ← hV.value_hide hlow (hinj.mono (strands_mono hT)) hT, value_eq (card_strands S)]
  rw [mobius_congr e1]
  refine mobius_comp_eq_zero (g := fun E ↦ V S.card (flip (c ∅) E)) (m := m)
    (hV.mobius_flip S.card (c ∅)) D (fun p ↦ loopOf (e p.1.1) ∪ loopOf (e p.1.2)) (fun p ↦ ?_)
    (fun p k T hk ↦ ?_) hS
  · exact (card_union_le _ _).trans (add_le_add (card_loopOf _) (card_loopOf _))
  · simp only [mem_union, not_or] at hk
    simp only [D, c, mem_filter, mem_univ, true_and, ofHeights, Function.comp_apply,
      hide_insert hk.1, hide_insert hk.2]

/-- Exchange the two strands of every loop in `U`. -/
noncomputable def swap (U : Finset ℕ) (h : ℕ → ℝ) (a : ℕ) : ℝ :=
  if a ≠ 0 ∧ (a - 1) / 2 ∈ U then (if a % 2 = 1 then h (a + 1) else h (a - 1)) else h a

/-- The strand whose height is copied in the doubled system. -/
def base (a : ℕ) : ℕ := if a = 0 then 0 else if a % 4 = 0 then a / 2 - 1 else a / 2 + 1

/-- The strands of the second loop of each pair. -/
def IsCopy (a : ℕ) : Prop := a ≠ 0 ∧ (a % 4 = 3 ∨ a % 4 = 0)

open Classical in
/-- Every loop `k` is replaced by two loops: `2 k` has the old heights, and `2 k + 1` runs back
slightly above it. -/
noncomputable def double (ε : ℝ) (h : ℕ → ℝ) (a : ℕ) : ℝ :=
  h (base a) + if IsCopy a then ε else 0

theorem base_mem {S E : Finset ℕ} (hE : ∀ j ∈ E, j / 2 ∈ S) {a : ℕ} (ha : a ∈ strands E) :
    base a ∈ strands S := by
  rw [mem_strands] at ha ⊢
  rcases ha with rfl | ⟨h1, h2⟩
  · simp [base]
  · right
    have := hE _ h2
    unfold base
    rw [if_neg h1]
    split_ifs with h3
    · exact ⟨by omega, by convert this using 1; omega⟩
    · exact ⟨by omega, by convert this using 1; omega⟩

theorem eq_of_base_eq {a b : ℕ} (h : base a = base b) (h' : IsCopy a ↔ IsCopy b) : a = b := by
  unfold base IsCopy at *
  split_ifs at h <;> omega

section Double

variable {ε : ℝ} {S E : Finset ℕ}

theorem double_cases (ε : ℝ) (h : ℕ → ℝ) (a : ℕ) :
    (IsCopy a ∧ double ε h a = h (base a) + ε) ∨ (¬IsCopy a ∧ double ε h a = h (base a)) := by
  unfold double
  by_cases H : IsCopy a <;> simp [H]

theorem double_injOn (hinj : Set.InjOn h (strands S)) (hε : 0 < ε)
    (gap : ∀ a ∈ strands S, ∀ b ∈ strands S, h a < h b → h a + ε < h b)
    (hE : ∀ j ∈ E, j / 2 ∈ S) : Set.InjOn (double ε h) (strands E) := by
  intro a ha b hb hab
  have ha' := base_mem hE ha
  have hb' := base_mem hE hb
  have hbase : base a = base b := by
    refine hinj ha' hb' ?_
    rcases lt_trichotomy (h (base a)) (h (base b)) with H | H | H
    · have := gap _ ha' _ hb' H
      rcases double_cases ε h a with ⟨-, e1⟩ | ⟨-, e1⟩ <;>
        rcases double_cases ε h b with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith
    · exact H
    · have := gap _ hb' _ ha' H
      rcases double_cases ε h a with ⟨-, e1⟩ | ⟨-, e1⟩ <;>
        rcases double_cases ε h b with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith
  refine eq_of_base_eq hbase ?_
  rcases double_cases ε h a with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
    rcases double_cases ε h b with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;> rw [e1, e2, hbase] at hab
  · simp [h1, h2]
  · linarith
  · linarith
  · simp [h1, h2]

/-- No height of the doubled system lies between a height and its copy. -/
theorem double_between (gap : ∀ a ∈ strands S, ∀ b ∈ strands S, h a < h b → h a + ε < h b)
    (hE : ∀ j ∈ E, j / 2 ∈ S) {c : ℕ} (hc : c ∈ strands S) {a : ℕ}
    (ha : a ∈ strands E) : ¬(h c < double ε h a ∧ double ε h a < h c + ε) := by
  rintro ⟨h1, h2⟩
  have ha' := base_mem hE ha
  rcases lt_trichotomy (h (base a)) (h c) with H | H | H
  · have := gap _ ha' _ hc H
    rcases double_cases ε h a with ⟨-, e⟩ | ⟨-, e⟩ <;> linarith
  · rcases double_cases ε h a with ⟨-, e⟩ | ⟨-, e⟩ <;> linarith
  · have := gap _ hc _ ha' H
    rcases double_cases ε h a with ⟨-, e⟩ | ⟨-, e⟩ <;> linarith

/-- The heights of the loop `2 k` and of its copy `2 k + 1`. -/
theorem double_loop (ε : ℝ) (h : ℕ → ℝ) (k : ℕ) :
    double ε h (4 * k + 1) = h (2 * k + 1) ∧ double ε h (4 * k + 2) = h (2 * k + 2) ∧
      double ε h (4 * k + 3) = h (2 * k + 2) + ε ∧ double ε h (4 * k + 4) = h (2 * k + 1) + ε := by
  have b1 : base (4 * k + 1) = 2 * k + 1 := by unfold base; split_ifs <;> omega
  have b2 : base (4 * k + 2) = 2 * k + 2 := by unfold base; split_ifs <;> omega
  have b3 : base (4 * k + 3) = 2 * k + 2 := by unfold base; split_ifs <;> omega
  have b4 : base (4 * k + 4) = 2 * k + 1 := by unfold base; split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [double, b1, if_neg (by unfold IsCopy; omega), add_zero]
  · rw [double, b2, if_neg (by unfold IsCopy; omega), add_zero]
  · rw [double, b3, if_pos (by unfold IsCopy; omega)]
  · rw [double, b4, if_pos (by unfold IsCopy; omega)]

theorem strands_insert_pair (E : Finset ℕ) (k : ℕ) :
    strands (insert (2 * k) (insert (2 * k + 1) E)) =
      insert (4 * k + 2) (insert (4 * k + 3) (insert (4 * k + 1) (insert (4 * k + 4)
        (strands E)))) := by
  rw [strands_insert, strands_insert]
  ext x
  simp only [mem_insert, show 2 * (2 * k) = 4 * k by ring,
    show 2 * (2 * k + 1) = 4 * k + 2 by ring]
  tauto

theorem lt_or_lt_of_mem_strands {E : Finset ℕ} {k c : ℕ} (h1 : 2 * k ∉ E) (h2 : 2 * k + 1 ∉ E)
    (hc : c ∈ strands E) : c < 4 * k + 1 ∨ 4 * k + 4 < c := by
  rcases mem_strands.1 hc with h | ⟨h, h3⟩
  · omega
  · have h4 : (c - 1) / 2 ≠ 2 * k := fun e ↦ h1 (e ▸ h3)
    have h5 : (c - 1) / 2 ≠ 2 * k + 1 := fun e ↦ h2 (e ▸ h3)
    omega

/-- A loop followed by its copy can be removed. -/
theorem IsFiniteType.value_double (hV : IsFiniteType m V) (hinj : Set.InjOn h (strands S))
    (hε : 0 < ε) (gap : ∀ a ∈ strands S, ∀ b ∈ strands S, h a < h b → h a + ε < h b)
    (hE : ∀ j ∈ E, j / 2 ∈ S) {k : ℕ} (hk : k ∈ S) (h1 : 2 * k ∉ E) (h2 : 2 * k + 1 ∉ E) :
    value V (strands (insert (2 * k) (insert (2 * k + 1) E))) (double ε h)
      = value V (strands E) (double ε h) := by
  have hE' : ∀ j ∈ insert (2 * k) (insert (2 * k + 1) E), j / 2 ∈ S := by
    intro j hj
    rcases mem_insert.1 hj with rfl | hj
    · convert hk using 1; omega
    rcases mem_insert.1 hj with rfl | hj
    · convert hk using 1; omega
    · exact hE j hj
  have hX (c) (hc : c ∈ strands E) := lt_or_lt_of_mem_strands h1 h2 hc
  have hm {a : ℕ} (ha : 4 * k + 1 ≤ a) (ha' : a ≤ 4 * k + 4) : a ∉ strands E := fun h ↦ by
    have := hX a h; omega
  have e := strands_insert_pair E k
  have hinj' := double_injOn hinj hε gap hE'
  obtain ⟨d1, d2, d3, d4⟩ := double_loop ε h k
  have m1 : 2 * k + 1 ∈ strands S := by
    rw [mem_strands, show (2 * k + 1 - 1) / 2 = k by omega]
    exact .inr ⟨by omega, hk⟩
  have m2 : 2 * k + 2 ∈ strands S := by
    rw [mem_strands, show (2 * k + 2 - 1) / 2 = k by omega]
    exact .inr ⟨by omega, hk⟩
  have hcard : (insert (4 * k + 1) (insert (4 * k + 4) (strands E))).card
      = 2 * (E.card + 1) + 1 := by
    rw [card_insert_of_notMem, card_insert_of_notMem (hm (by omega) le_rfl), card_strands]
    · ring
    · simp only [mem_insert, not_or]
      exact ⟨by omega, hm le_rfl (by omega)⟩
  have key1 := hV.value_remove (card_strands E) (a := 4 * k + 1) (b := 4 * k + 4) (by omega)
    (hm le_rfl (by omega)) (hm (by omega) le_rfl) hX
    (hinj'.mono (by rw [e]; intro x; simp only [coe_insert, Set.mem_insert_iff]; tauto))
    fun c hc ↦ by
      rw [d1, d4]
      exact ⟨double_between gap hE m1 hc, fun h ↦ by linarith [h.1, h.2]⟩
  have key2 := hV.value_remove hcard (a := 4 * k + 2) (b := 4 * k + 3) (by omega)
    (by
      simp only [mem_insert, not_or]
      exact ⟨by omega, by omega, hm (by omega) (by omega)⟩)
    (by
      simp only [mem_insert, not_or]
      exact ⟨by omega, by omega, hm (by omega) (by omega)⟩)
    (fun c hc ↦ by
      rcases mem_insert.1 hc with rfl | hc
      · omega
      rcases mem_insert.1 hc with rfl | hc
      · omega
      · have := hX c hc; omega)
    (by rw [← e]; exact hinj')
    fun c hc ↦ by
      rw [d2, d3]
      refine ⟨double_between gap hE' m2 ?_, fun h ↦ by linarith [h.1, h.2]⟩
      rw [e]
      simp only [mem_insert] at hc ⊢
      tauto
  rw [e, key2, key1]

end Double

/-- Where the loops go in the doubled system: those in `U` are replaced by their copies. -/
def place (U : Finset ℕ) (k : ℕ) : ℕ := if k ∈ U then 2 * k + 1 else 2 * k

theorem place_strictMono (U : Finset ℕ) : StrictMono (place U) := fun a b h ↦ by
  unfold place
  split_ifs <;> omega

/-- The strand map induced by a map `f` of loops. -/
def lift (f : ℕ → ℕ) (a : ℕ) : ℕ := if a = 0 then 0 else 2 * f ((a - 1) / 2) + 1 + (a - 1) % 2

theorem lift_strictMono {f : ℕ → ℕ} (hf : StrictMono f) : StrictMono (lift f) := fun a b hab ↦ by
  have := hf.monotone (show (a - 1) / 2 ≤ (b - 1) / 2 by omega)
  have h' : (a - 1) / 2 < (b - 1) / 2 → f ((a - 1) / 2) < f ((b - 1) / 2) := fun h ↦ hf h
  unfold lift
  split_ifs <;> omega

theorem strands_image (f : ℕ → ℕ) (T : Finset ℕ) :
    strands (T.image f) = (strands T).image (lift f) := by
  ext x
  simp only [mem_strands, mem_image]
  constructor
  · rintro (rfl | ⟨h1, k, hk, h2⟩)
    · exact ⟨0, .inl rfl, rfl⟩
    · refine ⟨2 * k + 1 + (x - 1) % 2, .inr ⟨by omega, by convert hk using 1; omega⟩, ?_⟩
      have e1 : (2 * k + 1 + (x - 1) % 2 - 1) / 2 = k := by omega
      rw [lift, if_neg (by omega), e1, h2]
      omega
  · rintro ⟨a, rfl | ⟨h1, h2⟩, rfl⟩
    · exact .inl rfl
    · rw [lift, if_neg h1]
      exact .inr ⟨by omega, _, h2, by omega⟩

theorem value_strands_image {f : ℕ → ℕ} (hf : StrictMono f) (T : Finset ℕ) :
    value V (strands (T.image f)) h = value V (strands T) (h ∘ lift f) := by
  rw [strands_image, value_image ((lift_strictMono hf).strictMonoOn _)]

theorem swap_eq_base (U : Finset ℕ) (h : ℕ → ℝ) (a : ℕ) :
    swap U h a = h (base (lift (place U) a)) := by
  by_cases ha : a = 0
  · simp [swap, lift, base, ha]
  · by_cases hU : (a - 1) / 2 ∈ U
    · rw [swap, if_pos ⟨ha, hU⟩]
      simp only [lift, if_neg ha, place, if_pos hU, base]
      split_ifs <;> first | omega | (congr 1; omega)
    · rw [swap, if_neg (by tauto)]
      simp only [lift, if_neg ha, place, if_neg hU, base]
      split_ifs <;> first | omega | (congr 1; omega)

theorem value_place {ε : ℝ} {S T U : Finset ℕ} (hTS : T ⊆ S) (hε : 0 < ε)
    (gap : ∀ a ∈ strands S, ∀ b ∈ strands S, h a < h b → h a + ε < h b)
    (hinj : Set.InjOn h (strands S)) :
    value V (strands (T.image (place U))) (double ε h) = value V (strands T) (swap U h) := by
  set F := lift (place U) with hF
  have hm {a : ℕ} (ha : a ∈ strands T) : base (F a) ∈ strands S := by
    refine base_mem (E := T.image (place U)) (fun j hj ↦ ?_)
      (strands_image _ T ▸ mem_image_of_mem F ha)
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hj
    convert hTS hk using 1
    unfold place
    split_ifs <;> omega
  rw [value_strands_image (place_strictMono U)]
  refine value_congr fun a ha b hb ↦ ?_
  rw [swap_eq_base, swap_eq_base]
  have g1 := gap _ (hm ha) _ (hm hb)
  have g2 := gap _ (hm hb) _ (hm ha)
  simp only [Function.comp_apply]
  rcases lt_trichotomy (h (base (F a))) (h (base (F b))) with H | H | H
  · have := g1 H
    rcases double_cases ε h (F a) with ⟨-, e1⟩ | ⟨-, e1⟩ <;>
      rcases double_cases ε h (F b) with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e1, e2] <;>
      exact iff_of_true (by linarith) H
  · have H' := hinj (hm ha) (hm hb) H
    have h0 : a = 0 ↔ b = 0 := by
      simp only [hF, lift, base, place] at H'
      split_ifs at H' <;> omega
    have hk : (a - 1) / 2 = (b - 1) / 2 := by
      simp only [hF, lift, base, place] at H'
      split_ifs at H' <;> omega
    have hab : F a = F b := by
      refine eq_of_base_eq H' ?_
      simp only [hF, lift, IsCopy, h0, hk]
      split_ifs <;> omega
    rw [(lift_strictMono (place_strictMono U)).injective hab]
    simp
  · have := g2 H
    rcases double_cases ε h (F a) with ⟨-, e1⟩ | ⟨-, e1⟩ <;>
      rcases double_cases ε h (F b) with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e1, e2] <;>
      exact iff_of_false (by linarith) (by linarith)

/-- There is room for the copies. -/
theorem exists_gap (X : Finset ℕ) (h : ℕ → ℝ) :
    ∃ ε > 0, ∀ a ∈ X, ∀ b ∈ X, h a < h b → h a + ε < h b := by
  have : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ a ∈ X, ∀ b ∈ X, h a < h b → h a + ε < h b := by
    refine (Filter.eventually_all_finset X).2 fun a _ ↦
      (Filter.eventually_all_finset X).2 fun b _ ↦ ?_
    by_cases hab : h a < h b
    · have : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε < h b - h a :=
        nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 hab))
      filter_upwards [this] with ε hε _ using by linarith
    · exact .of_forall fun _ H ↦ absurd H hab
  obtain ⟨ε, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
  exact ⟨ε, h2, h1⟩

/-- The places of the loops in `S`, sorted by membership in `R` and `U`. -/
theorem image_place {S R U : Finset ℕ} (hRS : R ⊆ S) (hU : U ⊆ R) :
    (S \ R).image (2 * ·) ∪ (R \ U).image (2 * ·) ∪ U.image (2 * · + 1) = S.image (place U) := by
  ext x
  simp only [mem_union, mem_image, mem_sdiff, place]
  constructor
  · rintro ((⟨k, ⟨h1, h2⟩, rfl⟩ | ⟨k, ⟨h1, h2⟩, rfl⟩) | ⟨k, h1, rfl⟩)
    · exact ⟨k, h1, if_neg fun h ↦ h2 (hU h)⟩
    · exact ⟨k, hRS h1, if_neg h2⟩
    · exact ⟨k, hRS (hU h1), if_pos h1⟩
  · rintro ⟨k, h1, rfl⟩
    by_cases h2 : k ∈ U
    · exact .inr ⟨k, h2, (if_pos h2).symm⟩
    · rw [if_neg h2]
      by_cases h3 : k ∈ R
      · exact .inl (.inr ⟨k, ⟨h3, h2⟩, rfl⟩)
      · exact .inl (.inl ⟨k, ⟨h1, h3⟩, rfl⟩)

/-- **Lemma 7 for several places.** Symmetrizing the places in `R` gives zero as soon as there are
more than `2 m` places when those in `R` count twice. -/
theorem IsFiniteType.sum_mobius_swap (hV : IsFiniteType m V) (hlow : ∀ a, -1 ≤ h a)
    {S R : Finset ℕ} (hRS : R ⊆ S) (hinj : Set.InjOn h (strands S))
    (hS : 2 * m < S.card + R.card) :
    ∑ U ∈ R.powerset, mobius (fun T ↦ value V (strands T) (swap U h)) S = 0 := by
  obtain ⟨ε, hε, gap⟩ := exists_gap (strands S) h
  let w (E : Finset ℕ) : ℝ := value V (strands E) (double ε h)
  let p (k : ℕ) := 2 * k
  let q (k : ℕ) := 2 * k + 1
  let A := (S \ R).image p
  have e1 (U) (hU : U ⊆ R) : mobius (fun T ↦ value V (strands T) (swap U h)) S
      = mobius w (A ∪ (R \ U).image p ∪ U.image q) := by
    rw [image_place hRS hU, mobius_image _ (place_strictMono U).injective.injOn]
    exact mobius_congr fun T hT ↦ (value_place hT hε gap hinj).symm
  have hsub : ∀ j ∈ A ∪ R.image p ∪ R.image q, j / 2 ∈ S := by
    intro j hj
    simp only [A, p, q, mem_union, mem_image, mem_sdiff] at hj
    rcases hj with (⟨k, ⟨h1, -⟩, rfl⟩ | ⟨k, h1, rfl⟩) | ⟨k, h1, rfl⟩
    · convert h1 using 1; omega
    · convert hRS h1 using 1; omega
    · convert hRS h1 using 1; omega
  rw [sum_congr rfl fun U hU ↦ e1 U (mem_powerset.1 hU), sum_mobius_reverse]
  · have hlow' (a) : -1 ≤ double ε h a := by
      rcases double_cases ε h a with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> linarith [hlow (base a)]
    have hpi : Function.Injective p := fun a b h ↦ by simp only [p] at h; omega
    have hqi : Function.Injective q := fun a b h ↦ by simp only [q] at h; omega
    rw [hV.mobius_value_eq_zero hlow' (double_injOn hinj hε gap hsub), mul_zero]
    rw [← image_union, sdiff_union_of_subset hRS, card_union_of_disjoint,
      card_image_of_injective _ hpi, card_image_of_injective _ hqi]
    · exact hS
    · rw [disjoint_left]
      simp only [p, q, mem_image, not_exists, not_and]
      rintro _ ⟨k, -, rfl⟩ j - h
      omega
  · rintro (a | a) (b | b) h <;> simp only [Sum.elim_inl, Sum.elim_inr, p, q] at h
    · congr 1; omega
    · omega
    · omega
    · congr 1; omega
  · intro k hk
    simp only [A, p, q, mem_image, mem_sdiff, not_exists, not_and]
    refine ⟨fun j hj h ↦ hj.2 ?_, fun j hj h ↦ ?_⟩
    · convert hk using 1; omega
    · omega
  · intro k hk T hT h1 h2
    exact hV.value_double hinj hε gap (fun j hj ↦ hsub j (hT hj)) (hRS hk) h1 h2

end Petal
