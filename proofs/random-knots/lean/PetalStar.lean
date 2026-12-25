import PetalMobius

/-!
# Petal diagrams and the three facts from topology

For odd `N` the star diagram is the closed polygon with `N` straight strands that joins the tips of
the petals. Two strands cross once if they are not cyclic neighbours, and otherwise not at all. A
crossing choice has one bit for every pair of strands, which says whether the earlier strand is the
upper one. The bits of cyclic neighbours have no meaning and are ignored. If the choice comes from
heights of the strands, the knot is that of the petal diagram with these heights.

`IsFiniteType m V` collects what the proof uses about a knot invariant `v` of finite type and order
at most `m`. Here `V n c` is the value of `v` on the star diagram with `2 n + 1` strands and
crossing choice `c`. For one strand it is the value on the trivial knot.
-/

namespace Petal

open Finset

/-- A pair of strands. It is a crossing of the star diagram unless the strands are cyclic
neighbours. -/
abbrev Crossing (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}

/-- For every pair we choose whether the earlier strand is the upper one. -/
abbrev Choice (N : ℕ) := Crossing N → Bool

/-- Change the crossings in `T`. -/
def flip {N : ℕ} (c : Choice N) (T : Finset (Crossing N)) : Choice N :=
  fun p ↦ if p ∈ T then !c p else c p

/-- The crossing choice of the petal diagram with the given heights. -/
noncomputable def ofHeights {N : ℕ} (h : Fin N → ℝ) : Choice N := fun p ↦ decide (h p.1.2 < h p.1.1)

/-- The strands that remain when the strands `i` and `i + 1` are removed. -/
def skip {N : ℕ} (i : ℕ) (j : Fin N) : Fin (N + 2) :=
  if j.1 < i then ⟨j, by omega⟩ else ⟨j + 2, by omega⟩

/-- The facts about a knot invariant of finite type and order at most `m` on which the proof
rests. The number `V n c` is its value on the star diagram with `2 n + 1` strands. -/
structure IsFiniteType (m : ℕ) (V : ∀ n, Choice (2 * n + 1) → ℝ) : Prop where
  /-- The alternating sum over the changes of `m + 1` bits is zero. If one of them is ignored, the
  terms cancel in pairs. Otherwise the sum is a derivative of order `m + 1` up to its sign. -/
  alternating (n : ℕ) (c : Choice (2 * n + 1)) (S : Finset (Crossing (2 * n + 1)))
    (hS : S.card = m + 1) : ∑ T ∈ S.powerset, (-1) ^ T.card * V n (flip c T) = 0
  /-- The top strand of a petal diagram can be moved to the bottom. -/
  rotate (n : ℕ) (h h' : Fin (2 * n + 1) → ℝ) (hh : h.Injective) (i : Fin (2 * n + 1))
    (top : ∀ j ≠ i, h j < h i) (bottom : ∀ j ≠ i, h' i < h' j) (rest : ∀ j ≠ i, h' j = h j) :
    V n (ofHeights h) = V n (ofHeights h')
  /-- Two consecutive strands of neighbouring heights can be removed from a petal diagram. -/
  remove (n : ℕ) (h : Fin (2 * n + 3) → ℝ) (hh : h.Injective) (i : ℕ) (hi : i + 1 < 2 * n + 3)
    (between : ∀ j, ¬(h ⟨i, by omega⟩ < h j ∧ h j < h ⟨i + 1, hi⟩) ∧
      ¬(h ⟨i + 1, hi⟩ < h j ∧ h j < h ⟨i, by omega⟩)) :
    V (n + 1) (ofHeights h) = V n (ofHeights (h ∘ skip i))

theorem flip_flip {N : ℕ} (c : Choice N) (S T : Finset (Crossing N)) :
    flip (flip c S) T = flip c (symmDiff S T) := by
  funext p
  by_cases h1 : p ∈ S <;> by_cases h2 : p ∈ T <;> simp [flip, mem_symmDiff, h1, h2]

theorem ofHeights_congr {N : ℕ} {h h' : Fin N → ℝ} (H : ∀ i j, h i < h j ↔ h' i < h' j) :
    ofHeights h = ofHeights h' := by
  funext p
  simp only [ofHeights, H]

/-- The value of `V` on the petal diagram formed by the strands in `X`, where `h` gives the heights.
It is zero if the number of strands is even. -/
noncomputable def value (V : ∀ n, Choice (2 * n + 1) → ℝ) (X : Finset ℕ) (h : ℕ → ℝ) : ℝ :=
  if hX : X.card = 2 * ((X.card - 1) / 2) + 1 then
    V ((X.card - 1) / 2) (ofHeights (h ∘ X.orderEmbOfFin hX)) else 0

variable {V : ∀ n, Choice (2 * n + 1) → ℝ} {X : Finset ℕ} {h h' : ℕ → ℝ} {n : ℕ}

theorem value_eq (hX : X.card = 2 * n + 1) :
    value V X h = V n (ofHeights (h ∘ X.orderEmbOfFin hX)) := by
  obtain rfl : n = (X.card - 1) / 2 := by omega
  rw [value, dif_pos hX]

/-- Only the order of the heights matters. -/
theorem value_congr (H : ∀ a ∈ X, ∀ b ∈ X, (h a < h b ↔ h' a < h' b)) :
    value V X h = value V X h' := by
  unfold value
  split_ifs with hX
  · congr 1
    exact ofHeights_congr fun i j ↦ H _ (X.orderEmbOfFin_mem hX i) _ (X.orderEmbOfFin_mem hX j)
  · rfl

/-- Strands can be renamed if their order is kept. -/
theorem value_image {f : ℕ → ℕ} (hf : StrictMonoOn f X) :
    value V (X.image f) h = value V X (h ∘ f) := by
  have hc : (X.image f).card = X.card := card_image_of_injOn hf.injOn
  by_cases hX : X.card = 2 * ((X.card - 1) / 2) + 1
  · rw [value_eq (hc.trans hX), value_eq hX, Function.comp_assoc]
    congr 3
    refine (orderEmbOfFin_unique _ (fun x ↦ mem_image_of_mem f (X.orderEmbOfFin_mem hX x))
      fun x y hxy ↦ ?_).symm
    exact hf (X.orderEmbOfFin_mem hX x) (X.orderEmbOfFin_mem hX y)
      ((X.orderEmbOfFin hX).strictMono hxy)
  · rw [value, value, dif_neg hX, dif_neg (by rwa [hc])]

theorem skip_strictMono {N : ℕ} (i : ℕ) : StrictMono (skip (N := N) i) := fun a b hab ↦ by
  have : a.1 < b.1 := hab
  rw [Fin.lt_def]
  unfold skip
  split_ifs <;> simp <;> omega

/-- Two strands of `X` that are consecutive in `X` and have neighbouring heights can be removed. -/
theorem IsFiniteType.value_remove {m : ℕ} (hV : IsFiniteType m V) (hX : X.card = 2 * n + 1)
    {a b : ℕ} (hab : a < b) (ha : a ∉ X) (hb : b ∉ X) (hX' : ∀ c ∈ X, c < a ∨ b < c)
    (hinj : Set.InjOn h ↑(insert a (insert b X)))
    (between : ∀ c ∈ X, ¬(h a < h c ∧ h c < h b) ∧ ¬(h b < h c ∧ h c < h a)) :
    value V (insert a (insert b X)) h = value V X h := by
  set Y := insert a (insert b X) with hY
  have hcard : Y.card = 2 * n + 3 := by
    rw [hY, card_insert_of_notMem (by simp [hab.ne, ha]), card_insert_of_notMem hb, hX]
  let e := Y.orderEmbOfFin hcard
  have he (i) : e i ∈ Y := Y.orderEmbOfFin_mem hcard i
  have hsurj (c) (hc : c ∈ Y) : ∃ i, e i = c := by
    have : c ∈ Set.range e := by rw [Y.range_orderEmbOfFin hcard]; exact hc
    exact this
  obtain ⟨i, hi⟩ := hsurj a (by simp [hY])
  obtain ⟨j, hj⟩ := hsurj b (by simp [hY])
  have hij : i < j := e.lt_iff_lt.1 (by rw [hi, hj]; exact hab)
  have hj' : j.1 = i.1 + 1 := by
    by_contra hne
    have hlt : i.1 + 1 < j.1 := by have : i.1 < j.1 := hij; omega
    let k : Fin (2 * n + 3) := ⟨i + 1, by omega⟩
    have h1 : a < e k := hi ▸ e.strictMono (show i < k from Nat.lt_succ_self _)
    have h2 : e k < b := hj ▸ e.strictMono (show k < j from hlt)
    rcases mem_insert.1 (he k) with h3 | h3
    · omega
    rcases mem_insert.1 h3 with h4 | h4
    · omega
    · rcases hX' _ h4 with h5 | h5 <;> omega
  have hi1 : i.1 + 1 < 2 * n + 3 := by omega
  have hj2 : (⟨i.1 + 1, hi1⟩ : Fin (2 * n + 3)) = j := Fin.ext hj'.symm
  rw [value_eq (n := n + 1) (show Y.card = 2 * (n + 1) + 1 by omega), value_eq hX]
  refine (hV.remove n (h ∘ e) ?_ i hi1 fun k ↦ ?_).trans ?_
  · exact fun x y hxy ↦ e.injective (hinj (he x) (he y) hxy)
  · simp only [Function.comp_apply, Fin.eta, hj2, hi, hj]
    rcases mem_insert.1 (he k) with h3 | h3
    · simp [h3]
    rcases mem_insert.1 h3 with h4 | h4
    · simp [h4]
    · exact between _ h4
  · rw [Function.comp_assoc]
    congr 3
    refine orderEmbOfFin_unique hX (fun k ↦ ?_) fun x y hxy ↦ e.strictMono (skip_strictMono i hxy)
    have hk : skip (N := 2 * n + 1) i k ≠ i ∧ skip (N := 2 * n + 1) i k ≠ j := by
      constructor <;> intro hc <;> have := congrArg Fin.val hc <;> unfold skip at this <;>
        split_ifs at this <;> simp at this <;> omega
    rcases mem_insert.1 (he (skip i k)) with h3 | h3
    · exact absurd (e.injective (h3.trans hi.symm)) hk.1
    rcases mem_insert.1 h3 with h4 | h4
    · exact absurd (e.injective (h4.trans hj.symm)) hk.2
    · exact h4

/-- The strands of the loops in `T` and the strand `0`. The loop `k` consists of the strands
`2 k + 1` and `2 k + 2`. -/
def strands (T : Finset ℕ) : Finset ℕ :=
  insert 0 (T.image (2 * · + 1) ∪ T.image (2 * · + 2))

theorem mem_strands {T : Finset ℕ} {a : ℕ} :
    a ∈ strands T ↔ a = 0 ∨ (a ≠ 0 ∧ (a - 1) / 2 ∈ T) := by
  simp only [strands, mem_insert, mem_union, mem_image]
  constructor
  · rintro (h | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact .inl h
    · exact .inr ⟨by omega, by convert hk using 1; omega⟩
    · exact .inr ⟨by omega, by convert hk using 1; omega⟩
  · rintro (h | ⟨h, hk⟩)
    · exact .inl h
    · rcases Nat.even_or_odd' a with ⟨c, rfl | rfl⟩
      · exact .inr (.inr ⟨_, hk, by omega⟩)
      · exact .inr (.inl ⟨_, hk, by omega⟩)

theorem strands_insert (T : Finset ℕ) (k : ℕ) :
    strands (insert k T) = insert (2 * k + 1) (insert (2 * k + 2) (strands T)) := by
  ext a
  simp only [mem_insert, mem_strands]
  constructor
  · rintro (h | ⟨h, h1 | h1⟩)
    · exact .inr (.inr (.inl h))
    · omega
    · exact .inr (.inr (.inr ⟨h, h1⟩))
  · rintro (h | h | h | ⟨h, h1⟩)
    · exact .inr ⟨by omega, .inl (by omega)⟩
    · exact .inr ⟨by omega, .inl (by omega)⟩
    · exact .inl h
    · exact .inr ⟨h, .inr h1⟩

theorem strands_empty : strands ∅ = {0} := by simp [strands]

theorem card_strands (T : Finset ℕ) : (strands T).card = 2 * T.card + 1 := by
  induction T using Finset.induction_on with
  | empty => simp [strands_empty]
  | insert k T hk ih =>
    rw [strands_insert, card_insert_of_notMem, card_insert_of_notMem, ih,
      card_insert_of_notMem hk]
    · ring
    · rw [mem_strands]
      rintro (h | ⟨-, h⟩)
      · omega
      · exact hk (by convert h using 1; omega)
    · rw [mem_insert, mem_strands]
      rintro (h | h | ⟨-, h⟩)
      · omega
      · omega
      · exact hk (by convert h using 1; omega)

theorem strands_mono {S T : Finset ℕ} (h : S ⊆ T) : strands S ⊆ strands T := fun a ha ↦ by
  rw [mem_strands] at ha ⊢
  exact ha.imp_right fun ⟨h1, h2⟩ ↦ ⟨h1, h h2⟩

end Petal
