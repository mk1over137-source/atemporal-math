/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this part of the Lean proof for the petal count manuscript.
-/
import StretchAltGaps
import StretchAltBad
import StretchAltClean

/-!
# One layer with a small loss

A new layer of d blocks is inserted into every timed word of r pairs with disjoint available
pairs. The mean number of bad blocks over all insertions is at most 24 d / (2r+1).
-/

namespace StretchAlt

open Finset PetalRepair PetalInsert PetalUpper

variable {d r k n : ℕ}

private theorem max_injective {w : Equiv.Perm (Fin n)} {p q : Fin k → Fin n}
    (hp : StrictMono p) (hq : ∀ i, (p i).val + 1 = (q i).val)
    (sep : ∀ i j, (p i).val + 1 ≠ (p j).val) :
    Function.Injective (fun i => max (w (p i)) (w (q i))) := by
  intro i j h
  dsimp only at h
  have h₁ := hq i
  have h₂ := hq j
  rcases max_choice (w (p i)) (w (q i)) with e|e <;>
    rcases max_choice (w (p j)) (w (q j)) with f|f <;>
    rw [e,f] at h <;> replace h := w.injective h
  · exact hp.injective h
  · exact (sep j i (by omega)).elim
  · exact (sep i j (by omega)).elim
  · exact hp.injective (by omega)

/-- The paired gaps of a word with k disjoint available pairs. The gap e x lies inside the pair x
in position, the gap l x lies inside it in height. -/
theorem word_gaps {w : Equiv.Perm (Fin (2*r))} (h : DisjointStarts w k) :
    ∃ e l : Fin k → Fin (2*r+1), Function.Injective e ∧ Function.Injective l ∧
      (∀ i j : Fin (2*r), i.val + 1 = j.val → Adj (w i) (w j) →
        ∃ x, e x = j.castSucc ∧ l x = (max (w i) (w j)).castSucc) ∧
      (∀ y b x, side (w y) b = l x → ∃ b', side y b' = e x) ∧
      (∀ y b b' x x', side y b = e x → side y b' = e x' → x = x') ∧
      (∀ x, #{y | ∃ b, side y b = e x} ≤ 2) := by
  obtain ⟨p, hp, hs, hsep⟩ := h
  have ht (x) : p x ∈ starts w := by rw [hs]; exact Set.mem_range_self x
  choose q hq hw using fun x => show ∃ j, (p x).val + 1 = j.val ∧
    Adj (w (p x)) (w j) from ht x
  have hi : Function.Injective q := by
    intro i j he
    have := hq i
    have := hq j
    exact hp.injective (by omega)
  have touch (y : Fin (2*r)) (b : Bool) (x : Fin k) (h : side y b = (q x).castSucc) :
      y = p x ∨ y = q x := by
    have h' := congrArg Fin.val h
    have := hq x
    cases b <;> simp only [side, ite_true, ite_false, Bool.false_eq_true, Fin.val_succ,
      Fin.val_castSucc] at h'
    · exact .inr (Fin.ext h')
    · exact .inl (Fin.ext (by omega))
  refine ⟨fun x => (q x).castSucc, fun x => (max (w (p x)) (w (q x))).castSucc,
    (Fin.castSucc_injective _).comp hi,
    (Fin.castSucc_injective _).comp (max_injective hp hq hsep), ?_, ?_, ?_, ?_⟩
  · intro i j hij ha
    have hm : i ∈ starts w := ⟨j, hij, ha⟩
    rw [hs] at hm
    obtain ⟨x, rfl⟩ := hm
    have hj : q x = j := Fin.ext ((hq x).symm.trans hij)
    subst hj
    exact ⟨x, rfl, rfl⟩
  · intro y b x h
    have h' := congrArg Fin.val h
    have hy : y = p x ∨ y = q x := by
      have a := hw x
      have hm : (w y).val = (w (p x)).val ∨ (w y).val = (w (q x)).val := by
        unfold Adj at a
        cases b <;> simp only [side, ite_true, ite_false, Bool.false_eq_true, Fin.val_succ,
          Fin.val_castSucc] at h' <;>
          rcases le_total (w (p x)) (w (q x)) with hle | hle <;>
          first | rw [max_eq_right hle] at h' | rw [max_eq_left hle] at h'
        all_goals omega
      exact hm.imp (fun h => w.injective (Fin.ext h)) (fun h => w.injective (Fin.ext h))
    rcases hy with rfl | rfl
    · exact ⟨true, Fin.ext (by simpa [side] using hq x)⟩
    · exact ⟨false, rfl⟩
  · intro y b b' x x' h h'
    have h₁ := hq x
    have h₂ := hq x'
    rcases touch y b x h with e | e <;> rcases touch y b' x' h' with e' | e' <;>
      rw [e] at e'
    · exact hp.injective e'
    · exact (hsep x' x (by omega)).elim
    · exact (hsep x x' (by omega)).elim
    · exact hi e'
  · intro x
    refine (card_le_card (t := {p x, q x}) fun y hy => ?_).trans card_le_two
    obtain ⟨b, hb⟩ := (mem_filter.mp hy).2
    simpa using touch y b x hb

private theorem prev_adj {m : ℕ} (f : Fin n → Fin m) (hf : StrictMono f)
    {x y : Fin n} (h : (f x).val + 1 = (f y).val) : x.val + 1 = y.val := by
  have hxy : x < y := hf.lt_iff_lt.mp (by omega)
  by_contra hne
  let z : Fin n := ⟨x.val + 1, by omega⟩
  have hz : z.val = x.val + 1 := rfl
  have h₁ := hf (show x < z by omega)
  have h₂ := hf (show z < y by omega)
  omega

private theorem no_fill {m z : ℕ} (hn : z = 2*d+m)
    (g : Fin (m+1) → ℕ) (hg : ∑ i, g i = d) (x y : Fin m)
    (e : Adj ((layoutOfGaps hn g hg).slot (.inr x))
      ((layoutOfGaps hn g hg).slot (.inr y))) :
    Adj x y ∧ g (max x y).castSucc = 0 := by
  let L := layoutOfGaps hn g hg
  rcases e with e | e
  · have hx := prev_adj _ L.old e
    rw [max_eq_right (show x ≤ y by omega)]
    exact ⟨.inl hx, Nat.eq_zero_of_not_pos fun hp =>
      layoutOfGaps_skip hn g hg hx hp (.inl e)⟩
  · have hx := prev_adj _ L.old e
    rw [max_eq_left (show y ≤ x by omega)]
    exact ⟨.inr hx, Nat.eq_zero_of_not_pos fun hp =>
      layoutOfGaps_skip hn g hg hx hp (.inl e)⟩

/-- The blocked configurations over one residual word: their number is D (2r+1) d k, and the
mean number of bad blocks is at most 24 d / (2r+1). -/
theorem word_configs {w : Equiv.Perm (Fin (2*r))} (h : DisjointStarts w k) (d : ℕ) :
    ∃ S : Finset (Config d (2*r) (2*(r+d))), (∀ C ∈ S, C.residual = w ∧ C.Blocked) ∧
      (#S : ℤ) = D (2*r+1) d k ∧
      (2*r+1) * ∑ C ∈ S, ∑ π : Equiv.Perm (Fin d), #(badBlocks C π) ≤
        24 * d * d.factorial * #S := by
  classical
  obtain ⟨e, l, he, hl, hblock, h₂, h₃, h₄⟩ := word_gaps h
  have hn : 2*(r+d) = 2*d + 2*r := by omega
  let P := pairs e l d
  have hP (p : P) : ∑ i, p.1.1 i = d ∧ ∑ i, p.1.2 i = d := (mem_pairs.mp p.2).1
  let c (p : P) : Config d (2*r) (2*(r+d)) :=
    ⟨layoutOfGaps hn p.1.1 (hP p).1, layoutOfGaps hn p.1.2 (hP p).2, w⟩
  have hc : Function.Injective c := by
    intro p q eq
    exact Subtype.ext (Prod.ext
      (layoutOfGaps_inj hn (hP p).1 (hP q).1 (congrArg Config.P eq))
      (layoutOfGaps_inj hn (hP p).2 (hP q).2 (congrArg Config.H eq)))
  have hcard : #((univ : Finset P).map ⟨c, hc⟩) = #P := by
    rw [card_map, card_univ, Fintype.card_coe]
  refine ⟨univ.map ⟨c, hc⟩, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨p, -, rfl⟩ := mem_map.mp hC
    refine ⟨rfl, ?_⟩
    intro i j hp hh
    obtain ⟨hij, z₁⟩ := no_fill hn p.1.1 (hP p).1 i j hp
    obtain ⟨hwh, z₂⟩ := no_fill hn p.1.2 (hP p).2 (w i) (w j) hh
    have hx : ∃ x, e x = (max i j).castSucc ∧ l x = (max (w i) (w j)).castSucc := by
      rcases hij with hij|hij
      · rw [max_eq_right (show i ≤ j by omega)]
        exact hblock i j hij hwh
      · rw [max_eq_left (show j ≤ i by omega), max_comm (w i)]
        exact hblock j i hij (Or.symm hwh)
    obtain ⟨x, hx, hy⟩ := hx
    have h₀ := (mem_pairs.mp p.2).2 x
    rw [hx, hy, z₁, z₂] at h₀
    omega
  · rw [hcard, card_pairs he hl, Fintype.card_fin, Fintype.card_fin]
  · rw [hcard, sum_map]
    simp only [Function.Embedding.coeFn_mk]
    let T (p : (Fin (2*r+1) → ℕ) × (Fin (2*r+1) → ℕ)) : ℕ :=
      ∑ y, #{b | 0 < p.1 (side y b)} * #{b | 0 < p.2 (side (w y) b)}
    have old (p : P) : ∑ y : Fin (2*r),
        #(blk ((c p).P.place (Equiv.refl _)).frame (.inr y)) *
          #(blk ((c p).H.place (c p).residual).frame (.inr y)) ≤ T p.1 :=
      sum_le_sum fun y _ => Nat.mul_le_mul (blk_old hn p.1.1 (hP p).1 (Equiv.refl _) y)
        (blk_old hn p.1.2 (hP p).2 w y)
    have touch := pairs_touch (Y := Fin (2*r)) he hl (fun y b => side y b)
      (fun y b => side (w y) b) (by simp) h₂ h₃ h₄ d
    have excess := pairs_excess e l d
    rw [Fintype.card_fin] at touch excess
    change (2*r+1) * ∑ p ∈ P, T p ≤ 20 * d^2 * #P at touch
    change (2*r+1) * ∑ p ∈ P, (d - #(supp p.1)) ≤ d * (d-1) * #P at excess
    rcases lt_trichotomy d 1 with hd | rfl | hd
    · obtain rfl : d = 0 := by omega
      have (p : P) (π : Equiv.Perm (Fin 0)) : #(badBlocks (c p) π) = 0 := by
        simpa using card_le_univ (badBlocks (c p) π)
      simp [this]
    · calc
        _ ≤ (2*r+1) * ∑ p : P, T p.1 :=
          Nat.mul_le_mul_left _ (sum_le_sum fun p _ => (bad_single _ _).trans (old p))
        _ = (2*r+1) * ∑ p ∈ P, T p := by rw [sum_coe_sort P T]
        _ ≤ 20 * 1^2 * #P := touch
        _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
    have one (p : P) : (d-1) * (d * ∑ π : Equiv.Perm (Fin d), #(badBlocks (c p) π)) ≤
        (d-1) * (d.factorial * T p.1) + d * (2 * d.factorial * (2 * (d - #(supp p.1.1)))) := by
      refine (bad_mean _ _).trans (Nat.add_le_add ?_ ?_)
      · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (old p))
      · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (blk_block hn p.1.1 (hP p).1 (Equiv.refl _)))
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos (show 0 < d - 1 by omega)
      (show 0 < d by omega))
    calc
      _ = (2*r+1) * ∑ p : P, (d-1) * (d * ∑ π : Equiv.Perm (Fin d), #(badBlocks (c p) π)) := by
        rw [← mul_sum, ← mul_sum]; ring
      _ ≤ (2*r+1) * ∑ p : P, ((d-1) * (d.factorial * T p.1) +
          d * (2 * d.factorial * (2 * (d - #(supp p.1.1))))) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun p _ => one p)
      _ = (2*r+1) * ∑ p ∈ P, ((d-1) * (d.factorial * T p) +
          d * (2 * d.factorial * (2 * (d - #(supp p.1))))) := by
        rw [sum_coe_sort P fun p => (d-1) * (d.factorial * T p) +
          d * (2 * d.factorial * (2 * (d - #(supp p.1))))]
      _ = (d-1) * d.factorial * ((2*r+1) * ∑ p ∈ P, T p) +
          4 * d * d.factorial * ((2*r+1) * ∑ p ∈ P, (d - #(supp p.1))) := by
        rw [sum_add_distrib]
        simp only [← mul_sum]
        ring
      _ ≤ (d-1) * d.factorial * (20 * d^2 * #P) +
          4 * d * d.factorial * (d * (d-1) * #P) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ touch) (Nat.mul_le_mul_left _ excess)
      _ = _ := by ring

theorem size_unique {w : Equiv.Perm (Fin n)} {a b : ℕ} (ha : DisjointStarts w a)
    (hb : DisjointStarts w b) : a = b := by
  obtain ⟨f, hf, h, -⟩ := ha
  obtain ⟨g, hg, h', -⟩ := hb
  have h₁ := Set.card_range_of_injective hf.injective
  have h₂ := Set.card_range_of_injective hg.injective
  rw [Fintype.card_fin] at h₁ h₂
  rw [← h₁, ← h₂]
  exact Fintype.card_congr (Equiv.cast (by rw [← h, h']))

/-- All blocked configurations with d new blocks over the timed words of r pairs with disjoint
available pairs: their number, and the mean number of bad blocks. -/
theorem layer_configs (r d : ℕ) :
    ∃ U : Finset (Config d (2*r) (2*(r+d))), (∀ C ∈ U, Timed C.residual ∧ C.Blocked) ∧
      (#U : ℤ) = ∑ k ∈ range (r+1), count r k * D (2*r+1) d k ∧
      (2*r+1) * ∑ C ∈ U, ∑ π : Equiv.Perm (Fin d), #(badBlocks C π) ≤
        24 * d * d.factorial * #U := by
  classical
  have ex : ∀ x : (_ : ℕ) × Equiv.Perm (Fin (2*r)), ∃ S : Finset (Config d (2*r) (2*(r+d))),
      x.2 ∈ layerWords r x.1 → (∀ C ∈ S, C.residual = x.2 ∧ C.Blocked) ∧
      (#S : ℤ) = D (2*r+1) d x.1 ∧
      (2*r+1) * ∑ C ∈ S, ∑ π : Equiv.Perm (Fin d), #(badBlocks C π) ≤
        24 * d * d.factorial * #S := by
    intro x
    by_cases hx : x.2 ∈ layerWords r x.1
    · obtain ⟨S, hS⟩ := word_configs (mem_layerWords.mp hx).2.1 d
      exact ⟨S, fun _ => hS⟩
    · exact ⟨∅, fun h => (hx h).elim⟩
  choose S hS using ex
  let I : Finset ((_ : ℕ) × Equiv.Perm (Fin (2*r))) :=
    (range (r+1)).sigma fun k => layerWords r k
  have hI {x} (hx : x ∈ I) : x.2 ∈ layerWords r x.1 := (mem_sigma.mp hx).2
  have disj : (I : Set _).PairwiseDisjoint S := by
    rintro ⟨a, w⟩ hx ⟨b, v⟩ hy hne
    refine disjoint_left.mpr fun C hC hC' => hne ?_
    have e₁ := ((hS _ (hI hx)).1 C hC).1
    have e₂ := ((hS _ (hI hy)).1 C hC').1
    obtain rfl : w = v := e₁.symm.trans e₂
    obtain rfl : a = b := size_unique (mem_layerWords.mp (hI hx)).2.1
      (mem_layerWords.mp (hI hy)).2.1
    rfl
  refine ⟨I.biUnion S, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨x, hx, hC⟩ := mem_biUnion.mp hC
    obtain ⟨e, hb⟩ := (hS x (hI hx)).1 C hC
    exact ⟨e ▸ (mem_layerWords.mp (hI hx)).1, hb⟩
  · rw [card_biUnion disj]
    push_cast
    rw [sum_congr rfl fun x hx => (hS x (hI hx)).2.1, sum_sigma]
    refine sum_congr rfl fun k _ => ?_
    simp [count]
  · rw [sum_biUnion disj, card_biUnion disj, mul_sum, mul_sum]
    exact sum_le_sum fun x hx => (hS x (hI hx)).2.2

theorem D_nonneg {r k : ℕ} (h : k ≤ r) (d : ℕ) : 0 ≤ D (2*r+1) d k := by
  have hi : Function.Injective (Fin.castLE (show k ≤ 2*r+1 by omega)) := Fin.castLE_injective _
  have := card_pairs hi hi d
  rw [Fintype.card_fin, Fintype.card_fin] at this
  rw [← this]
  exact Int.natCast_nonneg _

end StretchAlt
