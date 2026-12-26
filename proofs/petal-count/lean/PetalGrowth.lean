/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed the Lean proof.
-/
import PetalCount
import PetalGaps
import PetalLayout
import PetalRate
import PetalStages

/-! # Growth of the number of cancellable permutations

The surviving position and height give the two cuts for the upper bound.
For the lower bound we block every exposed pair of a residual word and
pad its paired list of gaps to the next prescribed size.
-/

namespace PetalGrowth

open PetalCyclic PetalInsert PetalGaps PetalUpper Filter
open scoped Topology

variable {n r a k d : ℕ}

/-- If two adjacent old labels are adjacent after insertion then they are
consecutive in the old order. -/
private theorem prev_adj {m : ℕ} (f : Fin n → Fin m) (hf : StrictMono f)
    {x y : Fin n} (h : (f x).val + 1 = (f y).val) : x.val + 1 = y.val := by
  have hxy : x < y := hf.lt_iff_lt.mp (by omega)
  by_contra hne
  let z : Fin n := ⟨x.val + 1, by omega⟩
  have hz : z.val = x.val + 1 := rfl
  have h₁ := hf (show x < z by omega)
  have h₂ := hf (show z < y by omega)
  omega

private theorem max_injective {w : Equiv.Perm (Fin n)} {p q : Fin a → Fin n}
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

private theorem padded {w : Equiv.Perm (Fin (2*r))} (h : DisjointStarts w a)
    (ha : a ≤ k) (hk : k ≤ r) :
    ∃ e l : Fin k ↪ Fin (2*r+1), ∀ i j : Fin (2*r),
      i.val + 1 = j.val → Adj (w i) (w j) →
      ∃ x, e x = j.castSucc ∧ l x = (max (w i) (w j)).castSucc := by
  obtain ⟨p,hp,hs,hsep⟩ := h
  have ht (x) : p x ∈ starts w := by rw [hs]; exact Set.mem_range_self x
  choose q hq _ using fun x => show ∃ j, (p x).val + 1 = j.val ∧
    Adj (w (p x)) (w j) from ht x
  have hi : Function.Injective q := by
    intro i j he
    have := hq i
    have := hq j
    exact hp.injective (by omega)
  let P : Fin a ↪ Fin (2*r+1) := ⟨fun i => (q i).castSucc,
    (Fin.castSucc_injective _).comp hi⟩
  let H : Fin a ↪ Fin (2*r+1) := ⟨fun i => (max (w (p i)) (w (q i))).castSucc,
    (Fin.castSucc_injective _).comp (max_injective hp hq hsep)⟩
  obtain ⟨e,he⟩ := PetalGaps.extend ha (by omega) P
  obtain ⟨l,hl⟩ := PetalGaps.extend ha (by omega) H
  refine ⟨e,l,fun i j hij hw => ?_⟩
  have hm : i ∈ starts w := ⟨j,hij,hw⟩
  rw [hs] at hm
  obtain ⟨x,rfl⟩ := hm
  have hj : q x = j := Fin.ext ((hq x).symm.trans hij)
  exact ⟨Fin.castLE ha x, by rw [he,← hj]; rfl, by rw [hl,← hj]; rfl⟩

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

private theorem enough_layouts (w : Equiv.Perm (Fin (2*r))) (hw : DisjointStarts w a)
    (ha : a ≤ k) (hk : k ≤ r) :
    G r d k ≤ Nat.card {C : Config d (2*r) (2*(r+d)) // C.residual = w ∧ C.Blocked} := by
  obtain ⟨e,l,h⟩ := padded hw ha hk
  have hn : 2*(r+d) = 2*d+2*r := by omega
  let c (b : Allocation e l d) : Config d (2*r) (2*(r+d)) :=
    ⟨layoutOfGaps hn b.pos b.pos_sum, layoutOfGaps hn b.ht b.ht_sum, w⟩
  have good (b : Allocation e l d) : (c b).Blocked := by
    intro i j hp hh
    obtain ⟨hij,h₁⟩ := no_fill hn b.pos b.pos_sum i j hp
    obtain ⟨hwh,h₂⟩ := no_fill hn b.ht b.ht_sum (w i) (w j) hh
    have hx : ∃ x, e x = (max i j).castSucc ∧ l x = (max (w i) (w j)).castSucc := by
      rcases hij with hij|hij
      · rw [max_eq_right (show i ≤ j by omega)]
        exact h i j hij hwh
      · rw [max_eq_left (show j ≤ i by omega),max_comm (w i)]
        exact h j i hij (Or.symm hwh)
    obtain ⟨x,hx,hy⟩ := hx
    have h₀ := b.blocked x
    rw [hx,hy,h₁,h₂] at h₀
    omega
  apply PetalGaps.lower e l (fun b => ⟨c b,rfl,good b⟩)
  intro b b' eq
  have hc : c b = c b' := congrArg Subtype.val eq
  have hx := layoutOfGaps_inj hn b.pos_sum b'.pos_sum (congrArg Config.P hc)
  have hy := layoutOfGaps_inj hn b.ht_sum b'.ht_sum (congrArg Config.H hc)
  cases b
  cases b'
  congr

theorem insert : PetalRate.Insertion PetalInsert.count G := by
  intro r d k a hd ha hk
  exact insert_count hd fun w hw => enough_layouts w (mem_layerWords.mp hw).2.1 ha hk

theorem counted (n d : ℕ) : PetalInsert.count n d ≤ F (2*n+1) := by
  have h : PetalInsert.count n d ≤ L n := count_le_timed n d
  exact h.trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < 2*n+1)).trans (lower_cut n))

/-- Explicit all-size bound for labelled cyclically cancellable permutations. -/
theorem finite (n : ℕ) :
    F (2*n+1) ≤ (2*n+1)*4^n*n.factorial*(3*n).choose n := by
  apply finite_upper
  exact (upper_cut n).trans (Nat.mul_le_mul_left _ (timed_le n))

theorem exponential (n : ℕ) : F (2*n+1) ≤ (2*n+1)*27^n*n.factorial := by
  refine (finite n).trans ?_
  rw [mul_right_comm _ n.factorial, mul_assoc (2*n+1)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (base_bound n))

/-- The factorial-normalized nth root tends to 27. -/
theorem growth :
    Tendsto (fun n : ℕ => ((F (2*n+1) : ℝ) / n.factorial) ^ ((n:ℝ)⁻¹)) atTop (𝓝 27) := by
  apply PetalRate.growth_of_counts exponential counted count_zero_pos insert
  exact fun r d k a t h s _ => slice r d k a t h s

end PetalGrowth
