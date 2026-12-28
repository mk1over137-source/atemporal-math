-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. See ../pinned/LICENSE and ../pinned/NOTICE.
-- Modified for the Lean 4.37.1 port on 27 December 2026.
-- Adapted from Counting.lean at revision 14d5320024ad869589bf68b3d46ccf25826f0949.
-- Extracted shared steps to SphereCells and split the remaining proof into lemmas.
-- The original names of the four definitions are retained as exports.
import SphereCells

-- Reduction touching-close-packed-atoms-share-four-neighbours.R2.H1.R1 of step touching-close-packed-atoms-share-four-neighbours.R2.H1
-- Credit: @bigdog69-lab
-- Parent geometry and implication by @drdedge in PR 355617.

/- Reduce the spherical count to four groups of finite integer tests.
Take stereographic radii at scale 1024, rounding down in cells of width one.
Longitudes have 131072 ticks per turn. The bound uses 48 bits after the
binary point and ten doublings. The corner test applies to every larger
radial interval with integer endpoints.

Sort by longitude and choose the least base-four word of radial labels
under rotations and reflections. The four ranges split the search by the
first four digits. Their endpoints reflect measured subdivision counts.
For each range, directed cycles of strictly positive total gain exclude
boxes without choosing actual longitudes. These four finite exclusions
are the remaining hypotheses. This file proves the geometric implication.

The angular estimates and a separate search are at
https://github.com/bigdog69-lab/open-math-agents/tree/d19887e05577bd88c4cdf4779bd4ae7aae341032/research/chemistry/integer-caps -/

namespace PairCaps.Counting

/-- Exclude sorted count candidates whose four-digit base-four prefix is below 28. -/
def H1 : Prop :=
  let step (w : ℕ) : ℕ := (2*w - 281474976710656)^2 / 281474976710656
  let start (k : ℕ) : ℕ := 281474976710656 - (986961*k^2 / 6400000 + 1)
  let bound (k : ℕ) : ℕ := step^[10] (start k) - 8589934592
  let allowed (x y c : ℕ) : Prop :=
    281474976710656*(1024^4+x^2*y^2)+16*1024^2*x*y*c ≤
      281474976710656*(3*1024^2*(x^2+y^2)+8*1024^2*x*y)
  let certify (l r s t k : ℕ) : Prop :=
    k = 0 ∨ ¬ ((allowed l s (bound (k-1)) ∨ allowed l t (bound (k-1))) ∨
      (allowed r s (bound (k-1)) ∨ allowed r t (bound (k-1))))
  let roll {n : ℕ} (p i : Fin n) : Fin n :=
    ⟨if p.val+i.val < n then p.val+i.val else p.val+i.val-n, by split <;> omega⟩
  let label (p : ℕ) : ℕ := if p < 274 then 0 else if p < 740 then 1 else if p < 1162 then 2 else 3
  let score (x : Fin 11 → ℕ) := (List.ofFn (fun i => label (x i))).foldl (fun b c => 4*b+c) 0
  ∀ x b : Fin 11 → ℕ,
  (∀ i, x i < 1774) →
  (Finset.univ.filter (fun i => 1162 ≤ x i)).card ≤ 3 →
  (∀ p : Fin 11, score x ≤ score (x ∘ roll p) ∧
    score x ≤ score (fun i => x (roll p i.rev))) →
  (Monotone b ∧ ∀ i, b i ≤ 131072) →
  (∀ i j, i ≠ j → ∀ l r s t k : ℕ, r ≤ 2269 → t ≤ 2269 → k ≤ 131072 →
    l ≤ x i → x i < r → s ≤ x j → x j < t → certify l r s t k →
      b i + k ≤ b j + (if j < i then 131072 else 0)) →
  score x / 4^7 < 28 → False

/-- Exclude sorted count candidates whose four-digit base-four prefix is in [28, 39). -/
def H2 : Prop :=
  let step (w : ℕ) : ℕ := (2*w - 281474976710656)^2 / 281474976710656
  let start (k : ℕ) : ℕ := 281474976710656 - (986961*k^2 / 6400000 + 1)
  let bound (k : ℕ) : ℕ := step^[10] (start k) - 8589934592
  let allowed (x y c : ℕ) : Prop :=
    281474976710656*(1024^4+x^2*y^2)+16*1024^2*x*y*c ≤
      281474976710656*(3*1024^2*(x^2+y^2)+8*1024^2*x*y)
  let certify (l r s t k : ℕ) : Prop :=
    k = 0 ∨ ¬ ((allowed l s (bound (k-1)) ∨ allowed l t (bound (k-1))) ∨
      (allowed r s (bound (k-1)) ∨ allowed r t (bound (k-1))))
  let roll {n : ℕ} (p i : Fin n) : Fin n :=
    ⟨if p.val+i.val < n then p.val+i.val else p.val+i.val-n, by split <;> omega⟩
  let label (p : ℕ) : ℕ := if p < 274 then 0 else if p < 740 then 1 else if p < 1162 then 2 else 3
  let score (x : Fin 11 → ℕ) := (List.ofFn (fun i => label (x i))).foldl (fun b c => 4*b+c) 0
  ∀ x b : Fin 11 → ℕ,
  (∀ i, x i < 1774) →
  (Finset.univ.filter (fun i => 1162 ≤ x i)).card ≤ 3 →
  (∀ p : Fin 11, score x ≤ score (x ∘ roll p) ∧
    score x ≤ score (fun i => x (roll p i.rev))) →
  (Monotone b ∧ ∀ i, b i ≤ 131072) →
  (∀ i j, i ≠ j → ∀ l r s t k : ℕ, r ≤ 2269 → t ≤ 2269 → k ≤ 131072 →
    l ≤ x i → x i < r → s ≤ x j → x j < t → certify l r s t k →
      b i + k ≤ b j + (if j < i then 131072 else 0)) →
  28 ≤ score x / 4^7 → score x / 4^7 < 39 → False

/-- Exclude sorted count candidates whose four-digit base-four prefix is in [39, 46). -/
def H3 : Prop :=
  let step (w : ℕ) : ℕ := (2*w - 281474976710656)^2 / 281474976710656
  let start (k : ℕ) : ℕ := 281474976710656 - (986961*k^2 / 6400000 + 1)
  let bound (k : ℕ) : ℕ := step^[10] (start k) - 8589934592
  let allowed (x y c : ℕ) : Prop :=
    281474976710656*(1024^4+x^2*y^2)+16*1024^2*x*y*c ≤
      281474976710656*(3*1024^2*(x^2+y^2)+8*1024^2*x*y)
  let certify (l r s t k : ℕ) : Prop :=
    k = 0 ∨ ¬ ((allowed l s (bound (k-1)) ∨ allowed l t (bound (k-1))) ∨
      (allowed r s (bound (k-1)) ∨ allowed r t (bound (k-1))))
  let roll {n : ℕ} (p i : Fin n) : Fin n :=
    ⟨if p.val+i.val < n then p.val+i.val else p.val+i.val-n, by split <;> omega⟩
  let label (p : ℕ) : ℕ := if p < 274 then 0 else if p < 740 then 1 else if p < 1162 then 2 else 3
  let score (x : Fin 11 → ℕ) := (List.ofFn (fun i => label (x i))).foldl (fun b c => 4*b+c) 0
  ∀ x b : Fin 11 → ℕ,
  (∀ i, x i < 1774) →
  (Finset.univ.filter (fun i => 1162 ≤ x i)).card ≤ 3 →
  (∀ p : Fin 11, score x ≤ score (x ∘ roll p) ∧
    score x ≤ score (fun i => x (roll p i.rev))) →
  (Monotone b ∧ ∀ i, b i ≤ 131072) →
  (∀ i j, i ≠ j → ∀ l r s t k : ℕ, r ≤ 2269 → t ≤ 2269 → k ≤ 131072 →
    l ≤ x i → x i < r → s ≤ x j → x j < t → certify l r s t k →
      b i + k ≤ b j + (if j < i then 131072 else 0)) →
  39 ≤ score x / 4^7 → score x / 4^7 < 46 → False

/-- Exclude sorted count candidates whose four-digit base-four prefix is at least 46. -/
def H4 : Prop :=
  let step (w : ℕ) : ℕ := (2*w - 281474976710656)^2 / 281474976710656
  let start (k : ℕ) : ℕ := 281474976710656 - (986961*k^2 / 6400000 + 1)
  let bound (k : ℕ) : ℕ := step^[10] (start k) - 8589934592
  let allowed (x y c : ℕ) : Prop :=
    281474976710656*(1024^4+x^2*y^2)+16*1024^2*x*y*c ≤
      281474976710656*(3*1024^2*(x^2+y^2)+8*1024^2*x*y)
  let certify (l r s t k : ℕ) : Prop :=
    k = 0 ∨ ¬ ((allowed l s (bound (k-1)) ∨ allowed l t (bound (k-1))) ∨
      (allowed r s (bound (k-1)) ∨ allowed r t (bound (k-1))))
  let roll {n : ℕ} (p i : Fin n) : Fin n :=
    ⟨if p.val+i.val < n then p.val+i.val else p.val+i.val-n, by split <;> omega⟩
  let label (p : ℕ) : ℕ := if p < 274 then 0 else if p < 740 then 1 else if p < 1162 then 2 else 3
  let score (x : Fin 11 → ℕ) := (List.ofFn (fun i => label (x i))).foldl (fun b c => 4*b+c) 0
  ∀ x b : Fin 11 → ℕ,
  (∀ i, x i < 1774) →
  (Finset.univ.filter (fun i => 1162 ≤ x i)).card ≤ 3 →
  (∀ p : Fin 11, score x ≤ score (x ∘ roll p) ∧
    score x ≤ score (fun i => x (roll p i.rev))) →
  (Monotone b ∧ ∀ i, b i ≤ 131072) →
  (∀ i j, i ≠ j → ∀ l r s t k : ℕ, r ≤ 2269 → t ≤ 2269 → k ≤ 131072 →
    l ≤ x i → x i < r → s ≤ x j → x j < t → certify l r s t k →
      b i + k ≤ b j + (if j < i then 131072 else 0)) →
  46 ≤ score x / 4^7 → False

end PairCaps.Counting

namespace OMA.R_touching_close_packed_atoms_share_four_neighbours_R2_H1_R1
open scoped RealInnerProductSpace
open PairCaps.Grid

-- Preserve the upstream names at the interface to the certificate proofs.
export PairCaps.Counting (H1 H2 H3 H4)

/-- Use the negative marked axis. Four radii at least 1162 supply four close neighbours. -/
private theorem local_count
    (exclude : ∀ p t : Fin 11 → ℝ,
      (∀ i, 0 ≤ p i ∧ p i < 1774 ∧ -Real.pi < t i ∧ t i ≤ Real.pi) →
      (∀ i j, i ≠ j → sep 1024 (p i) (p j) (Real.cos (t i-t j))) →
      ∃ I : Fin 4 → Fin 11, Function.Injective I ∧ ∀ j, 1162 ≤ p (I j))
    (e : Space) (u : Fin 11 → Space)
    (he : ⟪e,e⟫ = 1) (hu : ∀ i, ⟪u i,u i⟫ = 1 ∧ 2*⟪u i,e⟫ ≤ 1)
    (hc : ∀ i j, i ≠ j → 2*⟪u i,u j⟫ ≤ 1) :
    ∃ I : Fin 4 → Fin 11, Function.Injective I ∧ ∀ j, 1 ≤ 8*⟪u (I j),e⟫ := by
  have h (i) : -(1/2:ℝ) ≤ ⟪u i,-e⟫ := by
    rw [inner_neg_right]
    linarith only [(hu i).2]
  obtain ⟨p,t,hp,hpair⟩ := toChart (-e) (by rw [norm_neg,norm_from_one he]) u
    (fun i => (hu i).1) (fun i => lt_of_lt_of_le (by norm_num) (h i)) hc
  have small (i) : p i < 1774 := by
    have hq := radial_bound (h i) (hp i).2.2.2
    by_contra! hn
    nlinarith only [hq,hn]
  obtain ⟨I,hI,hb⟩ := exclude p t (fun i => ⟨(hp i).1,small i,(hp i).2.1,(hp i).2.2.1⟩) hpair
  refine ⟨I,hI,?_⟩
  intro j
  by_contra! hn
  have hz : -(1/8:ℝ) ≤ ⟪u (I j),-e⟫ := by
    rw [inner_neg_right]
    linarith only [hn]
  have hq := radial_bound hz (hp (I j)).2.2.2
  nlinarith only [hq,hb j]

/-- Round the chart to cells and use four distinct indices from the resulting configuration. -/
private theorem finite_count
    (noCode : ∀ x a : Fin 11 → ℕ, fits 1774 x a →
      ∃ I : Fin 4 → Fin 11, Function.Injective I ∧ ∀ j, 1162 ≤ x (I j))
    (e : Space) (u : Fin 11 → Space)
    (he : ⟪e,e⟫ = 1) (hu : ∀ i, ⟪u i,u i⟫ = 1 ∧ 2*⟪u i,e⟫ ≤ 1)
    (hc : ∀ i j, i ≠ j → 2*⟪u i,u j⟫ ≤ 1) :
    ∃ I : Fin 4 → Fin 11, Function.Injective I ∧ ∀ j, 1 ≤ 8*⟪u (I j),e⟫ := by
  refine local_count ?_ e u he hu hc
  intro p t h hs
  obtain ⟨I,hI,hJ⟩ := noCode _ _ (round_fits (maximum := 1774) p t (by simpa using h) hs)
  refine ⟨I,hI,fun j => ?_⟩
  apply le_trans _ (Nat.floor_le (h (I j)).1)
  exact_mod_cast hJ j

/-- Without four large radii the chosen ordering satisfies the quota of three. -/
private theorem count_root (score : (Fin 11 → ℕ) → ℕ)
    (h0 : ∀ x b, root 1774 3 score x b → False) :
    ∀ x a : Fin 11 → ℕ, fits 1774 x a →
       ∃ I : Fin 4 → Fin 11, Function.Injective I ∧ ∀ j, 1162 ≤ x (I j) := by
  intro x a h
  obtain ⟨σ,b,hσ,hb,hc,hm⟩ := choose_order h score
  let P := fun i => 1162 ≤ (x ∘ σ) i
  have hq : 4 ≤ (Finset.univ.filter P).card := by
    by_contra! hh
    exact h0 (x ∘ σ) b ⟨fun i => (h.1 (σ i)).1,by exact Nat.le_of_lt_succ hh,hm,hb,
      get_directed h hσ hb hc⟩
  have hcard : Fintype.card (Fin 4) ≤ Fintype.card {i // P i} := by
    rw [Fintype.card_fin,Fintype.card_subtype]
    exact hq
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨fun j => σ (f j).val,hσ.comp (Subtype.val_injective.comp f.injective),fun j =>
    (f j).property⟩

/-- The four finite exclusions together imply the spherical counting estimate. -/
theorem main : H1 → H2 → H3 → H4 → OMA.R_touching_close_packed_atoms_share_four_neighbours_R2.H1 := by
  intro s1 s2 s3 s4
  let label (p : ℕ) : ℕ := if p < 274 then 0 else if p < 740 then 1 else if p < 1162 then 2 else 3
  let score (x : Fin 11 → ℕ) := (List.ofFn (fun i => label (x i))).foldl (fun b c => 4*b+c) 0
  refine finite_count (count_root score ?_)
  intro x b h
  obtain ⟨hx,hq,hm,hb,hd⟩ := h
  rcases lt_or_ge (score x / 4^7) 28 with h1|h1
  · exact s1 x b hx hq hm hb hd h1
  rcases lt_or_ge (score x / 4^7) 39 with h2|h2
  · exact s2 x b hx hq hm hb hd h1 h2
  rcases lt_or_ge (score x / 4^7) 46 with h3|h3
  · exact s3 x b hx hq hm hb hd h2 h3
  exact s4 x b hx hq hm hb hd h3

end OMA.R_touching_close_packed_atoms_share_four_neighbours_R2_H1_R1
