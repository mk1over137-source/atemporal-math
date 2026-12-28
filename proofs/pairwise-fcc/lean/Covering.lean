-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache License 2.0. See ../pinned/LICENSE and ../pinned/NOTICE.
-- Modified for the Lean 4.37.1 port on 27 December 2026.
-- Adapted from Covering.lean at revision 14d5320024ad869589bf68b3d46ccf25826f0949.
-- Extracted shared steps to SphereCells and split the remaining proof into lemmas.
-- The original names of the four definitions are retained as exports.
import SphereCells

-- Reduction touching-close-packed-atoms-share-four-neighbours.R2.H2.R1 of step touching-close-packed-atoms-share-four-neighbours.R2.H2
-- Credit: @bigdog69-lab
-- Parent geometry and implication by @drdedge in PR 355617.

/- Reduce the spherical covering to four groups of finite integer tests.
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

namespace PairCaps.Covering

/-- Exclude sorted covering candidates whose four-digit base-four prefix is below 31. -/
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
  let label (p : ℕ) : ℕ := if p < 274 then 0 else if p < 740 then 1 else if p < 1359 then 2 else 3
  let score (x : Fin 12 → ℕ) := (List.ofFn (fun i => label (x i))).foldl (fun b c => 4*b+c) 0
  ∀ x b : Fin 12 → ℕ,
  (∀ i, x i < 2269) →
  (∀ p : Fin 12, score x ≤ score (x ∘ roll p) ∧
    score x ≤ score (fun i => x (roll p i.rev))) →
  (Monotone b ∧ ∀ i, b i ≤ 131072) →
  (∀ i j, i ≠ j → ∀ l r s t k : ℕ, r ≤ 2269 → t ≤ 2269 → k ≤ 131072 →
    l ≤ x i → x i < r → s ≤ x j → x j < t → certify l r s t k →
      b i + k ≤ b j + (if j < i then 131072 else 0)) →
  score x / 4^8 < 31 → False

/-- Exclude sorted covering candidates whose four-digit base-four prefix is in [31, 44). -/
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
  let label (p : ℕ) : ℕ := if p < 274 then 0 else if p < 740 then 1 else if p < 1359 then 2 else 3
  let score (x : Fin 12 → ℕ) := (List.ofFn (fun i => label (x i))).foldl (fun b c => 4*b+c) 0
  ∀ x b : Fin 12 → ℕ,
  (∀ i, x i < 2269) →
  (∀ p : Fin 12, score x ≤ score (x ∘ roll p) ∧
    score x ≤ score (fun i => x (roll p i.rev))) →
  (Monotone b ∧ ∀ i, b i ≤ 131072) →
  (∀ i j, i ≠ j → ∀ l r s t k : ℕ, r ≤ 2269 → t ≤ 2269 → k ≤ 131072 →
    l ≤ x i → x i < r → s ≤ x j → x j < t → certify l r s t k →
      b i + k ≤ b j + (if j < i then 131072 else 0)) →
  31 ≤ score x / 4^8 → score x / 4^8 < 44 → False

/-- Exclude sorted covering candidates whose four-digit base-four prefix is in [44, 64). -/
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
  let label (p : ℕ) : ℕ := if p < 274 then 0 else if p < 740 then 1 else if p < 1359 then 2 else 3
  let score (x : Fin 12 → ℕ) := (List.ofFn (fun i => label (x i))).foldl (fun b c => 4*b+c) 0
  ∀ x b : Fin 12 → ℕ,
  (∀ i, x i < 2269) →
  (∀ p : Fin 12, score x ≤ score (x ∘ roll p) ∧
    score x ≤ score (fun i => x (roll p i.rev))) →
  (Monotone b ∧ ∀ i, b i ≤ 131072) →
  (∀ i j, i ≠ j → ∀ l r s t k : ℕ, r ≤ 2269 → t ≤ 2269 → k ≤ 131072 →
    l ≤ x i → x i < r → s ≤ x j → x j < t → certify l r s t k →
      b i + k ≤ b j + (if j < i then 131072 else 0)) →
  44 ≤ score x / 4^8 → score x / 4^8 < 64 → False

/-- Exclude sorted covering candidates whose four-digit base-four prefix is at least 64. -/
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
  let label (p : ℕ) : ℕ := if p < 274 then 0 else if p < 740 then 1 else if p < 1359 then 2 else 3
  let score (x : Fin 12 → ℕ) := (List.ofFn (fun i => label (x i))).foldl (fun b c => 4*b+c) 0
  ∀ x b : Fin 12 → ℕ,
  (∀ i, x i < 2269) →
  (∀ p : Fin 12, score x ≤ score (x ∘ roll p) ∧
    score x ≤ score (fun i => x (roll p i.rev))) →
  (Monotone b ∧ ∀ i, b i ≤ 131072) →
  (∀ i j, i ≠ j → ∀ l r s t k : ℕ, r ≤ 2269 → t ≤ 2269 → k ≤ 131072 →
    l ≤ x i → x i < r → s ≤ x j → x j < t → certify l r s t k →
      b i + k ≤ b j + (if j < i then 131072 else 0)) →
  64 ≤ score x / 4^8 → False

end PairCaps.Covering

namespace OMA.R_touching_close_packed_atoms_share_four_neighbours_R2_H2_R1
open scoped RealInnerProductSpace
open PairCaps.Grid

-- Preserve the upstream names at the interface to the certificate proofs.
export PairCaps.Covering (H1 H2 H3 H4)

/-- The marked vector and the other eleven form a single separated family. -/
private theorem cons_pair (e : Space) (u : Fin 11 → Space)
    (hu : ∀ i, 2*⟪u i,e⟫ ≤ 1) (hc : ∀ i j, i ≠ j → 2*⟪u i,u j⟫ ≤ 1) :
    let v : Fin 12 → Space := Fin.cons e u
    ∀ i j, i ≠ j → 2*⟪v i,v j⟫ ≤ 1 := by
  intro v i j
  have vz : v 0 = e := by simp [v]
  have vs (k : Fin 11) : v k.succ = u k := by simp [v]
  refine Fin.cases ?_ (fun x => ?_) i
  · refine Fin.cases ?_ (fun z => ?_) j
    · exact fun f => (f rfl).elim
    intro _
    rw [vz,vs,real_inner_comm]
    exact hu z
  · refine Fin.cases ?_ (fun z => ?_) j
    · intro _
      rw [vs,vz]
      exact hu x
    intro ne
    rw [vs,vs]
    exact hc x z (fun eq => ne (congrArg Fin.succ eq))

/-- A missed point would give a twelve-point configuration with all radii below 2269. -/
private theorem covering
    (exclude : ∀ p t : Fin 12 → ℝ,
      (∀ i, 0 ≤ p i ∧ p i < 2269 ∧ -Real.pi < t i ∧ t i ≤ Real.pi) →
      (∀ i j, i ≠ j → sep 1024 (p i) (p j) (Real.cos (t i-t j))) → False)
    (e : Space) (u : Fin 11 → Space)
    (he : ⟪e,e⟫ = 1) (hu : ∀ i, ⟪u i,u i⟫ = 1 ∧ 2*⟪u i,e⟫ ≤ 1)
    (hc : ∀ i j, i ≠ j → 2*⟪u i,u j⟫ ≤ 1)
    (y : Space) (h1 : 1 < ⟪y,y⟫) (h2 : 4*⟪y,y⟫ ≤ 7) :
    ⟪y,y⟫ < 2*⟪y,e⟫ ∨ ∃ i, ⟪y,y⟫ < 2*⟪y,u i⟫ := by
  by_contra! outside
  let v : Fin 12 → Space := Fin.cons e u
  have vz : v 0 = e := by simp [v]
  have vs (i : Fin 11) : v i.succ = u i := by simp [v]
  have hv (i) : ⟪v i,v i⟫ = 1 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rwa [vz]
    rw [vs]
    exact (hu j).1
  have hp := cons_pair e u (fun i => (hu i).2) hc
  let w := -(‖y‖⁻¹ • y)
  have hr : 0 < ‖y‖ := by
    rw [real_inner_self_eq_norm_sq] at h1
    nlinarith only [h1,norm_nonneg y]
  have hw : ‖w‖ = 1 := by
    rw [show w = -(‖y‖⁻¹ • y) from rfl,norm_neg,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']
  have low (i) : -(1323/2000:ℝ) ≤ ⟪v i,w⟫ := by
    have h : 2*⟪y,v i⟫ ≤ ⟪y,y⟫ := by
      refine Fin.cases ?_ (fun z => ?_) i
      · rw [vz]
        exact outside.1
      rw [vs]
      exact outside.2 z
    change -(1323/2000:ℝ) ≤ ⟪v i,-(‖y‖⁻¹ • y)⟫
    rw [inner_neg_right,real_inner_smul_right,real_inner_comm y (v i),neg_le_neg_iff,
        inv_mul_le_iff₀ hr]
    rw [real_inner_self_eq_norm_sq] at h h2
    have ht : ‖y‖ ≤ 1323/1000 := by nlinarith only [h2]
    linarith only [h,mul_le_mul_of_nonneg_left ht hr.le]
  obtain ⟨p,t,hp',hpairs⟩ := toChart w hw v hv
    (fun i => lt_of_lt_of_le (by norm_num) (low i)) hp
  have small (i) : p i < 2269 := by
    have hq := radial_bound (low i) (hp' i).2.2.2
    by_contra! hn
    nlinarith only [hq,hn]
  exact exclude p t (fun i => ⟨(hp' i).1,small i,(hp' i).2.1,(hp' i).2.2.1⟩) hpairs

/-- Round the chart to cells and apply the finite exclusion. -/
private theorem finite_cover
    (noCode : ∀ x a : Fin 12 → ℕ, fits 2269 x a → False)
    (e : Space) (u : Fin 11 → Space)
    (he : ⟪e,e⟫ = 1) (hu : ∀ i, ⟪u i,u i⟫ = 1 ∧ 2*⟪u i,e⟫ ≤ 1)
    (hc : ∀ i j, i ≠ j → 2*⟪u i,u j⟫ ≤ 1)
    (y : Space) (h1 : 1 < ⟪y,y⟫) (h2 : 4*⟪y,y⟫ ≤ 7) :
    ⟪y,y⟫ < 2*⟪y,e⟫ ∨ ∃ i, ⟪y,y⟫ < 2*⟪y,u i⟫ := by
  refine covering ?_ e u he hu hc y h1 h2
  intro p t h hs
  exact noCode _ _ (round_fits (maximum := 2269) p t (by simpa using h) hs)

/-- The quota of twelve is automatic for a family indexed by Fin 12. -/
private theorem cover_root (score : (Fin 12 → ℕ) → ℕ)
    (h0 : ∀ x b, root 2269 12 score x b → False) :
    ∀ x a : Fin 12 → ℕ, fits 2269 x a → False := by
  intro x a h
  obtain ⟨σ,b,hσ,hb,hc,hm⟩ := choose_order h score
  refine h0 (x ∘ σ) b ⟨fun i => (h.1 (σ i)).1,?_,hm,hb,get_directed h hσ hb hc⟩
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The four finite exclusions together imply the open unit ball covering estimate. -/
theorem main : H1 → H2 → H3 → H4 → OMA.R_touching_close_packed_atoms_share_four_neighbours_R2.H2 := by
  intro s1 s2 s3 s4
  let label (p : ℕ) : ℕ := if p < 274 then 0 else if p < 740 then 1 else if p < 1359 then 2 else 3
  let score (x : Fin 12 → ℕ) := (List.ofFn (fun i => label (x i))).foldl (fun b c => 4*b+c) 0
  refine finite_cover (cover_root score ?_)
  intro x b h
  obtain ⟨hx,_,hm,hb,hd⟩ := h
  rcases lt_or_ge (score x / 4^8) 31 with h1|h1
  · exact s1 x b hx hm hb hd h1
  rcases lt_or_ge (score x / 4^8) 44 with h2|h2
  · exact s2 x b hx hm hb hd h1 h2
  rcases lt_or_ge (score x / 4^8) 64 with h3|h3
  · exact s3 x b hx hm hb hd h2 h3
  exact s4 x b hx hm hb hd h3

end OMA.R_touching_close_packed_atoms_share_four_neighbours_R2_H2_R1
