/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/

import MinorLabels
import MinorSwitch
import MinorTriangle

/-! # A low-valuation exchange determinant on fresh vertices

The 24r+3 labels for the odd triangle minor and 4r auxiliary vertices
suffice. The conclusion uses the actual integer exchange cycles and the
external factor two in each entry.
-/

namespace ExchangeMinor

open Matrix Finset TriangleRank LinkParity EightTrials

variable {α : Type*} {r : ℕ} {S : Finset α} {x : Fin r → Block α}

/-- Four independently rotated quadruples for each row/column index. -/
def chooseOrder (x : Fin r → Block α) (s : Fin r → Options) (t : Fin r → Fin 3)
    (i : Fin r) : Block α := selected (rotated (x i)) (s i) (t i)

theorem retain (h : Distinct S x) (s : Fin r → Options) (t : Fin r → Fin 3) :
    Distinct S (chooseOrder x s t) := by
  let f : Fin r → Fin 4 → Fin 3 := fun i => ![(s i).1,(s i).2.1,(s i).2.2,t i]
  have he (i j k) : chooseOrder x s t i j k = x i j (turn (f i j) k) := by
    fin_cases j <;> rfl
  constructor
  · intro i j k
    rw [he]
    exact h.inside _ _ _
  intro i j k u v w eq
  rw [he,he] at eq
  obtain ⟨rfl,rfl,e⟩ := h.unique _ _ _ _ _ _ eq
  exact ⟨rfl,rfl,injective_turn _ e⟩

variable [DecidableEq α] {B : Cross α} {C : Link α}
  {A : Fin r → Packet α}

private theorem agrees (h : Signed B C) (hx : Distinct S x)
    (he : ∀ i j, {x i j 0,x i j 1,x i j 2} = A i j)
    (i u : Fin r) (j v : Fin 4) (hne : j ≠ v) :
    (faceLink B (x i j) (x u v) : ZMod 2) = link C (A i j) (A u v) := by
  rw [← he,← he]
  apply face_mod h
  have sep (a b : Fin 4) : x i j a ≠ x u v b := fun eq =>
    hne (hx.unique _ _ _ _ _ _ eq).2.1
  have inj (l k) : Function.Injective (x l k) :=
    fun _ _ eq => (hx.unique _ _ _ _ _ _ eq).2.2
  simp [sep,(inj i j).eq_iff,(inj u v).eq_iff]

private theorem lift_det (h : Signed B C) (hx : Distinct S x)
    (he : ∀ i j, {x i j 0,x i j 1,x i j 2} = A i j) :
    ((minor (faceLink B) x).det : ZMod 2) = (minor (link C) A).det := by
  let f := Int.castRingHom (ZMod 2)
  change f _ = _
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  change ((entry (faceLink B) (x i) (x j) : ℤ) : ZMod 2) = entry (link C) (A i) (A j)
  rw [entry,entry,Int.cast_sub,Int.cast_mul,Int.cast_mul]
  rw [agrees h hx he _ _ _ _ (by decide),agrees h hx he _ _ _ _ (by decide),
    agrees h hx he _ _ _ _ (by decide),agrees h hx he _ _ _ _ (by decide)]

/-- Matrix C for the chosen row triples and column slots. -/
def exchangeMatrix (B : Cross α) (x : Fin r → Block α) : Matrix (Fin r) (Fin r) ℤ :=
  (2 : ℤ) • minor (swapLink B) x

theorem lift_choices (h : Signed B C) (hx : Distinct S x)
    (he : ∀ i j, {x i j 0,x i j 1,x i j 2} = A i j) (hm : (minor (link C) A).det ≠ 0) :
    ∃ y : Fin r → Block α, Distinct S y ∧
      ¬ (2 : ℤ) ^ (9*r+1) ∣ (exchangeMatrix B y).det := by
  have odd : ((minor (faceLink B) x).det : ZMod 2) ≠ 0 :=
    (lift_det h hx he).trans_ne hm
  obtain ⟨s,t,hs⟩ := low_valuation (fun i j => coefficient B (x i) (x j))
    _ odd (fun i j => sum_coefficient h _ _)
  exact ⟨_,retain hx s t,hs⟩

/-- Geometric determinant step of the sampled-minor lemma. The selected
16r labels are all distinct and the determinant is nonzero with
2-adic valuation at most 9r. -/
theorem odd_minor {D : α → α → ZMod 2} {W : Finset α → α → ZMod 2}
    (hd : Diagram D W C) (h : Signed B C) (r : ℕ) (hs : 28*r + 3 ≤ #S) :
    ∃ y : Fin r → Block α, Distinct S y ∧
      ¬ (2 : ℤ) ^ (9*r+1) ∣ (exchangeMatrix B y).det := by
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq (show 24*r + 3 ≤ #S by omega)
  obtain ⟨A,hA,hm⟩ := diagram_minor hd r he.ge
  obtain ⟨x,hx,hx'⟩ := label hA ht (by omega)
  exact lift_choices h hx hx' hm

end ExchangeMinor
