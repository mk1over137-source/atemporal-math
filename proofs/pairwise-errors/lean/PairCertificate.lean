/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairWords

/-!
# Certificates for sums of squares

A block consists of polynomials `q i` and a symmetric matrix `R` with entries in `ℤ + ℤ s`. The
matrix is positive semidefinite because `R = t L Lᵀ + E` with `t ≥ 0`, where `E` has entries of size
at most `ε` off the diagonal and at least `k ε` on the diagonal.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PairErrors

/-- Test for `0 ≤ x + y s`, where `s ≥ 0` and `s ^ 2 = r`. -/
def nonnegZ (r x y : ℤ) : Bool :=
  (decide (0 ≤ x) && decide (0 ≤ y)) || (decide (0 ≤ x) && decide (r * (y * y) ≤ x * x)) ||
    (decide (0 ≤ y) && decide (x * x ≤ r * (y * y)))

lemma nonneg_of_nonnegZ {r x y : ℤ} {s : ℝ} (hs0 : 0 ≤ s) (hs : s ^ 2 = r)
    (h : nonnegZ r x y = true) : 0 ≤ (x : ℝ) + y * s := by
  simp only [nonnegZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have hx {z : ℤ} (hz : 0 ≤ z) : (0 : ℝ) ≤ z := by exact_mod_cast hz
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · exact add_nonneg (hx h1) (mul_nonneg (hx h2) hs0)
  · have h3 : (y * s) ^ 2 ≤ (x : ℝ) ^ 2 := by
      have : (r : ℝ) * (y * y) ≤ x * x := by exact_mod_cast h2
      rw [mul_pow, hs]; linarith
    have := (abs_le_of_sq_le_sq' h3 (hx h1)).1
    linarith
  · have h3 : (x : ℝ) ^ 2 ≤ (y * s) ^ 2 := by
      have : (x : ℝ) * x ≤ r * (y * y) := by exact_mod_cast h2
      rw [mul_pow, hs]; linarith
    have := (abs_le_of_sq_le_sq' h3 (mul_nonneg (hx h1) hs0)).1
    linarith

/-- One block of a certificate. The lists `R` and `L` hold the rows of lower triangular matrices. -/
structure Block where
  /-- The number of polynomials. -/
  k : ℕ
  /-- The polynomials. -/
  q : List Poly
  /-- The rows of the lower triangle of the matrix, with entries `x + y s` written as pairs. -/
  R : List (List (ℤ × ℤ))
  /-- The rows of an approximate Cholesky factor. -/
  L : List (List ℤ)
  /-- The scale of the factorization. -/
  t : ℤ
  /-- A bound for the entries of the remainder. -/
  ε : ℤ

namespace Block

variable (B : Block)

/-- The polynomial with index `i`. -/
def poly (i : ℕ) : Poly := B.q.getD i []

/-- The entry `(i, j)` of `R`. -/
def ent (i j : ℕ) : ℤ × ℤ := (B.R.getD (max i j) []).getD (min i j) (0, 0)

/-- `∑ m, x m * y m`. -/
def dot : List ℤ → List ℤ → ℤ
  | x :: l, y :: l' => x * y + dot l l'
  | _, _ => 0

/-- The entry `(i, j)` of `L Lᵀ`. -/
def gram (i j : ℕ) : ℤ := dot (B.L.getD i []) (B.L.getD j [])

/-- The test for one entry. -/
def entryOK (r : ℤ) (i j : ℕ) : Bool :=
  if i = j then nonnegZ r ((B.ent i j).1 - B.t * B.gram i j - B.k * B.ε) (B.ent i j).2
  else nonnegZ r (B.ε - ((B.ent i j).1 - B.t * B.gram i j)) (-(B.ent i j).2) &&
    nonnegZ r (B.ε + ((B.ent i j).1 - B.t * B.gram i j)) (B.ent i j).2

/-- The test for all entries of `R`. -/
def psdOK (r : ℤ) : Bool :=
  decide (0 ≤ B.t) && decide (0 ≤ B.ε) && (List.range B.k).all fun i => (List.range B.k).all fun j => B.entryOK r i j

/-- `∑ j < k, R i j q j`. -/
def rowTree (r : ℤ) (i : ℕ) : ℕ → Tree
  | 0 => .nil
  | k + 1 => addPoly r (B.ent i k).1 (B.ent i k).2 (B.poly k) (rowTree r i k)

/-- `∑ i j, R i j (q i)ᴴ * q j`. -/
def tree (r : ℤ) : Tree :=
  sumTree (fun i => mulTree r ((B.rowTree r i B.k).terms []) (B.poly i)) B.k

end Block

section psd

variable {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]

omit [DecidableEq d] in
/-- A diagonally dominant matrix gives a sum of squares. -/
lemma posSemidef_of_dominant (k : ℕ) (Q : ℕ → Matrix d d 𝕜) (E : ℕ → ℕ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hsymm : ∀ i j, E i j = E j i) (hoff : ∀ i ∈ range k, ∀ j ∈ range k, i ≠ j → |E i j| ≤ ε)
    (hdiag : ∀ i ∈ range k, k * ε ≤ E i i) :
    (∑ i ∈ range k, ∑ j ∈ range k, E i j • ((Q i)ᴴ * Q j)).PosSemidef := by
  set F : ℕ → ℕ → ℝ := fun i j => if i = j then 0 else E i j with hF
  have hFs (i j : ℕ) : F i j = F j i := by simp only [hF, eq_comm (a := i), hsymm i j]
  have hFb : ∀ i ∈ range k, ∀ j ∈ range k, |F i j| ≤ ε := by
    intro i hi j hj
    by_cases h : i = j
    · simpa [hF, h] using hε
    · simpa [hF, h] using hoff i hi j hj h
  set G : ℕ → ℕ → Matrix d d 𝕜 := fun i j =>
    ((ε + F i j) / 4) • ((Q i + Q j)ᴴ * (Q i + Q j)) +
      ((ε - F i j) / 4) • ((Q i - Q j)ᴴ * (Q i - Q j)) with hG
  have hG0 : ∀ i ∈ range k, ∀ j ∈ range k, (G i j).PosSemidef := by
    intro i hi j hj
    have h := abs_le.mp (hFb i hi j hj)
    exact ((posSemidef_conjTranspose_mul_self _).smul (by linarith)).add
      ((posSemidef_conjTranspose_mul_self _).smul (by linarith))
  have hGe (i j : ℕ) : G i j = (F i j / 2) • ((Q i)ᴴ * Q j) + (F j i / 2) • ((Q j)ᴴ * Q i) +
      ((ε / 2) • ((Q i)ᴴ * Q i) + (ε / 2) • ((Q j)ᴴ * Q j)) := by
    rw [← hFs i j]
    simp only [hG, conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub]
    module
  have key : ∑ i ∈ range k, ∑ j ∈ range k, E i j • ((Q i)ᴴ * Q j) =
      ∑ i ∈ range k, (E i i - k * ε) • ((Q i)ᴴ * Q i) + ∑ i ∈ range k, ∑ j ∈ range k, G i j := by
    have h1 : ∑ i ∈ range k, ∑ j ∈ range k, G i j =
        ∑ i ∈ range k, ∑ j ∈ range k, F i j • ((Q i)ᴴ * Q j) +
          ∑ i ∈ range k, ((k : ℝ) * ε) • ((Q i)ᴴ * Q i) := by
      simp only [hGe, sum_add_distrib]
      rw [sum_comm (f := fun i j => (F j i / 2) • ((Q j)ᴴ * Q i)),
        sum_comm (f := fun _ j => (ε / 2) • ((Q j)ᴴ * Q j))]
      simp only [sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      rw [← sum_add_distrib, ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => by module
      · exact sum_congr rfl fun i _ => by module
    have h2 : ∑ i ∈ range k, ∑ j ∈ range k, E i j • ((Q i)ᴴ * Q j) =
        ∑ i ∈ range k, ∑ j ∈ range k, F i j • ((Q i)ᴴ * Q j) +
          ∑ i ∈ range k, E i i • ((Q i)ᴴ * Q i) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single_of_mem i hi]
      · simp [hF]
      · intro j _ hj
        simp [hF, hj.symm]
    rw [h1, h2]
    simp only [sub_smul, sum_sub_distrib]
    abel
  rw [key]
  refine (posSemidef_sum _ fun i hi => ?_).add
    (posSemidef_sum _ fun i hi => posSemidef_sum _ fun j hj => hG0 i hi j hj)
  exact (posSemidef_conjTranspose_mul_self _).smul (sub_nonneg.mpr (hdiag i hi))

lemma posSemidef_gram (k m : ℕ) (Q : ℕ → Matrix d d 𝕜) (L : ℕ → ℕ → ℝ) :
    (∑ i ∈ range k, ∑ j ∈ range k, (∑ l ∈ range m, L i l * L j l) • ((Q i)ᴴ * Q j)).PosSemidef := by
  have : ∑ i ∈ range k, ∑ j ∈ range k, (∑ l ∈ range m, L i l * L j l) • ((Q i)ᴴ * Q j) =
      ∑ l ∈ range m, (∑ i ∈ range k, L i l • Q i)ᴴ * ∑ i ∈ range k, L i l • Q i := by
    have hl (l : ℕ) : (∑ i ∈ range k, L i l • Q i)ᴴ * ∑ i ∈ range k, L i l • Q i =
        ∑ i ∈ range k, ∑ j ∈ range k, (L i l * L j l) • ((Q i)ᴴ * Q j) := by
      rw [conjTranspose_sum, Finset.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul]
    simp only [hl, Finset.sum_smul]
    rw [sum_comm (s := range m)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
  rw [this]
  exact posSemidef_sum _ fun l _ => posSemidef_conjTranspose_mul_self _

end psd

namespace Block

lemma dot_eq (l l' : List ℤ) (m : ℕ) (h : l.length ≤ m) :
    dot l l' = ∑ i ∈ range m, l.getD i 0 * l'.getD i 0 := by
  induction l generalizing l' m with
  | nil => cases l' <;> simp [dot]
  | cons x l ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at h; omega⟩
    cases l' with
    | nil => simp [dot]
    | cons y l' =>
      rw [dot, sum_range_succ', ih l' m (by simpa using h)]
      simp [add_comm]

variable (B : Block) {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]
  {X : Ltr → Matrix d d 𝕜} {s : ℝ} {r : ℤ}

/-- The real entry of `R`. -/
noncomputable def rent (s : ℝ) (i j : ℕ) : ℝ := ((B.ent i j).1 : ℝ) + (B.ent i j).2 * s

lemma evT_rowTree (hs : s ^ 2 = r) (i k : ℕ) :
    evT X s (B.rowTree r i k) = ∑ j ∈ range k, B.rent s i j • evP X s (B.poly j) := by
  induction k with
  | zero => simp [rowTree, evT]
  | succ k ih => rw [rowTree, evT_addPoly hs, ih, sum_range_succ, add_comm, rent]

lemma evT_tree (hX : ∀ l, (X l)ᴴ = X l) (hX2 : ∀ l, X l * X l = 1) (hs : s ^ 2 = r) :
    evT X s (B.tree r) = ∑ i ∈ range B.k, ∑ j ∈ range B.k,
      B.rent s i j • ((evP X s (B.poly i))ᴴ * evP X s (B.poly j)) := by
  rw [tree, evT_sumTree]
  refine sum_congr rfl fun i _ => ?_
  rw [evT_mulTree hX hX2 hs, evP_terms, B.evT_rowTree hs, List.reverse_nil, evW, Matrix.one_mul,
    Finset.mul_sum]
  exact sum_congr rfl fun j _ => by rw [mul_smul_comm]

theorem posSemidef_tree (hX : ∀ l, (X l)ᴴ = X l) (hX2 : ∀ l, X l * X l = 1) (hs0 : 0 ≤ s)
    (hs : s ^ 2 = r) (h : B.psdOK r = true) : (evT X s (B.tree r)).PosSemidef := by
  simp only [psdOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨ht, hε⟩, hR⟩ := h
  obtain ⟨m, hm⟩ : ∃ m, ∀ i, (B.L.getD i []).length ≤ m := by
    refine ⟨(B.L.map List.length).sum, fun i => ?_⟩
    by_cases hi : i < B.L.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact List.single_le_sum (by simp) _ (List.mem_map_of_mem (List.getElem_mem hi))
    · rw [List.getD_eq_default _ _ (not_lt.mp hi)]; simp
  rw [B.evT_tree hX hX2 hs]
  set Q : ℕ → Matrix d d 𝕜 := fun i => evP X s (B.poly i)
  set E : ℕ → ℕ → ℝ := fun i j => B.rent s i j - B.t * B.gram i j with hE
  have hgram (i j : ℕ) : (B.gram i j : ℝ) = ∑ l ∈ range m,
      ((B.L.getD i []).getD l 0 : ℝ) * ((B.L.getD j []).getD l 0 : ℝ) := by
    rw [gram, dot_eq _ _ m (hm i)]; push_cast; rfl
  have hEs (i j : ℕ) : E i j = E j i := by
    simp only [hE, rent, ent, max_comm i j, min_comm i j, hgram, mul_comm]
  have h1 := posSemidef_of_dominant B.k Q E (ε := B.ε) (by exact_mod_cast hε) hEs
    (fun i hi j hj hij => ?_) (fun i hi => ?_)
  · have h2 := (posSemidef_gram B.k m Q fun i l => ((B.L.getD i []).getD l 0 : ℝ)).smul
      (show (0 : ℝ) ≤ B.t by exact_mod_cast ht)
    have h3 := h1.add h2
    convert h3 using 1
    rw [Finset.smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_smul, ← add_smul, ← hgram]
    congr 1
    simp only [hE]; ring
  · have h2 := hR i (mem_range.mp hi) j (mem_range.mp hj)
    rw [entryOK, ite_eq_right hij, Bool.and_eq_true] at h2
    have h3 := nonneg_of_nonnegZ hs0 hs h2.1
    have h4 := nonneg_of_nonnegZ hs0 hs h2.2
    push_cast at h3 h4
    rw [abs_le]
    simp only [hE, rent]
    constructor <;> linarith
  · have h2 := hR i (mem_range.mp hi) i (mem_range.mp hi)
    rw [entryOK, ite_eq_left rfl] at h2
    have h3 := nonneg_of_nonnegZ hs0 hs h2
    push_cast at h3
    simp only [hE, rent]
    linarith

end Block

/-- A certificate: blocks, a common denominator `D` and the operator `U` for the pair `(a, b)`. -/
structure Cert where
  /-- The common denominator. -/
  D : ℤ
  /-- The diagonal blocks. -/
  blocks : List Block
  /-- The majorant for the first pair, multiplied by `D`. -/
  U : Poly

namespace Cert

/-- Exchange of the letters `a` and `b`. -/
def swap : Ltr → Ltr
  | .a => .b
  | .b => .a
  | l => l

variable (C : Cert)

/-- The operator `U` as a tree. -/
def UTree : Tree := addPoly 1 1 0 C.U .nil

/-- The sum of the blocks. -/
def total (r : ℤ) : List Block → Tree
  | [] => .nil
  | B :: l => Tree.merge (B.tree r) (total r l)

/-- The matrices of the blocks are positive semidefinite, the sum of the blocks is
`U + D (a - b)`, and `U` is symmetric in `a` and `b`. -/
def ok (r : ℤ) : Bool :=
  decide (0 < C.D) && C.blocks.all (fun B => B.psdOK r) &&
    ((total r C.blocks).merge
      (Tree.neg (Tree.add C.D 0 [.a] (Tree.add (-C.D) 0 [.b] C.UTree)))).isZero &&
    (C.UTree.merge (Tree.neg (C.UTree.rename swap))).isZero

section

variable {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]
  {X : Ltr → Matrix d d 𝕜} {s : ℝ} {r : ℤ}

/-- The value of the operator `U`. -/
noncomputable def val (X : Ltr → Matrix d d 𝕜) (s : ℝ) : Matrix d d 𝕜 :=
  (C.D : ℝ)⁻¹ • evT X s C.UTree

lemma posSemidef_total (hX : ∀ l, (X l)ᴴ = X l) (hX2 : ∀ l, X l * X l = 1) (hs0 : 0 ≤ s)
    (hs : s ^ 2 = r) (l : List Block) (h : l.all (fun B => B.psdOK r) = true) :
    (evT X s (total r l)).PosSemidef := by
  induction l with
  | nil => exact PosSemidef.zero
  | cons B l ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [total, evT_merge]
    exact (B.posSemidef_tree hX hX2 hs0 hs h.1).add (ih h.2)

variable {C}

lemma val_add (hX : ∀ l, (X l)ᴴ = X l) (hX2 : ∀ l, X l * X l = 1) (hs0 : 0 ≤ s)
    (hs : s ^ 2 = r) (h : C.ok r = true) : (C.val X s + (X .a - X .b)).PosSemidef := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hD, hB⟩, hP⟩, -⟩ := h
  have hD' : (0 : ℝ) < C.D := by exact_mod_cast hD
  have h1 := posSemidef_total hX hX2 hs0 hs _ hB
  have h2 := evT_eq_zero (X := X) (s := s) hP
  rw [evT_merge, evT_neg, evT_add, evT_add, add_neg_eq_zero] at h2
  rw [h2] at h1
  have h4 : ((C.D : ℝ) + (0 : ℤ) * s) • evW X [.a] + (((-C.D : ℤ) + (0 : ℤ) * s) • evW X [.b] +
      evT X s C.UTree) = (C.D : ℝ) • (X .a - X .b) + evT X s C.UTree := by
    simp only [evW, Matrix.mul_one]
    push_cast
    module
  rw [h4] at h1
  have h3 := h1.smul (inv_nonneg.mpr hD'.le)
  rwa [smul_add, smul_smul, inv_mul_cancel₀ hD'.ne', one_smul, add_comm] at h3

lemma val_swap (h : C.ok r = true) : C.val (X ∘ swap) s = C.val X s := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  have h2 := evT_eq_zero (X := X) (s := s) h.2
  rw [evT_merge, evT_neg, evT_rename, add_neg_eq_zero] at h2
  rw [val, val, h2]

lemma val_sub (hX : ∀ l, (X l)ᴴ = X l) (hX2 : ∀ l, X l * X l = 1) (hs0 : 0 ≤ s)
    (hs : s ^ 2 = r) (h : C.ok r = true) : (C.val X s - (X .a - X .b)).PosSemidef := by
  have := val_add (X := X ∘ swap) (fun l => hX _) (fun l => hX2 _) hs0 hs h
  rw [val_swap h] at this
  convert this using 1
  simp only [Function.comp, swap]; abel

/-- The test that renamed copies of `U` have the sum `(k₁ + k₂ s) + (g₁ + g₂ s) (l₁ + l₂ + …)`. -/
def sumOK (C : Cert) (k₁ k₂ g₁ g₂ : ℤ) (σ : List (Ltr → Ltr)) (ls : List Ltr) : Bool :=
  ((σ.map fun σ => C.UTree.rename σ).foldr Tree.merge
    (Tree.add (-(C.D * k₁)) (-(C.D * k₂)) []
      (ls.foldr (fun l t => Tree.add (-(C.D * g₁)) (-(C.D * g₂)) [l] t) .nil))).isZero

lemma sum_val (h : C.ok r = true) {k₁ k₂ g₁ g₂ : ℤ} {σ : List (Ltr → Ltr)} {ls : List Ltr}
    (hσ : C.sumOK k₁ k₂ g₁ g₂ σ ls = true) :
    (σ.map fun σ => C.val (X ∘ σ) s).sum =
      ((k₁ : ℝ) + k₂ * s) • 1 + ((g₁ : ℝ) + g₂ * s) • (ls.map X).sum := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  have hD : (C.D : ℝ) ≠ 0 := by exact_mod_cast h.1.1.1.ne'
  have h1 : ∀ (σ : List (Ltr → Ltr)) (t : Tree),
      evT X s ((σ.map fun σ => C.UTree.rename σ).foldr Tree.merge t) =
        (C.D : ℝ) • (σ.map fun σ => C.val (X ∘ σ) s).sum + evT X s t := by
    intro σ t
    induction σ with
    | nil => simp
    | cons τ σ ih =>
      rw [List.map_cons, List.foldr_cons, evT_merge, ih, evT_rename, List.map_cons, List.sum_cons,
        smul_add, val, smul_smul, mul_inv_cancel₀ hD, one_smul, add_assoc]
  have h2 : evT X s (ls.foldr (fun l t => Tree.add (-(C.D * g₁)) (-(C.D * g₂)) [l] t) .nil) =
      -((C.D : ℝ) • ((g₁ : ℝ) + g₂ * s) • (ls.map X).sum) := by
    clear hσ
    induction ls with
    | nil => simp [evT]
    | cons l ls ih =>
      rw [List.foldr_cons, evT_add, ih, List.map_cons, List.sum_cons, evW, evW, Matrix.mul_one]
      push_cast
      module
  have h3 := evT_eq_zero (X := X) (s := s) hσ
  rw [h1, evT_add, h2, evW] at h3
  have h4 : (C.D : ℝ) • (σ.map fun σ => C.val (X ∘ σ) s).sum =
      (C.D : ℝ) • (((k₁ : ℝ) + k₂ * s) • 1 + ((g₁ : ℝ) + g₂ * s) • (ls.map X).sum) := by
    rw [← sub_eq_zero, ← h3]
    push_cast
    module
  exact smul_right_injective _ hD h4

end

end Cert

end PairErrors
