/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude developed this Lean proof.
-/
import PairMajorant

/-!
# Polynomials in self-adjoint unitaries, and a checker for sums of squares

A word is a list of letters `a, b, c, e`. The letters stand for operators `X` with `X * X = 1` and
`Xᴴ = X`. Coefficients are numbers `x + y s` with integers `x`, `y` and `s ^ 2 = r`. A polynomial is
stored in a tree with four branches at each node.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder

namespace PairErrors

/-- Four letters. -/
inductive Ltr | a | b | c | e

/-- Equality of letters. -/
def Ltr.same : Ltr → Ltr → Bool
  | .a, .a => true
  | .b, .b => true
  | .c, .c => true
  | .e, .e => true
  | _, _ => false

lemma Ltr.eq_of_same : ∀ {k l : Ltr}, k.same l = true → k = l
  | .a, .a, _ => rfl
  | .b, .b, _ => rfl
  | .c, .c, _ => rfl
  | .e, .e, _ => rfl

/-- A list of words with coefficients. -/
abbrev Poly := List (List Ltr × ℤ × ℤ)

/-- The reduced word for `uᴴ * v`. -/
def red : List Ltr → List Ltr → List Ltr
  | [], v => v
  | k :: u, [] => List.reverseAux (k :: u) []
  | k :: u, l :: v => bif k.same l then red u v else List.reverseAux (k :: u) (l :: v)

/-- A tree of coefficients. -/
inductive Tree
  | nil
  | node (x y : ℤ) (ta tb tc te : Tree)

namespace Tree

/-- Add `x + y s` to the coefficient of a word. -/
def add (x y : ℤ) : List Ltr → Tree → Tree
  | [], nil => node x y nil nil nil nil
  | [], node x' y' ta tb tc te => node (x + x') (y + y') ta tb tc te
  | .a :: w, nil => node 0 0 (add x y w nil) nil nil nil
  | .b :: w, nil => node 0 0 nil (add x y w nil) nil nil
  | .c :: w, nil => node 0 0 nil nil (add x y w nil) nil
  | .e :: w, nil => node 0 0 nil nil nil (add x y w nil)
  | .a :: w, node x' y' ta tb tc te => node x' y' (add x y w ta) tb tc te
  | .b :: w, node x' y' ta tb tc te => node x' y' ta (add x y w tb) tc te
  | .c :: w, node x' y' ta tb tc te => node x' y' ta tb (add x y w tc) te
  | .e :: w, node x' y' ta tb tc te => node x' y' ta tb tc (add x y w te)

/-- The sum of two trees. -/
def merge : Tree → Tree → Tree
  | nil, t => t
  | node x y ta tb tc te, nil => node x y ta tb tc te
  | node x y ta tb tc te, node x' y' ta' tb' tc' te' =>
    node (x + x') (y + y') (merge ta ta') (merge tb tb') (merge tc tc') (merge te te')

/-- The negative of a tree. -/
def neg : Tree → Tree
  | nil => nil
  | node x y ta tb tc te => node (-x) (-y) (neg ta) (neg tb) (neg tc) (neg te)

/-- The tree of the letter `l` times `t`. -/
def put (t : Tree) : Ltr → Tree
  | .a => node 0 0 t nil nil nil
  | .b => node 0 0 nil t nil nil
  | .c => node 0 0 nil nil t nil
  | .e => node 0 0 nil nil nil t

/-- Rename the letters. -/
def rename (σ : Ltr → Ltr) : Tree → Tree
  | nil => nil
  | node x y ta tb tc te => merge (node x y nil nil nil nil)
      (merge (put (rename σ ta) (σ .a)) (merge (put (rename σ tb) (σ .b))
        (merge (put (rename σ tc) (σ .c)) (put (rename σ te) (σ .e)))))

/-- Test for zero. -/
def isZ : ℤ → Bool
  | .ofNat 0 => true
  | _ => false

/-- Test whether all coefficients vanish. -/
def isZero : Tree → Bool
  | nil => true
  | node x y ta tb tc te =>
    isZ x && isZ y && isZero ta && isZero tb && isZero tc && isZero te

/-- The words of a tree, each with the prefix `u` (in reversed order). -/
def terms : Tree → List Ltr → Poly
  | nil, _ => []
  | node x y ta tb tc te, u =>
    bif isZ x && isZ y then
      terms ta (.a :: u) ++ (terms tb (.b :: u) ++ (terms tc (.c :: u) ++ terms te (.e :: u)))
    else (u.reverse, x, y) ::
      (terms ta (.a :: u) ++ (terms tb (.b :: u) ++ (terms tc (.c :: u) ++ terms te (.e :: u))))

end Tree

/-- Add a multiple of a polynomial to a tree. -/
def addPoly (r x y : ℤ) : Poly → Tree → Tree
  | [], t => t
  | (w, x', y') :: q, t => Tree.add (x * x' + r * (y * y')) (x * y' + y * x') w (addPoly r x y q t)

/-- Add a multiple of `uᴴ * p` to a tree. -/
def addMul (r x y : ℤ) (u : List Ltr) : Poly → Tree → Tree
  | [], t => t
  | (w, x', y') :: q, t =>
    Tree.add (x * x' + r * (y * y')) (x * y' + y * x') (red u w) (addMul r x y u q t)

/-- The tree of `qᴴ * p`. -/
def mulTree (r : ℤ) (p : Poly) : Poly → Tree
  | [] => .nil
  | (u, x, y) :: q => addMul r x y u p (mulTree r p q)

/-- The sum of the first `k` trees. -/
def sumTree (f : ℕ → Tree) : ℕ → Tree
  | 0 => .nil
  | k + 1 => Tree.merge (f k) (sumTree f k)

/-! ### Values -/

section eval

variable {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜] (X : Ltr → Matrix d d 𝕜) (s : ℝ)

/-- The value of a word. -/
def evW : List Ltr → Matrix d d 𝕜
  | [] => 1
  | l :: w => X l * evW w

/-- The value of a polynomial. -/
noncomputable def evP : Poly → Matrix d d 𝕜
  | [] => 0
  | (w, x, y) :: p => ((x : ℝ) + y * s) • evW X w + evP p

/-- The value of a tree. -/
noncomputable def evT : Tree → Matrix d d 𝕜
  | .nil => 0
  | .node x y ta tb tc te => ((x : ℝ) + y * s) • 1 +
      (X .a * evT ta + X .b * evT tb + X .c * evT tc + X .e * evT te)

variable {X s}

lemma evW_append (u v : List Ltr) : evW X (u ++ v) = evW X u * evW X v := by
  induction u with
  | nil => simp [evW]
  | cons l u ih => rw [List.cons_append, evW, evW, ih, Matrix.mul_assoc]

lemma evW_reverse (hX : ∀ l, (X l)ᴴ = X l) (u : List Ltr) : evW X u.reverse = (evW X u)ᴴ := by
  induction u with
  | nil => simp [evW]
  | cons l u ih => simp [evW_append, ih, evW, conjTranspose_mul, hX]

lemma evW_red (hX : ∀ l, (X l)ᴴ = X l) (hX2 : ∀ l, X l * X l = 1) (u v : List Ltr) :
    evW X (red u v) = (evW X u)ᴴ * evW X v := by
  induction u generalizing v with
  | nil => simp [red, evW]
  | cons k u ih =>
    cases v with
    | nil => rw [red, List.reverseAux_eq, evW_append, evW_reverse hX]
    | cons l v =>
      rw [red]
      cases h : k.same l with
      | false => rw [Bool.cond_false, List.reverseAux_eq, evW_append, evW_reverse hX]
      | true =>
        obtain rfl := Ltr.eq_of_same h
        rw [Bool.cond_true, ih, evW, evW, conjTranspose_mul, hX, Matrix.mul_assoc,
          ← Matrix.mul_assoc (X k), hX2, Matrix.one_mul]

lemma evT_add (x y : ℤ) (w : List Ltr) (t : Tree) :
    evT X s (t.add x y w) = ((x : ℝ) + y * s) • evW X w + evT X s t := by
  induction w generalizing t with
  | nil =>
    cases t with
    | nil => simp [Tree.add, evT, evW]
    | node x' y' ta tb tc te =>
      simp only [Tree.add, evT, evW, Int.cast_add]
      module
  | cons l w ih =>
    cases t <;> cases l <;>
      simp only [Tree.add, evT, evW, ih, Int.cast_zero, zero_mul, add_zero, zero_smul, zero_add,
        Matrix.mul_zero, Matrix.mul_add, mul_smul_comm] <;> abel

lemma evT_merge (t t' : Tree) : evT X s (t.merge t') = evT X s t + evT X s t' := by
  induction t generalizing t' with
  | nil => simp [Tree.merge, evT]
  | node x y ta tb tc te ha hb hc he =>
    cases t' with
    | nil => simp [Tree.merge, evT]
    | node x' y' ta' tb' tc' te' =>
      simp only [Tree.merge, evT, ha, hb, hc, he, Int.cast_add, Matrix.mul_add]
      module

lemma evT_neg (t : Tree) : evT X s t.neg = - evT X s t := by
  induction t with
  | nil => simp [Tree.neg, evT]
  | node x y ta tb tc te ha hb hc he =>
    simp only [Tree.neg, evT, ha, hb, hc, he, Int.cast_neg, Matrix.mul_neg]
    module

lemma evT_put (t : Tree) (l : Ltr) : evT X s (t.put l) = X l * evT X s t := by
  cases l <;> simp [Tree.put, evT]

lemma evT_rename (σ : Ltr → Ltr) (t : Tree) : evT X s (t.rename σ) = evT (X ∘ σ) s t := by
  induction t with
  | nil => simp [Tree.rename, evT]
  | node x y ta tb tc te ha hb hc he =>
    simp only [Tree.rename, evT_merge, evT_put, ha, hb, hc, he, evT, Function.comp,
      Matrix.mul_zero, add_zero, add_assoc]

lemma eq_zero_of_isZ {x : ℤ} (h : Tree.isZ x = true) : x = 0 := by
  match x, h with
  | .ofNat 0, _ => rfl

lemma evT_eq_zero {t : Tree} (h : t.isZero = true) : evT X s t = 0 := by
  induction t with
  | nil => rfl
  | node x y ta tb tc te ha hb hc he =>
    simp only [Tree.isZero, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    simp [evT, ha h3, hb h4, hc h5, he h6, eq_zero_of_isZ h1, eq_zero_of_isZ h2]

lemma evP_append (p q : Poly) : evP X s (p ++ q) = evP X s p + evP X s q := by
  induction p with
  | nil => simp [evP]
  | cons c p ih => rw [List.cons_append, evP, evP, ih, add_assoc]

lemma evP_terms (t : Tree) (u : List Ltr) :
    evP X s (t.terms u) = evW X u.reverse * evT X s t := by
  induction t generalizing u with
  | nil => simp [Tree.terms, evP, evT]
  | node x y ta tb tc te ha hb hc he =>
    rw [Tree.terms]
    cases h : Tree.isZ x && Tree.isZ y with
    | true =>
      rw [Bool.and_eq_true] at h
      rw [Bool.cond_true]
      simp only [evP_append, ha, hb, hc, he, evT, eq_zero_of_isZ h.1, eq_zero_of_isZ h.2,
        List.reverse_cons, evW_append, evW, Matrix.mul_one, Matrix.mul_add, Matrix.mul_assoc]
      simp [add_assoc]
    | false =>
      rw [Bool.cond_false]
      simp only [evP, evP_append, ha, hb, hc, he, evT,
        List.reverse_cons, evW_append, evW, Matrix.mul_one, Matrix.mul_add, Matrix.mul_assoc,
        mul_smul_comm, add_assoc]

variable {r : ℤ}

lemma coef_mul (hs : s ^ 2 = r) (x y x' y' : ℤ) :
    ((x * x' + r * (y * y') : ℤ) : ℝ) + ((x * y' + y * x' : ℤ) : ℝ) * s =
      ((x : ℝ) + y * s) * (x' + y' * s) := by
  push_cast
  rw [← hs]; ring

lemma evT_addPoly (hs : s ^ 2 = r) (x y : ℤ) (q : Poly) (t : Tree) :
    evT X s (addPoly r x y q t) = ((x : ℝ) + y * s) • evP X s q + evT X s t := by
  induction q with
  | nil => simp [addPoly, evP]
  | cons c q ih =>
    obtain ⟨w, x', y'⟩ := c
    rw [addPoly, evT_add, ih, evP, coef_mul hs]
    module

lemma evT_addMul (hX : ∀ l, (X l)ᴴ = X l) (hX2 : ∀ l, X l * X l = 1) (hs : s ^ 2 = r) (x y : ℤ)
    (u : List Ltr) (q : Poly) (t : Tree) :
    evT X s (addMul r x y u q t) =
      ((x : ℝ) + y * s) • ((evW X u)ᴴ * evP X s q) + evT X s t := by
  induction q with
  | nil => simp [addMul, evP]
  | cons c q ih =>
    obtain ⟨w, x', y'⟩ := c
    rw [addMul, evT_add, ih, evP, coef_mul hs, evW_red hX hX2, Matrix.mul_add, mul_smul_comm]
    module

lemma evT_mulTree (hX : ∀ l, (X l)ᴴ = X l) (hX2 : ∀ l, X l * X l = 1) (hs : s ^ 2 = r)
    (p q : Poly) : evT X s (mulTree r p q) = (evP X s q)ᴴ * evP X s p := by
  induction q with
  | nil => simp [mulTree, evP, evT]
  | cons c q ih =>
    obtain ⟨u, x, y⟩ := c
    rw [mulTree, evT_addMul hX hX2 hs, ih, evP, conjTranspose_add, conjTranspose_smul, star_trivial,
      Matrix.add_mul, smul_mul_assoc]

lemma evT_sumTree (f : ℕ → Tree) (k : ℕ) :
    evT X s (sumTree f k) = ∑ i ∈ range k, evT X s (f i) := by
  induction k with
  | zero => simp [sumTree, evT]
  | succ k ih => rw [sumTree, evT_merge, ih, sum_range_succ, add_comm]

end eval

end PairErrors
