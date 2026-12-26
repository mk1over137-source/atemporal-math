/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkParityPath
import PlaneNull
import Mathlib.Tactic.FieldSimp

/-! # Straight-edge diagrams in Euclidean three-space

General position in space makes the lines on disjoint vertex pairs skew.
The projection is required to separate the first coordinates and to send
no three vertices to collinear points.
-/

namespace LinkParity

open PlaneNull TriangleRank

noncomputable section

/-- Record a point using its two projected coordinates and depth. -/
def vertex (p : Point) : Vertex := ⟨p 0, p 1, p 2⟩

/-- Write a nonvertical segment as a graph over the horizontal coordinate. -/
def piece (e : Point × Point) (he : e.1 0 ≠ e.2 0) : Piece :=
  let s (i : Fin 3) := (e.2 i - e.1 i) / (e.2 0 - e.1 0)
  ⟨min (e.1 0) (e.2 0), max (e.1 0) (e.2 0), by grind,
    s 1, e.1 1 - s 1 * e.1 0, s 2, e.1 2 - s 2 * e.1 0⟩

theorem endpoints {p q : Point} (h : p 0 ≠ q 0) :
    (piece (p,q) h).atX (p 0) = vertex p ∧ (piece (p,q) h).atX (q 0) = vertex q := by
  have hh := sub_ne_zero.mpr h.symm
  simp only [piece, Piece.atX, vertex, Vertex.mk.injEq]
  refine ⟨⟨trivial, ?_, ?_⟩, ⟨trivial, ?_, ?_⟩⟩ <;> field_simp <;> ring

theorem piece_symm {p q : Point} (h : p 0 ≠ q 0) :
    piece (p,q) h = piece (q,p) h.symm := by
  have hm (i : Fin 3) :
      (q i - p i) / (q 0 - p 0) = (p i - q i) / (p 0 - q 0) := by
    rw [← neg_sub (p i), ← neg_sub (p 0), neg_div_neg_eq]
  have hb (i : Fin 3) :
      p i - (p i - q i) / (p 0 - q 0) * p 0 = q i - (p i - q i) / (p 0 - q 0) * q 0 := by
    have hp := sub_ne_zero.mpr h
    field_simp
    ring
  simp [piece, hm, hb, min_comm, max_comm]

theorem joins_piece {p q : Point} (h : p 0 ≠ q 0) :
    Joins [piece (p,q) h] (vertex p) (vertex q) := by
  let e := piece (p,q) h
  rw [← (endpoints h).1, ← (endpoints h).2]
  rcases h.lt_or_gt with hl|hl
  · have hl' : e.l = p 0 := min_eq_left hl.le
    have hr' : e.r = q 0 := max_eq_right hl.le
    simpa only [hl', hr'] using (Joins.left e (.nil (e.atX e.r)))
  · have hl' : e.l = q 0 := min_eq_right hl.le
    have hr' : e.r = p 0 := max_eq_left hl.le
    simpa only [hl', hr'] using (Joins.right e (.nil (e.atX e.l)))

theorem vertex_injective : Function.Injective vertex := by
  intro p q h
  simp only [vertex, Vertex.mk.injEq] at h
  ext j
  fin_cases j <;> simp [h.1, h.2.1, h.2.2]

theorem piece_line {p q : Point} (h : p 0 ≠ q 0) (t : ℝ) :
    vertex (AffineMap.lineMap p q ((t - p 0) / (q 0 - p 0))) =
      (piece (p,q) h).atX t := by
  have hh := sub_ne_zero.mpr h.symm
  simp only [vertex, piece, Piece.atX, AffineMap.lineMap_apply_module, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Vertex.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

private theorem on_line {p q : Point} (h : p 0 ≠ q 0) (t : ℝ) :
    ∃ v ∈ affineSpan ℝ ({p,q} : Set Point), vertex v = (piece (p,q) h).atX t := by
  let r := (t - p 0)/(q 0 - p 0)
  exact ⟨AffineMap.lineMap p q r, mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨r,rfl⟩,
    piece_line h t⟩

variable {m : ℕ} {x : Fin m → Point} {i j k l : Fin m}

private theorem skew (hz : GeneralPosition x) (h : [i,j,k,l].Nodup) :
    Disjoint (affineSpan ℝ ({x i,x j} : Set Point) : Set Point)
      (affineSpan ℝ ({x k,x l} : Set Point) : Set Point) := by
  let a : Fin 4 → Fin m := ![i,j,k,l]
  have ha : Function.Injective a := by
    simp at h
    intro u v
    fin_cases u <;> fin_cases v <;> simp [a] <;> grind
  have hs : Disjoint ({0,1} : Set (Fin 4)) {2,3} := by simp
  have he := (hz 4 le_rfl a ha).affineSpan_disjoint_of_disjoint hs
  simpa [Set.image_pair, a] using he

/-- No three projected vertices have collinear planar images. -/
def Projected (x : Fin m → Point) : Prop :=
  ∀ i j k : Fin m, [i,j,k].Nodup →
    x k 1 ≠ ((x j 1 - x i 1)/(x j 0 - x i 0)) * (x k 0 - x i 0) + x i 1

private theorem clear_end (hx : Function.Injective (fun i => x i 0)) (hy : Projected x)
    (h : [i,j,k].Nodup) (hij : x i 0 ≠ x j 0) (f : Piece)
    (hf : f.atX (x k 0) = vertex (x k)) : f.Clear (piece (x i,x j) hij) (x k 0) := by
  have hi : x k 0 ≠ x i 0 := hx.ne (by simp at h; grind)
  have hj : x k 0 ≠ x j 0 := hx.ne (by simp at h; grind)
  refine ⟨?_,?_,fun _ _ => ?_⟩
  · change x k 0 ≠ min (x i 0) (x j 0)
    grind
  · change x k 0 ≠ max (x i 0) (x j 0)
    grind
  rw [hf]
  apply Ne.trans_eq (hy i j k h)
  simp only [piece, Piece.atX]
  ring

private theorem clear_both (hx : Function.Injective (fun i => x i 0)) (hy : Projected x)
    (h : [i,j,k,l].Nodup) (hij : x i 0 ≠ x j 0) (hkl : x k 0 ≠ x l 0) :
    let e := piece (x i,x j) hij
    let f := piece (x k,x l) hkl
    e.Clear f e.l ∧ e.Clear f e.r := by
  simp at h
  have ha := clear_end (k := i) hx hy (by simp; grind) hkl _ (endpoints hij).1
  have hb := clear_end (k := j) hx hy (by simp; grind) hkl _ (endpoints hij).2
  change Piece.Clear _ _ (min (x i 0) (x j 0)) ∧ Piece.Clear _ _ (max (x i 0) (x j 0))
  rcases hij.lt_or_gt with hi|hi
  · rw [min_eq_left hi.le, max_eq_right hi.le]
    exact ⟨ha,hb⟩
  · rw [min_eq_right hi.le, max_eq_left hi.le]
    exact ⟨hb,ha⟩

/-- Independent straight edges in a generic drawing are a regular pair of pieces. -/
theorem regular (hx : Function.Injective (fun i => x i 0)) (hy : Projected x)
    (hz : GeneralPosition x) (h : [i,j,k,l].Nodup) (hij : x i 0 ≠ x j 0)
    (hkl : x k 0 ≠ x l 0) : (piece (x i,x j) hij).Regular (piece (x k,x l) hkl) := by
  have e := clear_both hx hy h hij hkl
  have f := clear_both hx hy (by simp at h ⊢; grind) hkl hij
  refine ⟨e.1,e.2,f.1,f.2,?_⟩
  intro t _ h₁ h₂
  obtain ⟨u,hu,eu⟩ := on_line hij t
  obtain ⟨v,hv,ev⟩ := on_line hkl t
  have eq : u = v := by
    apply vertex_injective
    rw [eu,ev]
    exact Vertex.mk.injEq .. |>.mpr ⟨rfl,h₁,h₂⟩
  exact Set.disjoint_left.mp (skew hz h) hu (eq.symm ▸ hv)

private theorem graph_edges (x : Fin m → Point) :
    ∃ g : Finset (Fin m) → List Piece, ∀ a b : Fin m, ∀ h : x a 0 ≠ x b 0,
      g {a,b} = [piece (x a,x b) h] := by
  classical
  suffices h : ∀ T : Finset (Fin m), ∃ es : List Piece,
      ∀ a b : Fin m, ∀ h : x a 0 ≠ x b 0, T = {a,b} → es = [piece (x a,x b) h] by
    choose g hg using h
    exact ⟨g, fun a b h => hg _ a b h rfl⟩
  intro T
  by_cases ht : ∃ i j : Fin m, x i 0 ≠ x j 0 ∧ T = {i,j}
  · obtain ⟨i,j,hij,rfl⟩ := ht
    refine ⟨[piece (x i,x j) hij],?_⟩
    intro a b hab he
    have hi : i ∈ ({a,b} : Finset _) := by rw [← he]; simp
    have hj : j ∈ ({a,b} : Finset _) := by rw [← he]; simp
    have hne : i ≠ j := fun h => hij (h ▸ rfl)
    simp at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · contradiction
    · rfl
    · rw [piece_symm]
    · contradiction
  · refine ⟨[],fun a b hab he => ?_⟩
    exact (ht ⟨a,b,hab,he⟩).elim

/-- The diagram identities are realized by crossings of straight Euclidean segments.
The table on nonedges can be chosen arbitrarily. -/
theorem euclidean_diagram (x : Fin m → Point)
    (hx : Function.Injective (fun i => x i 0)) (hy : Projected x)
    (hz : GeneralPosition x) :
    ∃ D W C, Diagram (α := Fin m) D W C ∧
      ∀ a b c d : Fin m, [a,b,c,d].Nodup →
      ∀ (hab : x a 0 ≠ x b 0) (hcd : x c 0 ≠ x d 0),
        C {a,b} {c,d} = (piece (x a,x b) hab).cross (piece (x c,x d) hcd) := by
  obtain ⟨g,hg⟩ := graph_edges x
  have hj (i j : Fin m) (h : i ≠ j) : Joins (g {i,j}) (vertex (x i)) (vertex (x j)) := by
    rw [hg i j (hx.ne h)]
    exact joins_piece _
  refine ⟨_,_,_,projected_diagram _ g hx hj ?_,?_⟩
  · intro a b c d h
    have hab : x a 0 ≠ x b 0 := hx.ne (by simp at h; grind)
    have hcd : x c 0 ≠ x d 0 := hx.ne (by simp at h; grind)
    rw [hg a b hab, hg c d hcd]
    simp only [List.mem_singleton]
    rintro _ rfl _ rfl
    exact regular hx hy hz h hab hcd
  · intro a b c d _ hab hcd
    simp [hg a b hab, hg c d hcd, crossings]

end
end LinkParity
