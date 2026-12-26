/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import PlaneNull
import LinkParity

/-! # Signed crossing and the nine-term identity

An oriented edge pairing, odd in both variables, extends to the two closed
polygonal chains by summing over their directed sides. The two auxiliary
vertices used to close an edge are shared by all nine terms. Their extra
sides cancel in opposite directions. -/

namespace PlaneNull

open MeasureTheory Finset InfiniteRank TriangleRank

noncomputable section

/-- A signed crossing contribution from two directed edges. -/
abbrev Weight := Point × Point → Point × Point → ℤ

/-- Reversing either directed side negates the weight. -/
def Skew (w : Weight) : Prop :=
  (∀ e f, w e.swap f = -w e f) ∧ ∀ e f, w e f.swap = -w e f

private def close {α : Type*} (e : α × α) (p : α) : Fin 3 → α × α :=
  ![e, (e.2,p), (p,e.1)]

/-- The integer crossing sum over two closed three-edge cycles. -/
def pairSum (w : Weight) (u v : Fin 3 → Point × Point) : ℤ :=
  ∑ j, ∑ k, w (u j) (v k)

/-- Close each directed edge using its own auxiliary vertex, then pair the cycles. -/
def integrand (w : Weight) (e f z : Point × Point) : ℝ :=
  pairSum w (close e z.1) (close f z.2)

private theorem cancel_vertex (W : Point × Point → ℤ) (hw : ∀ e, W e.swap = -W e)
    (e : Point × Point) (p z : Point) :
    (∑ j, ∑ k, W (close (close e p j) z k)) = ∑ j, W (close e p j) := by
  have hz (a : Point) : W (z,a) = -W (a,z) := hw (a,z)
  simp [Fin.sum_univ_three, close, hz]
  abel

private theorem close_right {w : Weight} (hw : Skew w) (u : Fin 3 → Point × Point)
    (e : Point × Point) (p z : Point) :
    (∑ k, pairSum w u (close (close e p k) z)) = pairSum w u (close e p) := by
  unfold pairSum
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => cancel_vertex (w (u j)) (hw.2 _) e p z

private theorem close_left {w : Weight} (hw : Skew w) (v : Fin 3 → Point × Point)
    (e : Point × Point) (p z : Point) :
    (∑ j, pairSum w (close (close e p j) z) v) = pairSum w (close e p) v := by
  have hs (u : Fin 3 → Point × Point) :
      pairSum w u v = ∑ k, ∑ j, w (u j) (v k) := Finset.sum_comm
  simp_rw [hs]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun k _ =>
    cancel_vertex (fun a => w a (v k)) (fun _ => hw.1 _ _) e p z

private theorem nine {w : Weight} (hw : Skew w) (e f : Point × Point) (p q : Point)
    (z : Point × Point) :
    (∑ j, ∑ k, integrand w (close e p j) (close f q k) z) =
      (pairSum w (close e p) (close f q) : ℝ) := by
  unfold integrand
  norm_cast
  simp_rw [close_right hw]
  exact close_left hw _ _ _ _

/-- On disjoint edges the signed count reduces to a crossing diagram. -/
def HasDiagram {α : Type*} [DecidableEq α] (w : Weight) (x : α → Point) : Prop :=
  ∃ D W C, LinkParity.Diagram (α := α) D W C ∧ ∀ a b c d : α, [a,b,c,d].Nodup →
    C {a,b} {c,d} = (w (x a,x b) (x c,x d) : ZMod 2)

section

variable {α : Type*} [DecidableEq α] [Nonempty α]

private theorem sides_exist (T : Finset α) : ∃ u : Fin 3 → α × α,
    T.card = 3 → ∃ a b c, [a,b,c].Nodup ∧ T = {a,b,c} ∧ u = close (a,b) c := by
  by_cases h : T.card = 3
  · obtain ⟨a,b,c,hab,hac,hbc,ht⟩ := card_eq_three.mp h
    exact ⟨close (a,b) c, fun _ => ⟨a,b,c,by simp [hab,hac,hbc],ht,rfl⟩⟩
  · exact ⟨fun _ => Classical.arbitrary _, fun ht => (h ht).elim⟩

private def sides (T : Finset α) : Fin 3 → α × α := (sides_exist T).choose

private theorem side_ends : Endpoints (sides (α := α)) := by
  intro T ht j
  obtain ⟨a,b,c,h,eq,hu⟩ := (sides_exist T).choose_spec ht
  rw [show sides T = _ from hu, eq]
  simp at h
  fin_cases j <;> simp [close] <;> grind

private def mapped (x : α → Point) (T : Finset α) (i : Fin 3) : Point × Point :=
  (x (sides T i).1, x (sides T i).2)

private theorem mapped_cycle (x : α → Point) {T : Finset α} (h : T.card = 3) :
    ∃ e p, mapped x T = close e p := by
  obtain ⟨a,b,c,_,_,hu⟩ := (sides_exist T).choose_spec h
  refine ⟨(x a,x b),x c,?_⟩
  funext j
  unfold mapped
  rw [show sides T = _ from hu]
  fin_cases j <;> rfl

private theorem triangle_sum (F : Finset α → ZMod 2) {T : Finset α} (h : T.card = 3) :
    (∑ i ∈ T, F (T.erase i)) = ∑ j, F {(sides T j).1, (sides T j).2} := by
  obtain ⟨a,b,c,hn,eq,hu⟩ := (sides_exist T).choose_spec h
  rw [show sides T = _ from hu, eq]
  simp at hn
  rw [sum_insert (by simp; grind), sum_pair (by grind)]
  rw [erase_insert (by simp; grind), erase_insert_of_ne (by grind),
    erase_insert (by simp; grind), erase_insert_of_ne (by grind),
    erase_insert_of_ne (by grind), erase_singleton]
  rw [Fin.sum_univ_three]
  change F {b,c} + (F {a,c} + F {a,b}) = F {a,b} + F {b,c} + F {c,a}
  rw [pair_comm c a]
  abel

private theorem pair_mod {x : α → Point} {w : Weight} {C : Link α}
    (hw : ∀ a b c d : α, [a,b,c,d].Nodup →
      C {a,b} {c,d} = (w (x a,x b) (x c,x d) : ZMod 2))
    {T U : Finset α} (ht : T.card = 3) (hu : U.card = 3) (hd : Disjoint T U) :
    LinkParity.link C T U = (pairSum w (mapped x T) (mapped x U) : ZMod 2) := by
  unfold LinkParity.link pairSum
  rw [triangle_sum (fun e => ∑ j ∈ U, C e (U.erase j)) ht, Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [triangle_sum _ hu, Int.cast_sum]
  refine sum_congr rfl fun k _ => hw _ _ _ _ ?_
  obtain ⟨h₁,h₂,h₃⟩ := side_ends T ht j
  obtain ⟨h₄,h₅,h₆⟩ := side_ends U hu k
  simp
  grind [Finset.disjoint_left]

end

/-- A diagram produces integer links satisfying the two face relations and
Conway–Gordon parity. The nine-term identity holds for each auxiliary pair. -/
theorem HasDiagram.chainSample {m : ℕ} (hm : 0 < m) (μ : Measure Point)
    {x : Fin m → Point} {w : Weight} (d : HasDiagram w x) (h : Skew w) :
    KernelRank.ChainSample μ (integrand w) x := by
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨D,W,C,hd,hw⟩ := d
  let L (T U : Finset (Fin m)) : ℤ :=
    if T.card = 3 ∧ U.card = 3 ∧ Disjoint T U then pairSum w (mapped x T) (mapped x U)
    else (LinkParity.link C T U).val
  have he : reduced L = LinkParity.link C := by
    funext T U
    unfold reduced L
    split
    · next hp => exact (pair_mod hw hp.1 hp.2.1 hp.2.2).symm
    · simp
  refine ⟨L,sides,he.symm ▸ LinkParity.tetra C,?_,he.symm ▸ hd.parity,side_ends,?_⟩
  · rw [he]
    exact LinkParity.tetra_flip C
  intro T U ht hu htu
  apply ae_of_all
  intro z
  change (∑ j, ∑ k, integrand w (mapped x T j) (mapped x U k) z) = (L T U : ℝ)
  obtain ⟨e,p,he'⟩ := mapped_cycle x ht
  obtain ⟨f,q,hf'⟩ := mapped_cycle x hu
  unfold L
  rw [ite_eq_left ⟨ht,hu,htu⟩,he',hf']
  exact nine h _ _ _ _ _

private theorem measurable_close {X : Type*} [MeasurableSpace X]
    {e : X → Point × Point} {z : X → Point} (he : Measurable e) (hz : Measurable z)
    (j : Fin 3) : Measurable (fun p => close (e p) (z p) j) := by
  fin_cases j
  · exact he
  · exact he.snd.prodMk hz
  · exact hz.prodMk he.fst

theorem measurable_integrand {w : Weight}
    (hw : Measurable (fun p : (Point × Point) × (Point × Point) => (w p.1 p.2 : ℝ))) :
    Measurable (fun p : ((Point × Point) × (Point × Point)) × (Point × Point) =>
      integrand w p.1.1 p.1.2 p.2) := by
  unfold integrand pairSum
  simp_rw [Int.cast_sum]
  refine measurable_fun_sum _ fun j _ => measurable_fun_sum _ fun k _ => ?_
  exact hw.comp ((measurable_close measurable_fst.fst measurable_snd.fst j).prodMk
    (measurable_close measurable_fst.snd measurable_snd.snd k))

theorem integrand_bound {w : Weight} (hw : ∀ e f, ‖(w e f : ℝ)‖ ≤ 1) (e f z : Point × Point) :
    ‖integrand w e f z‖ ≤ 9 := by
  unfold integrand pairSum
  simp_rw [Int.cast_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => 3) fun j _ => ?_).trans (by norm_num)
  exact (norm_sum_le_of_le _ (n := fun _ => 1) fun _ _ => hw _ _).trans (by norm_num)

end
end PlaneNull
