/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
Claude (Anthropic) wrote this Lean proof for the Hamiltonian knots manuscript.
It uses the modules developed by OpenAI Codex that are imported below.
-/

import AtomCorollaries
import GaussProposition
import GraphCoherence
import LinkSignedExchange
import SharpUpper

/-! # Straight tours and the Gauss diagram formula

This file does not define the second Conway coefficient of a knot. It takes
an integer function on the subsets of three-space and assumes the two
properties in `PolyakViro`. They form one cited theorem, which is not proved
in this project. The other results of the project then give two-sided
bounds for this function on every straight embedding of the complete graph.

The last theorem needs no such input. It bounds the signed two-arrow sum for
polygonal edges in every projection that is good for the corners.
-/

namespace StraightConway
open PlaneNull TourObservable LatticeLimit EightTrials GaussFormula CassonGauss LinkParity
open StraightTour
open scoped Classical
noncomputable section

/-- The Gauss diagram formula of Polyak and Viro for the second Conway
coefficient, restricted to closed polygons, with the invariance of that
coefficient. This is a cited fact. It is a hypothesis here and is not proved.
The intended `a2` is the coefficient of z² in the Conway polynomial, with the
value 0 on sets that are not tame knots. It does not depend on the orientation.
Source: Polyak and Viro, Gauss diagram formulas for Vassiliev invariants, 1994. -/
structure PolyakViro (a2 : Set Point → ℤ) : Prop where
  /-- Subsets related by an ambient isotopy of three-space have the same value. -/
  invariant : ∀ U V, Ambient U V → a2 U = a2 V
  /-- On a closed polygon with a regular projection the value is the signed sum
  over the pairs of crossings met in the order under, over, over, under. -/
  formula : ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ y : Fin n → Point, Regular y →
    ∀ σ : Equiv.Perm (Fin n), a2 (polygon y σ) = arrows (y ∘ σ)

theorem PolyakViro.represented {a2 : Set Point → ℤ} (h : PolyakViro a2)
    (n : ℕ) [NeZero n] (hn : 3 ≤ n) : Represented n a2 := by
  intro y hy
  refine ⟨fun _ => True, quadratic, linearPart, quadratic_system, fun _ => trivial, fun σ => ?_⟩
  rw [quadratic_coeff, diagram_value hy.projected]
  exact h.formula n hn y hy σ

/-- The part of the cited fact used for knot types. The signed sums of two
regular polygons agree if the polygons are ambient isotopic. -/
theorem PolyakViro.coherent {a2 : Set Point → ℤ} (h : PolyakViro a2)
    (n : ℕ) [NeZero n] (hn : 3 ≤ n) : Coherent n :=
  coherent_iff.mpr ⟨a2, fun U V e => h.invariant U V e, h.represented n hn⟩

/-- The fraction of the (n-1)! cyclic orders of the vertices for which `a2` of
the closed polygon has the value k. -/
def share {n : ℕ} [NeZero n] (x : Fin n → Point) (a2 : Set Point → ℤ) (k : ℤ) : ℝ :=
  ((Finset.univ.filter fun ω : Cyclic n => a2 (polygon x ω.val) = k).card : ℝ) / (n-1).factorial

theorem share_eq {n : ℕ} [NeZero n] (x : Fin n → Point) (a2 : Set Point → ℤ) (k : ℤ) :
    share x a2 k = atom (cyclicLaw x a2) k := by
  rw [cyclicLaw, finiteLaw.atom_count, cyclic_card]; rfl

/-- The straight case of the first theorem of the manuscript, given the formula
of Polyak and Viro. The constants are absolute. Every value has share at most
C/n², and some value has share at least c/n². Four vertices of the embedding
may be coplanar. -/
theorem straight_headline :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a2 : Set Point → ℤ, PolyakViro a2 →
      ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ x : Fin n → Point, Embedded x →
        (∀ k, share x a2 k ≤ C / (n:ℝ)^2) ∧ ∃ k, c / (n:ℝ)^2 ≤ share x a2 k := by
  obtain ⟨c,C,hc,hC,h⟩ := cyclic_headline
  refine ⟨c/2,C,half_pos hc,hC,fun a2 ha n _ hn x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := h n hn x hx a2 (fun U V e => ha.invariant U V e) (ha.represented n hn)
  have hb : BddAbove (Set.range (atom (cyclicLaw x a2))) :=
    ⟨1,by rintro _ ⟨j,rfl⟩; exact MeasureTheory.measureReal_le_one⟩
  refine ⟨fun k => (share_eq x a2 k).trans_le ((le_ciSup hb k).trans h₂),?_⟩
  by_contra! hh
  have hle : largest (cyclicLaw x a2) ≤ c / 2 / (n:ℝ)^2 :=
    ciSup_le fun k => (share_eq x a2 k).symm.trans_le (hh k).le
  have hp : 0 < c / (n:ℝ)^2 := by
    have : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  rw [div_right_comm] at hle
  linarith

/-- Knot types in a straight embedding. The hypothesis `Coherent n` says that
the signed sums of two regular polygons agree if the polygons are ambient
isotopic. It follows from the cited fact by `PolyakViro.coherent`. The first bound
says that at most a fraction C/n² of the cyclic orders give polygons ambient
isotopic to a given set. The second gives at least n²/C cyclic orders whose
polygons are pairwise not ambient isotopic. -/
theorem straight_types :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], 3 ≤ n → Coherent n →
      ∀ x : Fin n → Point, Embedded x →
      (∀ U : Set Point,
        ((Finset.univ.filter fun ω : Cyclic n => Ambient (polygon x ω.val) U).card : ℝ) /
          (n-1).factorial ≤ C / (n:ℝ)^2) ∧
      ∃ T : Finset (Cyclic n), (n:ℝ)^2 / C ≤ T.card ∧
        ∀ ω ∈ T, ∀ τ ∈ T, ω ≠ τ → ¬Ambient (polygon x ω.val) (polygon x τ.val) := by
  obtain ⟨C,hC,h⟩ := coherent_classes
  refine ⟨C,hC,fun n _ hn hg x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := h n hn hg x hx
  refine ⟨h₁,?_⟩
  choose f hf using fun u : Set.range (kind x) => u.2
  have hi : Function.Injective f := fun u v e => Subtype.ext ((hf u).symm.trans (e ▸ hf v))
  refine ⟨Finset.univ.image f,?_,?_⟩
  · rw [Finset.card_image_of_injective _ hi,Finset.card_univ,← Nat.card_eq_fintype_card,
      div_le_iff₀ hC,mul_comm]
    exact h₂
  · intro ω hω τ hτ hne ha
    obtain ⟨u,-,rfl⟩ := Finset.mem_image.mp hω
    obtain ⟨v,-,rfl⟩ := Finset.mem_image.mp hτ
    refine hne (congrArg f (Subtype.ext ?_))
    rw [← hf u,← hf v]
    exact (kind_eq x _ _).mpr ha

/-- The crossing number bound for straight embeddings. Besides the formula of
Polyak and Viro it assumes that the number `cr` satisfies |a2| ≤ cr², a
consequence of the same formula for the minimum crossing number. The function
`cr` is otherwise arbitrary, since no crossing number is defined here. -/
theorem straight_crossing :
    ∃ C : ℝ, 0 < C ∧ ∀ a2 : Set Point → ℤ, PolyakViro a2 →
      ∀ cr : Set Point → ℕ, (∀ U, |(a2 U : ℝ)| ≤ (cr U : ℝ)^2) →
      ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ x : Fin n → Point, Embedded x → ∀ s : ℝ,
        ((Finset.univ.filter fun ω : Cyclic n => (cr (polygon x ω.val) : ℝ) ≤ s).card : ℝ) /
          (n-1).factorial ≤ C * (1+s^2) / (n:ℝ)^2 := by
  obtain ⟨c,C,hc,hC,h⟩ := straight_headline
  refine ⟨2*C,by positivity,fun a2 ha cr hcr n _ hn x hx s => ?_⟩
  let _ : MeasurableSpace (Cyclic n) := ⊤
  have : MeasurableSingletonClass (Cyclic n) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let μ : MeasureTheory.Measure (Cyclic n) := ProbabilityTheory.uniformOn Set.univ
  have : MeasureTheory.IsProbabilityMeasure μ := by unfold μ; infer_instance
  have key (P : Cyclic n → Prop) : μ.real {ω | P ω} =
      ((Finset.univ.filter P).card : ℝ) / (n-1).factorial := by
    rw [← cyclic_card n, MeasureTheory.measureReal_def, ProbabilityTheory.uniformOn_univ,
      show {ω | P ω} = (↑(Finset.univ.filter P) : Set (Cyclic n)) by ext; simp,
      MeasureTheory.Measure.count_apply_finset, ENNReal.toReal_div]
    simp
  have := AtomCorollaries.crossing (μ := μ) (A := fun ω => a2 (polygon x ω.val)) (C := C) (n := n)
    (fun k => by
      rw [key]
      have := (h a2 ha n hn x hx).1 k
      unfold share at this
      convert this)
    (fun ω => cr (polygon x ω.val)) (Filter.Eventually.of_forall fun ω => hcr _) s
  rwa [key] at this

/-- The finite estimates for the shares of `a2` in every straight embedding. This is the
earlier form of the finite proposition of the manuscript, where `FiniteAtoms.tail m` is the
probability of at least two successes among m trials of probability 10/63. The later
estimates with β and 8899/n are not proved in Lean. -/
theorem straight_finite {a2 : Set Point → ℤ} (h : PolyakViro a2) (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (x : Fin n → Point) (hx : Embedded x) (k : ℤ) :
    FiniteAtoms.tail (n/8) / 16 ≤ 1 - share x a2 k ∧ share x a2 k ^ 2 ≤ 1032696 / (5*n) ∧
      (16 ≤ n → 1/840 < 1 - share x a2 k) := by
  obtain ⟨y,ht,hr⟩ := regularize (by omega) hx
  have e := straight_estimates (by omega) y hr.projected.distinct hr.projected.noncollinear hr.space
  have hs : share x a2 k = FiniteAtoms.mass (fun ω => (gauss (straight y) ω : ℝ)) k := by
    rw [share_eq, ambient_law ht hr (fun U V e => h.invariant U V e) (h.represented n hn),
      tourLaw, finiteLaw.atom_count]
    simp only [reorder hr.projected,FiniteAtoms.mass,FiniteAtoms.hits,Int.cast_inj]
  have hb : BddAbove (Set.range fun u : ℤ =>
      FiniteAtoms.mass (fun ω => (gauss (straight y) ω : ℝ)) (u:ℝ)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨i,rfl⟩
    dsimp only
    rw [FiniteAtoms.mass,div_le_iff₀ (by positivity),one_mul,FiniteAtoms.hits]
    exact_mod_cast Finset.card_le_univ _
  have hk : share x a2 k ≤ MixedWalsh.pStar (fun ω => (gauss (straight y) ω : ℝ)) :=
    hs.trans_le (le_ciSup hb k)
  have h0 : 0 ≤ share x a2 k := by unfold share; positivity
  exact ⟨e.1.trans (sub_le_sub_left hk _),(pow_le_pow_left₀ h0 hk 2).trans e.2.1,
    fun h16 => hs ▸ e.2.2 h16 k⟩

/-- Polygonal edges. For every frame that is good for the corners, the signed two-arrow sum
of the projected tours satisfies the upper bound E/n² and the finite estimates. The constant
does not depend on the size, the graph or the frame. A good frame may still have triple
points, where the sum need not be a knot invariant. That there is a good frame without triple
points is not proved here. No fact about knot
invariants is assumed, and none is concluded. -/
theorem any_frame :
    ∃ E : ℝ, 0 < E ∧ ∀ {n : ℕ}, 0 < n → ∀ (v : Fin n → Point) (g : Finset (Fin n) → List Side),
      Function.Injective v →
      (∀ i j, i ≠ j → Route (g {i,j}) (v i) (v j)) →
      (∀ i j k l, [i,j,k,l].Nodup → ∀ e ∈ g {i,j}, ∀ f ∈ g {k,l}, Disjoint e.image f.image) →
      ∀ F : Frame, F.Good (LinkOriented.corners v g) →
      ∀ p, (∃ J, Travels (fun i => vertex (F.apply (v i))) (fun T => (g T).map F.render) J p) →
        SharpTour.PathBounds E p ∧ Estimates (fun ω => (gauss p ω : ℝ)) := by
  obtain ⟨E,hE,h⟩ := SharpTour.upper
  refine ⟨E,hE,?_⟩
  intro n hn v g hv hp hd F hF p ⟨J,ht⟩
  have hon := LinkOriented.on_corners v g
  have hx : Function.Injective (fun i => F.X (v i)) := fun i j hi =>
    hv (hF.1 (.inl (Set.mem_range_self _)) (.inl (Set.mem_range_self _)) hi)
  have hr : ∀ i j k l, [i,j,k,l].Nodup → ∀ e ∈ ((g {i,j}).map F.render),
      ∀ f ∈ ((g {k,l}).map F.render), e.Regular f := by
    intro i j k l hn e he f hf
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hf
    exact Frame.regular_pair hF (hon _ u hu) (hon _ w hw) (hd _ _ _ _ hn u hu w hw)
  have orients : ∀ {es : List Piece} {a b : Vertex} {q : List Step}, Walks es a b q →
      ∃ T, Orients es a b T ∧ ∀ f, chainSum q f = T f := by
    intro es a b q hw
    induction hw with
    | nil a => exact ⟨0,.nil a,by simp [chainSum]⟩
    | left e _ ih =>
      obtain ⟨T,hT,hs⟩ := ih
      refine ⟨_,.left e hT,fun f => ?_⟩
      have := hs f
      simp [chainSum,stepSign] at this ⊢
      simp [this]
    | right e _ ih =>
      obtain ⟨T,hT,hs⟩ := ih
      refine ⟨_,.right e hT,fun f => ?_⟩
      have := hs f
      simp [chainSum,stepSign] at this ⊢
      simp [this,sub_eq_add_neg,add_comm]
    | reverse _ ih =>
      obtain ⟨T,hT,hs⟩ := ih
      exact ⟨_,.reverse hT,fun f => by rw [backtrack_sum,hs,AddMonoidHom.neg_apply]⟩
  have hnet : Network (fun i => vertex (F.apply (v i))) (fun T => (g T).map F.render) J := by
    refine ⟨fun i j => ?_,fun i j hij => ?_⟩
    · ext f
      rw [AddMonoidHom.neg_apply,← ht.evaluates,← ht.evaluates,ht.reverse i j,backtrack_sum]
    obtain ⟨T,hT,hs⟩ := orients (ht.path i j hij)
    have : T = J i j := by
      ext f
      rw [← hs,ht.evaluates]
    exact this ▸ hT
  have d := projected_diagram (fun i => vertex (F.apply (v i))) (fun T => (g T).map F.render)
    hx (fun i j hij => (hp i j hij).project hF (hon _)) hr
  have hS := network_signed hnet
  have hR := network_reciprocal hnet hr
  refine ⟨SharpTour.path_bounds (SharpTour.path_upper h hn ht hR (ExchangeMinor.witnesses d hS)),?_⟩
  have e := (CassonGauss.expansion (pathCross J) (tie p)).finite hn d hS hR
  have ea := fun h16 => (CassonGauss.expansion (pathCross J) (tie p)).away h16 d hS hR
  have eq : tourSum (pathCross J) (tie p) = fun ω => (gauss p ω : ℝ) :=
    funext fun ω => SharpTour.path_statistic ht ω
  rw [eq] at e ea
  exact ⟨e.1,e.2,ea⟩

end
end StraightConway
