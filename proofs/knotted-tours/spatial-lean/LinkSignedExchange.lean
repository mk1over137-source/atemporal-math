/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import LinkSignedRoute

/-! # Independence of integer exchange links

Both polygonal paths in a swap have the same endpoints. Their formal
difference is closed as an integer chain. Consequently the signed exchange
tests, for all orders of the eight chosen vertices, have one value in all
admissible projections of the fixed drawing.
-/

open LinkParity PlaneNull EightTrials

namespace LinkOriented

noncomputable section

variable {n : ℕ} {v : Fin n → Point} {g : Finset (Fin n) → List Side}
    {J : Fin n → Fin n → Chain}

/-- All sides of the complete subgraph supported on a block. -/
def blockSides (g : Finset (Fin n) → List Side) (x : Fin 4 → Fin n) : Set Side :=
  {e | ∃ i j, i ≠ j ∧ e ∈ g {x i,x j}}

theorem Drawing.cycle_support (h : Drawing v g J) {x : Fin 4 → Fin n}
    (hx : Function.Injective x) : Supported (cycle J x) (blockSides g x) := by
  intro u w he
  have eq (i j : Fin 4) (hij : i ≠ j) : J (x i) (x j) u = J (x i) (x j) w :=
    (h.carries _ _ (hx.ne hij)).support _ _ fun e hm => he _ ⟨i,j,hij,hm⟩
  simp only [cycle,AddMonoidHom.add_apply,AddMonoidHom.sub_apply]
  rw [eq 0 1 (by decide),eq 1 2 (by decide),eq 2 3 (by decide),eq 0 2 (by decide),
    eq 2 1 (by decide),eq 1 3 (by decide)]

theorem Drawing.cycle_closed (h : Drawing v g J) {x : Fin 4 → Fin n}
    (hx : Function.Injective x) : Cycle (cycle J x) := by
  intro P
  have eq (i j : Fin 4) (hij : i ≠ j) := (h.carries _ _ (hx.ne hij)).boundary P
  simp only [cycle,AddMonoidHom.add_apply,AddMonoidHom.sub_apply]
  rw [eq 0 1 (by decide),eq 1 2 (by decide),eq 2 3 (by decide),eq 0 2 (by decide),
    eq 2 1 (by decide),eq 1 3 (by decide)]
  abel

private theorem pair_cycles (F : Frame) (J : Fin n → Fin n → Chain) (x y : Fin 4 → Fin n) :
    pairing F (cycle J x) (cycle J y) = cycle (cycle (pathCross (projectDrawing F J)) x) y := by
  let A (i j : Fin n) (e : Side) := J i j (weight F e)
  have right : (fun e => cycle J y (weight F e)) = cycle A y := by
    funext
    rfl
  have pair (i j k l : Fin n) : J i j (A k l) = pathCross (projectDrawing F J) i j k l :=
    pairing_project F _ _
  rw [pairing,right]
  simp only [cycle,map_sub,map_add,AddMonoidHom.sub_apply,AddMonoidHom.add_apply,pair,
    Pi.sub_apply,Pi.add_apply]

variable {S : Set Point}
  (he : ∀ t, ∀ e ∈ g t, e.On S)
  (hd : ∀ i j k l, [i,j,k,l].Nodup → ∀ e ∈ g {i,j}, ∀ f ∈ g {k,l},
    Disjoint e.image f.image)

include he hd

/-- Signed links of two disjoint swaps are unchanged by the projection. -/
theorem Drawing.exchange_independent (h : Drawing v g J) (hs : S.Finite) {F G : Frame}
    (hF : F.Good S) (hG : G.Good S) (a : Fin 8 ↪ Fin n) :
    exchange (pathCross (projectDrawing F J)) a = exchange (pathCross (projectDrawing G J)) a := by
  let x : Fin 4 → Fin n := fun i => a ⟨i.val,by omega⟩
  let y : Fin 4 → Fin n := fun i => a ⟨i.val+4,by omega⟩
  have hx : Function.Injective x := by
    intro i j hi
    simp [x,Fin.ext_iff] at hi ⊢
    exact hi
  have hy : Function.Injective y := by
    intro i j hi
    simp [y,Fin.ext_iff] at hi ⊢
    exact hi
  have corners (z : Fin 4 → Fin n) : ∀ e ∈ blockSides g z, e.On S := by
    rintro e ⟨i,j,_,hm⟩
    exact he _ _ hm
  change cycle (cycle (pathCross (projectDrawing F J)) x) y =
    cycle (cycle (pathCross (projectDrawing G J)) x) y
  rw [← pair_cycles,← pair_cycles]
  apply independent hs hF hG (h.cycle_support hx) (h.cycle_support hy) (h.cycle_closed hx)
    (h.cycle_closed hy) (corners _) (corners _)
  rintro e ⟨i,j,hij,he⟩ f ⟨k,l,hkl,hf⟩
  exact hd _ _ _ _ (by simp [x,y,Fin.ext_iff] at *; omega) e he f hf

omit he hd

/-- All coordinates needed to project the spatial drawing. -/
def corners (v : Fin n → Point) (g : Finset (Fin n) → List Side) : Set Point :=
  Set.range v ∪ (Side.p '' (⋃ T, {e | e ∈ g T}) ∪ Side.q '' (⋃ T, {e | e ∈ g T}))

theorem finite_corners (v : Fin n → Point) (g : Finset (Fin n) → List Side) :
    (corners v g).Finite := by
  have h : (⋃ T, {e | e ∈ g T}).Finite := Set.finite_iUnion fun T => (g T).finite_toSet
  exact (Set.finite_range _).union ((h.image _).union (h.image _))

theorem on_corners (v : Fin n → Point) (g : Finset (Fin n) → List Side)
    (T : Finset (Fin n)) (e : Side) (hm : e ∈ g T) : e.On (corners v g) := by
  have hu : e ∈ ⋃ T, {e | e ∈ g T} := Set.mem_iUnion.mpr ⟨T,hm⟩
  exact ⟨.inr (.inl ⟨e,hu,rfl⟩),.inr (.inr ⟨e,hu,rfl⟩)⟩

private theorem projected_regular {F : Frame} {J : Fin n → Fin n → Eval}
    (h : Realizes v g F J) :
    ∀ i j k l, [i,j,k,l].Nodup → ∀ e ∈ ((g {i,j}).map F.render),
      ∀ f ∈ ((g {k,l}).map F.render), e.Regular f := by
  intro i j k l hn e he f hf
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hf
  exact h.regular _ _ _ _ hn _ hu _ hw

include hd

/-- One integer test for each ordered sample, independent of the good
frame. It satisfies both the local and conditional trial estimates. -/
theorem spatial_trials (hv : Function.Injective v)
    (hp : ∀ i j, i ≠ j → Route (g {i,j}) (v i) (v j)) :
    ∃ J L, Drawing v g J ∧ (∃ F : Frame, F.Good (corners v g)) ∧
      (∀ F : Frame, F.Good (corners v g) →
        Realizes v g F (projectDrawing F J) ∧ Reciprocal (pathCross (projectDrawing F J)) ∧
          exchange (pathCross (projectDrawing F J)) = L) ∧
      (∀ e : Fin 8 ↪ Fin n, 6400 ≤ Finset.card
        {σ : Equiv.Perm (Fin 8) | L (σ.toEmbedding.trans e) ≠ 0}) ∧
      FiniteAtoms.Trials (count (fun e => decide (L e ≠ 0))) (n/8) FiniteAtoms.rate := by
  have hs := finite_corners v g
  obtain ⟨F,hF⟩ := Frame.exists_good _ hs
  obtain ⟨J,hJ⟩ := drawing_exists hp
  let A := projectDrawing F J
  refine ⟨J,exchange (pathCross A),hJ,⟨F,hF⟩,?_,?_⟩
  · intro G hG
    have h := hJ.realizes hG (on_corners v g) hd
    exact ⟨h,network_reciprocal h.oriented (projected_regular h),funext (hJ.exchange_independent
      (on_corners v g) hd hs hG hF)⟩
  have h := hJ.realizes hF (on_corners v g) hd
  have hx : Function.Injective (fun i => F.X (v i)) := fun i j hi =>
    hv (hF.1 (.inl (Set.mem_range_self _)) (.inl (Set.mem_range_self _)) hi)
  have d := projected_diagram (fun i => vertex (F.apply (v i))) (fun T => (g T).map F.render)
    hx (fun i j hij => (hp i j hij).project hF (on_corners _ _ _)) (projected_regular h)
  exact ⟨facebound d (network_signed h.oriented),signed_trials d (network_signed h.oriented)⟩

end
end LinkOriented
