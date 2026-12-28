module

public import FccCharts
import FccOverlap
import FccWord

/-!
P18. A change of at most two consecutive labels preserves the framed
endpoint when it preserves the sum. We expand labels into signed basis
steps, move matching or opposite letters to the front and induct on the
combined length of both words.
-/

public section

namespace Fcc

/-- A unit label tests the operator norm of the change of frame. -/
theorem frameGap_unit (R S : OrthogonalMap) {v : Point} (hv : ‖v‖ ≤ 1) :
    dist (R v) (S v) ≤ frameGap R S := by
  have h := (R.toContinuousLinearEquiv.toContinuousLinearMap -
    S.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm v
  rw [dist_eq_norm]
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) hv)

/-- Two descriptions in the same cubic orbit are equal if their gap is below one. -/
theorem orbit_eq_of_gap_lt_one {A R S : OrthogonalMap}
    (hr : R ∈ orbit A) (hs : S ∈ orbit A) (h : frameGap R S < 1) : R = S := by
  obtain ⟨f, -, hf, rfl⟩ := hr
  obtain ⟨g, -, hg, rfl⟩ := hs
  have he : f.toLinearEquiv.toLinearMap = g.toLinearEquiv.toLinearMap := by
    apply overlapBasis.ext
    intro i
    obtain ⟨hi, hn⟩ := overlapBasis_unit i
    have hlt := (frameGap_unit _ _ hn.le).trans_lt h
    change dist (A (f _)) (A (g _)) < 1 at hlt
    rw [A.isometry.dist_eq] at hlt
    change f (overlapBasis i) = g (overlapBasis i)
    by_contra hne
    have h₁ := hf.subset (Set.mem_image_of_mem f hi)
    have h₂ := hg.subset (Set.mem_image_of_mem g hi)
    rw [dist_eq_norm] at hlt
    exact hlt.not_ge (norm_vec_ge_one ⟨_, sub_mem_lattice h₁ h₂, sub_ne_zero.mpr hne⟩)
  have hfg : f = g := LinearIsometryEquiv.ext fun x => LinearMap.congr_fun he x
  rw [hfg]

private theorem gap_triangle (R S T : OrthogonalMap) :
    frameGap R T ≤ frameGap R S + frameGap S T := by
  unfold frameGap
  simp only [← dist_eq_norm]
  exact dist_triangle _ _ _

private theorem gap_symm (R S : OrthogonalMap) : frameGap R S = frameGap S R :=
  norm_sub_rev _ _

/-- From this frame another n successive labels stay outside the forbidden set B. -/
@[expose] def ready (X B : Finset Point) (A : Point → OrthogonalMap)
    (n : ℕ) (s : FramedSite) : Prop :=
  s.1 ∈ X ∧ s.2 ∈ orbit (A s.1) ∧ ∀ y ∈ B, 11 / 10 * n < dist s.1 y

/-- A contact step consumes one unit of the distance allowance and controls both errors. -/
theorem ready_step {X B : Finset Point} {A : Point → OrthogonalMap}
    {α C : ℝ} {step : FramedSite → Point → FramedSite}
    (hf : frameSystem α C X (X \ B) A step) (ha : α ≤ 1 / 10)
    {s : FramedSite} {n : ℕ} (hs : ready X B A (n + 1) s)
    {v : Point} (hv : v ∈ star lattice 0) :
    ready X B A n (step s v) ∧ dist (step s v).1 (s.1 + s.2 v) ≤ C * α ∧
      frameGap s.2 (step s v).2 ≤ C * α := by
  have hx : s.1 ∈ X \ B := by
    refine Finset.mem_sdiff.mpr ⟨hs.1, fun h => ?_⟩
    have he := hs.2.2 s.1 h
    rw [dist_self] at he
    exact (by positivity : (0 : ℝ) ≤ 11 / 10 * ↑(n + 1 : ℕ)).not_gt he
  obtain ⟨hb, he⟩ := (hf _ hx).2 _ hs.2.1
  have ht := Finset.mem_filter.mp (hb.mapsTo hv)
  have hm (y) (hy : y ∈ B) : 11 / 10 * n < dist (step s v).1 y := by
    have h := hs.2.2 y hy
    rw [Nat.cast_add, Nat.cast_one] at h
    linarith [dist_triangle s.1 (step s v).1 y, ht.2.2]
  have hy : (step s v).1 ∈ X \ B := by
    refine Finset.mem_sdiff.mpr ⟨ht.1, fun h => ?_⟩
    have he' := hm _ h
    rw [dist_self] at he'
    exact (by positivity : (0 : ℝ) ≤ 11 / 10 * n).not_gt he'
  have h := (he v hv).2 hy
  exact ⟨⟨ht.1, h.1, hm⟩, (he v hv).1, h.2.1⟩

private theorem ready_mono {X B : Finset Point} {A : Point → OrthogonalMap}
    {s : FramedSite} {m n : ℕ} (hs : ready X B A n s) (hm : m ≤ n) :
    ready X B A m s := by
  refine ⟨hs.1, hs.2.1, fun y hy => lt_of_le_of_lt ?_ (hs.2.2 y hy)⟩
  gcongr

private theorem two_labels {X B : Finset Point} {A : Point → OrthogonalMap}
    {α C : ℝ} {step : FramedSite → Point → FramedSite}
    (hf : frameSystem α C X (X \ B) A step) (ha : α ≤ 1 / 10)
    {s : FramedSite} (hs : ready X B A 2 s)
    (p : List Point) (hp : ∀ v ∈ p, v ∈ star lattice 0) (hl : p.length ≤ 2) :
    let t := p.foldl step s
    t.1 ∈ X ∧ t.2 ∈ orbit (A t.1) ∧ frameGap s.2 t.2 ≤ 2 * (C * α) ∧
      dist t.1 (s.1 + s.2 p.sum) ≤ 3 * (C * α) := by
  have hv := unit_step 0 (d := 1) (Or.inl rfl)
  have hd := dist_nonneg.trans (ready_step hf ha hs hv).2.1
  cases p with
  | nil =>
    refine ⟨hs.1, hs.2.1, ?_, ?_⟩
    · simp [frameGap, hd]
    · simp [hd]
  | cons v p =>
    obtain ⟨h₁, he₁, hg₁⟩ := ready_step hf ha hs (hp v (by simp))
    cases p with
    | nil =>
      refine ⟨h₁.1, h₁.2.1, hg₁.trans (by linarith), ?_⟩
      simpa using he₁.trans (by linarith : C * α ≤ 3 * (C * α))
    | cons w p =>
      have ht : p = [] := by simpa using hl
      subst p
      have hw := hp w (by simp)
      obtain ⟨h₂, he₂, hg₂⟩ := ready_step hf ha h₁ hw
      refine ⟨h₂.1, h₂.2.1, (gap_triangle _ (step s v).2 _).trans ?_, ?_⟩
      · simp only [List.foldl_cons, List.foldl_nil]
        linarith
      simp only [List.foldl_cons, List.foldl_nil, List.sum_cons, List.sum_nil, add_zero,
        map_add, ← add_assoc]
      apply (dist_triangle _ ((step s v).1 + (step s v).2 w) _).trans
      have hg := frameGap_unit (step s v).2 s.2 (v := w) (by simpa using hw.2.le)
      rw [gap_symm] at hg
      have he := (dist_add_add_le _ _ _ _).trans (add_le_add he₁ (hg.trans hg₁))
      linarith

/-- Each step spends one unit of the budget. Two units suffice for a local replacement. -/
private def relations (P : ℕ → FramedSite → Prop) (step : FramedSite → Point → FramedSite) :=
  ∀ n s, P (n + 1) s →
    P n s ∧ (∀ v ∈ star lattice 0, P n (step s v)) ∧
    (0 < n → ∀ p q : List Point, (∀ v ∈ p, v ∈ star lattice 0) →
      (∀ v ∈ q, v ∈ star lattice 0) → p.length ≤ 2 → q.length ≤ 2 → p.sum = q.sum →
      p.foldl step s = q.foldl step s)

private theorem frame_relations {X B : Finset Point} {A : Point → OrthogonalMap}
    {α C : ℝ} {step : FramedSite → Point → FramedSite}
    (hf : frameSystem α C X (X \ B) A step) (hsep : separated α X) (ha : α ≤ 1 / 10)
    (hd : C * α ≤ 1 / 10) :
    relations (ready X B A) step := by
  intro n s hs
  refine ⟨ready_mono hs (by omega), fun _ hv => (ready_step hf ha hs hv).1, ?_⟩
  intro hn p q hp hq hl hk he
  have h := two_labels hf ha (ready_mono hs (by omega))
  obtain ⟨hx, hr, hu, hi⟩ := h p hp hl
  obtain ⟨hy, ht, hv, hj⟩ := h q hq hk
  rw [he] at hi
  have hxy : (p.foldl step s).1 = (q.foldl step s).1 := by
    by_contra hne
    have hdxy := dist_triangle_right (p.foldl step s).1 (q.foldl step s).1 (s.1 + s.2 q.sum)
    linarith [hsep _ hx _ hy hne]
  rw [← hxy] at ht
  refine Prod.ext hxy (orbit_eq_of_gap_lt_one hr ht ?_)
  apply (gap_triangle _ s.2 _).trans_lt
  rw [gap_symm _ s.2]
  linarith

private abbrev Coord := Fin 3 → ℤ

private def signed (u : Coord) : Prop :=
  ∃ (i : Fin 3) (d : ℤ), (d = 1 ∨ d = -1) ∧ u = Pi.single i d

private theorem signed_label {a : Coord} (ha : signed a) :
    boxPoint a ∈ star lattice 0 := by
  obtain ⟨i, d, hd, rfl⟩ := ha
  exact unit_step i hd

private theorem signed_map {p : List Coord} (hp : ∀ a ∈ p, signed a) :
    ∀ v ∈ p.map boxPoint, v ∈ star lattice 0 := by
  intro v hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
  exact signed_label (hp _ ha)

private theorem map_box_sum (p : List Coord) : (p.map boxPoint).sum = boxPoint p.sum := by
  induction p with
  | nil =>
    have he := boxPoint_add 0 0
    simpa [eq_comm] using he
  | cons a p ih => rw [List.map_cons, List.sum_cons, ih, List.sum_cons, boxPoint_add]

private theorem basis_word {v : Point} (hv : v ∈ star lattice 0) :
    ∃ p : List Coord, (∀ a ∈ p, signed a) ∧ (p.map boxPoint).sum = v ∧ p.length ≤ 2 := by
  obtain ⟨a, ha⟩ := exists_boxPoint hv.1
  let w (i : Fin 3) : List Coord := List.replicate (a i).natAbs (Pi.single i (a i).sign)
  have hs (i : Fin 3) : ∀ b ∈ w i, signed b := by
    intro b hb
    obtain ⟨hn, rfl⟩ := List.mem_replicate.mp hb
    refine ⟨i, (a i).sign, ?_, rfl⟩
    have h : a i ≠ 0 := Int.natAbs_pos.mp (Nat.pos_of_ne_zero hn)
    rcases h.lt_or_gt with ht | ht
    · exact Or.inr (Int.sign_eq_neg_one_of_neg ht)
    · exact Or.inl (Int.sign_eq_one_of_pos ht)
  have he (i : Fin 3) : (w i).sum = Pi.single i (a i) := by
    unfold w
    rw [List.sum_replicate]
    funext j
    rw [Pi.smul_apply, nsmul_eq_mul, Pi.single_apply, Pi.single_apply]
    split
    · rw [mul_comm, Int.sign_mul_natAbs]
    · rw [mul_zero]
  refine ⟨w 0 ++ w 1 ++ w 2, ?_, ?_, ?_⟩
  · simp only [List.forall_mem_append]
    exact ⟨⟨hs 0, hs 1⟩, hs 2⟩
  · rw [map_box_sum, List.sum_append, List.sum_append, he, he, he, ← ha]
    apply congrArg boxPoint
    funext i
    fin_cases i <;> simp
  · simp only [List.length_append, w, List.length_replicate]
    have h := boxPoint_length a
    have hv' : ‖v‖ = 1 := by simpa using hv.2
    rw [ha, hv', mul_one, Fin.sum_univ_three] at h
    have ht := h.trans_lt (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3) |>.mpr (by norm_num))
    have h' : (a 0).natAbs + (a 1).natAbs + (a 2).natAbs < 3 := by exact_mod_cast ht
    omega

private theorem sum_without_opposite {p : List Coord} (hp : ∀ a ∈ p, signed a)
    {i : Fin 3} {d : ℤ} (hd : d = 1 ∨ d = -1) (hn : Pi.single i (-d) ∉ p) :
    0 ≤ d * p.sum i := by
  induction p with
  | nil => simp
  | cons a p ih =>
    obtain ⟨ha, hp⟩ := List.forall_mem_cons.mp hp
    rw [List.mem_cons, not_or] at hn
    obtain ⟨ha', hn⟩ := hn
    have h : 0 ≤ d * a i := by
      obtain ⟨j, e, he, rfl⟩ := ha
      by_cases hij : i = j
      · subst j
        rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> simp_all
      · simp [hij]
    rw [List.sum_cons, Pi.add_apply, mul_add]
    exact add_nonneg h (ih hp hn)

private theorem cancelling_letter {p q : List Coord} {a : Coord} (ha : signed a)
    (hp : ∀ b ∈ p, signed b) (hq : ∀ b ∈ q, signed b) (he : a + p.sum = q.sum) :
    -a ∈ p ∨ a ∈ q := by
  obtain ⟨i, d, hd, rfl⟩ := ha
  by_contra! hn
  have hs := sum_without_opposite (i := i) hp hd (by rw [Pi.single_neg]; exact hn.1)
  have ht := sum_without_opposite (i := i) (d := -d) hq
    (by rcases hd with rfl | rfl <;> simp) (by rw [neg_neg]; exact hn.2)
  have hh := congrFun he i
  rw [Pi.add_apply, Pi.single_eq_same] at hh
  rcases hd with rfl | rfl <;> simp at hs ht hh <;> omega

private theorem perm_labels {P : ℕ → FramedSite → Prop} {step : FramedSite → Point → FramedSite}
    (hr : relations P step) {n : ℕ} {s : FramedSite} (hs : P n s)
    {p q : List Coord} (h : p.Perm q) (hp : ∀ a ∈ p, signed a) (hl : p.length ≤ n) :
    (p.map boxPoint).foldl step s = (q.map boxPoint).foldl step s := by
  induction h generalizing n s with
  | nil => rfl
  | cons a h ih =>
    obtain ⟨ha, hp⟩ := List.forall_mem_cons.mp hp
    cases n with
    | zero => simp at hl
    | succ n =>
      have hs' := (hr n s hs).2.1 _ (signed_label ha)
      exact ih hs' hp (Nat.le_of_succ_le_succ hl)
  | swap a b p =>
    obtain ⟨hb, ha, -⟩ := List.forall_mem_cons.mp hp |>.imp_right List.forall_mem_cons.mp
    cases n with
    | zero => simp at hl
    | succ n =>
      have hpos : 0 < n := by simp only [List.length_cons] at hl; omega
      have ht := (hr n s hs).2.2 hpos [boxPoint b, boxPoint a] [boxPoint a, boxPoint b]
        (by simp [signed_label ha, signed_label hb]) (by simp [signed_label ha, signed_label hb])
        (by simp) (by simp) (by simp [add_comm])
      exact congrArg (fun t => (p.map boxPoint).foldl step t) ht
  | trans h₁ _ ih₁ ih₂ =>
    exact (ih₁ hs hp hl).trans (ih₂ hs (fun a ha => hp a (h₁.mem_iff.mpr ha))
      (h₁.length_eq ▸ hl))

/-- Compare two signed basis words within a shared length budget. -/
private def coherent (P : ℕ → FramedSite → Prop) (step : FramedSite → Point → FramedSite)
    (n : ℕ) : Prop :=
  ∀ s, P n s → ∀ p q : List Coord, (∀ a ∈ p, signed a) → (∀ a ∈ q, signed a) →
    p.length + q.length ≤ n → p.sum = q.sum →
      (p.map boxPoint).foldl step s = (q.map boxPoint).foldl step s

private theorem reduce_cons {P : ℕ → FramedSite → Prop} {step : FramedSite → Point → FramedSite}
    (hr : relations P step) {n : ℕ} (ih : coherent P step n) {s : FramedSite} (hs : P (n + 1) s)
    {p q : List Coord} {a : Coord} (hp : ∀ b ∈ a :: p, signed b) (hq : ∀ b ∈ q, signed b)
    (hl : (a :: p).length + q.length ≤ n + 1) (he : (a :: p).sum = q.sum) :
    ((a :: p).map boxPoint).foldl step s = (q.map boxPoint).foldl step s := by
  obtain ⟨ha, hp'⟩ := List.forall_mem_cons.mp hp
  rw [List.sum_cons] at he
  rw [List.length_cons] at hl
  obtain ⟨hs', hnext, hshort⟩ := hr n s hs
  rcases cancelling_letter ha hp' hq he with h | h
  · have hm := List.perm_cons_erase h
    have hm' := hm.cons a
    rw [perm_labels hr hs hm' hp (by rw [List.length_cons]; omega)]
    have hn : 0 < n := by have := List.length_pos_of_mem h; omega
    have hneg := hp' _ h
    have hh := hshort hn ([a, -a].map boxPoint) (([] : List Coord).map boxPoint)
      (signed_map (by simp [ha, hneg])) (by simp) (by simp) (by simp)
      (by rw [map_box_sum, map_box_sum]; simp)
    rw [hm.sum_eq, List.sum_cons, add_neg_cancel_left] at he
    change ((p.erase (-a)).map boxPoint).foldl step (([a, -a].map boxPoint).foldl step s) = _
    rw [hh, List.map_nil, List.foldl_nil]
    exact ih _ hs' _ _ (fun b hb => hp' b (List.mem_of_mem_erase hb)) hq
      (by rw [List.length_erase_of_mem h]; omega) he
  · have hm := List.perm_cons_erase h
    rw [perm_labels hr hs hm hq (by omega)]
    rw [hm.sum_eq, List.sum_cons, add_right_inj] at he
    exact ih _ (hnext _ (signed_label ha)) _ _ hp'
      (fun b hb => hq b (List.mem_of_mem_erase hb)) (by rw [List.length_erase_of_mem h]; omega) he

private theorem basis_coherent {P : ℕ → FramedSite → Prop} {step : FramedSite → Point → FramedSite}
    (hr : relations P step) (n : ℕ) : coherent P step n := by
  induction n with
  | zero =>
    intro s _ p q _ _ hl _
    obtain ⟨rfl, rfl⟩ : p = [] ∧ q = [] := by simpa using hl
    rfl
  | succ n ih =>
    intro s hs p q hp hq hl he
    cases p with
    | cons a p => exact reduce_cons hr ih hs hp hq hl he
    | nil =>
      cases q with
      | nil => rfl
      | cons b q =>
        exact (reduce_cons hr ih hs hq hp (by rw [add_comm]; exact hl) he.symm).symm

private theorem expand_labels {P : ℕ → FramedSite → Prop} {step : FramedSite → Point → FramedSite}
    (hr : relations P step) {n : ℕ} {s : FramedSite} (hs : P n s)
    (p : List Point) (hp : ∀ v ∈ p, v ∈ star lattice 0) (hl : 2 * p.length ≤ n) :
    ∃ q : List Coord, (∀ a ∈ q, signed a) ∧ (q.map boxPoint).sum = p.sum ∧
      q.length ≤ 2 * p.length ∧ (q.map boxPoint).foldl step s = p.foldl step s := by
  induction p generalizing n s with
  | nil => exact ⟨[], by simp⟩
  | cons v p ih =>
    rw [List.length_cons] at hl
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨hv, hp⟩ := List.forall_mem_cons.mp hp
      obtain ⟨r, hsign, he, hk⟩ := basis_word hv
      obtain ⟨-, hnext, hshort⟩ := hr n s hs
      obtain ⟨q, hq, hsum, hlen, hwalk⟩ := ih (hnext _ hv) hp (by omega)
      have h := hshort (by omega) (r.map boxPoint) [v] (signed_map hsign)
        (by simpa) (by simpa) (by simp) (by simpa)
      refine ⟨r ++ q, List.forall_mem_append.mpr ⟨hsign, hq⟩, ?_, ?_, ?_⟩
      · rw [List.map_append, List.sum_append, he, hsum, List.sum_cons]
      · rw [List.length_append, List.length_cons]
        omega
      · rw [List.map_append, List.foldl_append, h]
        exact hwalk

private theorem equal_labels {P : ℕ → FramedSite → Prop} {step : FramedSite → Point → FramedSite}
    (hr : relations P step) {k : ℕ} {s : FramedSite} (hs : P (4 * k) s)
    (p q : List Point) (hp : ∀ v ∈ p, v ∈ star lattice 0) (hq : ∀ v ∈ q, v ∈ star lattice 0)
    (hl : p.length ≤ k) (hk : q.length ≤ k) (he : p.sum = q.sum) :
    p.foldl step s = q.foldl step s := by
  obtain ⟨p', hp', he₁, hl₁, h₁⟩ := expand_labels hr hs p hp (by omega)
  obtain ⟨q', hq', he₂, hl₂, h₂⟩ := expand_labels hr hs q hq (by omega)
  rw [← h₁, ← h₂]
  apply basis_coherent hr _ s hs p' q' hp' hq' (by omega)
  apply boxPoint_injective
  rw [← map_box_sum, ← map_box_sum, he₁, he₂, he]

/-- P18. Local transport across one bond suffices for path independence. -/
theorem transportOfFrames (h : ∃ L a C : ℝ, 16 < L ∧ 0 < a ∧ 0 < C ∧
    ∀ α : ℝ, 0 < α → α < a → ∀ X : Finset Point, separated α X →
      ∃ A step, frameSystem α C X (X \ bad α L X) A step) : transportClaim := by
  obtain ⟨L, a, C, hL, ha, hC, hf⟩ := h
  let b := min a (min (1 / 10) (1 / (20 * C)))
  have hb : C * b < 1 / 10 := by
    have hbd : b ≤ 1 / (20 * C) := (min_le_right _ _).trans (min_le_right _ _)
    have he := (le_div_iff₀ (by positivity : 0 < 20 * C)).mp hbd
    linarith
  refine ⟨L, b, C, hL, by unfold b; positivity, hC, hb, ?_⟩
  intro α hα hsmall X hsep
  obtain ⟨A, step, hs⟩ := hf α hα (hsmall.trans_le (min_le_left _ _)) X hsep
  refine ⟨A, step, hs, ?_⟩
  intro x hx R hR T ht hfar
  have h₁ : α ≤ 1 / 10 := hsmall.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₂ : C * α ≤ 1 / 10 := (mul_le_mul_of_nonneg_left hsmall.le hC.le).trans hb.le
  apply equal_labels (frame_relations hs hsep h₁ h₂)
  refine ⟨(Finset.mem_sdiff.mp hx).1, hR, fun y hy => ?_⟩
  change 11 / 10 * ↑(4 * ⌈20 * T⌉₊) < dist x y
  push_cast
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 20 * T), hfar y hy]

end Fcc

