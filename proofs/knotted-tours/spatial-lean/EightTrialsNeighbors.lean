/-
Authors: Mohan Kolli (https://orcid.org/0009-0008-0270-2045)
OpenAI Codex developed this Lean proof for the Hamiltonian knots manuscript.
-/
import EightTrialsGraph

/-! # Closed neighborhoods on the 35 unordered splits

The split ordering is lexicographic in the three other labels on the side
containing zero. A bit of the corresponding natural number records whether
the two splits agree or differ by exchanging one pair.
-/

open Finset

namespace EightTrials

private def mask : Split → ℕ :=
  ![32212746751,19062623807,9878188639,5021783199,2544134431,
    17444147171,9448797157,5715416553,3898370545,7567457894,
    11351187114,13294071602,19736622796,22088448852,26894531992,
    17418940451,9442413637,5726775945,3920074513,7566115718,
    11366212938,13316692178,19761142060,22111134900,26910016120,
    7500055160,12324086964,14736988460,21313558738,23531431242,
    27867890566,32587388689,32928049801,33507331141,34120724515]

private def pop (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pop x n + (x.testBit n).toNat

private theorem pop_correct :
    ∀ i j : Split, pop (mask i &&& mask j) 35 = if i = j then 17 else 8 := by
  decide +kernel

private theorem pop_sum (x : ℕ) (n : ℕ) :
    pop x n = ∑ i : Fin n, (x.testBit i.val).toNat := by
  induction n with
  | zero => simp [pop]
  | succ n ih =>
    rw [pop,ih,Fin.sum_univ_castSucc]
    rfl

/-- The closed neighborhood used for the degree bound. -/
def neighbors (i : Split) : Finset Split := {j | (mask i).testBit j.val}

/-- All pairwise intersections are computed in the kernel. -/
theorem common_neighbors : Common neighbors := by
  intro i j
  have e : #(neighbors i ∩ neighbors j) = pop (mask i &&& mask j) 35 := by
    rw [neighbors,neighbors,← filter_and,card_filter,pop_sum]
    apply sum_congr rfl
    intro k _
    rw [Nat.testBit_and]
    cases (mask i).testBit k.val <;> cases (mask j).testBit k.val <;> simp
  rw [e,pop_correct]
  split <;> norm_num

/-- A table position specifies a split and two omitted face indices. -/
abbrev Cell := Split × Fin 4 × Fin 4

private def arrangement : Split → ℕ :=
  ![16434824,16431240,16398984,16137352,14040712,16427208,
    16394952,16133320,14036680,16362248,16100616,14003976,
    15838536,13741896,11644808,16423120,16390864,16129232,
    14032592,16358160,16096528,13999888,15834448,13737808,
    11640720,16325400,16063768,13967128,15801688,13705048,
    11607960,15539552,13442912,11345824,9248680]

/-- Given a split, read its eight labels, four on each side.
The first four contain zero and both groups are sorted. -/
def arrangementLabel (s : Split) (k : Fin 8) : Fin 8 :=
  ⟨(arrangement s >>> (3*k.val)) % 8, by omega⟩

theorem arrangement_injective (s : Split) : Function.Injective (arrangementLabel s) := by
  have h : ∀ t : Split, ∀ i j, arrangementLabel t i = arrangementLabel t j → i = j := by
    decide +kernel
  exact fun _ _ e => h s _ _ e

private def otherTable : Split → ℕ :=
  ![108554512367244290476889953807809477255726911011,
    109983155196449346742037357439454027556217916962,
    111411774909029538777520350004386764537390926354,
    112816723219016427851634010706114559996974287362,
    89982155294749501603563998465537020234570336754,
    201416297617395220742466701659147297354354658849,
    202844917329975412777949694224080034335527668241,
    204249865639962301852063354925807829795111029249,
    181415297715695375603993342685230290032707078641,
    271419703392208155418160644163932411359625872865,
    272824651702195044492274304865660206819209233873,
    249990083777928118244204292625082667056805283265,
    318491024481826516413608981834473266748748809649,
    295656456557559590165538969593895726986344859041,
    289969788331252644218523282235724751009100383633,
    429999153677939920257187768407899867702128512544,
    431427773390520112292670760972832604683301521936,
    432832721700507001366784421674560400142884882944,
    409998153776240075118714409433982860380480932336,
    500002559452752854932881710912684981707399726560,
    501407507762739744006995371614412777166983087568,
    478572939838472817758925359373835237404579136960,
    547073880542371215928330048583225837096522663344,
    524239312618104289680260036342648297334118712736,
    518552644391797343733244348984477321356874237328,
    637152137064393645062733648791379885543509950848,
    638557085374380534136847309493107681003093311856,
    615722517450113607888777297252530141240689361248,
    684223458154012006058181986461920740932632887632,
    661388890229745079810111974221343201170228937024,
    655702222003438133863096286863172225192984461616,
    752725837615678142862234444402152742024783200544,
    729891269691411216614164432161575202262379249936,
    724204601465104270667148744803404226285134774528,
    718540255783350602442052724077783391010807693552]

private def unpackCell (v : ℕ) : Cell :=
  (⟨(v/16)%35, by omega⟩,⟨(v/4)%4,by omega⟩,⟨v%4,by omega⟩)

/-- Reassign the two vertices outside a given pair of triangles to opposite sides.
Each row packs the sixteen cell indices in base 1024, low digit first. -/
def other (c : Cell) : Cell :=
  unpackCell ((otherTable c.1 >>> (10*(4*c.2.1.val + c.2.2.val))) % 1024)

theorem other_ne : ∀ c : Cell, (other c).1 ≠ c.1 := by decide +kernel

theorem other_mem (c : Cell) : (other c).1 ∈ neighbors c.1 := by
  have h : ∀ u : Cell, (mask u.1).testBit (other u).1.val := by decide +kernel
  exact mem_filter.mpr ⟨mem_univ _,h c⟩

theorem self_mem (s : Split) : s ∈ neighbors s := by
  have h : ∀ u : Split, (mask u).testBit u.val := by decide +kernel
  exact mem_filter.mpr ⟨mem_univ _,h s⟩

theorem other_distinct (s : Split) : Function.Injective (fun p => (other (s,p)).1) := by
  have h : ∀ t : Split, ∀ p q, (other (t,p)).1 = (other (t,q)).1 → p = q := by decide +kernel
  exact fun _ _ e => h s _ _ e

/-- Three labels in increasing order. -/
abbrev Triple := Fin 8 × Fin 8 × Fin 8

private def omitIndex : Fin 4 → Fin 3 → Fin 4 :=
  ![![1,2,3], ![0,2,3], ![0,1,3], ![0,1,2]]

/-- A slot on the first or second side of an ordered split. -/
def side (s : Split) (b : Bool) (i : Fin 4) : Fin 8 :=
  arrangementLabel s ⟨i.val + if b then 4 else 0, by split <;> omega⟩

/-- The two labels omitted by a pair of faces in their original side order. -/
def spare (c : Cell) : Fin 8 × Fin 8 :=
  (side c.1 false c.2.1, side c.1 true c.2.2)

/-- The three labels present on a given face. -/
def face (s : Split) (b : Bool) (i : Fin 4) : Triple :=
  (side s b (omitIndex i 0), side s b (omitIndex i 1), side s b (omitIndex i 2))

/-- Pair of opposite faces at an entry. -/
def triangles (c : Cell) : Triple × Triple :=
  (face c.1 false c.2.1,face c.1 true c.2.2)

/-- Two entries name the same unordered pair of triangles. -/
def samePair (p q : Triple × Triple) : Prop := p = q ∨ p = q.swap

private instance samePairDec (p q : Triple × Triple) : Decidable (samePair p q) := by
  unfold samePair
  infer_instance

theorem other_faces : ∀ c : Cell, samePair (triangles c) (triangles (other c)) := by
  decide +kernel

theorem other_spare : ∀ c : Cell, spare (other c) = spare c ∨ spare (other c) = (spare c).swap := by
  decide +kernel

private def orderedLabels : Fin 28 → ℕ :=
  ![16434824,16434768,16434264,16430176,16397416,16135280,
    14038136,16434705,16434201,16430113,16397353,16135217,
    14038073,16433690,16429602,16396842,16134706,14037562,
    16425507,16392747,16130611,14033467,16359980,16097844,
    14000700,15835701,13738557,11641406]

/-- The two missing labels, followed by the six labels of the parity test. -/
def sixOrder (t : Fin 28) (i : Fin 8) : Fin 8 :=
  ⟨(orderedLabels t >>> (3*i.val)) % 8, by omega⟩

theorem six_distinct : ∀ t, [sixOrder t 2,sixOrder t 3,sixOrder t 4,
    sixOrder t 5,sixOrder t 6,sixOrder t 7].Nodup := by decide +kernel

/-- The ten partitions indexed in the order of the Conway–Gordon identity. -/
def partitions (t : Fin 28) : Fin 10 → Triple × Triple :=
  let a := sixOrder t 2
  let b := sixOrder t 3
  let c := sixOrder t 4
  let d := sixOrder t 5
  let x := sixOrder t 6
  let y := sixOrder t 7
  ![((a,b,x),(c,d,y)), ((a,b,y),(c,d,x)), ((a,c,x),(b,d,y)), ((a,c,y),(b,d,x)),
    ((a,d,x),(b,c,y)), ((a,d,y),(b,c,x)), ((a,x,y),(b,c,d)), ((b,x,y),(a,c,d)),
    ((c,x,y),(a,b,d)), ((d,x,y),(a,b,c))]

private def assignment : Fin 28 → ℕ :=
  ![674078261331117914430747476240,675317411292166769236215201904,
    676556446921630223773903945776,677736359703319771018263856177,
    657930529182281779490754463794,638104126832690293782060534818,
    618277724483079686448412150819,302372054184056781151827791988,
    307328763382426398144708284468,312338556702429952766771270709,
    332150437757757836075791882294,351976840070458050254622235686,
    371803242383139142808498134055,109064930330866595026323972152,
    114074723650870149648386958393,133886604706198032957407569978,
    153713007018898247136237923370,173539409331579339690113821739,
    34847656836418494203262280825,54659537891746377512282892410,
    74485940204446591691113245802,94312342517127684244989144171,
    55839392878637201421446080682,75665795191337415600276434074,
    95492197504018508154152332443,76904945341681750469618396318,
    96731347654362843023494294687,97970497804675665859531979951]

/-- One assignment of the two spare vertices to the two faces. -/
def locate (t : Fin 28) (i : Fin 10) : Cell :=
  unpackCell ((assignment t >>> (10*i.val)) % 1024)

theorem locate_faces : ∀ t i, samePair (triangles (locate t i)) (partitions t i) := by
  decide +kernel

private def missing (t : Fin 28) := (sixOrder t 0,sixOrder t 1)

private theorem spare_locate : ∀ t i, spare (locate t i) = missing t ∨
    spare (locate t i) = (missing t).swap := by decide +kernel

private theorem spare_distinct : ∀ t u, missing t = missing u ∨
    missing t = (missing u).swap → t = u := by decide +kernel

/-- One witness for each six-set gives two distinct entries per witness. -/
def witness (f : Fin 28 → Fin 10) (z : Fin 28 × Bool) : Cell :=
  let c := locate z.1 (f z.1)
  if z.2 then other c else c

private theorem spare_witness (f : Fin 28 → Fin 10) (z : Fin 28 × Bool) :
    spare (witness f z) = missing z.1 ∨ spare (witness f z) = (missing z.1).swap := by
  have e := spare_locate z.1 (f z.1)
  simp only [witness]
  split
  · rcases other_spare (locate z.1 (f z.1)) with h|h
    · rw [h]
      exact e
    rw [h]
    rcases e with a|a <;> simp [a]
  exact e

theorem witness_injective (f : Fin 28 → Fin 10) : Function.Injective (witness f) := by
  rintro ⟨t,b⟩ ⟨u,c⟩ h
  have left := spare_witness f (t,b)
  have right := spare_witness f (u,c)
  rw [h] at left
  have eq : t = u := by
    apply spare_distinct
    rcases right with h|h <;> rcases left with k|k <;>
      have g := k.symm.trans h
    · exact Or.inl g
    · exact Or.inr (by simpa using congrArg Prod.swap g)
    · exact Or.inr g
    · exact Or.inl (by simpa using congrArg Prod.swap g)
  subst u
  cases b <;> cases c <;> simp only [witness,Bool.false_eq_true,ite_false,ite_true] at *
  · exact (other_ne _ (congrArg Prod.fst h.symm)).elim
  · exact (other_ne _ (congrArg Prod.fst h)).elim

end EightTrials
