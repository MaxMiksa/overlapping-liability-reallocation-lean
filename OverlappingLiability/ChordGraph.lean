import OverlappingLiability.ChordDisclosure
import OverlappingLiability.MinimalDisclosureAndAppsBridge

open PullbackAndConfluence Finset
open scoped Classical
noncomputable section
namespace MinimalDisclosureAndApps
variable {I J : Type} [Fintype I] [Fintype J] {O : Type*}
    {o l u : I × J → ℝ} {Y : (I × J → ℝ) → O}

theorem active_chord {F : Finset (I × J)}
    (he : chordEdge (transport o l u) (cycles I J) Y univ F) :
    circuit (activeSpace (moving (transport o l u))) F := by
  apply (activeCycleIff _ _).mpr
  constructor
  · obtain ⟨x,y,_,rfl⟩ := chord_realizes univ F he
    intro i h
    exact mem_filter.mpr ⟨mem_univ _,x.val,x.property,y.val,y.property,(mem_filter.mp h).2⟩
  · obtain ⟨v,hv,_,rfl⟩ := he
    exact ⟨v,hv,by simp⟩

theorem chordCatch (Q : Finset (I × J)) :
    Enough (fun x : transport o l u => x.val) (fun x => Y x.val) Q ↔
      catches (activeSpace (moving (transport o l u)))
        (chordEdge (transport o l u) (cycles I J) Y univ) Q := by
  rw [chordT5a cycleExtraction (subset_univ Q)]
  exact ⟨fun h C _ => h C,fun h C he => h C (active_chord he) he⟩

/-- A difference in the span of one cycle is one feasible segment, up to reversal. -/
theorem constant_on_cycle {v : I × J → ℝ} (hv : v ∈ cycles I J)
    (n : ¬ ChordVisible (transport o l u) {v} Y)
    (x y : transport o l u) (sub : supp (y.val-x.val) ⊆ supp v) : Y x.val = Y y.val := by
  have line (a b : transport o l u) (c : ℝ) (hc : 0 < c)
      (eq : b.val-a.val = c • v) : Y a.val = Y b.val := by
    have endpoint : ray a.val v c = b.val := by
      rw [ray,← eq,add_sub_cancel]
    have chord : Chord (transport o l u) a.val v c := by
      refine ⟨hc,?_⟩
      intro t ht
      have bounds (i : I × J) :
          l i ≤ ray a.val v t i ∧ ray a.val v t i ≤ u i := by
        have mid : min (a.val i) (b.val i) ≤ ray a.val v t i ∧
            ray a.val v t i ≤ max (a.val i) (b.val i) := by
          have e := congrFun endpoint i
          simp only [ray,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e ⊢
          rcases le_total 0 (v i) with p|p
          · exact ⟨(min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg ht.1 p)),
              le_trans (by linarith [mul_le_mul_of_nonneg_right ht.2 p]) (le_max_right _ _)⟩
          · exact ⟨le_trans (min_le_right _ _) (by linarith [mul_le_mul_of_nonpos_right ht.2 p]),
              (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.1 p)).trans
                (le_max_left _ _)⟩
        exact ⟨(le_min (a.property.2.1 i) (b.property.2.1 i)).trans mid.1,
          mid.2.trans (max_le (a.property.2.2 i) (b.property.2.2 i))⟩
      refine ⟨?_,fun i => (bounds i).1,fun i => (bounds i).2⟩
      rw [ray,add_sub_right_comm]
      exact (balanced I J).add_mem a.property.1 ((balanced I J).smul_mem _ (cycleCircuit hv).1)
    by_contra bad
    exact n ⟨a.val,v,c,rfl,chord,0,⟨le_rfl,hc.le⟩,c,⟨hc.le,le_rfl⟩,
      by rw [endpoint]; simpa [ray] using bad⟩
  have k : y.val-x.val ∈ balanced I J := by
    simpa using (balanced I J).sub_mem y.property.1 x.property.1
  obtain ⟨c,eq⟩ := circuitUnique (cycleCircuit hv) k sub
  rcases lt_trichotomy c 0 with neg|zero|pos
  · exact (line y x (-c) (neg_pos.mpr neg) (by rw [neg_smul,← eq,neg_sub])).symm
  · rw [zero,zero_smul] at eq
    rw [sub_eq_zero.mp eq]
  · exact line x y c pos eq

theorem chord_orientation {v : I × J → ℝ} (hv : v ∈ cycles I J) :
    chordEdge (transport o l u) (cycles I J) Y univ (supp v) ↔
      ChordVisible (transport o l u) {v} Y := by
  constructor
  · intro h
    obtain ⟨x,y,ne,eq⟩ := chord_realizes univ _ h
    by_contra n
    apply ne
    apply constant_on_cycle hv n
    rw [← eq]
    intro e m
    exact mem_filter.mpr ⟨mem_univ _,fun z => (mem_filter.mp m).2 (sub_eq_zero.mpr z.symm)⟩
  · exact fun h => ⟨v,hv,h,by simp⟩

theorem chordSaving :
    (∃ Q ⊆ moving (transport o l u),
      Enough (fun x : transport o l u => x.val) (fun x => Y x.val) Q ∧
        Q.card < graphNullity (moving (transport o l u))) ↔
    ∃ v ∈ cycles I J, supp v ⊆ moving (transport o l u) ∧
      ¬ ChordVisible (transport o l u) {v} Y := by
  rw [nullityEq]
  have k := t5b (activeSpace (moving (transport o l u)))
    (chordEdge (transport o l u) (cycles I J) Y univ)
  constructor
  · rintro ⟨Q,_,hq,lt⟩
    obtain ⟨C,hc,n⟩ := k.mp ⟨Q,(chordCatch Q).mp hq,lt⟩
    obtain ⟨sub,v,hv,rfl⟩ := (activeCycleIff _ _).mp hc
    exact ⟨v,hv,sub,mt (chord_orientation hv).mpr n⟩
  · rintro ⟨v,hv,s,n⟩
    obtain ⟨Q,hq,lt⟩ := k.mpr ⟨supp v,(activeCycleIff _ _).mpr ⟨s,v,hv,rfl⟩,
      mt (chord_orientation hv).mp n⟩
    refine ⟨Q ∩ moving (transport o l u),inter_subset_right,?_,
      lt_of_le_of_lt (card_le_card inter_subset_left) lt⟩
    intro x y h
    apply (chordCatch Q).mpr hq
    intro i hi
    by_cases m : i ∈ moving (transport o l u)
    · exact h i (mem_inter.mpr ⟨hi,m⟩)
    · exact outsideFixed m x y

theorem chordT5b (ne : (transport o l u).Nonempty) :
    let A := moving (transport o l u)
    let r := A.card + compCount A - (Fintype.card I + Fintype.card J)
    (∃ Q ⊆ A, Enough (fun x : transport o l u => x.val) id Q ∧ Q.card = r) ∧
    (∀ Q, Enough (fun x : transport o l u => x.val) id Q → r ≤ Q.card) ∧
    ((∃ Q ⊆ A, Enough (fun x : transport o l u => x.val) (fun x => Y x.val) Q ∧
      Q.card < r) ↔ ∃ v ∈ cycles I J, supp v ⊆ A ∧ ¬ ChordVisible (transport o l u) {v} Y) := by
  obtain ⟨a,b⟩ := transportTableRank ne
  exact ⟨a,b,chordSaving⟩

theorem chordQuietIff (Q : Finset (I × J)) :
    Enough (fun x : transport o l u => x.val) (fun x => Y x.val) Q ↔
      ∀ v ∈ cycles I J, supp v ⊆ moving (transport o l u) \ Q →
        ¬ ChordVisible (transport o l u) {v} Y := by
  rw [chordT5a cycleExtraction (subset_univ Q)]
  constructor
  · intro h v hv s vis
    obtain ⟨e,he,m⟩ := h _ ((chord_orientation hv).mpr vis)
    exact (mem_sdiff.mp (s m)).2 he
  · intro h C he
    have s := ((activeCycleIff _ _).mp (active_chord he)).1
    obtain ⟨v,hv,vis,rfl⟩ := he
    rw [inter_univ] at s ⊢
    by_contra n
    apply h v hv _ vis
    intro e m
    exact mem_sdiff.mpr ⟨s m,fun q => n ⟨e,q,m⟩⟩

section Restricted
variable {E : Type} {D : Set (E → ℝ)}

/-- An outcome need only exist on feasible records; outside the domain no
value of the outcome type is needed, even for an empty slice. -/
def onDomain (f : D → O) (x : E → ℝ) : Option O :=
  if h : x ∈ D then some (f ⟨x,h⟩) else none

theorem onDomain_val (f : D → O) (x : D) : onDomain f x.val = some (f x) := by
  simp [onDomain,x.property]

theorem onDomain_enough (f : D → O) (Q : Finset E) :
    Enough (fun x : D => x.val) f Q ↔
      Enough (fun x : D => x.val) (fun x => onDomain f x.val) Q := by
  simp only [Enough,onDomain_val,Option.some.injEq]

variable [Fintype E] {K : Submodule ℝ (E → ℝ)} {C : Set (E → ℝ)} {a p q : E → ℝ}

theorem domainT4 (gen : Generates K C) (f : Slice K a p q → O) :
    (∀ x y, f x = f y) ↔ ¬ ChordVisible (Slice K a p q) C (onDomain f) := by
  rw [← chordT4 gen]
  constructor
  · intro h x hx y hy
    exact (onDomain_val f ⟨x,hx⟩).trans
      ((congrArg some (h _ _)).trans (onDomain_val f ⟨y,hy⟩).symm)
  · intro h x y
    simpa only [onDomain_val,Option.some.injEq] using h x.val x.property y.val y.property

theorem domainT5a [DecidableEq E] (gen : Generates K C) (f : Slice K a p q → O)
    {Q U : Finset E} (s : Q ⊆ U) :
    Enough (fun x : Slice K a p q => x.val) f Q ↔
      Hits (chordEdge (Slice K a p q) C (onDomain f) U) Q :=
  (onDomain_enough f Q).trans (chordT5a gen s)

end Restricted

/-- The minimum is attained. It is compared with r, not with the size of a
particular sufficient questionnaire. -/
theorem domainT5b (f : transport o l u → O) :
    let A := moving (transport o l u)
    ∃ τ : ℕ, IsLeast {n | ∃ Q ⊆ A, Enough (fun x : transport o l u => x.val) f Q ∧
      Q.card = n} τ ∧ (τ < graphNullity A ↔
      ∃ v ∈ cycles I J, supp v ⊆ A ∧ ¬ ChordVisible (transport o l u) {v} (onDomain f)) := by
  let A := moving (transport o l u)
  let H := Enough (fun x : transport o l u => x.val) f
  have all : H A := by
    intro x y h
    apply congrArg f
    apply Subtype.ext
    funext i
    by_cases m : i ∈ A
    · exact h i m
    · exact outsideFixed m x y
  obtain ⟨Q,hQ,m⟩ := exists_min_image (A.powerset.filter H) card
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),all⟩⟩
  obtain ⟨s,h⟩ := mem_filter.mp hQ
  refine ⟨Q.card,⟨⟨Q,mem_powerset.mp s,h,rfl⟩,?_⟩,?_⟩
  · rintro n ⟨P,ps,ok,rfl⟩
    exact m P (mem_filter.mpr ⟨mem_powerset.mpr ps,ok⟩)
  · rw [← chordSaving]
    refine ⟨fun lt => ⟨Q,mem_powerset.mp s,(onDomain_enough f _).mp h,lt⟩,?_⟩
    rintro ⟨P,ps,ok,lt⟩
    exact lt_of_le_of_lt (m P (mem_filter.mpr
      ⟨mem_powerset.mpr ps,(onDomain_enough f _).mpr ok⟩)) lt

end MinimalDisclosureAndApps
