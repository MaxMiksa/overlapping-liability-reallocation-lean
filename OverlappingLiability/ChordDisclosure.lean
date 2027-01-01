import OverlappingLiability.ChordCore

open Finset PullbackAndConfluence
open scoped Classical
noncomputable section
namespace MinimalDisclosureAndApps

variable {E : Type} [Fintype E] {O : Type*}
    {D C : Set (E → ℝ)} {Y : (E → ℝ) → O}
    {K : Submodule ℝ (E → ℝ)} {o l u : E → ℝ}

/-- The first changing step, not merely a changing pair in the same fibre. -/
theorem walk_change {x y : E → ℝ} {n : ℕ} (w : Walk D C y x n) (hne : Y x ≠ Y y) :
    ∃ a v b, v ∈ C ∧ Chord D a v b ∧ Y a ≠ Y (ray a v b) ∧ supp v ⊆ supp (y-x) := by
  induction w with
  | done => exact (hne rfl).elim
  | @step x v b n hv hc box drop _ ih =>
    by_cases he : Y x = Y (ray x v b)
    · obtain ⟨a,z,c,hz,ch,ne,sub⟩ := ih (he ▸ hne)
      exact ⟨a,z,c,hz,ch,ne,Subset.trans sub drop.1⟩
    refine ⟨x,v,b,hv,hc,he,?_⟩
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,fun eq => ?_⟩
    have f : y i = x i := sub_eq_zero.mp eq
    have a := box b ⟨hc.1.le,le_rfl⟩ i
    rw [f,Set.uIcc_self,Set.mem_singleton_iff] at a
    exact (ray_disagrees (x:=x) hc.1.ne' i).mpr (mem_filter.mp hi).2
      (by simpa [ray] using a)

theorem changing_direction (gen : Generates K C) {x y : E → ℝ}
    (hx : x ∈ Slice K o l u) (hy : y ∈ Slice K o l u) (hne : Y x ≠ Y y) :
    ∃ v ∈ C, ChordVisible (Slice K o l u) {v} Y ∧ supp v ⊆ supp (y-x) := by
  obtain ⟨_,_,w⟩ := decompose gen hx hy
  obtain ⟨a,v,b,hv,hc,ne,s⟩ := walk_change w hne
  exact ⟨v,hv,⟨a,v,b,rfl,hc,0,⟨le_rfl,hc.1.le⟩,b,⟨hc.1.le,le_rfl⟩,
    by simpa [ray] using ne⟩,s⟩

theorem chordT4 (gen : Generates K C) :
    (∀ x ∈ Slice K o l u, ∀ y ∈ Slice K o l u, Y x = Y y) ↔
      ¬ ChordVisible (Slice K o l u) C Y := by
  refine ⟨chord_constant,fun h x hx y hy => ?_⟩
  by_contra ne
  obtain ⟨v,hv,⟨a,w,b,hw,rest⟩,_⟩ := changing_direction gen hx hy ne
  exact h ⟨a,w,b,(Set.mem_singleton_iff.mp hw).symm ▸ hv,rest⟩

theorem circuitT4 :
    (∀ x ∈ Slice K o l u, ∀ y ∈ Slice K o l u, Y x = Y y) ↔
      ¬ ChordVisible (Slice K o l u) (Circuits K) Y := chordT4 (circuitExtraction K)

variable [DecidableEq E]

def chordEdge (D C : Set (E → ℝ)) (Y : (E → ℝ) → O) (U F : Finset E) : Prop :=
  ∃ v ∈ C, ChordVisible D {v} Y ∧ supp v ∩ U = F

theorem chord_realizes (U F : Finset E) (h : chordEdge D C Y U F) :
    conflict (fun x : D => x.val) (fun x => Y x.val) U F := by
  obtain ⟨v,_,⟨a,w,b,hw,hc,s,hs,t,ht,ne⟩,rfl⟩ := h
  change w = v at hw
  subst w
  have st : s ≠ t := by rintro rfl; exact ne rfl
  refine ⟨⟨_,hc.2 s hs⟩,⟨_,hc.2 t ht⟩,ne,?_⟩
  ext i
  simp only [diff,mem_filter,mem_inter,supp,mem_univ,true_and,ray_disagrees st,and_comm]

theorem chord_refines (gen : Generates K C) (U F : Finset E)
    (h : conflict (fun x : Slice K o l u => x.val) (fun x => Y x.val) U F) :
    ∃ G, chordEdge (Slice K o l u) C Y U G ∧ G ⊆ F := by
  obtain ⟨x,y,ne,rfl⟩ := h
  obtain ⟨v,hv,vis,s⟩ := changing_direction gen x.property y.property ne
  refine ⟨_,⟨v,hv,vis,rfl⟩,fun i hi => ?_⟩
  obtain ⟨m,q⟩ := mem_inter.mp hi
  exact mem_filter.mpr ⟨q,fun e => (mem_filter.mp (s m)).2 (sub_eq_zero.mpr e.symm)⟩

theorem chord_core (gen : Generates K C) (U : Finset E) :
    core (chordEdge (Slice K o l u) C Y U) =
      core (conflict (fun x : Slice K o l u => x.val) (fun x => Y x.val) U) :=
  sameCore (chord_realizes U) (chord_refines gen U)

theorem chordT5a (gen : Generates K C) {Q U : Finset E} (sub : Q ⊆ U) :
    Enough (fun x : Slice K o l u => x.val) (fun x => Y x.val) Q ↔
      Hits (chordEdge (Slice K o l u) C Y U) Q := by
  rw [t5a _ _ sub,hitCore (chordEdge _ _ _ _) Q,chord_core gen]

theorem circuitT5a {Q U : Finset E} (sub : Q ⊆ U) :
    Enough (fun x : Slice K o l u => x.val) (fun x => Y x.val) Q ↔
      Hits (chordEdge (Slice K o l u) (Circuits K) Y U) Q :=
  chordT5a (circuitExtraction K) sub

theorem chord_empty (gen : Generates K C) (U : Finset E) :
    (∃ Q ⊆ U, Enough (fun x : Slice K o l u => x.val) (fun x => Y x.val) Q) ↔
      ¬ chordEdge (Slice K o l u) C Y U ∅ := by
  constructor
  · rintro ⟨Q,s,h⟩ bad
    obtain ⟨e,_,m⟩ := (chordT5a gen s).mp h _ bad
    simp at m
  · intro hn
    refine ⟨U,Subset.refl _,(chordT5a gen (Subset.refl U)).mpr ?_⟩
    rintro _ ⟨v,hv,vis,rfl⟩
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr
      (show supp v ∩ U ≠ ∅ from fun e => hn ⟨v,hv,vis,e⟩)
    exact ⟨i,(mem_inter.mp hi).2,hi⟩

theorem chord_optimum (gen : Generates K C) (U : Finset E) (w : E → ℝ)
    (ok : ¬ chordEdge (Slice K o l u) C Y U ∅) :
    ∃ Q ⊆ U, Enough (fun x : Slice K o l u => x.val) (fun x => Y x.val) Q ∧
      Hits (chordEdge (Slice K o l u) C Y U) Q ∧
      ∀ P ⊆ U, Hits (chordEdge (Slice K o l u) C Y U) P → ∑ e ∈ Q, w e ≤ ∑ e ∈ P, w e := by
  obtain ⟨Q,s,h,m⟩ := minCost (fun x : Slice K o l u => x.val) (fun x => Y x.val) U w
    ((emptyEdge _ _ _).mp ((chord_empty gen U).mpr ok))
  exact ⟨Q,s,h,(chordT5a gen s).mp h,fun P p b =>
    m P p ((t5a _ _ p).mp ((chordT5a gen p).mpr b))⟩

theorem chord_no_edges (gen : Generates K C) (U : Finset E) :
    Enough (fun x : Slice K o l u => x.val) (fun x => Y x.val) ∅ ↔
      ∀ F, ¬ chordEdge (Slice K o l u) C Y U F := by
  rw [chordT5a gen (empty_subset U)]
  simp [Hits]

theorem finite_chord_edges (U : Finset E) :
    {F | chordEdge D C Y U F}.Finite := Set.toFinite _

section Transport
variable {I J : Type} [Fintype I] [Fintype J] {a p q : I × J → ℝ}
    {Z : (I × J → ℝ) → O}

theorem transportChordT4 :
    (∀ x ∈ Slice (balanced I J) a p q, ∀ y ∈ Slice (balanced I J) a p q, Z x = Z y) ↔
      ¬ ChordVisible (Slice (balanced I J) a p q) (cycles I J) Z :=
  chordT4 cycleExtraction

theorem transportChordT5a {Q U : Finset (I × J)} (s : Q ⊆ U) :
    Enough (fun x : Slice (balanced I J) a p q => x.val) (fun x => Z x.val) Q ↔
      Hits (chordEdge (Slice (balanced I J) a p q) (cycles I J) Z U) Q :=
  chordT5a cycleExtraction s

end Transport
end MinimalDisclosureAndApps
