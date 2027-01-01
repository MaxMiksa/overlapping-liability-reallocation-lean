import OverlappingLiability.MinimalDisclosureAndAppsBridge

namespace MinimalDisclosureAndApps
open PullbackAndConfluence Finset
open scoped Classical
noncomputable section

variable {E O : Type} [Fintype E] [DecidableEq E] {K : Submodule ℝ (E → ℝ)}
  {A : Set (E → ℝ)} {o l u : E → ℝ} {Y : (E → ℝ) → O → ℝ}

theorem vectorHit (gen : Generates K A)
    (h : ∀ i, Regular (Slice K o l u) A (fun x => Y x i)) {Q U : Finset E} (sub : Q ⊆ U) :
    Enough (fun x : Slice K o l u => x.val) (fun x => Y x.val) Q ↔
    Hits (fun F => ∃ i, edge K A o l u (fun x => Y x i) U F) Q := by
  constructor
  · rintro hz F ⟨i,hF⟩
    exact (visibleHit gen (h i) sub).mp (fun x y e => congrFun (hz x y e) i) F hF
  · intro hz x y he
    exact funext fun i => (visibleHit gen (h i) sub).mpr
      (fun F hF => hz F ⟨i,hF⟩) x y he

theorem vectorCore (gen : Generates K A)
    (h : ∀ i, Regular (Slice K o l u) A (fun x => Y x i)) (U : Finset E) :
    core (fun F => ∃ i, edge K A o l u (fun x => Y x i) U F) =
    core (conflict (fun x : Slice K o l u => x.val) (fun x => Y x.val) U) := by
  apply sameCore
  · rintro F ⟨i,hi⟩
    obtain ⟨x,y,n,e⟩ := realizes _ _ hi
    exact ⟨x,y,fun eq => n (congrFun eq i),e⟩
  · intro F hf
    by_contra! miss
    have hit : Hits (fun G => ∃ i, edge K A o l u (fun x => Y x i) U G) (U \ F) := by
      intro G hg
      obtain ⟨e,he,n⟩ := Finset.not_subset.mp (miss G hg)
      obtain ⟨_,_,_,_,rfl⟩ := hg
      exact ⟨e,mem_sdiff.mpr ⟨(mem_inter.mp he).2,n⟩,he⟩
    obtain ⟨e,he,ne⟩ := (hitDiff _ _ sdiff_subset).mp
      ((vectorHit gen h sdiff_subset).mpr hit) F hf
    exact (mem_sdiff.mp he).2 ne

section TransportVector
variable {I J : Type} [Fintype I] [Fintype J]
    {o l u : I × J → ℝ} {Y : (I × J → ℝ) → O → ℝ}

/-- One common set of questions must determine all coordinates at once.
A cycle is invisible exactly when every coordinate is insensitive. -/
theorem vectorSaving
    (h : ∀ i, Regular (transport o l u) (cycles I J) (fun x => Y x i)) :
    (∃ Q ⊆ moving (transport o l u),
      Enough (fun x : transport o l u => x.val) (fun x => Y x.val) Q ∧
      Q.card < graphNullity (moving (transport o l u))) ↔
    ∃ v ∈ cycles I J, supp v ⊆ moving (transport o l u) ∧
      ∀ i, ¬ Visible (transport o l u) {v} (fun x => Y x i) := by
  let edges := fun F => ∃ i, edge (balanced I J) (cycles I J) o l u (fun x => Y x i) univ F
  have e (Q : Finset (I × J)) : Enough (fun x : transport o l u => x.val)
      (fun x => Y x.val) Q ↔ catches (activeSpace (moving (transport o l u))) edges Q := by
    rw [vectorHit cycleExtraction h (subset_univ Q)]
    exact ⟨fun hit F _ => hit F,fun hit F ⟨i,hF⟩ => hit F (movingVisible hF) ⟨i,hF⟩⟩
  rw [nullityEq]
  have k := t5b (activeSpace (moving (transport o l u))) edges
  constructor
  · rintro ⟨Q,_,hq,hl⟩
    obtain ⟨C,hc,hn⟩ := k.mp ⟨Q,(e Q).mp hq,hl⟩
    obtain ⟨sub,v,hv,rfl⟩ := (activeCycleIff _ _).mp hc
    exact ⟨v,hv,sub,fun i hvi => hn ⟨i,(visibleOrientation hv (h i)).mpr hvi⟩⟩
  · rintro ⟨v,hv,hs,hv0⟩
    have n : ¬ edges (supp v) := fun ⟨i,hi⟩ => hv0 i ((visibleOrientation hv (h i)).mp hi)
    obtain ⟨Q,hq,hl⟩ := k.mpr ⟨supp v,(activeCycleIff _ _).mpr ⟨hs,v,hv,rfl⟩,n⟩
    exact ⟨_,inter_subset_right,discardFixed ((e Q).mpr hq),
      lt_of_le_of_lt (card_le_card inter_subset_left) hl⟩

end TransportVector
end
end MinimalDisclosureAndApps
