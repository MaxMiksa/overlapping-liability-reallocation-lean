import OverlappingLiability.ChordDisclosure
import OverlappingLiability.JointExtrema

open PullbackAndConfluence Filter Topology
open scoped Classical
noncomputable section
namespace MinimalDisclosureAndApps

variable {E : Type} {D C : Set (E → ℝ)} {Y : (E → ℝ) → ℝ}

/-- This implication is local and does not use regularity. -/
theorem visible_implies_change (h : Visible D C Y) : ChordVisible D C Y := by
  obtain ⟨x,v,b,hv,hc,t,ht,n⟩ := h
  by_contra hn
  apply n
  apply HasDerivAt.deriv
  apply (hasDerivAt_const t (Y (ray x v t))).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact by_contra fun ne =>
    hn ⟨x,v,b,hv,hc,s,Set.Ioo_subset_Icc_self hs,t,Set.Ioo_subset_Icc_self ht,ne⟩

/-- Even an endpoint disagreement forces a witness off the given cuts. -/
theorem chord_stable_test {f : ℝ → ℝ} {b : ℝ} (c : ContinuousOn f (Set.Icc 0 b))
    (S : Finset ℝ) (d : ∀ t ∈ Set.Ioo 0 b, t ∉ S → DifferentiableAt ℝ f t) :
    (∃ s ∈ Set.Icc 0 b, ∃ t ∈ Set.Icc 0 b, f s ≠ f t) ↔
      ∃ t ∈ Set.Ioo 0 b, t ∉ S ∧ deriv f t ≠ 0 := by
  rw [← stable_chord c S d]
  constructor
  · rintro ⟨s,hs,t,ht,ne⟩
    by_contra! no
    have fix (z : ℝ) (hz : z ∈ Set.Icc 0 b) : f 0 = f z := by
      rcases hz.1.eq_or_lt with e|p
      · rw [e]
      apply glue f S p (c.mono (Set.Icc_subset_Icc_right hz.2))
      intro w hw hw'
      have a : w ∈ Set.Ioo 0 b := ⟨hw.1,hw.2.trans_le hz.2⟩
      simpa only [no w a] using (d w a hw').hasDerivAt
    exact ne ((fix s hs).symm.trans (fix t ht))
  · rintro ⟨t,ht,n⟩
    by_contra! same
    apply n
    apply HasDerivAt.deriv
    apply (hasDerivAt_const t (f t)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact same s (Set.Ioo_subset_Icc_self hs) t (Set.Ioo_subset_Icc_self ht)

theorem chord_iff_visible (reg : Regular D C Y) :
    ChordVisible D C Y ↔ Visible D C Y := by
  refine ⟨?_,visible_implies_change⟩
  rintro ⟨x,v,b,hv,hc,h⟩
  obtain ⟨c,S,d⟩ := reg x v b hv hc
  obtain ⟨t,ht,_,hn⟩ := (chord_stable_test c S d).mp h
  exact ⟨x,v,b,hv,hc,t,ht,hn⟩

theorem vector_chord_iff {I : Type*} {Z : (E → ℝ) → I → ℝ}
    (reg : ∀ i, Regular D C (fun x => Z x i)) :
    ChordVisible D C Z ↔ ∃ i, Visible D C (fun x => Z x i) := by
  constructor
  · rintro ⟨x,v,b,hv,hc,s,hs,t,ht,n⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp n
    exact ⟨i,(chord_iff_visible (reg i)).mp ⟨x,v,b,hv,hc,s,hs,t,ht,hi⟩⟩
  · rintro ⟨i,h⟩
    obtain ⟨x,v,b,hv,hc,s,hs,t,ht,n⟩ := visible_implies_change h
    exact ⟨x,v,b,hv,hc,s,hs,t,ht,fun e => n (congrFun e i)⟩

theorem regular_edges [Fintype E] [DecidableEq E] {K : Submodule ℝ (E → ℝ)}
    {o l u : E → ℝ} (reg : Regular (Slice K o l u) C Y) (U : Finset E) :
    chordEdge (Slice K o l u) C Y U = edge K C o l u Y U := by
  have iff (v : E → ℝ) (hv : v ∈ C) :
      ChordVisible (Slice K o l u) {v} Y ↔ Visible (Slice K o l u) {v} Y := by
    apply chord_iff_visible
    intro x w b hw
    change w = v at hw
    subst w
    exact reg x v b hv
  funext F
  apply propext
  exact ⟨fun ⟨v,hv,a,b⟩ => ⟨v,hv,(iff v hv).mp a,b⟩,
    fun ⟨v,hv,a,b⟩ => ⟨v,hv,(iff v hv).mpr a,b⟩⟩

end MinimalDisclosureAndApps
