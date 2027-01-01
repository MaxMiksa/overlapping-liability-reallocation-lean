import OverlappingLiability.ChordDisclosure

open PullbackAndConfluence Finset
open scoped Classical
noncomputable section
namespace MinimalDisclosureAndApps
variable {E : Type} [Fintype E] [DecidableEq E] {O : Type*}
    {C : Set (E → ℝ)} {Y : (E → ℝ) → O} {K : Submodule ℝ (E → ℝ)} {o l u : E → ℝ}

/-- Extend the attainable cost set by a single point representing impossibility. -/
def costs (D : Set (E → ℝ)) (Y : (E → ℝ) → O) (U : Finset E) (w : E → ℝ) :
    Set (WithTop ℝ) :=
  {c | c = ⊤ ∨ ∃ Q ⊆ U, Enough (fun x : D => x.val) (fun x => Y x.val) Q ∧
    c = ↑(∑ e ∈ Q, w e)}

theorem chord_cost_top (gen : Generates K C) (U : Finset E) (w : E → ℝ) :
    IsLeast (costs (Slice K o l u) Y U w) ⊤ ↔ chordEdge (Slice K o l u) C Y U ∅ := by
  constructor
  · intro top
    by_contra h
    obtain ⟨Q,q,e⟩ := (chord_empty gen U).mpr h
    exact not_le_of_gt (WithTop.coe_lt_top (∑ i ∈ Q, w i)) (top.2 (Or.inr ⟨Q,q,e,rfl⟩))
  · refine fun h => ⟨Or.inl rfl,?_⟩
    rintro _ (rfl | ⟨Q,q,e,_⟩)
    · exact le_rfl
    · exact ((chord_empty gen U).mp ⟨Q,q,e⟩ h).elim

theorem chord_cost_min (gen : Generates K C) (U : Finset E) (w : E → ℝ)
    (ok : ¬ chordEdge (Slice K o l u) C Y U ∅) :
    ∃ Q ⊆ U, Hits (chordEdge (Slice K o l u) C Y U) Q ∧
      IsLeast (costs (Slice K o l u) Y U w) ↑(∑ e ∈ Q, w e) := by
  obtain ⟨Q,q,h,hit,m⟩ := chord_optimum gen U w ok
  refine ⟨Q,q,hit,Or.inr ⟨Q,q,h,rfl⟩,?_⟩
  rintro _ (rfl | ⟨P,p,e,rfl⟩)
  · exact le_top
  · exact WithTop.coe_le_coe.mpr (m P p ((chordT5a gen p).mp e))

theorem chord_cost_zero (gen : Generates K C) (U : Finset E) (w : E → ℝ)
    (hw : ∀ i ∈ U, 0 ≤ w i) (no : ∀ F, ¬ chordEdge (Slice K o l u) C Y U F) :
    IsLeast (costs (Slice K o l u) Y U w) 0 := by
  refine ⟨Or.inr ⟨∅,empty_subset U,(chord_no_edges gen U).mpr no,by simp⟩,?_⟩
  rintro _ (rfl | ⟨P,p,_,rfl⟩)
  · exact le_top
  · exact WithTop.coe_le_coe.mpr (sum_nonneg fun i hi => hw i (p hi))

end MinimalDisclosureAndApps
