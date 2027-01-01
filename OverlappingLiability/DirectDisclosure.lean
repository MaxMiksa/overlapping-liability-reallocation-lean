import OverlappingLiability.DirectFlow
import OverlappingLiability.JointExtrema

open NetworkRegularity ClearingAndReallocation PullbackAndConfluence
open MinimalDisclosureAndApps Finset
open scoped Classical
noncomputable section

namespace DirectFlow
variable {R C I : Type} [Fintype I] [DecidableEq I] [Fintype R] [Fintype C]
    {o l u : R × C → ℝ}

/-- The support test refers to the clearing readout, never to a selected payment. -/
theorem T5a_L (F : (R × C → ℝ) → Net I) (h : AdmissibleL F (transport o l u))
    {Q V : Finset (R × C)} (sub : Q ⊆ V) :
    Enough (fun x : transport o l u => x.val) (fun x => B (F x.val)) Q ↔
    Hits (fun S => ∃ i, edge (balanced R C) (cycles R C) o l u (fun x => B (F x) i) V S) Q :=
  vectorHit cycleExtraction (regular_L F _ h) sub

theorem T5b_L (F : (R × C → ℝ) → Net I) (h : AdmissibleL F (transport o l u)) :
    (∃ Q ⊆ moving (transport o l u),
      Enough (fun x : transport o l u => x.val) (fun x => B (F x.val)) Q ∧
      Q.card < graphNullity (moving (transport o l u))) ↔
    ∃ v ∈ cycles R C, supp v ⊆ moving (transport o l u) ∧
      ∀ i, ¬ Visible (transport o l u) {v} (fun x => B (F x) i) :=
  vectorSaving (regular_L F _ h)

end DirectFlow
