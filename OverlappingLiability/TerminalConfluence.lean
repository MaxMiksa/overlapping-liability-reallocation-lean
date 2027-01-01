import OverlappingLiability.LedgerAndEnvelopes
import OverlappingLiability.PullbackAndConfluence

noncomputable section
namespace TerminalConfluence

open LedgerAndEnvelopes PullbackAndConfluence

variable {I J O : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def cells (X : Table I J) (e : I × J) := X e.2 e.1

def lift (A : Data I J) (X : Table I J) := addUnused A.W (cells X)

def readTable (y : I × Option J → ℝ) : Table I J := fun k i => y (i,some k)

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem readLift (A : Data I J) (X : Table I J) : readTable (lift A X) = X := rfl

def domain (A : Data I J) (X : Table I J) :=
  Slice (balanced I (Option J)) (lift A X) 0 (extCap A.W (cells A.C))

/-- The real columns are fixed at the terminal margins. The missing column
constraints in fixedFibre follow from the feasible reference table. -/
theorem terminalImage (A : Data I J) {X : Table I J} (tx : Terminal A false X)
    (he : low A = ceiling A) :
    lift A '' {Y | Terminal A false Y} = domain A X := by
  have unique : UniqueCol A false := (unique_col_iff A false).mpr (congrFun he)
  unfold domain lift
  rw [← fixedFibre]
  ext y
  constructor
  · rintro ⟨Y,ty,rfl⟩
    have hb := terminal_box (show Terminal A false Y from ty)
    refine ⟨cells Y,⟨?_,hb.2.1,fun k => congrFun (unique Y X ty tx) k⟩,rfl⟩
    exact fun e => hb.1 e.2 e.1
  · rintro ⟨z,⟨hc,hw,hz⟩,rfl⟩
    let Y : Table I J := fun k i => z (i,k)
    have eq : col Y = col X := funext hz
    have box : Box A Y := by
      refine ⟨fun k i => hc (i,k),hw,?_⟩
      rw [eq]
      exact (terminal_box tx).2.2
    exact ⟨Y,full_fiber unique tx eq box,rfl⟩

/-- T4 for every saturated finite-split history, expressed on the original
ledger. Only the analytic condition for the observable remains an input. -/
theorem Fconfluence (A : Data I J) {X : Table I J} (tx : Terminal A false X)
    (B : Table I J → O → ℝ)
    (reg : low A = ceiling A → ∀ i, Regular (domain A X) (cycles I (Option J))
      (fun y => B (readTable y) i)) :
    (∀ Y, Terminal A false Y → ∀ Z, Terminal A false Z → (col Y,B Y) = (col Z,B Z)) ↔
      low A = ceiling A ∧ ¬ ∃ i, Visible (domain A X) (cycles I (Option J))
        (fun y => B (readTable y) i) := by
  apply terminalT4 (A := {Y | Terminal A false Y}) (z := col)
    (a := low A) (b := ceiling A) (lift := lift A) (Y := fun y => B (readTable y))
    (o := lift A X) (l := 0) (u := extCap A.W (cells A.C))
    _ _ (terminalImage A tx) reg
  · intro Y ty k
    exact ⟨(T1 A k false).1.2 ⟨Y,ty,rfl⟩,(T1 A k false).2.2 ⟨Y,ty,rfl⟩⟩
  · intro k
    exact ⟨(T1 A k false).1.1,(T1 A k false).2.1⟩

/-- No prior choice of a terminal history is required. -/
theorem allF (A : Data I J) (B : Table I J → O → ℝ)
    (reg : low A = ceiling A → ∀ X, Terminal A false X → ∀ i,
      Regular (domain A X) (cycles I (Option J)) (fun y => B (readTable y) i)) :
    (∀ Y, Terminal A false Y → ∀ Z, Terminal A false Z → (col Y,B Y) = (col Z,B Z)) ↔
      (∀ k, low A k = ceiling A k) ∧
      ¬ ∃ X, Terminal A false X ∧ ∃ i, Visible (domain A X) (cycles I (Option J))
        (fun y => B (readTable y) i) := by
  obtain ⟨X,tx⟩ := terminal_exists A false
  have criterion := Fconfluence A tx B (fun he => reg he X tx)
  constructor
  · intro h
    refine ⟨congrFun (criterion.mp h).1,?_⟩
    rintro ⟨Y,ty,hv⟩
    exact ((Fconfluence A ty B (fun he => reg he Y ty)).mp h).2 hv
  · rintro ⟨he,hn⟩
    exact criterion.mpr ⟨funext he,fun hv => hn ⟨X,tx,hv⟩⟩

end TerminalConfluence
