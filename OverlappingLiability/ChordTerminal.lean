import OverlappingLiability.ChordDisclosure
import OverlappingLiability.TerminalConfluence

open LedgerAndEnvelopes PullbackAndConfluence MinimalDisclosureAndApps
namespace TerminalConfluence

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The observable after the original column sums can have an arbitrary codomain. -/
theorem allF_chord {O : Type*} (A : Data I J) (B : Table I J → O) :
    (∀ Y, Terminal A false Y → ∀ Z, Terminal A false Z → (col Y,B Y) = (col Z,B Z)) ↔
      (∀ k, low A k = ceiling A k) ∧
        ¬ ∃ X, Terminal A false X ∧ ChordVisible (domain A X)
          (cycles I (Option J)) (B ∘ readTable) := by
  constructor
  · intro h
    have he := (unique_col_iff A false).mp
      (fun Y Z ty tz => congrArg Prod.fst (h Y ty Z tz))
    refine ⟨he,?_⟩
    rintro ⟨X,tx,vis⟩
    apply chord_constant _ vis
    rw [← terminalImage A tx (funext he)]
    rintro _ ⟨Y,ty,rfl⟩ _ ⟨Z,tz,rfl⟩
    exact congrArg Prod.snd (h Y ty Z tz)
  · rintro ⟨he,n⟩ Y ty Z tz
    have unique := (unique_col_iff A false).mpr he
    have im := terminalImage A ty (funext he)
    have mem (X : Table I J) (hx : Terminal A false X) : lift A X ∈ domain A Y :=
      im ▸ (show lift A X ∈ lift A '' {W | Terminal A false W} from ⟨X,hx,rfl⟩)
    have nv : ¬ ChordVisible (domain A Y) (cycles I (Option J)) (B ∘ readTable) :=
      fun h => n ⟨Y,ty,h⟩
    exact Prod.ext (unique Y Z ty tz) (transportChordT4.mpr nv _ (mem Y ty) _ (mem Z tz))

end TerminalConfluence
