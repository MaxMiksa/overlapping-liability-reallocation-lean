import OverlappingLiability.ValueOracle
import OverlappingLiability.SquareJump
import OverlappingLiability.ChordDisclosure

open PullbackAndConfluence MinimalDisclosureAndApps ValueOracle
namespace SquareJump

theorem cycle_nonconstant (f : ℝ → ℝ) :
    ChordVisible domain (cycles Bool Bool) (fun x => f (x (false,false))) ↔
    NonconstantOn 0 1 f := by
  constructor
  · rintro ⟨x,v,b,_,c,s,hs,t,ht,n⟩
    have inside (z : Table) (hz : z ∈ domain) : z (false,false) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨hz.2.1 _,hz.2.2 _⟩
    exact ⟨_,inside _ (c.2 s hs),_,inside _ (c.2 t ht),n⟩
  · rintro ⟨s,hs,t,ht,n⟩
    exact ⟨_,_,_,loop_cycle,loop_chord,s,hs,t,ht,by simpa [loop_ray,table] using n⟩

theorem no_cycle_oracle :
    ¬ ∃ (S : Strategy) (A : (ℝ → ℝ) → Bool),
      (∀ f, Continuous f → Segments.Piece f → Run S f [] (A f)) ∧
      ∀ f, Continuous f → Segments.Piece f →
        (A f = true ↔ ChordVisible domain (cycles Bool Bool) (fun x => f (x (false,false)))) := by
  rintro ⟨S,A,r,c⟩
  exact no_adaptive_value_oracle zero_lt_one ⟨S,A,r,fun f hc hp =>
    (c f hc hp).trans (cycle_nonconstant f)⟩

theorem missed_edge :
    chordEdge domain (cycles Bool Bool) jump ∅ ∅ ∧
    ¬ ∃ Q ⊆ (∅ : Finset Cell), Enough record (jump ∘ record) Q := by
  have h : chordEdge domain (cycles Bool Bool) jump ∅ ∅ := by
    obtain ⟨x,v,b,hv,hc,rest⟩ := jump_chordVisible
    exact ⟨v,hv,⟨x,v,b,rfl,hc,rest⟩,by simp⟩
  exact ⟨h,fun ex => (chord_empty cycleExtraction ∅).mp
    (show ∃ Q ⊆ (∅ : Finset Cell), Enough (fun x : domain => x.val)
      (fun x => jump x.val) Q from ex) h⟩

end SquareJump
