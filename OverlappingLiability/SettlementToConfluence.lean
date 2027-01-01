import OverlappingLiability.SettlementContinuity
import OverlappingLiability.ConfluenceNetwork

noncomputable section
namespace SettlementContinuity
open NetworkRegularity ClearingAndReallocation PullbackAndConfluence Set

variable {R C I K : Type} [Fintype I] [Fintype K] [DecidableEq I]
    {D : Set (R × C → ℝ)} {A : (R × C → ℝ) → Book I K}
    {m : (R × C → ℝ) → K → I → ℝ} {r : K → I → ℝ} {o : I}

theorem external_admissible (v : (R × C → ℝ) → K → ℝ) (hr : ∀ k i, 0 < r k i)
    (hA : Admissible A D)
    (hv : ∀ x d b, d ∈ cycles R C → Chord D x d b → ∀ k, DataOn b (fun t => v (ray x d t) k))
    (hm : ∀ x d b, d ∈ cycles R C → Chord D x d b → ∀ k i, DataOn b (fun t => m (ray x d t) k i))
    (hf : ∀ z ∈ D, Feasible (A z) o (v z) (m z)) :
    Admissible (fun z => settle (A z) o (v z) r (m z) hr) D := by
  intro x d b hd hc
  have h : Raw b (fun t => A (ray x d t)) :=
    (raw_iff_inputs hc.1.le).mpr (hA x d b hd hc)
  exact external_inputs (m:=fun t => m (ray x d t)) (o:=o) (v:=fun t => v (ray x d t))
    hc.1.le h (hv x d b hd hc) hr (hm x d b hd hc) (fun t ht => hf _ (hc.2 t ht))

theorem proportional_admissible (hr : ∀ k i, 0 < r k i) (hA : Admissible A D)
    (hm : ∀ x d b, d ∈ cycles R C → Chord D x d b → ∀ k i, DataOn b (fun t => m (ray x d t) k i))
    (ho : ∀ z ∈ D, ∀ k, (A z).x o k ≤ (A z).b o k)
    (hn : ∀ z ∈ D, ∀ k i, 0 ≤ m z k i)
    (hz : ∀ z ∈ D, ∀ k, m z k o = 0)
    (hc : ∀ z ∈ D, ∀ k, (A z).failed o ((A z).partialPay o) k ≤ ∑ i, m z k i) :
    Admissible (fun z => settle (A z) o ((A z).partialPay o) r (m z) hr) D := by
  intro x d b hd h
  have a : Raw b (fun t => A (ray x d t)) :=
    (raw_iff_inputs h.1.le).mpr (hA x d b hd h)
  exact pro_rata_inputs (m:=fun t => m (ray x d t)) h.1.le a o hr (hm x d b hd h)
    (fun t ht => ho _ (h.2 t ht)) (fun t ht => hn _ (h.2 t ht))
    (fun t ht => hz _ (h.2 t ht)) (fun t ht => hc _ (h.2 t ht))

end SettlementContinuity
