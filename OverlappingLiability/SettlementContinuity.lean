import OverlappingLiability.ReallocationSegments

/-! Recognition after actual collection. The schedule, caps and raw ledger are
tested only on the closed chord. The pointwise book is independent of the
chord; clipping supplies the extension needed by the network input test. -/
noncomputable section
open ClearingAndReallocation ClearingAndReallocation.Water ReallocationSegments Segments
open Set
open scoped Classical

namespace SettlementContinuity

def clip (b t : ℝ) := max 0 (min t b)

theorem clip_mem {b : ℝ} (hb : 0 ≤ b) (t : ℝ) : clip b t ∈ Icc 0 b :=
  ⟨le_max_left _ _, max_le hb (min_le_right _ _)⟩

theorem clip_fixed {b t : ℝ} (ht : t ∈ Icc 0 b) : clip b t = t := by
  rw [clip, min_eq_left ht.2, max_eq_right ht.1]

/-- No regularity outside the chord is required, even for the rational pieces. -/
structure DataOn (b : ℝ) (f : ℝ → ℝ) : Prop where
  pieces : Piece fun t => f (clip b t)
  cont : ContinuousOn f (Icc 0 b)

variable {b : ℝ} {f : ℝ → ℝ}

theorem DataOn.of_extension (hb : 0 ≤ b) {g : ℝ → ℝ} (hg : Piece g)
    (he : EqOn f g (Icc 0 b)) (hc : ContinuousOn f (Icc 0 b)) : DataOn b f := by
  refine ⟨?_, hc⟩
  have h := (Piece.param.le (Piece.const 0)).branch (Piece.const (f 0))
    (((Piece.const b).le Piece.param).branch (Piece.const (f b)) hg)
  convert h using 1
  funext t
  dsimp only
  split
  · rename_i ht
    rw [clip, max_eq_left ((min_le_left _ _).trans ht)]
  · rename_i ht
    split
    · rename_i hu
      rw [clip, min_eq_right hu, max_eq_right hb]
    · rename_i hu
      have htMem : t ∈ Icc 0 b := ⟨le_of_not_ge ht, le_of_not_ge hu⟩
      rw [clip_fixed htMem, he htMem]

theorem DataOn.clipped (h : DataOn b f) (hb : 0 ≤ b) :
    Continuous fun t => f (clip b t) :=
  h.cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
    (clip_mem hb)

theorem of_clipped (h : Continuous fun t => f (clip b t)) : ContinuousOn f (Icc 0 b) :=
  h.continuousOn.congr fun _ ht => by rw [clip_fixed ht]

variable {I K : Type} [Fintype I] [Fintype K]
  {A : ℝ → Book I K} {o : I} {v : ℝ → K → ℝ} {r : K → I → ℝ}
  {m : ℝ → K → I → ℝ}

structure Raw (b : ℝ) (A : ℝ → Book I K) : Prop where
  x : ∀ i k, DataOn b fun t => (A t).x i k
  beta : ∀ i k, DataOn b fun t => (A t).b i k
  wealth : ∀ t ∈ Icc 0 b, (A t).W = (A 0).W

theorem Raw.pieces (H : Raw b A) (hb : 0 ≤ b) : BookPieces (fun t => A (clip b t)) := by
  refine ⟨fun i k => (H.x i k).pieces, fun i k => (H.beta i k).pieces, fun i => ?_⟩
  simp only [H.wealth _ (clip_mem hb _)]
  exact Piece.const _

theorem Raw.short (H : Raw b A) (hb : 0 ≤ b) (i : I) (k : K) :
    Continuous fun t => (A (clip b t)).d k i :=
  continuous_const.max (((H.beta i k).clipped hb).sub ((H.x i k).clipped hb))

theorem Raw.pro_rata (H : Raw b A) (hb : 0 ≤ b) (o : I) (k : K) :
    DataOn b fun t => (A t).partialPay o k := by
  refine ⟨(H.pieces hb).payment o k, of_clipped ?_⟩
  apply partial_continuous (A := fun t => A (clip b t)) o k (H.short hb o)
  simp only [Book.estate, H.wealth _ (clip_mem hb _)]
  exact continuous_const.sub (continuous_finset_sum _ fun j _ => (H.x o j).clipped hb)

structure Feasible (B : Book I K) (o : I) (w : K → ℝ) (c : K → I → ℝ) : Prop where
  valid : B.Valid o w
  debtor : ∀ k, B.x o k ≤ B.b o k
  nonneg : ∀ k i, 0 ≤ c k i
  frozen : ∀ k, c k o = 0
  capacity : ∀ k, B.failed o w k ≤ ∑ i, c k i

variable [DecidableEq I]

def extraPay (B : Book I K) (o : I) (w : K → ℝ) (r c : K → I → ℝ) (i : I) (k : K) :=
  selectWater (r k) (c k) (B.failed o w k) i

section Point
variable {B : Book I K} {w : K → ℝ} {c : K → I → ℝ}

theorem allocation (hr : ∀ k i, 0 < r k i) (h : Feasible B o w c) :
    (∀ i k, 0 ≤ extraPay B o w r c i k) ∧
    (∀ k, ∑ i, extraPay B o w r c i k = B.failed o w k) ∧
    (∀ k, Solution (r k) (c k) (B.failed o w k) (fun i => extraPay B o w r c i k)) ∧
    (∀ k, extraPay B o w r c o k = 0) := by
  obtain ⟨y, hy, hs, sol, hz, _⟩ :=
    B.reallocate h.valid h.debtor r c hr h.nonneg h.frozen h.capacity
  have e : extraPay B o w r c = y := funext fun i => funext fun k =>
    congrFun (select_correct (hr k) (h.nonneg k) (sol k)).2 i
  rw [e]
  exact ⟨hy, hs, sol, hz⟩

/-- Totalization by the original book outside feasibility has no settlement meaning. -/
def settle (B : Book I K) (o : I) (w : K → ℝ) (r c : K → I → ℝ)
    (hr : ∀ k i, 0 < r k i) : Book I K :=
  if h : Feasible B o w c then
    B.close h.valid h.debtor (extraPay B o w r c) (allocation hr h).1 (allocation hr h).2.1
  else B

theorem settle_spec (hr : ∀ k i, 0 < r k i) (h : Feasible B o w c) :
    let C := settle B o w r c hr
    C.x = B.update o w ∧
    (∀ i k, C.b i k = B.b i k - (if i = o then B.failed o w k else 0) +
      extraPay B o w r c i k) ∧ C.W = B.W ∧
    (∀ k, C.d k o = 0 ∧ C.a k o = 0) := by
  simp only [settle, dif_pos h]
  exact ⟨rfl, fun _ _ => rfl, rfl, B.no_double h.valid h.debtor _ _ _
    (allocation hr h).2.2.2⟩

end Point

/-- Both regularities for every intermediate coordinate, before clearing. -/
structure Stages (b : ℝ) (A : ℝ → Book I K) (o : I) (v : ℝ → K → ℝ)
    (r : K → I → ℝ) (m : ℝ → K → I → ℝ) : Prop where
  paid : ∀ k, DataOn b fun t => v t k
  failed : ∀ k, DataOn b fun t => (A t).failed o (v t) k
  rebate : ∀ i k, DataOn b fun t => (A t).rebate (v t) i k
  update : ∀ i k, DataOn b fun t => (A t).update o (v t) i k
  extra : ∀ i k, DataOn b fun t => extraPay (A t) o (v t) r (m t) i k

theorem stages (hb : 0 ≤ b) (H : Raw b A) (hv : ∀ k, DataOn b fun t => v t k)
    (hr : ∀ k i, 0 < r k i) (hm : ∀ k i, DataOn b fun t => m t k i)
    (hf : ∀ t ∈ Icc 0 b, Feasible (A t) o (v t) (m t)) :
    Stages b A o v r m := by
  let B := fun t => A (clip b t)
  let w := fun t => v (clip b t)
  let c := fun t => m (clip b t)
  have hp : BookPieces B := H.pieces hb
  have hw (k : K) : Piece fun t => w t k := (hv k).pieces
  have hwc (k : K) : Continuous fun t => w t k := (hv k).clipped hb
  have h (t : ℝ) : Feasible (B t) o (w t) (c t) := hf _ (clip_mem hb t)
  have cf (k : K) : Continuous fun t => (B t).failed o (w t) k :=
    (H.short hb o k).sub (hwc k)
  have cr (i : I) (k : K) : Continuous fun t => (B t).rebate (w t) i k := by
    refine share_continuous (T := fun t => (B t).T k) (v := fun t => w t k)
      (a := fun t => (B t).a k i) ?_ (hwc k) ?_ ?_ ?_
    · exact continuous_finset_sum _ fun j _ => H.short hb j k
    · exact continuous_const.max (((H.x i k).clipped hb).sub ((H.beta i k).clipped hb))
    · intro t
      have e := (h t).valid.1 k
      exact ⟨e.1, e.2.trans ((B t).d_le k o)⟩
    · intro t
      exact ⟨le_max_left _ _, (coord_le (a := (B t).a k)
        (fun _ => le_max_left _ _) i).trans_eq ((B t).totals k)⟩
  refine ⟨hv, fun k => ⟨hp.failed o hw k, of_clipped (cf k)⟩,
    fun i k => ⟨hp.rebate hw i k, of_clipped (cr i k)⟩, ?_, ?_⟩
  · intro i k
    have e : Continuous fun t => if i = o then w t k else 0 := by
      by_cases hi : i = o
      · simpa only [if_pos hi] using hwc k
      · simp only [if_neg hi]
        exact continuous_const
    exact ⟨hp.update o hw i k, of_clipped ((((H.x i k).clipped hb).add e).sub (cr i k))⟩
  · intro i k
    have cy : Continuous fun t j => extraPay (B t) o (w t) r (c t) j k :=
      continuous_solution (c := fun t => c t k) (hr k) (fun t => (h t).nonneg k)
        (fun j => (hm k j).clipped hb) (cf k) (fun t => (allocation hr (h t)).2.2.1 k)
    exact ⟨select_piece (m := fun t => c t k) (r k) (fun j => (hm k j).pieces)
      (hp.failed o hw k) i, of_clipped ((continuous_apply i).comp cy)⟩

theorem settled_raw (hb : 0 ≤ b) (H : Raw b A) (hr : ∀ k i, 0 < r k i)
    (hf : ∀ t ∈ Icc 0 b, Feasible (A t) o (v t) (m t)) (s : Stages b A o v r m) :
    Raw b (fun t => settle (A t) o (v t) r (m t) hr) := by
  have e (t : ℝ) (ht : t ∈ Icc 0 b) := settle_spec hr (hf t ht)
  refine ⟨?_, ?_, ?_⟩
  · intro i k
    refine ⟨?_, (s.update i k).cont.congr fun t ht => ?_⟩
    · simp only [(e _ (clip_mem hb _)).1]
      exact (s.update i k).pieces
    · rw [(e t ht).1]
  · intro i k
    have d : DataOn b (fun t => if i = o then (A t).failed o (v t) k else 0) := by
      by_cases hi : i = o
      · simpa only [if_pos hi] using s.failed k
      · simp only [if_neg hi]
        exact ⟨Piece.const _, continuousOn_const⟩
    refine ⟨?_, (((H.beta i k).cont.sub d.cont).add (s.extra i k).cont).congr
      fun t ht => (e t ht).2.1 i k⟩
    simp only [(e _ (clip_mem hb _)).2.1]
    exact (((H.beta i k).pieces.sub d.pieces).add (s.extra i k).pieces)
  · intro t ht
    exact (e t ht).2.2.1.trans ((H.wealth t ht).trans (e 0 ⟨le_rfl, hb⟩).2.2.1.symm)

/-- Exactly the existential body of NetworkRegularity.Admissible, for one ray. -/
def Inputs (b : ℝ) (F : ℝ → Book I K) : Prop :=
  ∃ T : ℝ → Book I K, (∀ t ∈ Icc 0 b, F t = T t) ∧
    (∀ i k, Piece fun t => (T t).x i k) ∧ (∀ i k, Piece fun t => (T t).b i k) ∧
    (∀ i k, ContinuousOn (fun t => (T t).x i k) (Icc 0 b)) ∧
    (∀ i k, ContinuousOn (fun t => (T t).b i k) (Icc 0 b)) ∧
    (∀ t, (T t).W = (T 0).W)

omit [DecidableEq I] in
theorem raw_iff_inputs (hb : 0 ≤ b) : Raw b A ↔ Inputs b A := by
  constructor
  · intro H
    have p := H.pieces hb
    exact ⟨fun t => A (clip b t), fun t ht => congrArg A (clip_fixed ht).symm, p.x, p.b,
      fun i k => ((H.x i k).clipped hb).continuousOn,
      fun i k => ((H.beta i k).clipped hb).continuousOn,
      fun t => (H.wealth _ (clip_mem hb t)).trans (H.wealth _ (clip_mem hb 0)).symm⟩
  · rintro ⟨T, e, px, pb, cx, cb, hw⟩
    refine ⟨fun i k => DataOn.of_extension hb (px i k) (fun t ht => ?_)
        ((cx i k).congr fun t ht => ?_),
      fun i k => DataOn.of_extension hb (pb i k) (fun t ht => ?_)
        ((cb i k).congr fun t ht => ?_), fun t ht => ?_⟩
    all_goals rw [e t ht]
    rw [e 0 ⟨le_rfl, hb⟩, hw t]

theorem external_inputs (hb : 0 ≤ b) (H : Raw b A) (hv : ∀ k, DataOn b fun t => v t k)
    (hr : ∀ k i, 0 < r k i) (hm : ∀ k i, DataOn b fun t => m t k i)
    (hf : ∀ t ∈ Icc 0 b, Feasible (A t) o (v t) (m t)) :
    Inputs b (fun t => settle (A t) o (v t) r (m t) hr) :=
  (raw_iff_inputs hb).mp (settled_raw hb H hr hf (stages hb H hv hr hm hf))

theorem pro_rata_inputs (hb : 0 ≤ b) (H : Raw b A) (o : I)
    (hr : ∀ k i, 0 < r k i) (hm : ∀ k i, DataOn b fun t => m t k i)
    (ho : ∀ t ∈ Icc 0 b, ∀ k, (A t).x o k ≤ (A t).b o k)
    (hn : ∀ t ∈ Icc 0 b, ∀ k i, 0 ≤ m t k i)
    (hz : ∀ t ∈ Icc 0 b, ∀ k, m t k o = 0)
    (hc : ∀ t ∈ Icc 0 b, ∀ k, (A t).failed o ((A t).partialPay o) k ≤ ∑ i, m t k i) :
    Inputs b (fun t => settle (A t) o ((A t).partialPay o) r (m t) hr) :=
  external_inputs (o := o) (v := fun t => (A t).partialPay o) hb H (H.pro_rata hb o)
    hr hm fun t ht => ⟨((A t).pro_rata o).1, ho t ht, hn t ht, hz t ht, hc t ht⟩

end SettlementContinuity
