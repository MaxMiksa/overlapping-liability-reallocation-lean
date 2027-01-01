import OverlappingLiability.RationalSegments
import OverlappingLiability.ClearingAndReallocation

/-! Section 10.2 (16): branch certificates for statutory preprocessing.
The selector is defined even off the feasible chord; its correctness only uses
feasibility at the point of evaluation. -/
noncomputable section
open Finset Segments ClearingAndReallocation ClearingAndReallocation.Water
open scoped Classical

namespace ReallocationSegments

variable {I K : Type} [Fintype I] [Fintype K]

theorem piece_min {f g : ℝ → ℝ} (hf : Piece f) (hg : Piece g) :
    Piece fun t => min (f t) (g t) := by
  simpa only [min_def] using (hf.le hg).branch hf hg

section Selector
variable [DecidableEq I] {r : I → ℝ} {m : ℝ → I → ℝ} {v : ℝ → ℝ}

theorem theta_piece (r : I → ℝ) (M : Finset I)
    (hm : ∀ i, Piece fun t => m t i) (hv : Piece v) :
    Piece fun t => theta r M (m t) (v t) := by
  by_cases h : Mᶜ = ∅
  · simp only [theta, if_pos h]
    exact Piece.sum univ (a := fun t i => m t i / r i) fun i => (hm i).div (Piece.const _)
  · simp only [theta, if_neg h]
    exact (hv.sub (Piece.sum M hm)).div (Piece.const _)

theorem candidate_piece (r : I → ℝ) (M : Finset I)
    (hm : ∀ i, Piece fun t => m t i) (hv : Piece v) (i : I) :
    Piece fun t => piece r M (m t) (v t) i := by
  by_cases h : i ∈ M
  · simpa only [piece, if_pos h] using hm i
  · simpa only [piece, if_neg h] using (theta_piece r M hm hv).mul (Piece.const (r i))

theorem accept_test (r : I → ℝ) (M : Finset I)
    (hm : ∀ i, Piece fun t => m t i) (hv : Piece v) :
    Test fun t => Accept r M (m t) (v t) := by
  have ht := theta_piece r M hm hv
  have hp := candidate_piece r M hm hv
  have he : Test fun t => ∀ i, piece r M (m t) (v t) i =
      fill r (m t) (theta r M (m t) (v t)) i :=
    Test.all (a := fun t i => piece r M (m t) (v t) i =
      fill r (m t) (theta r M (m t) (v t)) i)
      fun i => (hp i).eq (piece_min (hm i) (ht.mul (Piece.const (r i))))
  have hs := (Piece.sum univ (a := fun t => piece r M (m t) (v t)) hp).eq hv
  simpa only [Accept, funext_iff] using ((Piece.const 0).le ht).and (he.and hs)

def count (r m : I → ℝ) (v : ℝ) : ℝ :=
  ∑ M : Finset I, if Accept r M m v then (1 : ℝ) else 0

def numerator (r m : I → ℝ) (v : ℝ) (i : I) : ℝ :=
  ∑ M : Finset I, if Accept r M m v then piece r M m v i else 0

def selectWater (r m : I → ℝ) (v : ℝ) (i : I) :=
  if count r m v = 0 then 0 else numerator r m v i / count r m v

theorem select_piece (r : I → ℝ) (hm : ∀ i, Piece fun t => m t i)
    (hv : Piece v) (i : I) : Piece fun t => selectWater r (m t) (v t) i := by
  have hc : Piece fun t => count r (m t) (v t) :=
    Piece.sum univ (a := fun t M => if Accept r M (m t) (v t) then (1 : ℝ) else 0)
      fun M => (accept_test r M hm hv).branch (Piece.const 1) (Piece.const 0)
  have hn : Piece fun t => numerator r (m t) (v t) i :=
    Piece.sum univ (a := fun t M => if Accept r M (m t) (v t) then piece r M (m t) (v t) i else 0)
      fun M => (accept_test r M hm hv).branch (candidate_piece r M hm hv i) (Piece.const 0)
  exact (hc.eq (Piece.const 0)).branch (Piece.const 0) (hn.div hc)

theorem select_correct {c y : I → ℝ} {V : ℝ} (hr : ∀ i, 0 < r i)
    (hc : ∀ i, 0 ≤ c i) (h : Solution r c V y) :
    0 < count r c V ∧ selectWater r c V = y := by
  obtain ⟨M,hM⟩ := cover hr hc h
  have hpos : 0 < count r c V := by
    apply sum_pos'
    · intro J _
      split <;> norm_num
    · exact ⟨M, mem_univ _, by rw [if_pos hM]; exact zero_lt_one⟩
  refine ⟨hpos, funext fun i => ?_⟩
  rw [selectWater, if_neg hpos.ne', div_eq_iff hpos.ne', count, mul_sum]
  apply sum_congr rfl
  intro J _
  by_cases hj : Accept r J c V
  · rw [if_pos hj, if_pos hj, mul_one]
    exact congrFun (Water.unique hr (branch_sound hj) h) i
  · rw [if_neg hj, if_neg hj, mul_zero]

theorem water_on_chord {s : Set ℝ} {y : ℝ → I → ℝ}
    (hr : ∀ i, 0 < r i) (hm : ∀ i, Piece fun t => m t i) (hv : Piece v)
    (hc : ∀ t ∈ s, ∀ i, 0 ≤ m t i) (hy : ∀ t ∈ s, Solution r (m t) (v t) (y t)) :
    ∃ f : ℝ → I → ℝ, (∀ i, Piece fun t => f t i) ∧ Set.EqOn f y s :=
  ⟨fun t => selectWater r (m t) (v t), select_piece r hm hv,
    fun t ht => (select_correct hr (hc t ht) (hy t ht)).2⟩

omit [DecidableEq I] in
theorem water_piece {y : ℝ → I → ℝ}
    (hr : ∀ i, 0 < r i) (hm : ∀ i, Piece fun t => m t i) (hv : Piece v)
    (hc : ∀ t i, 0 ≤ m t i) (hy : ∀ t, Solution r (m t) (v t) (y t)) (i : I) :
    Piece fun t => y t i := by
  classical
  have e : (fun t => selectWater r (m t) (v t) i) = fun t => y t i :=
    funext fun t => congrFun (select_correct hr (hc t) (hy t)).2 i
  exact e ▸ select_piece r hm hv i
end Selector


theorem adjustment_piece {r : I → ℝ} {b f m y : ℝ → I → ℝ}
    (hr : ∀ i, 0 < r i) (hb : ∀ i, Piece fun t => b t i)
    (hf : ∀ i, Piece fun t => f t i) (hm : ∀ i, Piece fun t => m t i)
    (hc : ∀ t i, 0 ≤ m t i) (hy : ∀ t, Solution r (m t) (∑ i, f t i) (y t)) (i : I) :
    Piece fun t => b t i - f t i + y t i :=
  ((hb i).sub (hf i)).add (water_piece hr hm (Piece.sum univ hf) hc hy i)

theorem share_piece {v a T : ℝ → ℝ} (hv : Piece v) (ha : Piece a) (ht : Piece T) :
    Piece fun t => share (v t) (a t) (T t) :=
  (ht.eq (Piece.const 0)).branch (Piece.const 0) ((hv.mul ha).div ht)

/-- Only the input ledger coordinates are required to have rational pieces. -/
structure BookPieces (A : ℝ → Book I K) : Prop where
  x : ∀ i k, Piece fun t => (A t).x i k
  b : ∀ i k, Piece fun t => (A t).b i k
  W : ∀ i, Piece fun t => (A t).W i

namespace BookPieces
variable {A : ℝ → Book I K} (H : BookPieces A) {v : ℝ → K → ℝ}
include H

theorem short (i : I) (k : K) : Piece fun t => (A t).d k i :=
  (Piece.const 0).max ((H.b i k).sub (H.x i k))

theorem excess (i : I) (k : K) : Piece fun t => (A t).a k i :=
  (Piece.const 0).max ((H.x i k).sub (H.b i k))

theorem total (k : K) : Piece fun t => (A t).T k :=
  Piece.sum univ (a := fun t => (A t).d k) fun i => H.short i k

theorem debt (o : I) : Piece fun t => (A t).debt o :=
  Piece.sum univ (a := fun t k => (A t).d k o) (H.short o)

theorem estate (o : I) : Piece fun t => (A t).estate o :=
  (H.W o).sub (Piece.sum univ (a := fun t => (A t).x o) (H.x o))

theorem payment (o : I) (k : K) : Piece fun t => (A t).partialPay o k :=
  ((H.debt o).eq (Piece.const 0)).branch (Piece.const 0)
    ((H.short o k).mul (piece_min (Piece.const 1) ((H.estate o).div (H.debt o))))

theorem failed (o : I) (hv : ∀ k, Piece fun t => v t k) (k : K) :
    Piece fun t => (A t).failed o (v t) k := (H.short o k).sub (hv k)

theorem rebate (hv : ∀ k, Piece fun t => v t k) (i : I) (k : K) :
    Piece fun t => (A t).rebate (v t) i k := share_piece (hv k) (H.excess i k) (H.total k)

theorem liability (i j : I) : Piece fun t => (A t).L i j :=
  Piece.sum univ (a := fun t k => (A t).item k i j) fun k =>
    share_piece (H.short i k) (H.excess j k) (H.total k)

theorem row (i : I) : Piece fun t => (A t).network.l i :=
  Piece.sum univ (a := fun t => (A t).L i) (H.liability i)

theorem route (i j : I) : Piece fun t => (A t).network.P i j :=
  ((H.row i).eq (Piece.const 0)).branch (Piece.const 0) ((H.liability i j).div (H.row i))

theorem deficit (i : I) : Piece fun t => (A t).network.q i :=
  (Piece.sum univ (a := fun t => (A t).b i) (H.b i)).sub (H.W i)

variable [DecidableEq I]

theorem update (o : I) (hv : ∀ k, Piece fun t => v t k) (i : I) (k : K) :
    Piece fun t => (A t).update o (v t) i k := by
  have h : Piece fun t => if i = o then v t k else 0 := by
    by_cases hio : i = o
    · simpa only [if_pos hio] using hv k
    · simpa only [if_neg hio] using Piece.const 0
  exact ((H.x i k).add h).sub (H.rebate hv i k)

theorem closed {o : I} (hv : ∀ k, Piece fun t => v t k)
    (valid : ∀ t, (A t).Valid o (v t)) (ho : ∀ t k, (A t).x o k ≤ (A t).b o k)
    {y : ℝ → I → K → ℝ} (hy : ∀ t i k, 0 ≤ y t i k)
    (hs : ∀ t k, ∑ i, y t i k = (A t).failed o (v t) k)
    (hp : ∀ i k, Piece fun t => y t i k) :
    BookPieces (fun t => (A t).close (valid t) (ho t) (y t) (hy t) (hs t)) := by
  refine ⟨H.update o hv, ?_, H.W⟩
  intro i k
  have h : Piece fun t => if i = o then (A t).failed o (v t) k else 0 := by
    by_cases hio : i = o
    · simpa only [if_pos hio] using H.failed o hv k
    · simpa only [if_neg hio] using Piece.const 0
  exact ((H.b i k).sub h).add (hp i k)

/-- The first payment can be certified separately or instantiated by
    pro rata payment. Feasibility, not regularity of the solution, is input. -/
theorem settle {o : I} (hv : ∀ k, Piece fun t => v t k)
    (valid : ∀ t, (A t).Valid o (v t)) (ho : ∀ t k, (A t).x o k ≤ (A t).b o k)
    {r : K → I → ℝ} {m : ℝ → K → I → ℝ}
    (hr : ∀ k i, 0 < r k i) (hm : ∀ t k i, 0 ≤ m t k i)
    (hp : ∀ k i, Piece fun t => m t k i) (hz : ∀ t k, m t k o = 0)
    (hc : ∀ t k, (A t).failed o (v t) k ≤ ∑ i, m t k i) :
    ∃ C : ℝ → Book I K, BookPieces C ∧
      (∀ t, (C t).x = (A t).update o (v t)) ∧
      (∀ t k, (C t).d k o = 0 ∧ (C t).a k o = 0) ∧
      (∀ t k, Solution (r k) (m t k) ((A t).failed o (v t) k)
        (fun i => (C t).b i k - ((A t).b i k -
          (if i = o then (A t).failed o (v t) k else 0)))) := by
  have ex (t : ℝ) := (A t).reallocate (valid t) (ho t) r (m t) hr (hm t) (hz t) (hc t)
  choose y hy hs h using ex
  have py (i : I) (k : K) : Piece fun t => y t i k :=
    water_piece (y := fun t i => y t i k) (m := fun t => m t k)
      (hr k) (hp k) (H.failed o hv k) (fun t => hm t k) (fun t => (h t).1 k) i
  refine ⟨_, H.closed hv valid ho hy hs py, fun _ => rfl, fun t => (h t).2.2.1, ?_⟩
  intro t k
  simpa only [Book.close, add_sub_cancel_left] using (h t).1 k

theorem settle_pro_rata {o : I} (ho : ∀ t k, (A t).x o k ≤ (A t).b o k)
    {r : K → I → ℝ} {m : ℝ → K → I → ℝ}
    (hr : ∀ k i, 0 < r k i) (hm : ∀ t k i, 0 ≤ m t k i)
    (hp : ∀ k i, Piece fun t => m t k i) (hz : ∀ t k, m t k o = 0)
    (hc : ∀ t k, (A t).failed o ((A t).partialPay o) k ≤ ∑ i, m t k i) :
    ∃ C : ℝ → Book I K, BookPieces C ∧
      (∀ t, (C t).x = (A t).update o ((A t).partialPay o)) ∧
      (∀ t k, (C t).d k o = 0 ∧ (C t).a k o = 0) ∧
      (∀ t k, Solution (r k) (m t k) ((A t).failed o ((A t).partialPay o) k)
        (fun i => (C t).b i k - ((A t).b i k -
          (if i = o then (A t).failed o ((A t).partialPay o) k else 0)))) :=
  H.settle (v := fun t => (A t).partialPay o) (H.payment o)
    (fun t => ((A t).pro_rata o).1) ho hr hm hp hz hc

end BookPieces


namespace Reserve
/-! (9) as a special case of (8). The initial proportional amount is cut
at the final cap, so only its excess is lost and only unused cap remains.
Empty participation is allowed when V = 0. -/

def initial (r : I → ℝ) (V : ℝ) (i : I) := level r univ V * r i
def retained (r m : I → ℝ) (V : ℝ) := fill r m (level r univ V)
def loss (r m : I → ℝ) (V : ℝ) := initial r V - retained r m V
def headroom (r m : I → ℝ) (V : ℝ) := m - retained r m V

variable {r m y : I → ℝ} {V : ℝ}

theorem initial_sum (hr : ∀ i, 0 < r i) (hv : 0 ≤ V) (hc : V ≤ ∑ i, m i) :
    ∑ i, initial r V i = V := by
  rcases (univ : Finset I).eq_empty_or_nonempty with he|hn
  · rw [he, sum_empty] at hc ⊢
    exact le_antisymm hv hc
  · exact paid_at_level hr hn V

theorem data (hr : ∀ i, 0 < r i) (hm : ∀ i, 0 ≤ m i) (hv : 0 ≤ V)
    (hc : V ≤ ∑ i, m i) :
    (∀ i, 0 ≤ loss r m V i ∧ loss r m V i ≤ initial r V i) ∧
    (∀ i, 0 ≤ headroom r m V i) ∧
    ∑ i, loss r m V i ≤ ∑ i, headroom r m V i := by
  have ht : 0 ≤ level r univ V := div_nonneg hv (sum_nonneg fun i _ => (hr i).le)
  refine ⟨fun i => ⟨sub_nonneg.mpr (min_le_right _ _),
    sub_le_self _ (le_min (hm i) (mul_nonneg ht (hr i).le))⟩,
    fun i => sub_nonneg.mpr (min_le_left _ _), ?_⟩
  simp only [loss, headroom, Pi.sub_apply, sum_sub_distrib, initial_sum hr hv hc]
  exact sub_le_sub_right hc _

theorem fill_add (hr : ∀ i, 0 < r i) {s : ℝ} (hs : 0 ≤ s) :
    fill r m (level r univ V + s) =
    retained r m V + fill r (headroom r m V) s := by
  funext i
  simp only [Pi.add_apply, fill, headroom, Pi.sub_apply, retained, add_mul]
  have h := mul_nonneg hs (hr i).le
  rcases le_total (m i) (level r univ V * r i) with he|he
  · rw [min_eq_left (he.trans (le_add_of_nonneg_right h)), min_eq_left he,
      sub_self, min_eq_left h, add_zero]
  · rw [min_eq_right he]
    rcases le_total (m i - level r univ V * r i) (s * r i) with h1|h1
    · rw [min_eq_left (show m i ≤ level r univ V * r i + s * r i by linarith),
        min_eq_left h1]
      ring
    · rw [min_eq_right (show level r univ V * r i + s * r i ≤ m i by linarith),
        min_eq_right h1]

theorem level_lower (hr : ∀ i, 0 < r i) {t : ℝ} (ht : 0 ≤ t)
    (he : ∑ i, fill r m t i = V) : level r univ V ≤ t := by
  rcases (univ : Finset I).eq_empty_or_nonempty with hz|hn
  · simpa only [level, hz, sum_empty, div_zero] using ht
  · apply (div_le_iff₀ (weights hr hn)).mpr
    rw [← he, mul_sum]
    exact sum_le_sum fun i _ => min_le_right _ _

theorem equivalence (hr : ∀ i, 0 < r i) (hv : 0 ≤ V) (hc : V ≤ ∑ i, m i) :
    Solution r m V y ↔ ∃ z, Solution r (headroom r m V) (∑ i, loss r m V i) z ∧
      y = initial r V - loss r m V + z := by
  have e : initial r V - loss r m V = retained r m V := sub_sub_cancel _ _
  have f : ∑ i, loss r m V i = V - ∑ i, retained r m V i := by
    simp only [loss, Pi.sub_apply, sum_sub_distrib, initial_sum hr hv hc]
  rw [e, f]
  constructor
  · rintro ⟨t,ht,rfl,he⟩
    have hle := level_lower hr ht he
    have hs := sub_nonneg.mpr hle
    have h := fill_add (m := m) (V := V) hr hs
    rw [add_sub_cancel] at h
    refine ⟨_, ⟨_, hs, rfl, ?_⟩, h⟩
    rw [h] at he
    simp only [Pi.add_apply, sum_add_distrib] at he
    linarith
  · rintro ⟨_, ⟨s,hs,rfl,hz⟩, rfl⟩
    have h : 0 ≤ level r univ V := div_nonneg hv (sum_nonneg fun i _ => (hr i).le)
    refine ⟨_, add_nonneg h hs, (fill_add hr hs).symm, ?_⟩
    simp only [Pi.add_apply, sum_add_distrib, hz, add_sub_cancel]

theorem initial_piece (r : I → ℝ) {v : ℝ → ℝ} (hv : Piece v) (i : I) :
    Piece fun t => initial r (v t) i :=
  (hv.div (Piece.const _)).mul (Piece.const _)

theorem bridge_piece (r : I → ℝ) {c : ℝ → I → ℝ} {v : ℝ → ℝ}
    (hm : ∀ i, Piece fun t => c t i) (hv : Piece v) (i : I) :
    (Piece fun t => loss r (c t) (v t) i) ∧
    (Piece fun t => headroom r (c t) (v t) i) := by
  have hi := initial_piece r hv i
  have hk := piece_min (hm i) hi
  exact ⟨hi.sub hk, (hm i).sub hk⟩

end Reserve
end ReallocationSegments
