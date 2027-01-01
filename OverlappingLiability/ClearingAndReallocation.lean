import Mathlib.Order.FixedPoints
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace ClearingAndReallocation
open Finset
variable {I K : Type} [Fintype I] [Fintype K]

def incoming (P : I → I → ℝ) (u : I → ℝ) (i : I) := ∑ j, P j i * u j

omit [Fintype I] in
theorem ordered_eq {s : Finset I} {x y : I → ℝ}
    (h : ∀ i ∈ s, x i ≤ y i) (e : ∑ i ∈ s, x i = ∑ i ∈ s, y i) :
    ∀ i ∈ s, x i = y i := by
  intro i hi
  exact (h i hi).eq_or_lt.resolve_right fun hlt =>
    (ne_of_lt (sum_lt_sum h ⟨i, hi, hlt⟩)) e

def share (v a T : ℝ) := if T = 0 then 0 else v * a / T

theorem share_sum {a : I → ℝ} {v T : ℝ} (ha : ∑ i, a i = T)
    (hz : T = 0 → v = 0) : ∑ i, share v (a i) T = v := by
  by_cases h : T = 0
  · simp [share, h, hz h]
  simp only [share, if_neg h, div_eq_mul_inv, ← sum_mul, ← mul_sum, ha, mul_assoc, mul_inv_cancel₀ h, mul_one]

theorem coord_le {a : I → ℝ} (h : ∀ i, 0 ≤ a i) (i : I) :
    a i ≤ ∑ j, a j := single_le_sum (fun j _ => h j) (mem_univ i)

theorem share_bounds {v a T : ℝ} (hv : 0 ≤ v) (ha : 0 ≤ a) (ht : v ≤ T) :
    0 ≤ share v a T ∧ share v a T ≤ a := by
  unfold share
  split
  · exact ⟨le_rfl, ha⟩
  · have hp : 0 < T := lt_of_le_of_ne (hv.trans ht) (Ne.symm ‹T ≠ 0›)
    exact ⟨by positivity, (div_le_iff₀ hp).2 (by nlinarith)⟩

structure Net (I : Type) [Fintype I] where
  P : I → I → ℝ
  l : I → ℝ
  b : I → ℝ
  X : I → ℝ
  W : I → ℝ
  pos : ∀ i j, 0 ≤ P i j
  cap : ∀ i, 0 ≤ l i
  base : ∀ i, 0 ≤ b i
  paid : ∀ i, 0 ≤ X i
  cash : X ≤ W
  rows : ∀ i, l i ≠ 0 → ∑ j, P i j = 1
  zero : ∀ i, l i = 0 → ∀ j, P i j = 0
  balance : ∀ i, l i - incoming P l i = b i - X i

def nominal (L : I → I → ℝ) (i : I) := ∑ j, L i j
def routing (L : I → I → ℝ) (i j : I) :=
  if nominal L i = 0 then 0 else L i j / nominal L i

theorem route_mul {L : I → I → ℝ} (h : ∀ i j, 0 ≤ L i j) (i j : I) :
    routing L i j * nominal L i = L i j := by
  unfold routing
  split
  · have a := coord_le (h i) j
    change L i j ≤ nominal L i at a
    rw [zero_mul]
    exact le_antisymm (h i j) (a.trans_eq ‹nominal L i = 0›)
  · exact div_mul_cancel₀ _ ‹nominal L i ≠ 0›

def fromMatrix (L : I → I → ℝ) (b X W : I → ℝ)
    (h : ∀ i j, 0 ≤ L i j) (hb : ∀ i, 0 ≤ b i) (hx : ∀ i, 0 ≤ X i) (hc : X ≤ W)
    (he : ∀ i, nominal L i - ∑ j, L j i = b i - X i) : Net I where
  P := routing L
  l := nominal L
  b := b
  X := X
  W := W
  pos i j := by
    unfold routing
    split
    · exact le_rfl
    · exact div_nonneg (h i j) (sum_nonneg fun k _ => h i k)
  cap i := sum_nonneg fun j _ => h i j
  base := hb
  paid := hx
  cash := hc
  rows i hi := by
    simp only [routing, if_neg hi, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hi
  zero i hi j := by simp [routing, hi]
  balance i := by simpa only [incoming, route_mul h] using he i

structure Book (I K : Type) [Fintype I] [Fintype K] where
  x : I → K → ℝ
  b : I → K → ℝ
  W : I → ℝ
  hx : ∀ i k, 0 ≤ x i k
  hb : ∀ i k, 0 ≤ b i k
  cash : ∀ i, ∑ k, x i k ≤ W i
  col : ∀ k, ∑ i, x i k = ∑ i, b i k

namespace Book
variable (A : Book I K)
def d (k : K) (i : I) := max 0 (A.b i k - A.x i k)
def a (k : K) (i : I) := max 0 (A.x i k - A.b i k)
def T (k : K) := ∑ i, A.d k i
def item (k : K) (i j : I) := share (A.d k i) (A.a k j) (A.T k)
def L (i j : I) := ∑ k, A.item k i j

theorem diff (k : K) (i : I) : A.d k i - A.a k i = A.b i k - A.x i k := by
  unfold d a
  rcases le_total (A.b i k) (A.x i k) with h|h
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h), sub_zero]

theorem totals (k : K) : ∑ i, A.a k i = A.T k := by
  have e := congrArg (fun f : I → ℝ => ∑ i, f i) (funext (A.diff k))
  simp only [sum_sub_distrib, A.col, sub_self] at e
  exact (sub_eq_zero.mp e).symm

theorem d_le (k : K) (i : I) : A.d k i ≤ A.T k :=
  coord_le (a := A.d k) (fun _ => le_max_left _ _) i

theorem zeros (k : K) (h : A.T k = 0) (i : I) : A.d k i = 0 ∧ A.a k i = 0 :=
  ⟨le_antisymm ((A.d_le k i).trans_eq h) (le_max_left _ _),
   le_antisymm ((coord_le (a := A.a k) (fun _ => le_max_left _ _) i).trans_eq
     ((A.totals k).trans h)) (le_max_left _ _)⟩

theorem row (k : K) (i : I) : ∑ j, A.item k i j = A.d k i :=
  share_sum (A.totals k) fun h => (A.zeros k h i).1

theorem column (k : K) (i : I) : ∑ j, A.item k j i = A.a k i := by
  have e := share_sum (a := A.d k) (T := A.T k) (v := A.a k i) rfl
    (fun h => (A.zeros k h i).2)
  simpa only [item, share, mul_comm (A.a k i)] using e

theorem diag (i : I) : A.L i i = 0 := by
  apply sum_eq_zero
  intro k _
  rcases le_total (A.b i k) (A.x i k) with h|h
  · simp [item, share, d, max_eq_left (sub_nonpos.mpr h)]
  · simp [item, share, a, max_eq_left (sub_nonpos.mpr h)]

theorem rows (i : I) : nominal A.L i = ∑ k, A.d k i := by
  unfold nominal L
  rw [sum_comm]
  simp only [A.row]

theorem balance (i : I) :
    nominal A.L i - ∑ j, A.L j i = ∑ k, A.b i k - ∑ k, A.x i k := by
  rw [A.rows]
  unfold L
  rw [sum_comm (f := fun j k => A.item k j i)]
  simp only [A.column, ← sum_sub_distrib, A.diff]

theorem uniform_bound : ∑ i, nominal A.L i = ∑ k, A.T k ∧
    ∑ k, A.T k ≤ ∑ k, ∑ i, A.x i k := by
  constructor
  · simp only [A.rows, T]
    rw [sum_comm]
  · apply sum_le_sum
    intro k _
    rw [A.col]
    exact sum_le_sum fun i _ => max_le (A.hb i k) (sub_le_self _ (A.hx i k))

def network : Net I := fromMatrix A.L (fun i => ∑ k, A.b i k)
  (fun i => ∑ k, A.x i k) A.W
  (fun i _ => sum_nonneg fun k _ =>
    (share_bounds (le_max_left _ _) (le_max_left _ _) (A.d_le k i)).1)
  (fun i => sum_nonneg fun k _ => A.hb i k) (fun i => sum_nonneg fun k _ => A.hx i k) A.cash A.balance
end Book


theorem sub_min (x y z : ℝ) : x - min y z = max (x-y) (x-z) := by
  rcases le_total y z with h|h
  · rw [min_eq_left h, max_eq_left (sub_le_sub_left h _)]
  · rw [min_eq_right h, max_eq_right (sub_le_sub_left h _)]

theorem sub_max (x y z : ℝ) : x - max y z = min (x-y) (x-z) := by
  rcases le_total y z with h|h
  · rw [max_eq_right h, min_eq_right (sub_le_sub_left h _)]
  · rw [max_eq_left h, min_eq_left (sub_le_sub_left h _)]

namespace Net
variable (N : Net I)

def q (i : I) := N.b i - N.W i
def e (i : I) := N.W i - N.X i
def pay (p : I → ℝ) (i : I) := min (N.l i) (N.e i + incoming N.P p i)
def loss (u : I → ℝ) (i : I) := max 0 (N.q i + incoming N.P u i)
def equity (p : I → ℝ) (i : I) := N.e i + incoming N.P p i - p i
def burden (p : I → ℝ) (i : I) := N.X i + p i - incoming N.P p i
def within (p : I → ℝ) := ∀ i, 0 ≤ p i ∧ p i ≤ N.l i
def Root (p : I → ℝ) := N.within p ∧ N.pay p = p
def Unpaid (u : I → ℝ) := N.within u ∧ N.loss u = u

theorem inc_mono : Monotone (incoming N.P) :=
  fun _ _ h i => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (N.pos j i)

theorem inc_pos {p : I → ℝ} (h : N.within p) (i : I) : 0 ≤ incoming N.P p i :=
  sum_nonneg fun j _ => mul_nonneg (N.pos j i) (h j).1

theorem pay_self {p : I → ℝ} (h : N.within p) : N.within (N.pay p) :=
  fun i => ⟨le_min (N.cap i) (add_nonneg (sub_nonneg.mpr (N.cash i)) (N.inc_pos h i)),
    min_le_left _ _⟩

theorem pay_mono : Monotone N.pay :=
  fun _ _ h i => min_le_min le_rfl (add_le_add_left (N.inc_mono h i) _)

theorem complement {p : I → ℝ} (h : N.within p) : N.within (N.l - p) :=
  fun i => ⟨sub_nonneg.mpr (h i).2, sub_le_self _ (h i).1⟩

theorem inc_sub (p : I → ℝ) (i : I) :
    incoming N.P (N.l - p) i = incoming N.P N.l i - incoming N.P p i := by
  simp only [incoming, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem conjugate (p : I → ℝ) : N.loss (N.l - p) = N.l - N.pay p := by
  funext i
  simp only [loss, q, N.inc_sub, Pi.sub_apply, pay, e]
  rw [sub_min, sub_self]
  congr 1
  linarith [N.balance i]

theorem loss_self {u : I → ℝ} (h : N.within u) : N.within (N.loss u) := by
  have a := N.complement (N.pay_self (N.complement h))
  rwa [← N.conjugate, sub_sub_cancel] at a

theorem loss_mono : Monotone N.loss :=
  fun _ _ h i => max_le_max le_rfl (add_le_add_left (N.inc_mono h i) _)

theorem duality (p : I → ℝ) : N.Root p ↔ N.Unpaid (N.l - p) := by
  simp only [Root, Unpaid, N.conjugate, sub_right_inj]
  exact and_congr_left' ⟨N.complement, fun h => by
    simpa only [sub_sub_cancel] using N.complement h⟩

theorem reverse (p r : I → ℝ) : N.l - p ≤ N.l - r ↔ r ≤ p :=
  ⟨fun h i => (sub_le_sub_iff_left _).mp (h i),
   fun h i => sub_le_sub_left (h i) _⟩

abbrev Box := ∀ i, Set.Icc (0 : ℝ) (N.l i)
instance boxFact (i : I) : Fact ((0 : ℝ) ≤ N.l i) := ⟨N.cap i⟩
def readBox (p : N.Box) : I → ℝ := fun i => (p i).val
def pack (p : I → ℝ) (h : N.within p) : N.Box := fun i => ⟨p i, h i⟩
def F : N.Box →o N.Box where
  toFun p := N.pack _ (N.pay_self (p := N.readBox p) fun i => (p i).property)
  monotone' _ _ h := N.pay_mono (show N.readBox _ ≤ N.readBox _ from h)

theorem fixed_iff (p : N.Box) : N.F p = p ↔ N.Root (N.readBox p) := by
  constructor
  · intro h
    exact ⟨fun i => (p i).property, congrArg N.readBox h⟩
  · intro h
    exact funext fun i => Subtype.ext (congrFun h.2 i)

abbrev Roots := Function.fixedPoints N.F

def rootLattice : CompleteLattice N.Roots := inferInstance

def least := N.readBox N.F.lfp
def greatest := N.readBox N.F.gfp
theorem least_root : N.Root N.least := (N.fixed_iff _).mp N.F.map_lfp
theorem greatest_root : N.Root N.greatest := (N.fixed_iff _).mp N.F.map_gfp

theorem sandwich {p : I → ℝ} (hp : N.Root p) : N.least ≤ p ∧ p ≤ N.greatest := by
  have h := (N.fixed_iff (N.pack p hp.1)).mpr hp
  exact ⟨N.F.lfp_le_fixed h, N.F.le_gfp h.ge⟩

theorem least_unpaid : N.Unpaid (N.l - N.greatest) ∧
    ∀ u, N.Unpaid u → N.l - N.greatest ≤ u := by
  refine ⟨(N.duality _).mp N.greatest_root, fun u hu => ?_⟩
  have h := (N.duality (N.l - u)).mpr (by simpa using hu)
  simpa using (N.reverse N.greatest (N.l - u)).mpr (N.sandwich h).2

theorem flows {p : I → ℝ} (h : N.within p) :
    ∑ i, incoming N.P p i = ∑ i, p i := by
  unfold incoming
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases hz : N.l i = 0
  · have hp := le_antisymm ((h i).2.trans_eq hz) (h i).1
    simp [hp]
  rw [← sum_mul, N.rows i hz, one_mul]

theorem equity_total {p : I → ℝ} (hp : N.Root p) :
    ∑ i, N.equity p i = ∑ i, N.e i := by
  simp only [equity, sum_sub_distrib, sum_add_distrib, N.flows hp.1, add_sub_cancel_right]

theorem equity_formula {p : I → ℝ} (hp : N.Root p) (i : I) :
    N.equity p i = max (N.e i + incoming N.P p i - N.l i) 0 := by
  unfold equity
  conv_lhs => rhs; rw [← hp.2]
  rw [pay, sub_min, sub_self]

theorem equity_unique {p : I → ℝ} (hp : N.Root p) : N.equity N.least = N.equity p := by
  have h : ∀ i ∈ (univ : Finset I), N.equity N.least i ≤ N.equity p i := by
    intro i _
    rw [N.equity_formula N.least_root, N.equity_formula hp]
    exact max_le_max (sub_le_sub (add_le_add le_rfl (N.inc_mono (N.sandwich hp).1 i)) le_rfl) le_rfl
  exact funext fun i => ordered_eq h ((N.equity_total N.least_root).trans
    (N.equity_total hp).symm) i (mem_univ i)

theorem net_equity (p : I → ℝ) (i : I) : N.burden p i = N.W i - N.equity p i := by
  unfold burden equity e
  ring

theorem unique {p r : I → ℝ} (hp : N.Root p) (hr : N.Root r) : N.burden p = N.burden r := by
  funext i
  rw [N.net_equity, N.net_equity, ← N.equity_unique hp, ← N.equity_unique hr]

theorem total {p : I → ℝ} (hp : N.Root p) : ∑ i, N.burden p i = ∑ i, N.X i := by
  simp only [burden, sum_sub_distrib, sum_add_distrib, N.flows hp.1, add_sub_cancel_right]

theorem net_loss (u : I → ℝ) (i : I) :
    N.burden (N.l - u) i = N.b i + incoming N.P u i - u i := by
  rw [burden, N.inc_sub, Pi.sub_apply]
  linarith [N.balance i]

theorem net_min {u : I → ℝ} (hu : N.Unpaid u) (i : I) :
    N.burden (N.l - u) i = min (N.W i) (N.b i + incoming N.P u i) := by
  rw [N.net_loss]
  conv_lhs => rhs; rw [← hu.2]
  rw [loss, q, sub_max, sub_zero, min_comm]
  congr 1
  ring

theorem bounds {p : I → ℝ} (hp : N.Root p) (i : I) :
    0 ≤ N.burden p i ∧ N.burden p i ≤ N.W i := by
  have hu := (N.duality _).mp hp
  have he := N.net_min hu i
  rw [sub_sub_cancel] at he
  rw [he]
  have hw : 0 ≤ N.W i := (N.paid i).trans (N.cash i)
  exact ⟨le_min hw (add_nonneg (N.base i) (N.inc_pos hu.1 i)), min_le_left _ _⟩

theorem no_shortage {p : I → ℝ} (hp : N.Root p) : N.burden p = N.b ↔ N.b ≤ N.W := by
  constructor
  · intro h i
    rw [← h]
    exact (N.bounds hp i).2
  · intro h
    have hz : N.Unpaid 0 := by
      refine ⟨fun i => ⟨le_rfl, N.cap i⟩, ?_⟩
      funext i
      simp [loss, q, incoming, max_eq_left (sub_nonpos.mpr (h i))]
    have hr := (N.duality N.l).mpr (by simpa using hz)
    rw [N.unique hp hr]
    funext i
    unfold burden
    linarith [N.balance i]

end Net


namespace Water
variable (r m : I → ℝ)
def fill (t : ℝ) (i : I) := min (m i) (t * r i)
def level (s : Finset I) (V : ℝ) := V / ∑ i ∈ s, r i
def locked (s : Finset I) (V : ℝ) := s.filter fun i => m i ≤ level r s V * r i
def rest (s : Finset I) (V : ℝ) := s.filter fun i => ¬ m i ≤ level r s V * r i
def residual (s : Finset I) (V : ℝ) := V - ∑ i ∈ locked r m s V, m i

/-- Each step deletes exactly the entire weakly capped batch. -/
inductive Runs : Finset I → ℝ → ℝ → Prop
  | empty (t : ℝ) (ht : 0 ≤ t) : Runs ∅ 0 t
  | stop (s : Finset I) (V : ℝ) (hs : s.Nonempty) (hv : 0 ≤ V)
      (hl : locked r m s V = ∅) : Runs s V (level r s V)
  | step (s : Finset I) (V t : ℝ) (hs : (locked r m s V).Nonempty)
      (hv : 0 ≤ V) (ht : level r s V ≤ t)
      (next : Runs (rest r m s V) (residual r m s V) t) : Runs s V t

variable {r m}
omit [Fintype I] in
theorem partition (r m : I → ℝ) (s : Finset I) (V : ℝ) (f : I → ℝ) :
    ∑ i ∈ locked r m s V, f i + ∑ i ∈ rest r m s V, f i = ∑ i ∈ s, f i :=
  sum_filter_add_sum_filter_not _ _ _

omit [Fintype I] in
theorem weights (hr : ∀ i, 0 < r i) {s : Finset I} (hs : s.Nonempty) :
    0 < ∑ i ∈ s, r i := sum_pos (fun i _ => hr i) hs

omit [Fintype I] in
theorem paid_at_level (hr : ∀ i, 0 < r i) {s : Finset I} (hs : s.Nonempty) (V : ℝ) :
    ∑ i ∈ s, level r s V * r i = V := by
  rw [← mul_sum, level, div_mul_cancel₀ _ (weights hr hs).ne']

omit [Fintype I] in
theorem sound (hr : ∀ i, 0 < r i) {s : Finset I} {V t : ℝ} (run : Runs r m s V t) :
    0 ≤ t ∧ ∑ i ∈ s, fill r m t i = V := by
  induction run with
  | empty t ht => exact ⟨ht, sum_empty⟩
  | stop s V hs hv hl =>
    refine ⟨div_nonneg hv (weights hr hs).le, ?_⟩
    refine Eq.trans (sum_congr rfl ?_) (paid_at_level hr hs V)
    intro i hi
    apply min_eq_right
    by_contra! h
    have hmem : i ∈ locked r m s V := mem_filter.mpr ⟨hi,h.le⟩
    rw [hl] at hmem
    simp at hmem
  | step s V t hs hv ht next ih =>
    refine ⟨ih.1, ?_⟩
    rw [← partition r m s V, ih.2, residual]
    have he : ∀ i ∈ locked r m s V, fill r m t i = m i := by
      intro i hi
      exact min_eq_left ((mem_filter.mp hi).2.trans (mul_le_mul_of_nonneg_right ht (hr i).le))
    rw [sum_congr rfl he, add_sub_cancel]

omit [Fintype I] in
theorem terminate (hr : ∀ i, 0 < r i) (s : Finset I)
    (V : ℝ) (hv : 0 ≤ V) (hc : V ≤ ∑ i ∈ s, m i) :
    ∃ t, Runs r m s V t ∧ level r s V ≤ t := by
  induction s using Finset.strongInductionOn generalizing V with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hz|hs
    · subst s
      rw [sum_empty] at hc
      obtain rfl := le_antisymm hc hv
      exact ⟨0, Runs.empty _ le_rfl, by simp [level]⟩
    rcases (locked r m s V).eq_empty_or_nonempty with hz|hl
    · exact ⟨_, Runs.stop s V hs hv hz, le_rfl⟩
    have h0 : 0 ≤ level r s V := div_nonneg hv (weights hr hs).le
    have a := partition r m s V (fun i => level r s V * r i)
    rw [paid_at_level hr hs, ← mul_sum (rest r m s V)] at a
    have b : ∑ i ∈ locked r m s V, m i ≤ ∑ i ∈ locked r m s V, level r s V * r i :=
      sum_le_sum fun _ hi => (mem_filter.mp hi).2
    have hinc : level r s V * ∑ i ∈ rest r m s V, r i ≤ residual r m s V := by
      unfold residual
      linarith
    have hv' := le_trans (mul_nonneg h0 (sum_nonneg fun i _ => (hr i).le)) hinc
    have hc' : residual r m s V ≤ ∑ i ∈ rest r m s V, m i := by
      unfold residual
      linarith [partition r m s V m]
    rcases (rest r m s V).eq_empty_or_nonempty with he|hn
    · rw [he, sum_empty] at hc'
      refine ⟨_, Runs.step s V _ hl hv le_rfl ?_, le_rfl⟩
      rw [he, le_antisymm hc' hv']
      exact Runs.empty _ h0
    have hstrict : rest r m s V ⊂ s := by
      refine ⟨filter_subset _ _, ?_⟩
      intro h
      obtain ⟨i, hi⟩ := hl
      exact (mem_filter.mp (h (mem_filter.mp hi).1)).2 (mem_filter.mp hi).2
    obtain ⟨t, ht, ht'⟩ := ih _ hstrict _ hv' hc'
    have hle := ((le_div_iff₀ (weights hr hn)).mpr hinc).trans ht'
    exact ⟨t, Runs.step s V t hl hv hle ht, hle⟩

def Solution (r m : I → ℝ) (V : ℝ) (y : I → ℝ) :=
  ∃ t, 0 ≤ t ∧ y = fill r m t ∧ ∑ i, y i = V

theorem exists_solution (hr : ∀ i, 0 < r i) (_hm : ∀ i, 0 ≤ m i) {V : ℝ}
    (hv : 0 ≤ V) (hc : V ≤ ∑ i, m i) : ∃ y, Solution r m V y := by
  obtain ⟨t, run, _⟩ := terminate (m := m) hr univ V hv hc
  exact ⟨_, t, (sound hr run).1, rfl, (sound hr run).2⟩

theorem unique (hr : ∀ i, 0 < r i) {V : ℝ} {x y : I → ℝ}
    (hx : Solution r m V x) (hy : Solution r m V y) : x = y := by
  obtain ⟨t, _, rfl, he⟩ := hx
  obtain ⟨u, _, rfl, hf⟩ := hy
  have mono : Monotone (fill r m) := fun _ _ h i =>
    min_le_min le_rfl (mul_le_mul_of_nonneg_right h (hr i).le)
  rcases le_total t u with h|h
  · exact funext fun i => ordered_eq (fun j _ => mono h j) (he.trans hf.symm) i (mem_univ i)
  · exact (funext fun i => ordered_eq (fun j _ => mono h j) (hf.trans he.symm) i (mem_univ i)).symm

theorem cap_gap {y : I → ℝ} (hy : y ≤ m) (V : ℝ) :
    V - ∑ i, m i ≤ V - ∑ i, y i :=
  sub_le_sub_left (sum_le_sum fun i _ => hy i) _

theorem feasible_iff (hr : ∀ i, 0 < r i) (hm : ∀ i, 0 ≤ m i) (V : ℝ) :
    (∃ y, Solution r m V y) ↔ 0 ≤ V ∧ V ≤ ∑ i, m i := by
  refine ⟨?_, fun h => exists_solution hr hm h.1 h.2⟩
  rintro ⟨_, t, ht, rfl, rfl⟩
  exact ⟨sum_nonneg fun i _ => le_min (hm i) (mul_nonneg ht (hr i).le),
    sum_le_sum fun _ _ => min_le_left _ _⟩

theorem no_participants [IsEmpty I] (hr : ∀ i, 0 < r i) (hm : ∀ i, 0 ≤ m i) (V : ℝ) :
    (∃ y, Solution r m V y) ↔ V = 0 := by
  rw [feasible_iff hr hm]
  simp [le_antisymm_iff, and_comm]

omit [Fintype I] in
theorem reserve {M y : I → K → ℝ} {W : I → ℝ} (hm : ∀ i k, y i k ≤ M i k)
    (hw : ∀ i, ∑ k, M i k ≤ W i) (i : I) : ∑ k, y i k ≤ W i :=
  (sum_le_sum fun k _ => hm i k).trans (hw i)


section Pieces
variable [DecidableEq I]

/-- Affine branch indexed by the saturated set. On the full branch the
    sum of the breakpoints is a convenient (not necessarily least) level. -/
def theta (r : I → ℝ) (M : Finset I) (m : I → ℝ) (V : ℝ) :=
  if Mᶜ = ∅ then ∑ i, m i / r i else (V - ∑ i ∈ M, m i) / ∑ i ∈ Mᶜ, r i

def piece (r : I → ℝ) (M : Finset I) (m : I → ℝ) (V : ℝ) (i : I) :=
  if i ∈ M then m i else theta r M m V * r i

def Accept (r : I → ℝ) (M : Finset I) (m : I → ℝ) (V : ℝ) :=
  0 ≤ theta r M m V ∧ piece r M m V = fill r m (theta r M m V) ∧
    ∑ i, piece r M m V i = V

theorem branch_sound {M : Finset I} {V : ℝ} (h : Accept r M m V) :
    Solution r m V (piece r M m V) := ⟨_, h.1, h.2⟩

theorem cover (hr : ∀ i, 0 < r i) (hm : ∀ i, 0 ≤ m i)
    {V : ℝ} {y : I → ℝ} (hy : Solution r m V y) : ∃ M, Accept r M m V := by
  obtain ⟨t, ht, rfl, hv⟩ := hy
  let M := univ.filter fun i => m i ≤ t * r i
  have mem (i : I) : i ∈ M ↔ m i ≤ t * r i := by simp [M]
  have left : ∀ i ∈ M, fill r m t i = m i := fun i h => min_eq_left ((mem i).mp h)
  have right : ∀ i ∈ Mᶜ, fill r m t i = t * r i := by
    intro i hi
    exact min_eq_right (le_of_not_ge (mt (mem i).mpr (mem_compl.mp hi)))
  refine ⟨M, ?_⟩
  rcases (Mᶜ : Finset I).eq_empty_or_nonempty with hz|hn
  · have all (i : I) : i ∈ M := by
      by_contra h
      have hi := mem_compl.mpr h
      simp [hz] at hi
    have hp (i : I) : 0 ≤ m i / r i := div_nonneg (hm i) (hr i).le
    have ge (i : I) : m i ≤ theta r M m V * r i := by
      rw [theta, if_pos hz]
      exact (div_le_iff₀ (hr i)).mp (coord_le hp i)
    refine ⟨by rw [theta, if_pos hz]; exact sum_nonneg fun i _ => hp i, ?_, ?_⟩
    · funext i
      rw [piece, if_pos (all i), fill, min_eq_left (ge i)]
    · refine Eq.trans (sum_congr rfl ?_) hv
      intro i _
      rw [piece, if_pos (all i), left i (all i)]
  · have htheta : theta r M m V = t := by
      rw [theta, if_neg hn.ne_empty, div_eq_iff (weights hr hn).ne']
      rw [← sum_add_sum_compl M, sum_congr rfl left, sum_congr rfl right, ← mul_sum] at hv
      linarith
    have e : piece r M m V = fill r m t := by
      funext i
      rw [piece, htheta]
      split
      · exact (left _ ‹i ∈ M›).symm
      · exact (right _ (mem_compl.mpr ‹i ∉ M›)).symm
    unfold Accept
    rw [htheta, e]
    exact ⟨ht, rfl, hv⟩

theorem continuous_solution {D : Type} [TopologicalSpace D] {c y : D → I → ℝ} {v : D → ℝ}
    (hr : ∀ i, 0 < r i) (hm : ∀ x i, 0 ≤ c x i)
    (hc : ∀ i, Continuous fun x => c x i) (hv : Continuous v)
    (hy : ∀ x, Solution r (c x) (v x) (y x)) : Continuous y := by
  let S (M : Finset I) := {x | Accept r M (c x) (v x)}
  have ht (M : Finset I) : Continuous fun x => theta r M (c x) (v x) := by
    unfold theta
    by_cases h : Mᶜ = ∅
    · simp only [if_pos h, div_eq_mul_inv]
      exact continuous_finset_sum _ fun i _ => (hc i).mul continuous_const
    · simp only [if_neg h, div_eq_mul_inv]
      exact (hv.sub (continuous_finset_sum _ fun i _ => hc i)).mul continuous_const
  have hp (M : Finset I) (i : I) : Continuous fun x => piece r M (c x) (v x) i := by
    by_cases h : i ∈ M
    · simpa only [piece, if_pos h] using hc i
    · simpa only [piece, if_neg h] using (ht M).mul (continuous_const (y := r i))
  apply (locallyFinite_of_finite S).continuous
  · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (cover hr (hm x) (hy x))
  · intro M
    exact (isClosed_le continuous_const (ht M)).inter
      ((isClosed_eq (continuous_pi (hp M)) (continuous_pi fun i =>
        (hc i).min ((ht M).mul continuous_const))).inter
       (isClosed_eq (continuous_finset_sum _ fun i _ => hp M i) hv))
  · intro M
    apply (continuous_pi (hp M)).continuousOn.congr
    exact fun x hx => unique hr (hy x) (branch_sound hx)
end Pieces
end Water


/-- Fixed preprocessor output as an explicit unknown, with induced order. -/
def jointIso {D R : Type} [Preorder D] [Preorder R] (a : D) :
    {z : D × R // z.1 = a} ≃o R where
  toFun z := z.val.2
  invFun p := ⟨(a,p), rfl⟩
  left_inv z := Subtype.ext (Prod.ext z.property.symm rfl)
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    change x.val.2 ≤ y.val.2 ↔ x.val.1 ≤ y.val.1 ∧ x.val.2 ≤ y.val.2
    rw [x.property, y.property]
    simp

namespace Net
def shift (N : Net I) (u : I → ℝ) (i : I) := incoming N.P u i - u i

theorem k0 {D : Type} (N : D → Net I) (u : D → I → ℝ) :
    (∀ x y, (N x).burden ((N x).l - u x) = (N y).burden ((N y).l - u y)) ↔
    (∀ x y, (N x).b - (N y).b = (N y).shift (u y) - (N x).shift (u x)) := by
  simp only [funext_iff, net_loss, Pi.sub_apply, shift]
  constructor <;> intro h x y i <;> linarith [h x y i]

theorem k1 (N M : Net I) {p v : I → ℝ} (hp : N.Root p) (hv : M.Root v)
    (hb : N.b = M.b) (hn : N.b ≤ N.W) (hm : M.b ≤ M.W) : N.burden p = M.burden v := by
  rw [(N.no_shortage hp).mpr hn, (M.no_shortage hv).mpr hm, hb]
end Net

namespace Book
variable (A : Book I K)

theorem total {p : I → ℝ} (h : A.network.Root p) :
    ∑ i, A.network.burden p i = ∑ k, ∑ i, A.x i k := by
  rw [A.network.total h]
  exact sum_comm

theorem isolated (C : Book I K) {p v : I → ℝ} (hp : A.network.Root p)
    (hv : C.network.Root v) {r M : K → I → ℝ} {V : K → ℝ}
    (hr : ∀ k i, 0 < r k i)
    (ha : ∀ k, Water.Solution (r k) (M k) (V k) (fun i => A.b i k))
    (hc : ∀ k, Water.Solution (r k) (M k) (V k) (fun i => C.b i k))
    (hw : ∀ i, ∑ k, M k i ≤ A.W i) (hw' : ∀ i, ∑ k, M k i ≤ C.W i) :
    A.network.burden p = C.network.burden v := by
  have he : A.b = C.b := funext fun i => funext fun k =>
    congrFun (Water.unique (hr k) (ha k) (hc k)) i
  have hle (i : I) : ∑ k, A.b i k ≤ ∑ k, M k i := by
    apply sum_le_sum
    intro k _
    obtain ⟨t, _, h, _⟩ := ha k
    exact (congrFun h i).le.trans (min_le_left _ _)
  have hb : A.network.b = C.network.b := by
    change (fun i => ∑ k, A.b i k) = (fun i => ∑ k, C.b i k)
    rw [he]
  apply Net.k1 _ _ hp hv hb (fun i => (hle i).trans (hw i))
  rw [← hb]
  exact fun i => (hle i).trans (hw' i)

variable (o : I)
def estate := A.W o - ∑ k, A.x o k
def debt := ∑ k, A.d k o
def partialPay (k : K) :=
  if A.debt o = 0 then 0 else A.d k o * min 1 (A.estate o / A.debt o)
def Valid (v : K → ℝ) :=
  (∀ k, 0 ≤ v k ∧ v k ≤ A.d k o) ∧ ∑ k, v k ≤ A.estate o

theorem debt_nonneg : 0 ≤ A.debt o := sum_nonneg fun _ _ => le_max_left _ _

theorem pro_rata : A.Valid o (A.partialPay o) ∧
    ∑ k, A.partialPay o k = min (A.debt o) (A.estate o) := by
  have he : 0 ≤ A.estate o := sub_nonneg.mpr (A.cash o)
  have hd := A.debt_nonneg o
  have e : ∑ k, A.partialPay o k = min (A.debt o) (A.estate o) := by
    by_cases h : A.debt o = 0
    · simp [partialPay, h, min_eq_left he]
    simp only [partialPay, if_neg h, ← sum_mul]
    change A.debt o * _ = _
    rw [mul_min_of_nonneg _ _ hd, mul_one, mul_div_cancel₀ _ h]
  refine ⟨⟨?_, e.le.trans (min_le_right _ _)⟩, e⟩
  intro k
  have hk : 0 ≤ A.d k o := le_max_left _ _
  unfold partialPay
  split
  · exact ⟨le_rfl, hk⟩
  · exact ⟨mul_nonneg hk (le_min zero_le_one (div_nonneg he hd)),
      mul_le_of_le_one_right hk (min_le_left _ _)⟩

variable {o : I} {v : K → ℝ}
def rebate (v : K → ℝ) (i : I) (k : K) := share (v k) (A.a k i) (A.T k)

theorem rebate_bounds (h : A.Valid o v) (i : I) (k : K) :
    0 ≤ A.rebate v i k ∧ A.rebate v i k ≤ A.a k i :=
  share_bounds (h.1 k).1 (le_max_left _ _) ((h.1 k).2.trans (A.d_le k o))

theorem rebate_sum (h : A.Valid o v) (k : K) : ∑ i, A.rebate v i k = v k :=
  share_sum (A.totals k) fun hz =>
    le_antisymm ((h.1 k).2.trans_eq (A.zeros k hz o).1) (h.1 k).1

variable [DecidableEq I]
def update (o : I) (v : K → ℝ) (i : I) (k : K) :=
  A.x i k + (if i = o then v k else 0) - A.rebate v i k
def failed (o : I) (v : K → ℝ) (k : K) := A.d k o - v k

theorem update_col (h : A.Valid o v) (k : K) :
    ∑ i, A.update o v i k = ∑ i, A.x i k := by
  simp [update, sum_sub_distrib, sum_add_distrib, A.rebate_sum h]

theorem update_nonneg (h : A.Valid o v) (i : I) (k : K) : 0 ≤ A.update o v i k := by
  have ha : A.a k i ≤ A.x i k := max_le (A.hx i k) (sub_le_self _ (A.hb i k))
  exact sub_nonneg.mpr (((A.rebate_bounds h i k).2.trans ha).trans (le_add_of_nonneg_right
    (by split; exact (h.1 k).1; exact le_rfl)))

theorem update_cash (h : A.Valid o v) (i : I) : ∑ k, A.update o v i k ≤ A.W i := by
  have hr : 0 ≤ ∑ k, A.rebate v i k := sum_nonneg fun k _ => (A.rebate_bounds h i k).1
  simp only [update, sum_sub_distrib, sum_add_distrib]
  by_cases hi : i = o
  · subst i
    simp only [if_true]
    have hs := h.2
    unfold estate at hs
    linarith
  · simp only [if_neg hi, sum_const_zero, add_zero]
    exact (sub_le_self _ hr).trans (A.cash i)

theorem freeze (h : A.Valid o v) (ho : ∀ k, A.x o k ≤ A.b o k) (k : K) :
    A.update o v o k = A.b o k - A.failed o v k ∧
    0 ≤ A.failed o v k ∧ A.failed o v k ≤ A.b o k := by
  have ha : A.a k o = 0 := max_eq_left (sub_nonpos.mpr (ho k))
  have hz : A.rebate v o k = 0 := by
    have hb := A.rebate_bounds h o k
    exact le_antisymm (hb.2.trans_eq ha) hb.1
  refine ⟨?_, sub_nonneg.mpr (h.1 k).2, (sub_le_self _ (h.1 k).1).trans
    (max_le (A.hb o k) (sub_le_self _ (A.hx o k)))⟩
  rw [update, if_pos rfl, hz, failed, d, max_eq_right (sub_nonneg.mpr (ho k))]
  ring

theorem other_cash (hi : i ≠ o) (v : K → ℝ) :
    A.W i - ∑ k, A.update o v i k = A.W i - ∑ k, A.x i k + ∑ k, A.rebate v i k := by
  simp only [update, if_neg hi, add_zero, sum_sub_distrib]
  ring

/-- Certified or proportional first settlement; y records only the redistribution. -/
def close (h : A.Valid o v) (ho : ∀ k, A.x o k ≤ A.b o k)
    (y : I → K → ℝ) (hy : ∀ i k, 0 ≤ y i k) (hs : ∀ k, ∑ i, y i k = A.failed o v k) :
    Book I K where
  x := A.update o v
  b i k := A.b i k - (if i = o then A.failed o v k else 0) + y i k
  W := A.W
  hx := A.update_nonneg h
  hb i k := by
    apply add_nonneg _ (hy i k)
    apply sub_nonneg.mpr
    split
    · subst i
      exact (A.freeze h ho k).2.2
    · exact A.hb i k
  cash := A.update_cash h
  col k := by simp [A.update_col h, A.col, sum_add_distrib, sum_sub_distrib, hs]

theorem no_double (h : A.Valid o v) (ho : ∀ k, A.x o k ≤ A.b o k)
    (y : I → K → ℝ) (hy : ∀ i k, 0 ≤ y i k) (hs : ∀ k, ∑ i, y i k = A.failed o v k)
    (hz : ∀ k, y o k = 0) (k : K) :
    (A.close h ho y hy hs).d k o = 0 ∧ (A.close h ho y hy hs).a k o = 0 := by
  simp [close, d, a, hz, (A.freeze h ho k).1]
end Book


namespace PairExample
def crossed : Book (Fin 2) (Fin 2) where
  x i k := if i = k then 0 else 1
  b i k := if i = k then 1 else 0
  W _ := 1
  hx _ _ := by split <;> norm_num
  hb _ _ := by split <;> norm_num
  cash i := by fin_cases i <;> norm_num [Fin.sum_univ_succ]
  col k := by fin_cases k <;> norm_num [Fin.sum_univ_succ]

theorem crossed_data (i j : Fin 2) :
    crossed.network.l i = 1 ∧ crossed.network.X i = 1 ∧
    crossed.network.P i j = if i = j then 0 else 1 := by
  change nominal crossed.L i = 1 ∧ ∑ k, crossed.x i k = 1 ∧
    routing crossed.L i j = _
  fin_cases i <;> fin_cases j <;>
    norm_num [routing, nominal, Book.L, Book.item, Book.T, Book.d, Book.a, share,
      crossed, Fin.sum_univ_succ, max_def]

theorem multiple (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    crossed.network.Root (fun _ => s) ∧ crossed.network.burden (fun _ => s) = fun _ => 1 := by
  have hP (i j : Fin 2) := (crossed_data i j).2.2
  have hx (i : Fin 2) := (crossed_data i i).2.1
  have hw (i : Fin 2) : crossed.network.W i = 1 := rfl
  have hl (i : Fin 2) := (crossed_data i i).1
  have hf (i : Fin 2) : incoming crossed.network.P (fun _ => s) i = s := by
    fin_cases i <;> norm_num [incoming, Fin.sum_univ_succ, hP]
  refine ⟨⟨fun i => ⟨hs, ht.trans_eq (hl i).symm⟩, ?_⟩, ?_⟩
  · funext i
    simp only [Net.pay, Net.e, hf, hw, hx, hl, sub_self, zero_add, min_eq_right ht]
  · funext i
    simp [Net.burden, hx, hf]

theorem all_roots (p : Fin 2 → ℝ) : crossed.network.Root p ↔
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ p = fun _ => s := by
  constructor
  · intro h
    have e := congrFun h.2 0
    have hP (i j : Fin 2) := (crossed_data i j).2.2
    have hw : crossed.network.W 0 = 1 := rfl
    have h1 : p 1 ≤ 1 := (h.1 1).2.trans_eq (crossed_data 1 1).1
    norm_num [Net.pay, Net.e, hw, (crossed_data 0 0).2.1, (crossed_data 0 0).1,
      incoming, Fin.sum_univ_succ, hP, min_eq_right h1] at e
    refine ⟨p 1, (h.1 1).1, h1, ?_⟩
    funext i
    fin_cases i
    · exact e.symm
    · rfl
  · rintro ⟨s,hs,ht,rfl⟩
    exact (multiple s hs ht).1
end PairExample

namespace Feedback
abbrev Guess := Fin 3 → ℝ
def first (r : Guess) := min (3/4 : ℝ) (r 0)
def second (r : Guess) := min (3/4 : ℝ) (min (r 1) (1 - first r))
def last (r : Guess) := 1 - first r - second r
def paid (r : Guess) : Guess := ![first r, second r, last r]
def W : Guess := ![0,0,1]

variable {r : Guess}
theorem external (hr : 0 ≤ r) :
    0 ≤ first r ∧ first r ≤ 3/4 ∧ first r ≤ r 0 ∧
    0 ≤ second r ∧ second r ≤ 3/4 ∧ second r ≤ r 1 ∧
    0 ≤ last r ∧ last r ≤ 1 ∧ last r = min 1 (min (1 + r 2) (last r)) := by
  have h0 : 0 ≤ first r := le_min (by norm_num) (hr 0)
  have h1 : first r ≤ 3/4 := min_le_left _ _
  have h2 : 0 ≤ second r := le_min (by norm_num) (le_min (hr 1) (by linarith))
  have h3 : second r ≤ 1 - first r := (min_le_right _ _).trans (min_le_right _ _)
  have h4 : last r ≤ 1 := by unfold last; linarith
  have hr2 : 0 ≤ r 2 := hr 2
  exact ⟨h0, h1, min_le_right _ _, h2, min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), sub_nonneg.mpr h3, h4,
    by rw [min_eq_right (show last r ≤ 1 + r 2 by linarith), min_eq_right h4]⟩

def book (hr : 0 ≤ r) : Book (Fin 3) Unit where
  x i _ := paid r i
  b i _ := W i
  W i := W i + r i
  hx i _ := by
    obtain ⟨a,_,_,b,_,_,c,_⟩ := external hr
    fin_cases i
    · exact a
    · exact b
    · exact c
  hb i _ := by fin_cases i <;> norm_num [W]
  cash i := by
    obtain ⟨_,_,a,_,_,b,_,c,_⟩ := external hr
    have d : 0 ≤ r 2 := hr 2
    fin_cases i <;> simp [paid, W] <;> linarith
  col _ := by
    simp [Fin.sum_univ_succ, paid, W, last]

/-- R+ uses just the current resources, not a second round of receipts. -/
def payment (hr : 0 ≤ r) (i : Fin 3) :=
  min ((book hr).network.l i) ((book hr).network.e i)
def receipts (hr : 0 ≤ r) := incoming (book hr).network.P (payment hr)
def Fixed (r : Guess) := ∃ hr : 0 ≤ r, receipts hr = r

theorem all_paid (hr : 0 ≤ r) : payment hr = (book hr).network.l := by
  funext i
  apply min_eq_left
  change nominal (book hr).L i ≤ W i + r i - ∑ k, (book hr).x i k
  rw [(book hr).rows]
  simp only [Fintype.sum_unique, Book.d]
  apply max_le
  · exact sub_nonneg.mpr (by simpa using (book hr).cash i)
  · exact sub_le_sub_right (le_add_of_nonneg_right (show 0 ≤ r i from hr i)) _

theorem formula (hr : 0 ≤ r) : receipts hr = ![first r, second r, 0] := by
  obtain ⟨a,_,_,b,_,_,_,c,_⟩ := external hr
  unfold receipts
  rw [all_paid]
  funext i
  have h := (book hr).network.balance i
  change nominal (book hr).L i - incoming (book hr).network.P (book hr).network.l i =
    (∑ k, (book hr).b i k) - ∑ k, (book hr).x i k at h
  have e : nominal (book hr).L i - ![first r, second r, (0 : ℝ)] i =
      (∑ k, (book hr).b i k) - ∑ k, (book hr).x i k := by
    rw [(book hr).rows]
    simp only [Fintype.sum_unique, Book.d]
    fin_cases i <;> simp [book, W, paid, max_eq_left (neg_nonpos.mpr a),
      max_eq_left (neg_nonpos.mpr b), max_eq_right (sub_nonneg.mpr c)]
  exact sub_right_inj.mp (h.trans e.symm)

theorem triangle : Fixed r ↔ 0 ≤ r ∧ r 2 = 0 ∧ r 0 ≤ 3/4 ∧ r 1 ≤ 3/4 ∧
    r 0 + r 1 ≤ 1 := by
  constructor
  · rintro ⟨hr,h⟩
    rw [formula hr] at h
    have he : first r = r 0 := congrFun h 0
    have hf : second r = r 1 := congrFun h 1
    obtain ⟨_,a,_,_,b,_,c,_⟩ := external hr
    unfold last at c
    exact ⟨hr, (congrFun h 2).symm, he ▸ a, hf ▸ b, by linarith⟩
  · rintro ⟨hr,hz,ha,hb,hc⟩
    refine ⟨hr, ?_⟩
    have h : first r = r 0 := min_eq_right ha
    have e : second r = r 1 := by
      rw [second, h, min_eq_left (show r 1 ≤ 1 - r 0 by linarith), min_eq_right hb]
    rw [formula hr, h, e]
    funext i
    fin_cases i <;> simp [hz]

theorem constant_net (hr : 0 ≤ r) : (book hr).network.burden (payment hr) = W := by
  rw [all_paid]
  funext i
  have h := (book hr).network.balance i
  have e : (book hr).network.b i = W i := by
    change ∑ k, (book hr).b i k = _
    simp [book]
  unfold Net.burden
  linarith

def axisA : Guess := ![3/4,0,0]
def axisC : Guess := ![0,3/4,0]
def high : Guess := ![3/4,3/4,0]

theorem no_upper : Fixed axisA ∧ Fixed axisC ∧
    ¬ ∃ r, Fixed r ∧ axisA ≤ r ∧ axisC ≤ r := by
  have ha : 0 ≤ axisA := by intro i; fin_cases i <;> norm_num [axisA]
  have hc : 0 ≤ axisC := by intro i; fin_cases i <;> norm_num [axisC]
  refine ⟨triangle.mpr ⟨ha, rfl, by norm_num [axisA]⟩, triangle.mpr ⟨hc, rfl, by norm_num [axisC]⟩, ?_⟩
  rintro ⟨r, h, a, c⟩
  have h1 : 3/4 ≤ r 0 := a 0
  have h2 : 3/4 ≤ r 1 := c 1
  linarith [(triangle.mp h).2.2.2.2]

theorem nonmonotone : ∃ (hc : 0 ≤ axisC) (hh : 0 ≤ high),
    axisC ≤ high ∧ receipts hc 1 = 3/4 ∧ receipts hh 1 = 1/4 ∧ ¬ receipts hc ≤ receipts hh := by
  have hc : 0 ≤ axisC := by intro i; fin_cases i <;> norm_num [axisC]
  have hh : 0 ≤ high := by intro i; fin_cases i <;> norm_num [high]
  have h : axisC ≤ high := by intro i; fin_cases i <;> norm_num [high, axisC]
  refine ⟨hc,hh,h,?_⟩
  rw [formula, formula]
  norm_num [second, first, axisC, high, min_def]
  intro e
  have := e 1
  norm_num at this
end Feedback


namespace Net
variable (N : Net I)

theorem fixed_factor {D : Type} [Preorder D] (a : D) :
    Nonempty ({z : D × N.Roots // z.1 = a} ≃o N.Roots) := ⟨jointIso a⟩

theorem complete_roots (s : Set N.Roots) :
    (∃ p, IsLUB s p) ∧ ∃ p, IsGLB s p :=
  ⟨⟨_, isLUB_sSup s⟩, ⟨_, isGLB_sInf s⟩⟩

def unpaidIso : N.Roots ≃o OrderDual {u : I → ℝ // N.Unpaid u} where
  toFun p := OrderDual.toDual ⟨N.l - N.readBox p.val,
    (N.duality _).mp ((N.fixed_iff _).mp p.property)⟩
  invFun u := by
    let v := OrderDual.ofDual u
    have h : N.Root (N.l - v.val) := (N.duality _).mpr (by
      rw [sub_sub_cancel]
      exact v.property)
    exact ⟨N.pack _ h.1, (N.fixed_iff _).mpr h⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    change N.l i - (N.l i - N.readBox p.val i) = _
    rw [sub_sub_cancel]
    rfl
  right_inv u := by
    apply OrderDual.ofDual.injective
    apply Subtype.ext
    exact sub_sub_cancel _ _
  map_rel_iff' := fun {p q} => N.reverse (N.readBox q.val) (N.readBox p.val)

theorem reversed_roots : Nonempty (N.Roots ≃o OrderDual {u : I → ℝ // N.Unpaid u}) :=
  ⟨N.unpaidIso⟩

theorem t2 : ∃ p, N.Root p ∧ ∀ r, N.Root r →
    N.equity r = N.equity p ∧ N.burden r = N.burden p ∧
    (∀ i, 0 ≤ N.burden r i ∧ N.burden r i ≤ N.W i) ∧
    (∑ i, N.burden r i = ∑ i, N.X i) ∧ (N.burden r = N.b ↔ N.b ≤ N.W) :=
  ⟨_, N.least_root, fun _ h => ⟨(N.equity_unique h).symm, N.unique h N.least_root,
      N.bounds h, N.total h, N.no_shortage h⟩⟩
end Net

namespace Water
variable {r m : I → ℝ}

theorem run_iff (hr : ∀ i, 0 < r i) (hm : ∀ i, 0 ≤ m i) {V : ℝ} {y : I → ℝ} :
    Solution r m V y ↔ ∃ t, Runs r m univ V t ∧ y = fill r m t := by
  constructor
  · intro h
    obtain ⟨hv, hc⟩ := (feasible_iff hr hm V).mp ⟨y,h⟩
    obtain ⟨t, ht, _⟩ := terminate (m := m) hr univ V hv hc
    exact ⟨t, ht, unique hr h ⟨t, (sound hr ht).1, rfl, (sound hr ht).2⟩⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t, (sound hr ht).1, rfl, (sound hr ht).2⟩

omit [Fintype I] in
theorem redistribution (hr : ∀ i, 0 < r i) (s : Finset I) (hs : s.Nonempty)
    (V : ℝ) (hn : (rest r m s V).Nonempty) (i : I) :
    level r (rest r m s V) (residual r m s V) * r i - level r s V * r i =
    (∑ j ∈ locked r m s V, (level r s V * r j - m j)) * r i /
      (∑ j ∈ rest r m s V, r j) := by
  have e := partition r m s V (fun j => level r s V * r j)
  rw [paid_at_level hr hs, ← mul_sum (rest r m s V)] at e
  rw [sum_sub_distrib, show (∑ j ∈ locked r m s V, level r s V * r j) =
    V - level r s V * ∑ j ∈ rest r m s V, r j by linarith]
  unfold residual
  unfold level
  field_simp [(weights hr hn).ne']
  ring

theorem affine_piece [DecidableEq I] (r : I → ℝ) (M : Finset I) (m n : I → ℝ)
    (V U a b : ℝ) (i : I) :
    piece r M (fun j => a * m j + b * n j) (a*V + b*U) i =
      a * piece r M m V i + b * piece r M n U i := by
  by_cases hi : i ∈ M
  · simp only [piece, if_pos hi]
  simp only [piece, if_neg hi, theta]
  split
  · simp only [div_eq_mul_inv, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    ring

theorem saturation (hr : ∀ i, 0 < r i) (hm : ∀ i, 0 ≤ m i) :
    Solution r m (∑ i, m i) m := by
  obtain ⟨y, h⟩ := exists_solution hr hm (sum_nonneg fun i _ => hm i) le_rfl
  obtain ⟨t, ht, rfl, he⟩ := h
  have e : fill r m t = m := funext fun i => ordered_eq (x := fill r m t)
    (y := m) (fun _ _ => min_le_left _ _) he i (mem_univ i)
  exact ⟨t, ht, e.symm, rfl⟩

theorem insufficient (hr : ∀ i, 0 < r i) (hm : ∀ i, 0 ≤ m i)
    {V : ℝ} (h : ∑ i, m i < V) :
    (¬ ∃ y, Solution r m V y) ∧
      IsLeast {gap : ℝ | ∃ u y, Solution r m u y ∧ gap = V - u} (V - ∑ i, m i) := by
  refine ⟨fun he => (not_le.mpr h) ((feasible_iff hr hm V).mp he).2,
    ⟨⟨_,_,saturation hr hm,rfl⟩,?_⟩⟩
  rintro _ ⟨u,y,hy,rfl⟩
  exact sub_le_sub_left ((feasible_iff hr hm u).mp ⟨y,hy⟩).2 _

theorem adjustment {b f y : I → ℝ} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ b i)
    (hr : ∀ i, 0 < r i) (hm : ∀ i, 0 ≤ m i) (h : Solution r m (∑ i, f i) y) :
    (∀ i, 0 ≤ b i - f i + y i) ∧ ∑ i, (b i - f i + y i) = ∑ i, b i := by
  obtain ⟨t,ht,rfl,e⟩ := h
  exact ⟨fun i => add_nonneg (sub_nonneg.mpr (hf i).2)
    (le_min (hm i) (mul_nonneg ht (hr i).le)),
    by rw [sum_add_distrib, sum_sub_distrib, e, sub_add_cancel]⟩

theorem single_damage (hr : ∀ i, 0 < r i) {x W : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hw : x ≤ W) : ∃! y, Solution r W (∑ i, x i) y := by
  obtain ⟨y,h⟩ := exists_solution hr (fun i => (hx i).trans (hw i))
    (sum_nonneg fun i _ => hx i) (sum_le_sum fun i _ => hw i)
  exact ⟨y,h,fun _ h' => unique hr h' h⟩
end Water


section Boundary
variable {D : Type} [TopologicalSpace D]

/-- At a vanishing denominator the output is squeezed by that denominator.
    Off it the ordinary continuous formula applies locally. -/
theorem zero_guard {T f g : D → ℝ} (ht : Continuous T)
    (hg : ∀ x, T x ≠ 0 → ContinuousAt g x)
    (he : ∀ x, T x ≠ 0 → f x = g x) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ T x) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : T x = 0
  · have hf := le_antisymm ((hb x).2.trans_eq h) (hb x).1
    unfold ContinuousAt
    rw [hf]
    have hh := ht.continuousAt (x := x)
    unfold ContinuousAt at hh
    rw [h] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun y => (hb y).1) (fun y => (hb y).2)
  · apply (hg x h).congr
    exact (ht.continuousAt.eventually_ne h).mono fun y hy => (he y hy).symm

theorem share_continuous {T v a : D → ℝ} (ht : Continuous T)
    (hv : Continuous v) (ha : Continuous a)
    (hb : ∀ x, 0 ≤ v x ∧ v x ≤ T x) (hc : ∀ x, 0 ≤ a x ∧ a x ≤ T x) :
    Continuous fun x => share (v x) (a x) (T x) := by
  apply zero_guard (g := fun x => v x * a x / T x) ht
  · exact fun _ h => (hv.continuousAt.mul ha.continuousAt).div ht.continuousAt h
  · exact fun x h => if_neg h
  · intro x
    have hp := share_bounds (hb x).1 (hc x).1 (hb x).2
    exact ⟨hp.1,hp.2.trans (hc x).2⟩

theorem partial_continuous {A : D → Book I K} (o : I) (k : K)
    (hd : ∀ j, Continuous fun x => (A x).d j o)
    (he : Continuous fun x => (A x).estate o) :
    Continuous fun x => (A x).partialPay o k := by
  have ht : Continuous fun x => (A x).debt o := continuous_finset_sum _ fun j _ => hd j
  apply zero_guard (g := fun x => (A x).d k o * min 1 ((A x).estate o / (A x).debt o)) ht
  · exact fun _ h => (hd k).continuousAt.mul (continuousAt_const.min
      (he.continuousAt.div ht.continuousAt h))
  · exact fun x h => if_neg h
  · intro x
    have h := ((A x).pro_rata o).1.1 k
    exact ⟨h.1, h.2.trans (coord_le (a := fun j => (A x).d j o) (fun _ => le_max_left _ _) k)⟩
end Boundary

namespace Book
variable [DecidableEq I] (A : Book I K) {o : I} {v : K → ℝ}

omit [DecidableEq I] in
theorem zero_debt (h : A.debt o = 0) (k : K) :
    A.partialPay o k = 0 ∧ A.failed o (A.partialPay o) k = 0 := by
  have e : A.d k o = 0 := le_antisymm
    ((coord_le (a := fun j => A.d j o) (fun _ => le_max_left _ _) k).trans_eq h)
    (le_max_left _ _)
  simp [partialPay, h, failed, e]

omit [DecidableEq I] in
theorem zero_item (h : A.Valid o v) {k : K} (hz : A.T k = 0) (i : I) :
    v k = 0 ∧ A.rebate v i k = 0 :=
  ⟨le_antisymm ((h.1 k).2.trans_eq (A.zeros k hz o).1) (h.1 k).1,
    by simp [rebate, share, hz]⟩

/-- All first-phase receipts and payments cancel exactly once in the final burden. -/
theorem terminal (h : A.Valid o v) (ho : ∀ k, A.x o k ≤ A.b o k)
    (y : I → K → ℝ) (hy : ∀ i k, 0 ≤ y i k) (hs : ∀ k, ∑ i, y i k = A.failed o v k)
    (p : I → ℝ) (i : I) :
    let N := (A.close h ho y hy hs).network
    N.burden p i = ∑ k, A.x i k + (if i = o then ∑ k, v k else 0) -
      ∑ k, A.rebate v i k + p i - incoming N.P p i := by
  let N := (A.close h ho y hy hs).network
  have e : N.X i = ∑ k, A.x i k + (if i = o then ∑ k, v k else 0) -
      ∑ k, A.rebate v i k := by
    change ∑ k, A.update o v i k = _
    by_cases hi : i = o <;> simp [update, hi, sum_add_distrib, sum_sub_distrib]
  exact congrArg (fun z => z + p i - incoming N.P p i) e

/-- Feasible caps with zero cap on the frozen payer generate a valid second book.
    Ineligible outsiders may likewise be assigned zero caps and dummy positive weights. -/
theorem reallocate (h : A.Valid o v) (ho : ∀ k, A.x o k ≤ A.b o k)
    (r m : K → I → ℝ) (hr : ∀ k i, 0 < r k i) (hm : ∀ k i, 0 ≤ m k i)
    (hz : ∀ k, m k o = 0) (hc : ∀ k, A.failed o v k ≤ ∑ i, m k i) :
    ∃ (y : I → K → ℝ) (hy : ∀ i k, 0 ≤ y i k)
      (hs : ∀ k, ∑ i, y i k = A.failed o v k),
      (∀ k, Water.Solution (r k) (m k) (A.failed o v k) (fun i => y i k)) ∧
      (∀ k, y o k = 0) ∧
      (∀ k, (A.close h ho y hy hs).d k o = 0 ∧ (A.close h ho y hy hs).a k o = 0) ∧
      ∃ p, (A.close h ho y hy hs).network.Root p ∧
        ∑ i, (A.close h ho y hy hs).network.burden p i = ∑ k, ∑ i, A.x i k := by
  have ex (k : K) := Water.exists_solution (hr k) (hm k) (A.freeze h ho k).2.1 (hc k)
  choose f hf using ex
  let y (i : I) (k : K) := f k i
  have hb (i : I) (k : K) : 0 ≤ y i k ∧ y i k ≤ m k i := by
    obtain ⟨t,ht,e,_⟩ := hf k
    unfold y
    rw [e]
    exact ⟨le_min (hm k i) (mul_nonneg ht (hr k i).le), min_le_left _ _⟩
  have hy (i : I) (k : K) := (hb i k).1
  have hs (k : K) : ∑ i, y i k = A.failed o v k := by
    obtain ⟨_,_,_,e⟩ := hf k
    exact e
  have he (k : K) := le_antisymm ((hb o k).2.trans_eq (hz k)) (hy o k)
  let C := A.close h ho y hy hs
  refine ⟨y,hy,hs,hf,he,A.no_double h ho y hy hs he,_,C.network.least_root,?_⟩
  rw [C.total C.network.least_root]
  exact sum_congr rfl fun k _ => A.update_col h k
end Book
end ClearingAndReallocation
