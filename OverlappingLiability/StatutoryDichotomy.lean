import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace StatutoryDichotomy
open Finset Filter Topology
variable {I K Y : Type*} [Fintype I] [Fintype K]

def incoming (P : I → I → ℝ) (u : I → ℝ) (i : I) := ∑ j, P j i * u j

def net (b : I → ℝ) (P : I → I → ℝ) (u : I → ℝ) : I → ℝ :=
  b + (incoming P u - u)

/-- (10) holds for any selection, not just the least unpaid root. -/
theorem K0 (b u : Y → I → ℝ) (P : Y → I → I → ℝ) :
    (∀ y z, net (b y) (P y) (u y) = net (b z) (P z) (u z)) ↔
    ∀ y z, b y - b z = (incoming (P z) (u z) - u z) -
      (incoming (P y) (u y) - u y) := by
  apply forall_congr'
  intro y
  apply forall_congr'
  intro z
  rw [sub_eq_sub_iff_add_eq_add, add_comm _ (b z)]
  rfl

def root (b W L : I → ℝ) (P : I → I → ℝ) (u : I → ℝ) :=
  ∀ i, 0 ≤ u i ∧ u i ≤ L i ∧ u i = max (b i - W i + incoming P u i) 0

theorem K1 (b W L : I → ℝ) (P : I → I → ℝ) (hb : b ≤ W) (hl : 0 ≤ L)
    (hp : ∀ i j, 0 ≤ P i j) (hs : ∀ i, ∑ j, P i j ≤ 1) :
    IsLeast {u | root b W L P u} 0 ∧ ∀ u, root b W L P u → net b P u = b := by
  constructor
  · refine ⟨fun i => ?_, fun u hu i => (hu i).1⟩
    simp [incoming, hl i, max_eq_right (sub_nonpos.mpr (hb i)), show 0 ≤ L i from hl i]
  intro u hu
  have le (i : I) : u i ≤ incoming P u i := by
    rw [(hu i).2.2]
    exact max_le (add_le_of_nonpos_left (sub_nonpos.mpr (hb i)))
      (sum_nonneg fun j _ => mul_nonneg (hp j i) (hu j).1)
  have tot : ∑ i, incoming P u i ≤ ∑ i, u i := by
    unfold incoming
    rw [sum_comm]
    exact sum_le_sum fun i _ => by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (hu i).1 (hs i)
  have eq : u = incoming P u := by
    funext i
    exact (sum_eq_sum_iff_of_le (s := univ) (fun j _ => le j)).mp
      (le_antisymm (sum_le_sum fun j _ => le j) tot) i (mem_univ i)
  simp [net, ← eq]

def level (m r : I → ℝ) (s : ℝ) (i : I) := min (m i) (s * r i)

theorem level_unique (m r : I → ℝ) (hr : ∀ i, 0 ≤ r i) (s t : ℝ)
    (h : ∑ i, level m r s i = ∑ i, level m r t i) :
    level m r s = level m r t := by
  have mono : Monotone (level m r) :=
    fun _ _ hst i => min_le_min le_rfl (mul_le_mul_of_nonneg_right hst (hr i))
  funext i
  rcases le_total s t with hst | hst
  · exact (sum_eq_sum_iff_of_le (s := univ) (fun j _ => mono hst j)).mp h i (mem_univ i)
  · exact ((sum_eq_sum_iff_of_le (s := univ) (fun j _ => mono hst j)).mp h.symm i (mem_univ i)).symm

theorem level_exists (m r : I → ℝ) (hm : ∀ i, 0 ≤ m i) (hr : ∀ i, 0 < r i)
    (D : ℝ) (hd : 0 ≤ D) (hc : D ≤ ∑ i, m i) :
    ∃ s ≥ 0, ∑ i, level m r s i = D := by
  let T := ∑ i, m i / r i
  have pos (i : I) := div_nonneg (hm i) (hr i).le
  have top (i : I) : level m r T i = m i :=
    min_eq_left ((div_le_iff₀ (hr i)).mp
      (single_le_sum (f := fun j => m j / r j) (fun j _ => pos j) (mem_univ i)))
  have cont : Continuous (fun s => ∑ i, level m r s i) :=
    continuous_finset_sum _ fun i _ => continuous_const.min (continuous_id.mul continuous_const)
  obtain ⟨s, hs, eq⟩ := intermediate_value_Icc (show 0 ≤ T from sum_nonneg fun i _ => pos i)
    cont.continuousOn (show D ∈ Set.Icc _ _ from
      ⟨by simpa [level, min_eq_right (hm _)] using hd, by simpa [top] using hc⟩)
  exact ⟨s, hs.1, eq⟩

def debt (a t : K → ℝ) (k : K) := max (a k - t k) 0
def total (a t : K → ℝ) := ∑ k, debt a t k
def gap (a : K → ℝ) (w : ℝ) := max ((∑ k, a k) - w) 0
def share (a t : K → ℝ) (k : K) :=
  if total a t = 0 then 0 else debt a t k / total a t
def pay (a t : K → ℝ) (w : ℝ) :=
  min (total a t) (w - (∑ k, t k) + total t a)
def cost (D a t : K → ℝ) (w : ℝ) (k : K) :=
  D k - t k + debt t a k - pay a t w * share a t k

omit [Fintype K] in
theorem balance (a t : K → ℝ) (k : K) :
    debt a t k - debt t a k = a k - t k := by
  unfold debt
  rcases le_total (a k) (t k) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]

theorem totals (a t : K → ℝ) :
    total a t - total t a = (∑ k, a k) - ∑ k, t k := by
  simp only [total, ← sum_sub_distrib, balance]

theorem debt_le (a t : K → ℝ) (k : K) :
    0 ≤ debt a t k ∧ debt a t k ≤ total a t :=
  ⟨le_max_right _ _, single_le_sum (f := debt a t) (fun _ _ => le_max_right _ _) (mem_univ k)⟩

theorem share_mul (a t : K → ℝ) (k : K) :
    total a t * share a t k = debt a t k := by
  unfold share
  split
  · next h => rw [mul_zero]; exact le_antisymm (debt_le a t k).1 ((debt_le a t k).2.trans_eq h)
  · next h => exact mul_div_cancel₀ _ h

theorem share_sum (a t : K → ℝ) (h : 0 < total a t) :
    ∑ k, share a t k = 1 := by
  simp only [share, if_neg h.ne', div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ h.ne'

theorem K2 (D a t : K → ℝ) (w : ℝ) (hw : ∑ k, t k ≤ w) :
    gap a w ≤ total a t ∧ pay a t w = total a t - gap a w ∧
    (∑ k, pay a t w * share a t k) = pay a t w ∧
    (∑ k, t k) - total t a + pay a t w = min w (∑ k, a k) ∧
    ∀ k, cost D a t w k = D k - a k + gap a w * share a t k := by
  have h := totals a t
  have nn (x y : K → ℝ) : 0 ≤ total x y := sum_nonneg fun k _ => (debt_le x y k).1
  have bd : gap a w ≤ total a t := max_le (by linarith [nn t a]) (nn a t)
  have p : pay a t w = total a t - gap a w := by
    unfold pay gap
    rcases le_total (∑ k, a k) w with e | e
    · rw [max_eq_right (sub_nonpos.mpr e), min_eq_left (by linarith), sub_zero]
    · rw [max_eq_left (sub_nonneg.mpr e), min_eq_right (by linarith)]
      linarith
  refine ⟨bd, p, ?_, ?_, fun k => ?_⟩
  · rw [← mul_sum]
    rcases (nn a t).eq_or_lt with e | e
    · have z : pay a t w = 0 := by linarith [show 0 ≤ gap a w from le_max_right _ _]
      rw [z, zero_mul]
    · rw [share_sum a t e, mul_one]
  · rw [p]
    unfold gap
    rcases le_total (∑ k, a k) w with e | e
    · rw [max_eq_right (sub_nonpos.mpr e), min_eq_right e]
      linarith
    · rw [max_eq_left (sub_nonneg.mpr e), min_eq_left e]
      linarith
  · rw [cost, p, sub_mul, share_mul]
    linarith [balance a t k]

theorem K2_cases (D a t : K → ℝ) (w : ℝ) (hw : ∑ k, t k ≤ w) :
    (total a t = 0 → gap a w = 0) ∧
    (gap a w = 0 → ∀ k, cost D a t w k = D k - a k) ∧
    (0 < gap a w → 0 < total a t ∧ ∀ k,
      cost D a t w k = D k - a k + gap a w * debt a t k / total a t) := by
  obtain ⟨bd, _, _, _, e⟩ := K2 D a t w hw
  refine ⟨fun h => le_antisymm (bd.trans_eq h) (le_max_right _ _),
    fun h k => by rw [e, h, zero_mul, add_zero], fun h => ⟨h.trans_le bd, fun k => ?_⟩⟩
  rw [e, share, if_neg (h.trans_le bd).ne', mul_div_assoc]

def collect (M : I → K → ℝ) (v : K → ℝ) (i : I) := ∑ k, M i k * v k

omit [Fintype I] in
theorem K2_survival (D a : K → ℝ) (w : ℝ) (M : I → K → ℝ)
    (t : Y → K → ℝ) (hw : ∀ y, ∑ k, t y k ≤ w) :
    (∃ y z, collect M (cost D a (t y) w) ≠ collect M (cost D a (t z) w)) ↔
    0 < gap a w ∧ ∃ y z, collect M (share a (t y)) ≠ collect M (share a (t z)) := by
  have formula (y : Y) (i : I) : collect M (cost D a (t y) w) i =
      collect M (D - a) i + gap a w * collect M (share a (t y)) i := by
    unfold collect
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rw [(K2 D a _ w (hw y)).2.2.2.2, Pi.sub_apply]
    ring
  constructor
  · rintro ⟨y,z,h⟩
    constructor
    · by_contra! hz
      have g := le_antisymm hz (show 0 ≤ gap a w from le_max_right _ _)
      exact h (funext fun i => by rw [formula, formula, g, zero_mul, zero_mul])
    · exact ⟨y,z,fun e => h (funext fun i => by rw [formula, formula, e])⟩
  · rintro ⟨g,y,z,h⟩
    refine ⟨y,z,fun e => h (funext fun i => ?_)⟩
    have q := congrFun e i
    rw [formula, formula] at q
    exact mul_left_cancel₀ g.ne' (add_left_cancel q)


theorem K2_fiber (D a t : K → ℝ) (w : ℝ) (hw : ∑ k, t k = w) (ht : t ≤ a) :
    total a t = gap a w ∧ ∀ k, cost D a t w k = D k - t k := by
  have h : total a t = gap a w := by
    have z : total t a = 0 := sum_eq_zero fun k _ => max_eq_right (sub_nonpos.mpr (ht k))
    have e := totals a t
    rw [z, sub_zero, hw] at e
    exact e.trans (max_eq_left (e ▸ (show 0 ≤ total a t from
      sum_nonneg fun k _ => (debt_le a t k).1) : 0 ≤ (∑ k, a k) - w)).symm
  refine ⟨h, fun k => ?_⟩
  rw [(K2 D a t w hw.le).2.2.2.2, ← h, share_mul, debt, max_eq_left (sub_nonneg.mpr (ht k))]
  ring

theorem K2_distinct (D a : K → ℝ) (w : ℝ) (t : Y → K → ℝ)
    (hw : ∀ y, ∑ k, t y k = w) (ht : ∀ y, t y ≤ a) :
    (∃ y z, cost D a (t y) w ≠ cost D a (t z) w) ↔
    0 < gap a w ∧ ∃ y z, t y ≠ t z := by
  constructor
  · rintro ⟨y,z,h⟩
    refine ⟨?_, y,z,fun e => h (by rw [e])⟩
    by_contra! hn
    have g := le_antisymm hn (show 0 ≤ gap a w from le_max_right _ _)
    exact h (funext fun k => ((K2_cases D a _ w (hw y).le).2.1 g k).trans
      ((K2_cases D a _ w (hw z).le).2.1 g k).symm)
  · rintro ⟨_,y,z,h⟩
    refine ⟨y,z,fun e => h (funext fun k => ?_)⟩
    have q := congrFun e k
    rw [(K2_fiber D a _ w (hw y) (ht y)).2, (K2_fiber D a _ w (hw z) (ht z)).2] at q
    exact sub_right_injective q

omit [Fintype I] in
theorem common_owner (a t : K → ℝ) (w : ℝ) (hw : ∑ k, t k ≤ w)
    (hg : 0 < gap a w) (v : I → ℝ) :
    collect (fun i _ => v i) (share a t) = v := by
  funext i
  rw [collect, ← mul_sum, share_sum a t (hg.trans_le (K2 a a t w hw).1), mul_one]

def pair (x y : ℝ) (k : Bool) := if k then x else y
def both (x : ℝ) (_ : Bool) := x

theorem strict_bottleneck (s : ℝ) (_lo : 0 ≤ s) (hi : s ≤ 5/2) :
    (∑ k, both s k) ≤ 5 ∧ gap (both 3) 5 = 1 ∧
    ∀ k, share (both 3) (both s) k = 1/2 ∧ cost (both 6) (both 3) (both s) 5 k = 7/2 := by
  have hw : ∑ k, both s k ≤ 5 := by rw [Fintype.sum_bool]; unfold both; linarith
  have hg : gap (both 3) 5 = 1 := by norm_num [gap, both, Fintype.sum_bool]
  refine ⟨hw,hg,fun k => ?_⟩
  have p : 0 < 3 - s := by linarith
  have hs : share (both 3) (both s) k = 1/2 := by
    simp only [share, total, Fintype.sum_bool, debt, both, max_eq_left p.le,
      if_neg (show 3 - s + (3 - s) ≠ 0 by linarith)]
    apply (div_eq_iff (by linarith : 3 - s + (3 - s) ≠ 0)).mpr
    ring
  refine ⟨hs, ?_⟩
  rw [(K2 _ _ _ _ hw).2.2.2.2, hg, hs]
  norm_num [both]

/-- I's two failed claims and the ensuing equal-weight increase. -/
theorem KC_initial (t : ℝ) (lo : 2 ≤ t) (hi : t ≤ 3) :
    0 ≤ t - 2 ∧ 0 ≤ 6 - t - 2 ∧ (t - 2) + (6 - t - 2) = 2 ∧
    min (2:ℝ) 0 = 0 ∧ (2:ℝ) + (2 - min 2 0) * 2 / (2+2) = 3 ∧
    (2:ℝ)+2 < 5 ∧ (5:ℝ) < 3+3 := by
  norm_num
  all_goals repeat' first | constructor | linarith

theorem KC (t : ℝ) (lo : 2 ≤ t) (hi : t ≤ 3) :
    let x := pair t (5-t)
    total (both 3) x = 1 ∧ pay (both 3) x 5 = 0 ∧
    debt (both 3) x true = 3-t ∧ debt (both 3) x false = t-2 ∧
    cost (both 6) (both 3) x 5 true = 6-t ∧ cost (both 6) (both 3) x 5 false = 1+t := by
  let x := pair t (5-t)
  have hw : ∑ k, x k = 5 := by simp [Fintype.sum_bool,x,pair]
  have ht : x ≤ both 3 := by intro k; cases k <;> simp [x,pair,both] <;> linarith
  obtain ⟨e,c⟩ := K2_fiber (both 6) _ x _ hw ht
  change total (both 3) x = 1 ∧ pay (both 3) x 5 = 0 ∧ debt (both 3) x true = 3-t ∧ debt (both 3) x false = t-2 ∧ cost (both 6) (both 3) x 5 true = 6-t ∧ cost (both 6) (both 3) x 5 false = 1+t
  rw [e, (K2 (both 6) (both 3) x 5 hw.le).2.1, e, sub_self, c, c]
  norm_num [gap, debt, both, x, pair, Fintype.sum_bool, max_eq_left (sub_nonneg.mpr hi),
    max_eq_left (show 0 ≤ 3 - (5-t) by linarith)]
  all_goals repeat' first | constructor | linarith


theorem KC_paths :
    min (3:ℝ) 5 = 3 ∧ min (3:ℝ) (5-3) = 2 ∧
    (∀ t ∈ ({2,3} : Set ℝ), cost (both 6) (both 3) (pair t (5-t)) 5 true = 6-t) ∧
    cost (both 6) (both 3) (pair 3 2) 5 = pair 3 4 ∧
    cost (both 6) (both 3) (pair 2 3) 5 = pair 4 3 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro t h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl <;> exact (KC _ (by norm_num) (by norm_num)).2.2.2.2.1
  all_goals funext k; cases k <;>
    norm_num [cost,pay,share,total,debt,both,pair,Fintype.sum_bool]

theorem KC_water :
    (min (0:ℝ) 3, min (3:ℝ) 3, min (6:ℝ) 3) = (0,3,3) ∧
    (min (0:ℝ) 4, min (2:ℝ) 4, min (6:ℝ) 4) = (0,2,4) := by norm_num

theorem KC_gross (k : Bool) :
    let x := pair 5 0
    debt x (both 3) true = 2 ∧ debt (both 3) x false = 3 ∧
    pay (both 3) x 5 = 2 ∧ pay (both 3) x 5 * share (both 3) x false = 2 ∧
    cost (both 6) (both 3) x 5 k = pair 3 4 k ∧
    cost (both 6) (both 3) (pair 0 5) 5 k = pair 4 3 k := by
  cases k <;> norm_num [cost,pay,share,total,debt,both,pair,Fintype.sum_bool]

def splitRound : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | n+1 => let p := splitRound n; (p.1 / 2, p.2 + p.1 / 2)

theorem KC_rounds (n : ℕ) :
    splitRound n = ((1/2)^n, 1-(1/2)^n) := by
  induction n with
  | zero => norm_num [splitRound]
  | succ n ih =>
    simp only [splitRound,ih,pow_succ,Prod.mk.injEq]
    constructor <;> ring

theorem KC_limit :
    Tendsto (fun n => (splitRound n).1) atTop (𝓝 0) ∧
    Tendsto (fun n => (splitRound n).2) atTop (𝓝 1) := by
  simp only [KC_rounds]
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)
  exact ⟨h, by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h⟩

def dueA (t : ℝ) := (4-t)/2
def dueE (t : ℝ) := (t-2)/2
def rate (t : ℝ) :=
  min (dueA t + dueA (5-t)) (dueE t + dueE (5-t)) / (dueA t + dueA (5-t))
def separate (t : ℝ) := 6-t + dueE t - rate t * dueA t

theorem KC_separate (t : ℝ) (lo : 2 ≤ t) (hi : t ≤ 3) :
    0 ≤ dueE t ∧ dueE t ≤ t ∧ 0 ≤ dueA t ∧ dueA t - dueE t = 3-t ∧
    dueA t + dueA (5-t) = 3/2 ∧ dueE t + dueE (5-t) = 1/2 ∧
    rate t = 1/3 ∧ rate t * dueA t = (4-t)/6 ∧ separate t = (13-t)/3 := by
  have a : dueA t + dueA (5-t) = 3/2 := by unfold dueA; ring
  have e : dueE t + dueE (5-t) = 1/2 := by unfold dueE; ring
  have r : rate t = 1/3 := by rw [rate,a,e]; norm_num
  refine ⟨?_,?_,?_,?_,a,e,r,?_,?_⟩ <;> simp only [separate,r,dueA,dueE] <;> linarith

theorem KC_separate_ends :
    separate 3 = 10/3 ∧ separate 2 = 11/3 ∧ separate 3 + separate 2 = 7 ∧
    separate 3 ≠ 3 ∧ separate 2 ≠ 4 := by
  norm_num [separate,rate,dueA,dueE]

theorem KC_common (t : ℝ) (lo : 2 ≤ t) (hi : t ≤ 3) :
    ∑ k, cost (both 6) (both 3) (pair t (5-t)) 5 k = 7 := by
  obtain ⟨_,_,_,_,p,q⟩ := KC t lo hi
  rw [Fintype.sum_bool,p,q]
  ring

theorem GNC :
    (5/2:ℝ) + 7/2 = 6 ∧ (5/2:ℝ) + 5/2 = 5 ∧ (7/2:ℝ) ≤ 6 ∧
    debt (pair 3 2) (both (5/2)) true = 1/2 ∧ debt (both (5/2)) (pair 3 2) false = 1/2 ∧
    debt (pair 3 2) (both 3) true = 0 ∧
    pay (both (5/2)) (pair 3 2) 5 = 1/2 ∧
    cost (both 6) (both (5/2)) (pair 3 2) 5 = both (7/2) ∧
    cost (both 6) (both (5/2)) (pair 2 3) 5 = both (7/2) := by
  norm_num [debt,pair,both,pay,total,Fintype.sum_bool]
  constructor <;> funext k <;> cases k <;> norm_num [cost,pay,share,total,debt,both,pair,Fintype.sum_bool]

theorem common_target {X : Type*} (A : Y → Set X) :
    (∃ x, ∀ y, x ∈ A y) ↔ (⋂ y, A y).Nonempty := by simp [Set.Nonempty]

theorem KC_disjoint :
    Disjoint ({cost (both 6) (both 3) (pair 3 2) 5} : Set (Bool → ℝ))
      {cost (both 6) (both 3) (pair 2 3) 5} := by
  rw [KC_paths.2.2.2.1, KC_paths.2.2.2.2, Set.disjoint_singleton]
  intro h
  have := congrFun h true
  norm_num [pair] at this


/-- Additional judgments: no recoveries from any other source. -/
def receipt (D U : ℝ) (y : I → ℝ) := D - U + ∑ i, y i

theorem cap_test (D U : ℝ) (y h : I → ℝ) (hy : y ≤ h) :
    (receipt D U y = D ↔ ∑ i, y i = U) ∧
    (∑ i, h i = U → (receipt D U y = D ↔ y = h)) ∧
    (∑ i, h i < U → receipt D U y < D) := by
  have eq : receipt D U y = D ↔ ∑ i, y i = U := by unfold receipt; constructor <;> intro <;> linarith
  refine ⟨eq,fun he => ?_,fun hs => ?_⟩
  · rw [eq, ← he]
    exact ⟨fun e => funext fun i => (sum_eq_sum_iff_of_le (s := univ)
      (fun j _ => hy j)).mp e i (mem_univ i), fun e => by rw [e]⟩
  · unfold receipt
    linarith [sum_le_sum (s := univ) (fun i _ => hy i)]

def absolute (U : ℝ) (r h : I → ℝ) (i : I) := min (h i) (U * r i)
def relative (U : ℝ) (r h : I → ℝ) (i : I) :=
  if ∑ j, r j = 0 then 0 else min (h i) (U * r i / ∑ j, r j)

theorem absolute_short (D U : ℝ) (r h : I → ℝ) (hu : 0 < U) (hp : ∑ i, r i < 1) :
    ∑ i, absolute U r h i ≤ U * ∑ i, r i ∧ receipt D U (absolute U r h) < D := by
  have b : ∑ i, absolute U r h i ≤ U * ∑ i, r i := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => min_le_right _ _
  refine ⟨b,?_⟩
  unfold receipt
  linarith [mul_lt_mul_of_pos_left hp hu]

theorem relative_caps (U : ℝ) (r h : I → ℝ) (hu : 0 ≤ U) (hr : ∀ i, 0 ≤ r i)
    (hh : ∀ i, 0 ≤ h i) :
    (∀ i, 0 ≤ relative U r h i ∧ relative U r h i ≤ h i) ∧
    ∑ i, relative U r h i ≤ U ∧
    (0 < ∑ i, r i → ((∑ i, relative U r h i) = U ↔ ∀ i, U * r i / (∑ j, r j) ≤ h i)) := by
  rcases (sum_nonneg (s := univ) (fun i _ => hr i)).eq_or_lt with e | p
  · simp [relative,e.symm,hh,hu]
  let q := fun i => U * r i / ∑ j, r j
  have eq : ∑ i, q i = U := by
    simp only [q, div_eq_mul_inv, ← sum_mul, ← mul_sum, mul_assoc, mul_inv_cancel₀ p.ne', mul_one]
  have le (i : I) : relative U r h i ≤ q i := by
    rw [relative, if_neg p.ne']
    exact min_le_right _ _
  refine ⟨fun i => ?_, (sum_le_sum fun i _ => le i).trans_eq eq, fun _ => ⟨fun he i => ?_,fun hi => ?_⟩⟩
  · rw [relative,if_neg p.ne']
    exact ⟨le_min (hh i) (div_nonneg (mul_nonneg hu (hr i)) p.le),min_le_left _ _⟩
  · have e := (sum_eq_sum_iff_of_le (s := univ) (fun j _ => le j)).mp (he.trans eq.symm) i (mem_univ i)
    rw [relative,if_neg p.ne'] at e
    exact e.ge.trans (min_le_left _ _)
  · exact (sum_congr rfl fun i _ => by rw [relative,if_neg p.ne',min_eq_right (hi i)]).trans eq

theorem empty_claimants [IsEmpty I] (D U : ℝ) (hu : 0 < U) (y : I → ℝ) :
    receipt D U y < D := by simp [receipt,hu]

def usExtra (t : ℝ) := relative (4-t) (fun _ : Unit => 6) (fun _ => 6/2) ()
def usCost (t : ℝ) := 6 + usExtra t

theorem KUS_i :
    (10:ℝ) > (1/10)*15 ∧ (15:ℝ) < 20 ∧ min (4:ℝ) 5 = 4 ∧
    min (4:ℝ) (5-4) = 1 ∧ (10:ℝ)-6-4 = 0 ∧ (10:ℝ)-6-1 = 3 ∧
    (6:ℝ)+4+0 = 10 ∧ (6:ℝ)+1+3 = 10 ∧ (6:ℝ)+3 = 9 ∧ (4:ℝ)+1 = 5 := by norm_num

theorem KUS_ii (t : ℝ) (lo : 1 ≤ t) (hi : t ≤ 4) :
    0 ≤ 4-t ∧ 4-t ≤ 6/2 ∧ usExtra t = 4-t ∧ usCost t = 10-t ∧ t + usCost t = 10 ∧
    usExtra (5-t) = t-1 ∧ usCost (5-t) = 5+t ∧ (5-t) + usCost (5-t) = 10 := by
  have f (s : ℝ) (h : 1 ≤ s) : usExtra s = 4-s := by
    norm_num [usExtra,relative]
    linarith
  rw [usCost, usCost, f t lo, f (5-t) (by linarith)]
  exact ⟨by linarith,by linarith,rfl,by ring,by ring,by ring,by ring,by ring⟩

theorem KUS_paths :
    (usCost 4,usCost 1) = (6,9) ∧ (usCost 1,usCost 4) = (9,6) ∧
    usExtra 1 = 6/2 ∧ usExtra 4 = 0 ∧
    absolute 3 (fun _ : Unit => 6/10) (fun _ => 6/2) () = 9/5 ∧
    (3:ℝ) - 9/5 = 6/5 := by norm_num [usCost,usExtra,relative,absolute]

theorem KUS_fixed (y : Bool → ℝ) (hh : y ≤ both (6/2))
    (hf : receipt 20 6 y = 20) : y = both 3 := by
  have e := ((cap_test _ _ _ _ hh).2.1
    (by norm_num [both,Fintype.sum_bool])).mp hf
  rw [e]
  norm_num


/-- Two losses of four. Issuer has only two for two claims of two each. -/
def issuer := (2:ℝ) * min 1 (2/(2+2))
def excessA (s : ℝ) := max (s-1) 0
def excessE (s : ℝ) := max (4-s-1) 0
def refund (s : ℝ) :=
  if excessA s + excessE s = 0 then 0 else
    issuer * excessA s / (excessA s + excessE s)
def adjusted (s : ℝ) := s - refund s
def basis (t : ℝ) := pair (adjusted t) (adjusted (2-t))
def rawDue (s : ℝ) := max (1-s) 0
def rawPaid (s : ℝ) := min (rawDue s) (refund s + refund (2-s))
def oldCost (s : ℝ) := 4-s - (issuer - refund s) - rawPaid s
def revisedCost (t : ℝ) := cost (both (4-issuer)) (both (1+(2-issuer)/2)) (basis t) 2

theorem issuer_cash : issuer = 1 ∧ 2-issuer = 1 ∧ 1+(2-issuer)/2 = 3/2 := by norm_num [issuer]

theorem basis_left (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    refund t = 0 ∧ refund (2-t) = (1-t)/2 ∧
    basis t = pair t ((3-t)/2) := by
  have h : refund t = 0 := by simp [refund,excessA,max_eq_right (sub_nonpos.mpr hi)]
  have e : refund (2-t) = (1-t)/2 := by
    have s : excessA (2-t) = 1-t := by
      rw [excessA,max_eq_left (by linarith)]; ring
    have q : excessE (2-t) = 1+t := by
      rw [excessE,max_eq_left (by linarith)]; ring
    rw [refund,s,q,issuer_cash.1,show 1-t+(1+t) = 2 by ring,if_neg (by norm_num)]
    ring
  refine ⟨h,e,?_⟩
  rw [basis, adjusted, adjusted, h,e,sub_zero,show 2-t-(1-t)/2 = (3-t)/2 by ring]

theorem Yi_left (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    rawPaid t = (1-t)/2 ∧
    oldCost t = (5-t)/2 ∧ oldCost (2-t) = (3+t)/2 ∧
    total (both (3/2)) (basis t) = (3-t)/2 ∧
    pay (both (3/2)) (basis t) 2 = (1-t)/2 ∧
    revisedCost t true = 3/2 + (3-2*t)/(3-t) ∧
    revisedCost t false = 3/2 + t/(3-t) := by
  have b := (basis_left t lo hi).2.2
  have hw : ∑ k, basis t k ≤ 2 := by rw [b,Fintype.sum_bool]; simp [pair]; linarith
  obtain ⟨r,s,_⟩ := basis_left t lo hi
  have paid : rawPaid t = (1-t)/2 := by
    rw [rawPaid,r,s,rawDue,max_eq_left (by linarith),min_eq_right (by linarith),zero_add]
  have zero : rawPaid (2-t) = 0 := by
    rw [rawPaid,show 2-(2-t) = t by ring,r,s,rawDue,max_eq_right (by linarith),min_eq_left (by linarith)]
  refine ⟨paid, ?_, ?_, ?_⟩
  · rw [oldCost,r,paid,issuer_cash.1]; ring
  · rw [oldCost,s,zero,issuer_cash.1]; ring
  obtain ⟨_,p',_,_,c'⟩ := K2 (both 3) (both (3/2)) _ _ hw
  have v : total (both (3/2)) (basis t) = (3-t)/2 := by
    simp only [b,total,debt,Fintype.sum_bool,pair,both,if_true,Bool.false_eq_true,if_false]
    rw [max_eq_left (by linarith),max_eq_left (by linarith)]
    ring
  have g' : gap (both (3/2)) 2 = 1 := by norm_num [gap,both,Fintype.sum_bool]
  unfold revisedCost
  rw [issuer_cash.2.2, issuer_cash.1,show (4:ℝ)-1 = 3 by norm_num,
    p',c',c',g',v]
  have hn : (3-t)/2 ≠ 0 := by linarith
  simp only [zero_mul,add_zero,one_mul,share,v,if_neg hn]
  simp only [b,debt,pair,both,
    if_true,Bool.false_eq_true,if_false]
  rw [max_eq_left (by linarith),max_eq_left (by linarith)]
  have hn' : 3-t ≠ 0 := by linarith
  refine ⟨trivial, by ring, ?_, ?_⟩ <;> field_simp <;> ring_nf <;> simp


theorem revised_reflect (t : ℝ) (k : Bool) :
    revisedCost (2-t) k = revisedCost t (!k) := by
  have v (a : ℝ) : total (both a) (basis (2-t)) = total (both a) (basis t) := by
    simp [total, Fintype.sum_bool, debt, basis, pair, both, add_comm]
  have z (a : ℝ) : total (basis (2-t)) (both a) = total (basis t) (both a) := by
    simp [total, Fintype.sum_bool, debt, basis, pair, both, add_comm]
  have e : ∑ i, basis (2-t) i = ∑ i, basis t i := by
    simp [Fintype.sum_bool,basis,pair,add_comm]
  simp only [revisedCost,cost,pay,share,v,z,e]
  cases k <;> simp [debt,both,basis,pair]

theorem Yi_right (t : ℝ) (lo : 1 ≤ t) (hi : t ≤ 2) :
    oldCost t = (5-t)/2 ∧ oldCost (2-t) = (3+t)/2 ∧
    revisedCost t true = 3/2 + (2-t)/(3-(2-t)) ∧
    revisedCost t false = 3/2 + (3-2*(2-t))/(3-(2-t)) := by
  obtain ⟨_,a,b,_,_,c,d⟩ := Yi_left (2-t) (by linarith) (by linarith)
  rw [show 2-(2-t) = t by ring] at b
  rw [revised_reflect] at c d
  exact ⟨by linarith,by linarith,d,c⟩

theorem Yi_examples :
    refund 2 = 1/2 ∧ revisedCost 1 true = 2 ∧ revisedCost 1 false = 2 ∧
    revisedCost 2 true = 3/2 ∧ revisedCost 2 false = 5/2 ∧
    revisedCost 0 true = 5/2 ∧ revisedCost 0 false = 3/2 := by
  obtain ⟨_,_,_,_,_,a,b⟩ := Yi_left 1 (by norm_num) le_rfl
  obtain ⟨_,_,c,d⟩ := Yi_right 2 (by norm_num) le_rfl
  obtain ⟨_,_,_,_,_,e,f⟩ := Yi_left 0 le_rfl (by norm_num)
  rw [a,b,c,d,e,f]
  norm_num [refund,excessA,excessE,issuer]

theorem K1_isolated (m r base : K → I → ℝ) (D : K → ℝ) (W : I → ℝ)
    (hm : ∀ k i, 0 ≤ m k i) (hr : ∀ k i, 0 < r k i)
    (hd : ∀ k, 0 ≤ D k) (hc : ∀ k, D k ≤ ∑ i, m k i)
    (reserve : ∀ i, ∑ k, (base k i + m k i) ≤ W i) :
    ∃ b : I → ℝ, b ≤ W ∧
      (∃ s : K → ℝ, ∀ k, 0 ≤ s k ∧ ∑ i, level (m k) (r k) (s k) i = D k) ∧
      ∀ s : K → ℝ, (∀ k, ∑ i, level (m k) (r k) (s k) i = D k) →
        (fun i => ∑ k, (base k i + level (m k) (r k) (s k) i)) = b := by
  have ex := fun k => level_exists (m k) (r k) (hm k) (hr k) (D k) (hd k) (hc k)
  let t := fun k => Classical.choose (ex k)
  have ht (k : K) : 0 ≤ t k ∧ ∑ i, level (m k) (r k) (t k) i = D k :=
    Classical.choose_spec (ex k)
  refine ⟨fun i => ∑ k, (base k i + level (m k) (r k) (t k) i),
    fun i => le_trans (sum_le_sum fun k _ => add_le_add le_rfl (min_le_left _ _)) (reserve i),
    ⟨t,ht⟩, fun s hs => ?_⟩
  funext i
  apply sum_congr rfl
  intro k _
  rw [level_unique (m k) (r k) (fun j => (hr k j).le) (s k) (t k) ((hs k).trans (ht k).2.symm)]

theorem K1_single (W r x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hw : x ≤ W)
    (hr : ∀ i, 0 < r i) :
    ∃ s ≥ 0, ∑ i, level W r s i = ∑ i, x i :=
  level_exists W r (fun i => (hx i).trans (hw i)) hr _ (sum_nonneg fun i _ => hx i)
    (sum_le_sum fun i _ => hw i)


/-- Star specialization of (6). A leaf has at most one creditor (the hub);
the hub pays each leaf its nominal proportion. -/
def starRoot (D a t W : K → ℝ) (w p : ℝ) (q : K → ℝ) :=
  0 ≤ p ∧ p ≤ total a t ∧ p = min (total a t) (w - (∑ k, t k) + ∑ k, q k) ∧
  ∀ k, 0 ≤ q k ∧ q k ≤ debt t a k ∧
    q k = min (debt t a k) (W k - (D k - t k) + p * share a t k)

theorem share_nonneg (a t : K → ℝ) (k : K) : 0 ≤ share a t k := by
  unfold share
  split
  · exact le_rfl
  · exact div_nonneg (debt_le a t k).1 (sum_nonneg fun j _ => (debt_le a t j).1)

theorem K2_clearing (D a t W : K → ℝ) (w : ℝ) (hw : ∑ k, t k ≤ w)
    (cash : ∀ k, D k - t k ≤ W k) (solvent : ∀ k, D k - a k ≤ W k)
    (p : ℝ) (q : K → ℝ) :
    starRoot D a t W w p q ↔ p = pay a t w ∧ q = debt t a := by
  have leaf (x : ℝ) (hx : 0 ≤ x) (k : K) :
      min (debt t a k) (W k - (D k - t k) + x * share a t k) = debt t a k := by
    apply min_eq_left
    have h := mul_nonneg hx (share_nonneg a t k)
    exact max_le (by linarith [solvent k]) (by linarith [cash k])
  constructor
  · rintro ⟨hp,_,e,hq⟩
    have eq := funext fun k => (hq k).2.2.trans (leaf p hp k)
    rw [eq] at e
    exact ⟨e,eq⟩
  · rintro ⟨rfl,rfl⟩
    have h : 0 ≤ pay a t w := le_min (sum_nonneg fun k _ => (debt_le a t k).1)
      (add_nonneg (sub_nonneg.mpr hw) (sum_nonneg fun k _ => (debt_le t a k).1))
    exact ⟨h,min_le_left _ _,rfl, fun k => ⟨(debt_le t a k).1,le_rfl,(leaf _ h k).symm⟩⟩

theorem K2_unpaid (D a t : K → ℝ) (w : ℝ) (hw : ∑ k, t k ≤ w) (k : K) :
    debt a t k - pay a t w * share a t k = gap a w * share a t k ∧
    0 ≤ gap a w * share a t k ∧ gap a w * share a t k ≤ debt a t k ∧
    cost D a t w k = D k - (a k - gap a w * share a t k) := by
  obtain ⟨bd,h,_,_,e⟩ := K2 D a t w hw
  refine ⟨?_,mul_nonneg (le_max_right _ _) (share_nonneg a t k),
    (mul_le_mul_of_nonneg_right bd (share_nonneg a t k)).trans_eq (share_mul a t k),?_⟩
  · rw [h,sub_mul,share_mul]; ring
  · rw [e]; ring

/-- Same two-case routing, with the original six already collected.
The extra payment is calculated only after the four-unit calls on A. -/
def runUS (extra : ℝ → ℝ) (first : Bool) (k : Bool) :=
  let a := min (4:ℝ) 5
  let t := if k = first then a else min 4 (5-a)
  (t, 6 + extra t, t + 6 + extra t)

theorem KUS_joint (first : Bool) :
    runUS (fun t => 4-t) first = runUS usExtra first ∧
    runUS usExtra first first = (4,6,10) ∧
    runUS usExtra first (!first) = (1,9,10) ∧
    runUS usExtra true true ≠ runUS usExtra false true := by
  constructor
  · funext k
    cases first <;> cases k <;> norm_num [runUS,usExtra,relative]
  · cases first <;> norm_num [runUS,usExtra,relative]

theorem Yi_issuer_split (s : ℝ) (_lo : 0 ≤ s) (hi : s ≤ 2) :
    0 < excessA s + excessE s ∧
    issuer - refund s = issuer * excessE s / (excessA s + excessE s) ∧
    0 ≤ refund s ∧ refund s ≤ excessA s := by
  have e : 1 ≤ excessE s := le_trans (by linarith) (le_max_left _ _)
  have a : 0 ≤ excessA s := le_max_right _ _
  have p : 0 < excessA s + excessE s := by linarith
  rw [refund,if_neg p.ne',issuer_cash.1,one_mul,one_mul]
  refine ⟨p,?_,div_nonneg a p.le,?_⟩
  · field_simp
  · exact div_le_self a (by linarith)

omit [Fintype K] in
/-- The product matching rule with two parties on an item collapses to
a single edge, including at equality. -/
theorem hub_matching (a t D : K → ℝ) (k : K) :
    let short := debt a t k
    let over := max ((D k - t k) - (D k - a k)) 0
    let gross := debt t a k + over
    (if gross = 0 then 0 else short * over / gross) = short := by
  dsimp only
  rw [show D k - t k - (D k - a k) = a k - t k by ring]
  rcases le_or_gt (a k) (t k) with h | h
  · simp [debt,max_eq_right (sub_nonpos.mpr h)]
  · have p := sub_pos.mpr h
    simp only [debt,max_eq_left p.le,max_eq_right (sub_nonpos.mpr h.le),zero_add,if_neg p.ne']
    exact mul_div_cancel_right₀ _ p.ne'

theorem KC_issuer_claims (t : ℝ) (lo : 2 ≤ t) (hi : t ≤ 3) :
    let a := max (t-2) 0
    let e := max (6-t-2) 0
    0 < a+e ∧ 2*a/(a+e) = t-2 ∧ 2*e/(a+e) = 4-t ∧
    2 * a / (a+e) + 2 * e / (a+e) = 2 := by
  dsimp only
  rw [max_eq_left (by linarith), max_eq_left (by linarith),show t-2+(6-t-2) = 2 by ring]
  exact ⟨by norm_num,by ring,by ring,by ring⟩

theorem KC_full_call :
    min (6:ℝ) (min 6 5) = 5 ∧ min (6:ℝ) (min 6 (5-5)) = 0 ∧
    min (6:ℝ) (min (6-5) 6) = 1 ∧ min (6:ℝ) (min (6-0) 6) = 6 := by norm_num

theorem Yi_fixed (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2) :
    cost (both 3) (both 1) (basis t) 2 = both 2 := by
  have nonneg (s : ℝ) (l : 0 ≤ s) (u : s ≤ 2) := (Yi_issuer_split s l u).2.2.1
  have hw : ∑ i, basis t i ≤ 2 := by
    simp only [basis,Fintype.sum_bool,pair,if_true,Bool.false_eq_true,if_false,adjusted]
    linarith [nonneg t lo hi,nonneg (2-t) (by linarith) (by linarith)]
  have g : gap (both 1) 2 = 0 := by norm_num [gap,both,Fintype.sum_bool]
  funext i
  rw [(K2_cases (both 3) (both 1) _ _ hw).2.1 g]
  norm_num [both]

theorem absolute_capped_short (D U : ℝ) (r h y : I → ℝ)
    (hu : 0 < U) (hp : ∑ i, r i < 1) (hy : y ≤ absolute U r h) :
    receipt D U y < D := by
  have e := (absolute_short D U r h hu hp).2
  unfold receipt at *
  exact lt_of_le_of_lt (add_le_add le_rfl (sum_le_sum fun i _ => hy i)) e

/-- §4.1(ii), conditional on the normalized interpretation. The personal
cap is half of the original share, not half the uncollectible amount. -/
theorem KUS_normalized (U : ℝ) (s : I → ℝ) (hs : ∀ i, 0 ≤ s i)
    (pos : 0 < ∑ i, s i) :
    (∀ i, relative U s (fun j => s j / 2) i = s i * min (U / ∑ j, s j) (1/2)) ∧
    (∑ i, relative U s (fun j => s j / 2) i) = min U ((∑ i, s i) / 2) := by
  have eq (i : I) : relative U s (fun j => s j / 2) i =
      s i * min (U / ∑ j, s j) (1/2) := by
    rw [relative,if_neg pos.ne',mul_min_of_nonneg _ _ (hs i),min_comm]
    congr 1 <;> ring
  refine ⟨eq,?_⟩
  simp only [eq,← sum_mul]
  rw [mul_min_of_nonneg _ _ pos.le,mul_div_cancel₀ _ pos.ne',mul_one_div]

theorem KUS_zero_weight (U : ℝ) (s : I → ℝ) (hz : ∑ i, s i = 0) :
    relative U s (fun j => s j / 2) = 0 := by
  funext i
  simp [relative,hz]

/-- Allowing both a common target and the two local outcomes separates
existence of a selection from universal equality of the projected outcomes. -/
theorem GNC_choice :
    let A := fun t : ℝ => ({both (7/2), cost (both 6) (both 3) (pair t (5-t)) 5} : Set (Bool → ℝ))
    (∃ x, ∀ t ∈ Set.Icc (2:ℝ) 3, x ∈ A t) ∧
    ∃ x ∈ A 3, ∃ y ∈ A 2, x true ≠ y true := by
  dsimp only
  constructor
  · exact ⟨both (7/2),fun _ _ => Set.mem_insert _ _⟩
  · refine ⟨cost (both 6) (both 3) (pair 3 (5-3)) 5, by simp,
      cost (both 6) (both 3) (pair 2 (5-2)) 5, by simp, ?_⟩
    rw [(KC 3 (by norm_num) le_rfl).2.2.2.2.1, (KC 2 le_rfl (by norm_num)).2.2.2.2.1]
    norm_num

end StatutoryDichotomy
