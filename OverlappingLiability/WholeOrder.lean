import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Permutation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! The residual state retains all three constraints separately. Under S, for
instance, a raw unused cap need not be clipped a second time: the remaining
column balance is tested at every step. -/
noncomputable section
namespace WholeOrder
open Finset

inductive Rule where
  | S | N | P

structure State (I K : Type) where
  cash : I → ℝ
  left : K → ℝ
  cap : I × K → ℝ
  paid : I × K → ℝ

variable {I K : Type} [DecidableEq I] [DecidableEq K]
variable (m : Rule)

def amount (x : State I K) (e : I × K) :=
  min (x.cash e.1) (min (x.left e.2) (x.cap e))

def adjust (m : Rule) (a d r : ℝ) := match m with
  | .S => a
  | .N => max 0 (a-d)
  | .P => a * (r-d)/r

def step (x : State I K) (e : I × K) : State I K :=
  let d := amount x e
  if 0 < d then
    { cash := fun i => if i = e.1 then x.cash i - d else x.cash i
      left := fun k => if k = e.2 then x.left k - d else x.left k
      cap := fun f => if f = e then x.cap f - d else
        if f.2 = e.2 then adjust m (x.cap f) d (x.left e.2) else x.cap f
      paid := fun f => if f = e then x.paid f + d else x.paid f }
  else x

def legal (x : State I K) :=
  (∀ i, 0 ≤ x.cash i) ∧ (∀ k, 0 ≤ x.left k) ∧ ∀ e, 0 ≤ x.cap e

omit [DecidableEq I] [DecidableEq K] in
theorem adjust_bounds {a d r : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hr : d ≤ r) :
    0 ≤ adjust m a d r ∧ adjust m a d r ≤ a := by
  cases m
  · exact ⟨ha,le_rfl⟩
  · exact ⟨le_max_left _ _,max_le ha (sub_le_self _ hd.le)⟩
  · have h := hd.trans_le hr
    exact ⟨div_nonneg (mul_nonneg ha (sub_nonneg.mpr hr)) h.le,
      (div_le_iff₀ h).mpr (mul_le_mul_of_nonneg_left (sub_le_self _ hd.le) ha)⟩

theorem step_bounds {x : State I K} (hx : legal x) (e : I × K) :
    legal (step m x e) ∧ ∀ f, amount (step m x e) f ≤ amount x f := by
  by_cases h : 0 < amount x e
  · have hw : amount x e ≤ x.cash e.1 := min_le_left _ _
    have hr : amount x e ≤ x.left e.2 := (min_le_right _ _).trans (min_le_left _ _)
    have hc : amount x e ≤ x.cap e := (min_le_right _ _).trans (min_le_right _ _)
    have w (i : I) : 0 ≤ (step m x e).cash i ∧ (step m x e).cash i ≤ x.cash i := by
      by_cases hi : i = e.1
      · subst i
        simpa only [step,if_pos h,if_true] using And.intro (sub_nonneg.mpr hw)
          (sub_le_self (x.cash e.1) h.le)
      · simp [step,h,hi,hx.1]
    have r (k : K) : 0 ≤ (step m x e).left k ∧ (step m x e).left k ≤ x.left k := by
      by_cases hk : k = e.2
      · subst k
        simpa only [step,if_pos h,if_true] using And.intro (sub_nonneg.mpr hr)
          (sub_le_self (x.left e.2) h.le)
      · simp [step,h,hk,hx.2.1]
    have c (f : I × K) : 0 ≤ (step m x e).cap f ∧ (step m x e).cap f ≤ x.cap f := by
      by_cases hf : f = e
      · subst f
        simpa only [step,if_pos h,if_true] using And.intro (sub_nonneg.mpr hc)
          (sub_le_self (x.cap e) h.le)
      by_cases hk : f.2 = e.2
      · simpa only [step,if_pos h,if_neg hf,if_pos hk] using adjust_bounds m (hx.2.2 f) h hr
      · simp [step,h,hf,hk,hx.2.2]
    exact ⟨⟨fun i => (w i).1,fun k => (r k).1,fun f => (c f).1⟩,
      fun f => min_le_min (w _).2 (min_le_min (r _).2 (c _).2)⟩
  · simpa [step,h] using hx

theorem seals (x : State I K) (e : I × K) : amount (step m x e) e ≤ 0 := by
  by_cases h : 0 < amount x e
  · rw [amount]
    simp only [step,if_pos h,if_true]
    unfold amount
    rw [min_le_iff,min_le_iff]
    have a := min_choice (x.cash e.1) (min (x.left e.2) (x.cap e))
    have b := min_choice (x.left e.2) (x.cap e)
    rcases a with a|a
    · exact Or.inl (by rw [a,sub_self])
    · rw [a]
      rcases b with b|b <;> simp [b]
  · simpa [step,h] using le_of_not_gt h

def run (x : State I K) (l : List (I × K)) := l.foldl (step m) x

inductive Takes : State I K → List (I × K) → Prop
  | nil (x) : Takes x []
  | cons (x e l) : 0 < amount x e → Takes (step m x e) l → Takes x (e::l)

def stopped (x : State I K) := ∀ e, amount x e ≤ 0

def Terminal (x y : State I K) := stopped y ∧ ∃ l, Takes m x l ∧ run m x l = y

theorem visited {x : State I K} (hx : legal x) (l : List (I × K)) (e : I × K) :
    amount (run m x l) e ≤ amount x e ∧ (e ∈ l → amount (run m x l) e ≤ 0) := by
  induction l generalizing x with
  | nil => simp [run]
  | cons f l ih =>
    obtain ⟨a,b⟩ := step_bounds m hx f
    obtain ⟨c,d⟩ := ih a
    refine ⟨c.trans (b e),fun he => ?_⟩
    rcases List.mem_cons.mp he with rfl|hl
    · exact c.trans (seals m _ _)
    · exact d hl

theorem distinct {x : State I K} {l : List (I × K)} (hx : legal x) (h : Takes m x l) :
    l.Nodup ∧ ∀ e ∈ l, 0 < amount x e := by
  induction h with
  | nil => simp
  | cons x e l he _ ih =>
    obtain ⟨a,b⟩ := step_bounds m hx e
    obtain ⟨c,d⟩ := ih a
    refine ⟨List.nodup_cons.mpr ⟨fun h => not_lt_of_ge (seals m x e) (d e h),c⟩,?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact he
    · exact (d f hf).trans_le (b f)

theorem omit_zero (x : State I K) (l : List (I × K)) :
    ∃ r, Takes m x r ∧ run m x r = run m x l := by
  induction l generalizing x with
  | nil => exact ⟨[],.nil x,rfl⟩
  | cons e l ih =>
    by_cases he : 0 < amount x e
    · obtain ⟨r,h,hr⟩ := ih (step m x e)
      exact ⟨e::r,.cons _ _ _ he h,hr⟩
    · simpa [run,step,he] using ih x

theorem run_stopped {x : State I K} (h : stopped x) (l : List (I × K)) :
    run m x l = x := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have hs : step m x e = x := if_neg (not_lt_of_ge (h e))
    change run m (step m x e) l = x
    rwa [hs]

variable [Fintype I] [Fintype K]

def orders (I K : Type) [Fintype I] [Fintype K] :=
  (univ : Finset (I × K)).toList.permutations

theorem terminal_iff {x y : State I K} (hx : legal x) :
    Terminal m x y ↔ ∃ l ∈ orders I K, run m x l = y := by
  let all := (univ : Finset (I × K)).toList
  have mem (e : I × K) : e ∈ all := mem_toList.mpr (mem_univ e)
  constructor
  · rintro ⟨h,l,hl,rfl⟩
    let r := all.filter fun e => decide (e ∉ l)
    have hr (e : I × K) : e ∈ r ↔ e ∉ l := by simp [r,mem]
    have nd : (l++r).Nodup := List.nodup_append.mpr
      ⟨(distinct m hx hl).1,List.Nodup.filter _ (nodup_toList _),
       List.disjoint_left.mpr fun e he h' => (hr e).mp h' he⟩
    refine ⟨l++r,List.mem_permutations.mpr ((List.perm_ext_iff_of_nodup nd
      (nodup_toList _)).mpr fun e => ?_),?_⟩
    · exact iff_of_true (List.mem_append.mpr (or_iff_not_imp_left.mpr (hr e).mpr)) (mem e)
    · unfold run
      rw [List.foldl_append]
      exact run_stopped m h r
  · rintro ⟨l,hl,rfl⟩
    exact ⟨fun e => (visited m hx l e).2 ((List.mem_permutations.mp hl).mem_iff.mpr
      (mem e)),omit_zero m x l⟩

theorem extrema {x : State I K} (hx : legal x) (f : State I K → ℝ) :
    ∃ a b, Terminal m x a ∧ Terminal m x b ∧
      ∀ y, Terminal m x y → f a ≤ f y ∧ f y ≤ f b := by
  let L := (orders I K).toFinset
  have hL : L.Nonempty := ⟨_, List.mem_toFinset.mpr (List.mem_permutations.mpr
    (List.Perm.refl _))⟩
  obtain ⟨l,hl,lo⟩ := exists_min_image L (fun r => f (run m x r)) hL
  obtain ⟨r,hr,hi⟩ := exists_max_image L (fun r => f (run m x r)) hL
  refine ⟨_,_,(terminal_iff m hx).mpr ⟨l,List.mem_toFinset.mp hl,rfl⟩,
    (terminal_iff m hx).mpr ⟨r,List.mem_toFinset.mp hr,rfl⟩,?_⟩
  intro y hy
  obtain ⟨s,hs,rfl⟩ := (terminal_iff m hx).mp hy
  exact ⟨lo s (List.mem_toFinset.mpr hs),hi s (List.mem_toFinset.mpr hs)⟩


def first : State Bool Bool where
  cash := fun _ => 1
  left := fun _ => 1
  cap := fun e => if e = (true,true) then 0 else 1
  paid := fun _ => 0

def orderA := [(false,false),(false,true),(true,false),(true,true)]
def orderB := [(false,true),(true,false),(false,false),(true,true)]

def received (x : State Bool Bool) := (1-x.left false,1-x.left true)

theorem orders_legal : orderA ∈ orders Bool Bool ∧ orderB ∈ orders Bool Bool := by
  constructor
  · apply List.mem_permutations.mpr
    apply (List.perm_ext_iff_of_nodup (by decide : orderA.Nodup) (nodup_toList _)).mpr
    rintro ⟨i,k⟩
    cases i <;> cases k <;> simp [orderA]
  · apply List.mem_permutations.mpr
    apply (List.perm_ext_iff_of_nodup (by decide : orderB.Nodup) (nodup_toList _)).mpr
    rintro ⟨i,k⟩
    cases i <;> cases k <;> simp [orderB]

theorem immediate_outcomes :
    received (run .S first orderA) = (1,0) ∧ received (run .S first orderB) = (1,1) := by
  norm_num [received,run,orderA,orderB,List.foldl,first,step,amount,adjust,min_def]

theorem no_immediate (Y : List (Bool × Bool) → ℝ × ℝ)
    (forced : ∀ l ∈ orders Bool Bool, Y l = received (run .S first l)) :
    (¬ ∀ l ∈ orders Bool Bool, ∀ r ∈ orders Bool Bool, Y l = Y r) ∧
    (∃ l ∈ orders Bool Bool, ∃ r ∈ orders Bool Bool, (Y l).1 ≤ (Y r).1 ∧ (Y l).2 < (Y r).2) := by
  obtain ⟨a,b⟩ := orders_legal
  have ha := (forced _ a).trans immediate_outcomes.1
  have hb := (forced _ b).trans immediate_outcomes.2
  refine ⟨fun h => ?_,orderA,a,orderB,b,by simp [ha,hb]⟩
  have e := h _ a _ b
  norm_num [ha,hb] at e

end WholeOrder
