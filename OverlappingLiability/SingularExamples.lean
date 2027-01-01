import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace SingularExamples
open Finset Matrix Set
variable {I : Type} [Fintype I]

def incoming (P : I → I → ℝ) (u : I → ℝ) (i : I) := ∑ j, P j i * u j
def net (P : I → I → ℝ) (b u : I → ℝ) (i : I) := b i + incoming P u i - u i

structure Root (P : I → I → ℝ) (c q u : I → ℝ) : Prop where
  nn : ∀ i, 0 ≤ u i
  cap : ∀ i, u i ≤ c i
  eqn : ∀ i, u i = max 0 (q i + incoming P u i)

def active (P : I → I → ℝ) (u : I → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => if 0 < u i then P i j else 0
def block [DecidableEq I] (P : I → I → ℝ) (u : I → ℝ) : Matrix I I ℝ := 1 - active P u

def swap : Fin 2 → Fin 2 → ℝ := ![![0,1],![1,0]]

theorem swap_roots (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) :
    Root swap 1 0 (fun _ => s) := by
  refine ⟨fun _ => h.1,fun _ => h.2,fun i => ?_⟩
  fin_cases i <;> simp [incoming,swap,Fin.sum_univ_two,max_eq_right h.1]

theorem arbitrary_root_singular :
    Root swap 1 0 1 ∧ IsLeast {u | Root swap 1 0 u} 0 ∧
    (∀ i : Fin 2, 0 < (1 : Fin 2 → ℝ) i) ∧ ¬ IsUnit (block swap 1) := by
  refine ⟨swap_roots 1 ⟨zero_le_one,le_rfl⟩,
    ⟨swap_roots 0 ⟨le_rfl,zero_le_one⟩,fun u hu i => hu.nn i⟩,fun _ => zero_lt_one,?_⟩
  rw [← isUnit_transpose, ← mulVec_injective_iff_isUnit]
  intro h
  have eq : (block swap 1)ᵀ *ᵥ (1 : Fin 2 → ℝ) = (block swap 1)ᵀ *ᵥ 0 := by
    rw [mulVec_zero,block,transpose_sub,transpose_one,sub_mulVec,one_mulVec,sub_eq_zero]
    funext i
    fin_cases i <;> simp [mulVec,dotProduct,active,swap,Fin.sum_univ_two]
  exact one_ne_zero (h eq)

abbrev Person := Fin 4
abbrev Item := Fin 3

theorem vec32 {α : Type} (a : α) (b : Fin 2 → α) :
    vecCons a b (2 : Fin 3) = b 1 := rfl
theorem vec42 {α : Type} (a : α) (b : Fin 3 → α) :
    vecCons a b (2 : Fin 4) = b 1 := rfl
theorem vec43 {α : Type} (a : α) (b : Fin 3 → α) :
    vecCons a b (3 : Fin 4) = b 2 := rfl
attribute [local simp] vec32 vec42 vec43

def W : Person → ℝ := ![1,1,0,2]
def x (t : ℝ) : Item → Person → ℝ :=
  ![![0,1-t,0,t],![1,0,0,0],![0,t,0,1-t]]
def target : Item → Person → ℝ :=
  ![![1,0,0,0],![0,1,0,0],![0,0,1,0]]
def rows (y : Item → Person → ℝ) (i : Person) := ∑ k, y k i
def diff (t : ℝ) (k : Item) := x t k - target k
def excess (y : Person → ℝ) (i : Person) := max 0 (y i)
def shortfall (y : Person → ℝ) (i : Person) := max 0 (-y i)
def total (y : Person → ℝ) := ∑ i, excess y i
def fractions (y : Person → ℝ) (i : Person) :=
  if total y = 0 then 0 else excess y i / total y
def paired (y : Person → ℝ) (i j : Person) := shortfall y i * fractions y j
def L (t : ℝ) (i j : Person) := ∑ k, paired (diff t k) i j
def cap (t : ℝ) (i : Person) := ∑ j, L t i j
def P (t : ℝ) (i j : Person) := if cap t i = 0 then 0 else L t i j / cap t i
def edges (t : ℝ) : Person → Person → ℝ :=
  ![![0,1-t,0,t],![1,0,0,0],![0,t,0,1-t],![0,0,0,0]]
def C : Person → ℝ := ![1,1,1,0]
def X : Person → ℝ := ![1,1,0,1]
def Q : Person → ℝ := ![0,0,1,-2]

theorem cash (t : ℝ) : rows (x t) = X ∧ rows target = C ∧ rows target - W = Q ∧
    X ≤ W ∧ W - X = ![0,0,0,1] := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals first | funext i | intro i
  all_goals fin_cases i <;> norm_num [rows,Fin.sum_univ_three,x,X,target,W,Q,C]

variable {t : ℝ}

theorem feasible (ht : t ∈ Icc (0:ℝ) 1) :
    (∀ k i, x t k i ∈ Icc (0:ℝ) 1) ∧
    (∀ k, ∑ i, x t k i = 1) ∧ (∀ k, ∑ i, target k i = 1) ∧ rows (x t) ≤ W := by
  obtain ⟨lo,hi⟩ := ht
  refine ⟨?_,?_,?_,by rw [(cash t).1]; exact (cash t).2.2.2.1⟩
  · intro k i
    fin_cases k <;> fin_cases i <;> norm_num [x,lo,hi,sub_nonneg.mpr hi]
  · intro k
    fin_cases k <;> norm_num [x,Fin.sum_univ_four]
  · intro k
    fin_cases k <;> norm_num [target,Fin.sum_univ_four]

theorem parts (ht : t ∈ Icc (0:ℝ) 1) (k : Item) :
    excess (diff t k) = x t k ∧ shortfall (diff t k) = target k := by
  constructor <;> funext i <;> fin_cases k <;> fin_cases i <;>
    norm_num [excess,shortfall,diff,x,target,max_eq_right ht.1,
      max_eq_right (sub_nonneg.mpr ht.2),max_eq_left (neg_nonpos.mpr ht.1),
      max_eq_left (neg_nonpos.mpr (sub_nonneg.mpr ht.2)),max_eq_left (sub_nonpos.mpr ht.2)]

theorem matching (ht : t ∈ Icc (0:ℝ) 1) :
    L t = edges t ∧ cap t = C ∧ P t = edges t := by
  have h (k : Item) : total (diff t k) = 1 := by
    unfold total
    rw [(parts ht k).1,(feasible ht).2.1]
  have e : L t = edges t := by
    funext i j
    simp only [L,paired,fractions,h,if_neg one_ne_zero,div_one,
      (parts ht _).1,(parts ht _).2,Fin.sum_univ_three]
    fin_cases i <;> simp [target,edges,x]
    fin_cases j <;> rfl
  have c : cap t = C := by
    funext i
    fin_cases i <;> norm_num [cap,e,edges,C,Fin.sum_univ_four]
  refine ⟨e,c,?_⟩
  funext i j
  fin_cases i <;> simp [P,c,e,C,edges]
  fin_cases j <;> rfl


def family (s : ℝ) : Person → ℝ := ![s,s,1,0]

theorem incoming_edges (t : ℝ) (u : Person → ℝ) :
    incoming (edges t) u =
    ![u 1, (1-t)*u 0 + t*u 2, 0, t*u 0 + (1-t)*u 2] := by
  funext i
  fin_cases i <;> simp [incoming,edges,Fin.sum_univ_four]

theorem roots (ht : t ∈ Icc (0:ℝ) 1) (u : Person → ℝ) :
    Root (edges t) C Q u ↔ ∃ s ∈ Icc (0:ℝ) 1, t * (1-s) = 0 ∧ u = family s := by
  constructor
  · intro h
    have a : u 0 = u 1 := by
      simpa [incoming_edges,Q,max_eq_right (h.nn 1)] using h.eqn 0
    have b : u 2 = 1 := by simpa [incoming_edges,Q] using h.eqn 2
    have c : u 3 = 0 := le_antisymm (h.cap 3) (h.nn 3)
    have r : 0 ≤ (1-t)*u 0 + t*u 2 :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (h.nn 0)) (mul_nonneg ht.1 (h.nn 2))
    have e : u 1 = (1-t)*u 0 + t*u 2 := by
      simpa [incoming_edges,Q,max_eq_right r] using h.eqn 1
    rw [b,a] at e
    refine ⟨u 1,⟨h.nn 1,h.cap 1⟩,by linarith,?_⟩
    funext i
    fin_cases i <;> simp [family,a,b,c]
  · rintro ⟨s,⟨lo,hi⟩,e,rfl⟩
    have z : (1-t)*s + t = s := by linarith
    have n : -2 + (t*s+(1-t)) ≤ 0 := by linarith
    constructor
    · intro i
      fin_cases i <;> norm_num [family,lo]
    · intro i
      fin_cases i <;> norm_num [family,C,hi]
    · intro i
      rw [incoming_edges]
      fin_cases i <;> norm_num [family,Q,z,max_eq_right lo,max_eq_left n]

def least (t : ℝ) := family (if t = 0 then 0 else 1)

theorem least_root (ht : t ∈ Icc (0:ℝ) 1) :
    IsLeast {u | Root (P t) (cap t) (rows target - W) u} (least t) := by
  rw [(matching ht).2.2,(matching ht).2.1,(cash t).2.2.1]
  constructor
  · apply (roots ht _).2
    unfold least
    split
    · next h => exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [h,zero_mul],rfl⟩
    · exact ⟨1,⟨zero_le_one,le_rfl⟩,by simp,rfl⟩
  · intro u hu
    obtain ⟨s,hs,e,rfl⟩ := (roots ht u).1 hu
    by_cases h : t = 0
    · intro i
      fin_cases i <;> simp [least,h,family,hs.1]
    · have eq : 1 = s := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left h)
      simp [least,h,eq]

theorem net_all (ht : t ∈ Icc (0:ℝ) 1) {u : Person → ℝ}
    (hu : Root (P t) (cap t) (rows target - W) u) :
    net (P t) (rows target) u = X := by
  rw [(matching ht).2.2,(matching ht).2.1,(cash t).2.2.1] at hu
  obtain ⟨s,_,e,rfl⟩ := (roots ht u).1 hu
  rw [(matching ht).2.2,(cash t).2.1]
  funext i
  fin_cases i <;> simp [net,incoming_edges,C,X,family] <;> linarith


theorem conservation (ht : t ∈ Icc (0:ℝ) 1) :
    cap t - incoming (P t) (cap t) = rows target - rows (x t) := by
  rw [(matching ht).2.2,(matching ht).2.1,(cash t).1,(cash t).2.1,incoming_edges]
  funext i
  fin_cases i <;> norm_num [C,X]

def Payment (t : ℝ) (p : Person → ℝ) :=
  ∀ i, 0 ≤ p i ∧ p i ≤ cap t i ∧
    p i = min (cap t i) (W i - rows (x t) i + incoming (P t) p i)

theorem payment_iff (ht : t ∈ Icc (0:ℝ) 1) (p : Person → ℝ) :
    Payment t p ↔ Root (P t) (cap t) (rows target - W) (cap t - p) := by
  have f (i : Person) : (rows target - W) i + incoming (P t) (cap t - p) i =
      cap t i - (W i - rows (x t) i + incoming (P t) p i) := by
    have h := congrFun (conservation ht) i
    simp only [Pi.sub_apply,incoming,mul_sub,sum_sub_distrib] at h ⊢
    linarith
  have eq (i : Person) :
      (cap t - p) i = max 0 ((rows target - W) i + incoming (P t) (cap t - p) i) ↔
      p i = min (cap t i) (W i - rows (x t) i + incoming (P t) p i) := by
    rw [f, Pi.sub_apply]
    rcases le_total (cap t i) (W i - rows (x t) i + incoming (P t) p i) with h | h
    · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),sub_eq_zero,eq_comm]
    · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h),sub_right_inj]
  exact ⟨fun h => ⟨fun i => sub_nonneg.mpr (h i).2.1,fun i => sub_le_self _ (h i).1,
    fun i => (eq i).2 (h i).2.2⟩,fun h i => ⟨(sub_le_self_iff _).mp (h.cap i),
      sub_nonneg.mp (h.nn i),(eq i).1 (h.eqn i)⟩⟩

theorem greatest_payment (ht : t ∈ Icc (0:ℝ) 1) :
    IsGreatest {p | Payment t p} (cap t - least t) := by
  constructor
  · apply (payment_iff ht _).2
    rw [sub_sub_cancel]
    exact (least_root ht).1
  · intro p hp i
    have h := (least_root ht).2 ((payment_iff ht p).1 hp) i
    simp only [Pi.sub_apply] at h ⊢
    linarith

def defaults (t : ℝ) := {i : Person | 0 < least t i}

theorem jump_zero :
    least 0 = ![0,0,1,0] ∧ defaults 0 = {2} ∧ cap 0 - least 0 = ![1,1,0,0] := by
  have h : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  rw [(matching h).2.1]
  refine ⟨by simp [least,family],?_,?_⟩
  · ext i
    fin_cases i <;> norm_num [defaults,least,family] <;> decide
  · funext i
    fin_cases i <;> norm_num [C,least,family]

theorem jump_pos (ht : t ∈ Icc (0:ℝ) 1) (pos : 0 < t) :
    least t = ![1,1,1,0] ∧ defaults t = {0,1,2} ∧ cap t - least t = 0 := by
  rw [(matching ht).2.1]
  refine ⟨by simp [least,family,pos.ne'],?_,?_⟩
  · ext i
    fin_cases i <;> norm_num [defaults,least,family,pos.ne'] <;> decide
  · funext i
    fin_cases i <;> norm_num [C,least,family,pos.ne']

theorem discontinuous : ¬ ContinuousWithinAt least (Icc (0:ℝ) 1) 0 := by
  intro h
  have hc : ContinuousWithinAt (fun t => least t 0) (Icc (0:ℝ) 1) 0 :=
    (continuous_apply (0 : Person)).continuousAt.comp_continuousWithinAt h
  obtain ⟨δ,hd,he⟩ := Metric.continuousWithinAt_iff.mp hc 1 zero_lt_one
  let r := min 1 (δ / 2)
  have hr : 0 < r := lt_min zero_lt_one (by linarith)
  have e := he (x := r) ⟨hr.le,min_le_left _ _⟩ (by
    rw [Real.dist_eq,sub_zero,abs_of_pos hr]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
  norm_num [Real.dist_eq,least,family,hr.ne'] at e

theorem net_constant (ht : t ∈ Icc (0:ℝ) 1) :
    net (P t) (rows target) (least t) = ![1,1,0,1] :=
  net_all ht (least_root ht).1


theorem all_payments (ht : t ∈ Icc (0:ℝ) 1) (p : Person → ℝ) :
    Payment t p ↔ ∃ s ∈ Icc (0:ℝ) 1, t*s = 0 ∧ p = ![s,s,0,0] := by
  rw [payment_iff ht,(matching ht).2.2,(matching ht).2.1,(cash t).2.2.1,roots ht]
  constructor
  · rintro ⟨r,⟨lo,hi⟩,e,h⟩
    refine ⟨1-r,⟨by linarith,by linarith⟩,e,?_⟩
    rw [← sub_sub_cancel C p,h]
    funext i
    fin_cases i <;> simp [C,family]
  · rintro ⟨s,⟨lo,hi⟩,e,rfl⟩
    refine ⟨1-s,⟨by linarith,by linarith⟩,by simpa using e,?_⟩
    funext i
    fin_cases i <;> simp [C,family]

theorem equity (ht : t ∈ Icc (0:ℝ) 1) {p : Person → ℝ} (hp : Payment t p) :
    incoming (P t) p = p ∧ W - rows (x t) + incoming (P t) p - p = ![0,0,0,1] := by
  obtain ⟨s,_,e,rfl⟩ := (all_payments ht p).1 hp
  have h : incoming (P t) ![s,s,0,0] = ![s,s,0,0] := by
    rw [(matching ht).2.2,incoming_edges]
    funext i
    fin_cases i <;> simp [e]
    linarith
  rw [h,add_sub_cancel_right,(cash t).1]
  exact ⟨rfl,(cash t).2.2.2.2⟩

/-- The positive-side mask retained at t=0 admits a circulation. -/
theorem frozen_singular : ¬ IsUnit (block (P 0) (family 1)) := by
  have ht : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  rw [(matching ht).2.2,← isUnit_transpose,← mulVec_injective_iff_isUnit]
  intro h
  let v : Person → ℝ := ![1,1,0,0]
  have eq : (block (edges 0) (family 1))ᵀ *ᵥ v = (block (edges 0) (family 1))ᵀ *ᵥ 0 := by
    rw [mulVec_zero,block,transpose_sub,transpose_one,sub_mulVec,one_mulVec,sub_eq_zero]
    funext i
    fin_cases i <;> norm_num [mulVec,dotProduct,active,family,edges,v,Fin.sum_univ_four]
  have z := congrFun (h eq) 0
  norm_num [v] at z

structure Data (P : I → I → ℝ) (c q : I → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ P i j
  rows : ∀ i, ∑ j, P i j ≤ 1
  full : ∀ i, 0 < c i → ∑ j, P i j = 1
  cap : ∀ i, 0 ≤ c i
  feasible : ∀ i, q i + incoming P c i ≤ c i

theorem valid (ht : t ∈ Icc (0:ℝ) 1) : Data (P t) (cap t) (rows target - W) := by
  have row (i : Person) : ∑ j, P t i j = cap t i := by
    rw [(matching ht).2.2,cap,(matching ht).1]
  constructor
  · intro i j
    rw [(matching ht).2.2]
    fin_cases i <;> fin_cases j <;> norm_num [edges,ht.1,sub_nonneg.mpr ht.2]
  · intro i
    rw [row,(matching ht).2.1]
    fin_cases i <;> norm_num [C]
  · intro i
    rw [row,(matching ht).2.1]
    fin_cases i <;> norm_num [C]
  · intro i
    rw [(matching ht).2.1]
    fin_cases i <;> norm_num [C]
  · intro i
    have h := congrFun (conservation ht) i
    simp only [Pi.sub_apply] at h ⊢
    linarith [(feasible ht).2.2.2 i]

theorem swap_valid : Data swap 1 0 := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [swap]
  all_goals intro i; fin_cases i <;> norm_num [swap,incoming,Fin.sum_univ_two]

end SingularExamples
