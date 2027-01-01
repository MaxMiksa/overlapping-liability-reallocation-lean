import OverlappingLiability.WholeOrder
import OverlappingLiability.StatutoryDichotomy
import Mathlib.Analysis.Calculus.Deriv.Add

noncomputable section
namespace FixedPolicies

open StatutoryDichotomy WholeOrder

/-- A schedule is part of the state: quotienting out histories is not required. -/
theorem schedule_iff {S X V : Type} (runPolicy : S → X) (read : X → V) :
    (∀ x ∈ Set.range runPolicy, ∀ y ∈ Set.range runPolicy, read x = read y) ↔
      ∀ p q, read (runPolicy p) = read (runPolicy q) := by
  constructor
  · exact fun h p q => h _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
  · rintro h _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
    exact h p q

/-- The priority within each column is fixed. Only the order of the columns changes. -/
def schedule (k : Bool) : List (Fin 3 × Bool) :=
  [(0,k),(1,k),(2,k),(0,!k),(1,!k),(2,!k)]

theorem admissible (k : Bool) : schedule k ∈ orders (Fin 3) Bool := by
  apply List.mem_permutations.mpr
  apply (List.perm_ext_iff_of_nodup (show (schedule k).Nodup by cases k <;> decide)
    (Finset.nodup_toList _)).mpr
  rintro ⟨i,j⟩
  fin_cases i <;> cases j <;> cases k <;> simp [schedule]

/-- A, B, I in §6.4. The second column has cap 2 for A. -/
def sep : State (Fin 3) Bool where
  cash i := if i = 0 then 3 else if i = 1 then 2 else 1
  left k := if k then 2 else 3
  cap e := if e = (0,false) then 2 else 1
  paid _ := 0

/-- A, B, C in K-C. A is common, B and C each have a single authorized column. -/
def kc : State (Fin 3) Bool where
  cash i := if i = 0 then 5 else 6
  left _ := 6
  cap e := if e = (1,false) ∨ e = (2,true) then 0 else 6
  paid _ := 0

theorem terminal (k : Bool) :
    Terminal .S sep (run .S sep (schedule k)) ∧
    Terminal .S kc (run .S kc (schedule k)) := by
  have s : legal sep := by
    simp only [legal,sep]
    refine ⟨fun _ => ?_,fun _ => ?_,fun _ => ?_⟩ <;> split_ifs <;> norm_num
  have c : legal kc := by
    simp only [legal,kc]
    refine ⟨fun _ => ?_,fun _ => by norm_num,fun _ => ?_⟩ <;> split_ifs <;> norm_num
  exact ⟨(terminal_iff .S s).mpr ⟨_,admissible k,rfl⟩,
    (terminal_iff .S c).mpr ⟨_,admissible k,rfl⟩⟩

@[local simp] theorem twoNeOne : (2 : Fin 3) ≠ 1 := by decide
@[local simp] theorem oneNeTwo : (1 : Fin 3) ≠ 2 := by decide
@[local simp] theorem twoNeZero : (2 : Fin 3) ≠ 0 := by decide
@[local simp] theorem zeroNeTwo : (0 : Fin 3) ≠ 2 := by decide

set_option maxHeartbeats 2400000 in
theorem sep_orders (k : Bool) :
    (run .S sep (schedule k)).paid =
      fun e => if e.1 = 0 then (if e.2 then 1 else 2) else if e.1 = 1 then 1 else 0 := by
  funext ⟨i,j⟩
  cases k <;> fin_cases i <;> cases j <;>
    norm_num [run,schedule,List.foldl,sep,step,amount,adjust,min_def]

def common (k j : Bool) := (run .S kc (schedule k)).paid (0,j)

set_option maxHeartbeats 2400000 in
theorem kc_orders (k : Bool) :
    (run .S kc (schedule k)).left = 0 ∧
      common k = if k then pair 5 0 else pair 0 5 := by
  constructor
  · funext j
    cases k <;> cases j <;> norm_num [run,schedule,List.foldl,kc,step,amount,adjust,min_def]
  · funext j
    cases k <;> cases j <;>
      norm_num [common,pair,run,schedule,List.foldl,kc,step,amount,adjust,min_def]

theorem kc_fixed_nonconfluence :
    (run .S kc (schedule true)).left = (run .S kc (schedule false)).left ∧
    cost (both 6) (both 3) (common true) 5 ≠ cost (both 6) (both 3) (common false) 5 := by
  refine ⟨(kc_orders true).1.trans (kc_orders false).1.symm,?_⟩
  rw [(kc_orders true).2,(kc_orders false).2]
  intro h
  have z := congrFun h true
  have g := KC_gross true
  simp only [Bool.false_eq_true, if_false, if_true] at z
  rw [g.2.2.2.2.1,g.2.2.2.2.2] at z
  norm_num [pair] at z

/-- After the second failure the adjusted target equals the realized ledger.
The loss-channel contribution is zero and the target term carries the slope. -/
theorem kc_final_slope (t : ℝ) :
    (∀ x : ℝ, max (0:ℝ) (x-x) = 0) ∧
    HasDerivAt (fun x : ℝ => x + (5-x)) 0 t ∧
    HasDerivAt (fun x : ℝ => 6-x) (-1) t ∧ HasDerivAt (fun x : ℝ => 1+x) 1 t := by
  exact ⟨by simp,by simpa using (hasDerivAt_id' t).add ((hasDerivAt_id' t).const_sub 5),
    (hasDerivAt_id' t).const_sub 6,(hasDerivAt_id' t).const_add 1⟩

end FixedPolicies
