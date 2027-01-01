import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace PriorSeparation
open Finset Matrix Filter Topology
variable {I : Type} [Fintype I]

theorem vec32 {α : Type} (a : α) (b : Fin 2 → α) :
    vecCons a b (2 : Fin 3) = b 1 := rfl
theorem vec42 {α : Type} (a : α) (b : Fin 3 → α) :
    vecCons a b (2 : Fin 4) = b 1 := rfl
theorem vec43 {α : Type} (a : α) (b : Fin 3 → α) :
    vecCons a b (3 : Fin 4) = b 2 := rfl
attribute [local simp] vec32 vec42 vec43

def short (b x : I → ℝ) (i : I) := max 0 (b i - x i)
def volume (b x : I → ℝ) := ∑ i, short b x i
def matchR (b x : I → ℝ) (i j : I) :=
  if volume b x = 0 then 0 else short b x i * short x b j / volume b x
def row (L : I → I → ℝ) (i : I) := ∑ j, L i j
def prob (L : I → I → ℝ) (i j : I) := if row L i = 0 then 0 else L i j / row L i
def incoming (P : I → I → ℝ) (p : I → ℝ) (i : I) := ∑ j, P j i * p j
def Clears (L : I → I → ℝ) (e p : I → ℝ) :=
  ∀ i, 0 ≤ p i ∧ p i ≤ row L i ∧ p i = min (row L i) (e i + incoming (prob L) p i)

abbrev Tri := Fin 3
def w : Tri → ℝ := ![1,4,4]
def b : Tri → ℝ := ![2,1,1]
def x (s : ℝ) : Tri → ℝ := ![s,2,2-s]
def e (s : ℝ) := w - x s
def L (s : ℝ) := matchR b (x s)
def P (s : ℝ) := prob (L s)
def flow (s : ℝ) : Tri → ℝ := ![1-s,0,0]
def burden (s : ℝ) := x s + flow s - incoming (P s) (flow s)

variable {s : ℝ}

theorem d1_ledger (h : s ∈ Set.Ioo (0:ℝ) 1) :
    (∀ i, 0 ≤ x s i ∧ x s i ≤ 4 ∧ x s i ≤ w i) ∧
    ∑ i, x s i = 4 ∧ ∑ i, b i = 4 ∧ e s = ![1-s,2,2+s] := by
  obtain ⟨lo,hi⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [x,w] <;> repeat' first | constructor | linarith
  · simp [x,Fin.sum_univ_three]
    ring
  · norm_num [b,Fin.sum_univ_three]
  · funext i
    fin_cases i <;> norm_num [e,x,w]
    ring

theorem d1_match (h : s ∈ Set.Ioo (0:ℝ) 1) :
    L s = ![![0,1,1-s],0,0] ∧ row (L s) = ![2-s,0,0] ∧
    P s = ![![0,1/(2-s),(1-s)/(2-s)],0,0] := by
  obtain ⟨lo,hi⟩ := h
  have pos : 0 < 2-s := by linarith
  have d : short b (x s) = ![2-s,0,0] := by
    funext i
    fin_cases i <;> norm_num [short,b,x,max_eq_right pos.le,
      max_eq_left (by linarith : 1-(2-s) ≤ 0), max_eq_left (by linarith : s-1 ≤ 0)]
  have a : short (x s) b = ![0,1,1-s] := by
    funext i
    fin_cases i <;> norm_num [short,b,x,max_eq_left (by linarith : s-2 ≤ 0),
      max_eq_right (by linarith : 0 ≤ 2-s-1),max_eq_right (by linarith : 0 ≤ 1-s)]
    ring
  have v : volume b (x s) = 2-s := by simp [volume,d,Fin.sum_univ_three]
  have l : L s = ![![0,1,1-s],0,0] := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [L,matchR,v,pos.ne',d,a,mul_div_cancel_left₀ _ pos.ne']
  have c : row (L s) = ![2-s,0,0] := by
    funext i
    fin_cases i <;> simp [row,l,Fin.sum_univ_three]
    ring
  refine ⟨l,c,?_⟩
  funext i j
  rw [P,prob,c,l]
  fin_cases i <;> simp [pos.ne']
  fin_cases j <;> simp

theorem d1_incoming (h : s ∈ Set.Ioo (0:ℝ) 1) (p : Tri → ℝ) :
    incoming (P s) p = ![0,1/(2-s)*p 0,(1-s)/(2-s)*p 0] := by
  rw [(d1_match h).2.2]
  funext i
  fin_cases i <;> simp [incoming,Fin.sum_univ_three]

theorem d1_stable (h : s ∈ Set.Ioo (0:ℝ) 1) :
    (∀ i j, 0 < P s i j ↔ i = 0 ∧ j ≠ 0) ∧
    e s 0 + incoming (P s) (flow s) 0 < row (L s) 0 ∧
    (∀ i, i ≠ 0 → row (L s) i < e s i + incoming (P s) (flow s) i) := by
  have a : 0 < 1-s := sub_pos.mpr h.2
  have z : 0 < 2-s := by linarith
  have p := div_pos a z
  have q := one_div_pos.mpr z
  rw [d1_incoming h,(d1_ledger h).2.2.2,(d1_match h).2.1,(d1_match h).2.2]
  refine ⟨?_,by simp,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [p,q]
    linarith
  · intro i hi
    rw [one_div] at q
    fin_cases i <;> norm_num [flow] at hi ⊢ <;> linarith [mul_pos p a,mul_pos q a,h.1]


theorem d1_clearing (h : s ∈ Set.Ioo (0:ℝ) 1) (p : Tri → ℝ) :
    Clears (L s) (e s) p ↔ p = flow s := by
  have c := (d1_match h).2.1
  have e0 := (d1_ledger h).2.2.2
  constructor
  · intro hp
    funext i
    obtain ⟨lo,hi,f⟩ := hp i
    change p i = min _ (e s i + incoming (P s) p i) at f
    rw [d1_incoming h,c,e0] at f
    rw [c] at hi
    fin_cases i <;> simp [flow,min_eq_right (by linarith : 1-s ≤ 2-s)] at * <;> linarith
  · rintro rfl i
    refine ⟨?_,?_,?_⟩
    · fin_cases i <;> simp [flow,sub_nonneg.mpr h.2.le]
    · rw [c]
      fin_cases i <;> simp [flow]
    · change flow s i = min (row (L s) i) (e s i + incoming (P s) (flow s) i)
      by_cases hi : i = 0
      · subst i
        rw [min_eq_right (d1_stable h).2.1.le]
        rw [d1_incoming h,e0]
        simp [flow]
      · rw [min_eq_left ((d1_stable h).2.2 i hi).le,c]
        fin_cases i <;> simp [flow] at *

theorem d1_output (h : s ∈ Set.Ioo (0:ℝ) 1) :
    row (L s) - flow s = ![1,0,0] ∧ burden s 1 = 1 + (2-s)⁻¹ := by
  have hn : 2-s ≠ 0 := by linarith [h.2]
  constructor
  · rw [(d1_match h).2.1]
    funext i
    fin_cases i <;> simp [flow]
    ring
  · simp [burden,d1_incoming h,x,flow]
    field_simp
   
    ring

def delta (s : ℝ) (i j : Tri) := deriv (fun t => P t i j) s
def fixedDomain (s : ℝ) :=
  (∀ i, deriv (fun t => row (L t) i) s = 0) ∧
  (∀ i, deriv (fun t => e t i) s = 0) ∧
  (∀ j, ∑ i, row (L s) i * delta s i j = 0) ∧
  (∀ i, delta s i i = 0) ∧ (∀ i, ∑ j, delta s i j = 0) ∧
  (∀ i j, P s i j = 0 → delta s i j = 0)

theorem d1_derivatives (h : s ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => row (L t) 0) (-1) s ∧
    HasDerivAt (fun t => e t 0) (-1) s ∧
    HasDerivAt (fun t => P t 0 1) (1/(2-s)^2) s ∧
    HasDerivAt (fun t => burden t 1) (1/(2-s)^2) s := by
  have near := isOpen_Ioo.mem_nhds h
  have hn : 2-s ≠ 0 := by linarith [h.2]
  have inv : HasDerivAt (fun t : ℝ => (2-t)⁻¹) (1/(2-s)^2) s := by
    simpa using (((hasDerivAt_id' s).const_sub 2).inv hn)
  refine ⟨((hasDerivAt_id' s).const_sub 2).congr_of_eventuallyEq ?_,
    ((hasDerivAt_id' s).const_sub 1).congr_of_eventuallyEq ?_,
    inv.congr_of_eventuallyEq ?_,(inv.const_add 1).congr_of_eventuallyEq ?_⟩
  · exact Filter.eventually_of_mem near fun t ht => congrFun (d1_match ht).2.1 0
  · exact Filter.eventually_of_mem near fun t ht => congrFun (d1_ledger ht).2.2.2 0
  · exact Filter.eventually_of_mem near fun t ht => by simp [(d1_match ht).2.2]
  · exact Filter.eventually_of_mem near fun t ht => (d1_output ht).2

theorem D1 (h : s ∈ Set.Ioo (0:ℝ) 1) :
    deriv (fun t => row (L t) 0) s ≠ 0 ∧ deriv (fun t => e t 0) s ≠ 0 ∧
    (∑ i, row (L s) i * delta s i 1) = 1/(2-s) ∧
    (∑ i, row (L s) i * delta s i 1) ≠ 0 ∧ ¬ fixedDomain s := by
  obtain ⟨a,b',c,_⟩ := d1_derivatives h
  have hn : 2-s ≠ 0 := by linarith [h.2]
  have e' : ∑ i, row (L s) i * delta s i 1 = 1/(2-s) := by
    simp [(d1_match h).2.1,Fin.sum_univ_three,delta,c.deriv]
    field_simp
   
    ring
  have ne := e'.trans_ne (one_div_ne_zero hn)
  exact ⟨by rw [a.deriv]; norm_num,by rw [b'.deriv]; norm_num,e',ne,fun f => ne (f.2.2.1 1)⟩


/- K-C: 0=issuer, 1=hub, 2 and 3=exclusive parties. True denotes
the first claim (owner 2); first is the claim served first. -/
abbrev Four := Fin 4
def wallet : Four → ℝ := ![0,5,6,6]
def callA (first k : Bool) : ℕ :=
  let initial := min 3 5
  if k = first then initial else min 3 (5-initial)
def ledgerN (first k : Bool) : Four → ℕ :=
  let paid := callA first k
  ![0,paid,if k then 6-paid else 0,if k then 0 else 6-paid]
def ledger (first k : Bool) (i : Four) : ℝ := ledgerN first k i
def outlay (first : Bool) (i : Four) := ∑ k, ledger first k i
def initialTarget (k : Bool) : Four → ℝ := ![2,2,if k then 2 else 0,if k then 0 else 2]
def initialL (first k : Bool) := matchR (initialTarget k) (ledger first k)
def initialDebt (first : Bool) (i j : Four) := ∑ k, initialL first k i j

theorem d2_ledger (first : Bool) :
    (∀ k i, ledger first k i ∈ Set.Icc (0:ℝ) 6) ∧
    (∀ k, ∑ i, ledger first k i = 6) ∧ outlay first ≤ wallet ∧
    outlay first = if first then ![0,5,3,4] else ![0,5,4,3] := by
  refine ⟨?_,?_,?_,?_⟩
  · intro k i
    cases first <;> cases k <;> fin_cases i <;> norm_num [ledger,ledgerN,callA]
  · intro k
    cases first <;> cases k <;> norm_num [ledger,ledgerN,callA,Fin.sum_univ_four]
  · intro i
    cases first <;> fin_cases i <;> norm_num [wallet,outlay,Fintype.sum_bool,ledger,ledgerN,callA]
  · funext i
    cases first <;> fin_cases i <;> norm_num [outlay,Fintype.sum_bool,ledger,ledgerN,callA]

theorem d2_initial (first k : Bool) (i j : Four) :
    initialL first k i j =
      if i = 0 then ledger first k j - (if j = 0 then 0 else initialTarget k j) else 0 := by
  have v : volume (initialTarget k) (ledger first k) = 2 := by
    cases first <;> cases k <;>
      norm_num [volume,short,Fin.sum_univ_four,initialTarget,ledger,ledgerN,callA]
  have d : short (initialTarget k) (ledger first k) i = if i = 0 then 2 else 0 := by
    cases first <;> cases k <;> fin_cases i <;>
      norm_num [short,initialTarget,ledger,ledgerN,callA]
  rw [initialL,matchR,v,d]
  by_cases h : i = 0
  · cases first <;> cases k <;> fin_cases j <;>
      norm_num [short,h,initialTarget,ledger,ledgerN,callA]
  · simp [h]

theorem d2_initial_debt (first : Bool) :
    initialDebt first = ![![0,1,if first then 1 else 2,if first then 2 else 1],0,0,0] := by
  funext i j
  simp only [initialDebt,Fintype.sum_bool,d2_initial]
  cases first <;> fin_cases i <;> fin_cases j <;>
    norm_num [ledger,ledgerN,initialTarget,callA]

/-- Resource admissibility includes all final schedules, without even
requiring pro rata payment or maximality. -/
def Legal (first : Bool) (N M : Four → Four → ℝ) :=
  (∀ i j, 0 ≤ M i j ∧ M i j ≤ N i j) ∧
  ∀ i, row M i ≤ wallet i - outlay first i + ∑ j, M j i

theorem only_zero (first : Bool) (N : Four → Four → ℝ) (d : Four)
    (hN : ∀ i j, 0 ≤ N i j) (one : ∀ i j, i ≠ d → N i j = 0)
    (diag : N d d = 0) (spent : outlay first d = wallet d)
    (M : Four → Four → ℝ) : Legal first N M ↔ M = 0 := by
  constructor
  · rintro ⟨box,budget⟩
    have zero (i j : Four) (h : N i j = 0) : M i j = 0 :=
      le_antisymm ((box i j).2.trans_eq h) (box i j).1
    have inc : ∑ j, M j d = 0 := by
      apply sum_eq_zero
      intro j _
      by_cases e : j = d
      · subst j; exact zero d d diag
      · exact zero j d (one j d e)
    have bound := budget d
    rw [spent,sub_self,inc,add_zero] at bound
    funext i j
    by_cases eq : i = d
    · subst i
      exact le_antisymm ((single_le_sum (f := M d) (fun k _ => (box d k).1)
        (mem_univ j)).trans bound) (box d j).1
    · exact zero i j (one i j eq)
  · rintro rfl
    exact ⟨fun i j => ⟨le_rfl,hN i j⟩,fun i => by
      simpa [row] using (d2_ledger first).2.2.1 i⟩


theorem issuer_zero (first : Bool) (M : Four → Four → ℝ) :
    Legal first (initialDebt first) M ↔ M = 0 := by
  apply only_zero first _ 0
  · intro i j
    rw [d2_initial_debt]
    cases first <;> fin_cases i <;> fin_cases j <;> norm_num
  · intro i j h
    rw [d2_initial_debt]
    fin_cases i <;> simp at h ⊢
  · rw [d2_initial_debt]; rfl
  · rw [(d2_ledger first).2.2.2]
    cases first <;> rfl

def failed (first k : Bool) := row (initialL first k) 0

theorem issuer_failure (first k : Bool) : failed first k = 2 := by
  simp only [failed,row,Fin.sum_univ_four,d2_initial]
  cases first <;> cases k <;> norm_num [ledger,ledgerN,callA,initialTarget,
    show (2 : Four) ≠ 0 by decide,show (3 : Four) ≠ 0 by decide]

def adjusted (first k : Bool) (i : Four) :=
  if i = 0 then 0 else initialTarget k i + failed first k * initialTarget k i / (2+2)
def layer (first k : Bool) := matchR (adjusted first k) (ledger first k)
def network (first : Bool) (i j : Four) := ∑ k, layer first k i j

theorem d2_adjusted (first k : Bool) :
    adjusted first k = ![0,3,if k then 3 else 0,if k then 0 else 3] ∧
    ∑ i, adjusted first k i = 6 := by
  have eq : adjusted first k = ![0,3,if k then 3 else 0,if k then 0 else 3] := by
    funext i
    cases k <;> fin_cases i <;> norm_num [adjusted,issuer_failure,initialTarget]
  rw [eq]
  cases k <;> norm_num [Fin.sum_univ_four]

theorem layer_volume (first k : Bool) :
    volume (adjusted first k) (ledger first k) = if k = first then 0 else 1 := by
  rw [(d2_adjusted first k).1]
  cases first <;> cases k <;>
    norm_num [volume,short,Fin.sum_univ_four,ledger,ledgerN,callA]

theorem d2_network (first : Bool) :
    network first = ![0,![0,0,if first then 0 else 1,if first then 1 else 0],0,0] := by
  funext i j
  simp only [network,Fintype.sum_bool,layer,matchR,layer_volume]
  cases first <;> norm_num
  all_goals
    simp only [(d2_adjusted _ _).1]
    fin_cases i <;> fin_cases j <;> norm_num [short,ledger,ledgerN,callA]

theorem d2_unique (first : Bool) (M : Four → Four → ℝ) :
    Legal first (network first) M ↔ M = 0 := by
  apply only_zero first _ 1
  · intro i j
    rw [d2_network]
    cases first <;> fin_cases i <;> fin_cases j <;> norm_num
  · intro i j h
    rw [d2_network]
    fin_cases i <;> simp at h ⊢
  · rw [d2_network]; rfl
  · rw [(d2_ledger first).2.2.2]
    cases first <;> rfl

def finalCash (first : Bool) (M : Four → Four → ℝ) (i : Four) :=
  outlay first i + row M i - ∑ j, M j i

theorem d2_outcome {first : Bool} {M : Four → Four → ℝ}
    (h : Legal first (network first) M) :
    finalCash first M = if first then ![0,5,3,4] else ![0,5,4,3] := by
  rw [(d2_unique first M).mp h]
  funext i
  simp [finalCash,row,(d2_ledger first).2.2.2]

def LegalN (first : Bool) (M : Four → Four → ℕ) :=
  Legal first (network first) (fun i j => (M i j : ℝ))

def netN (first : Bool) (M : Four → Four → ℕ) (i : Four) :=
  (∑ k, ledgerN first k i) + (∑ j, M i j) - ∑ j, M j i

theorem d2_discrete (first : Bool) (M : Four → Four → ℕ) :
    (LegalN first M ↔ M = 0) ∧
    (LegalN first M → netN first M 2 = if first then 3 else 4) := by
  have eq : LegalN first M ↔ M = 0 := by
    rw [LegalN,d2_unique]
    constructor
    · intro h
      funext i j
      have e := congrFun (congrFun h i) j
      simpa using e
    · rintro rfl
      funext i j
      simp
  refine ⟨eq,fun h => ?_⟩
  rw [eq.mp h]
  cases first <;> norm_num [netN,Fintype.sum_bool,ledgerN,callA]


/-- The quantifiers differ even with arbitrary resource-respecting
terminal matrices as schedules. Neither network has an empty domain. -/
theorem D2 :
    (∀ f, ∃! M, Legal f (network f) M) ∧
    (∀ f M N, Legal f (network f) M → Legal f (network f) N →
      finalCash f M = finalCash f N) ∧
    network true ≠ network false ∧
    (∀ M N, Legal true (network true) M → Legal false (network false) N →
      M = N ∧ finalCash true M 2 = 3 ∧ finalCash false N 2 = 4) := by
  refine ⟨fun f => ⟨0,(d2_unique f _).2 rfl,fun M h => (d2_unique f M).1 h⟩,
    fun f M N h k => (d2_outcome h).trans (d2_outcome k).symm,?_,?_⟩
  · intro h
    have e := congrFun (congrFun h 1) 2
    norm_num [d2_network] at e
  · intro M N h k
    rw [d2_outcome h,d2_outcome k]
    exact ⟨((d2_unique _ _).1 h).trans ((d2_unique _ _).1 k).symm,rfl,rfl⟩

/-- The putative common network may use any state and schedule types.
Only terminal-state confluence and a single history-blind readout matter. -/
theorem D2_no_fixed_encoding {Schedule State : Type*}
    (allowed : Schedule → Prop) (terminal : Schedule → State)
    (confluent : ∀ σ τ, allowed σ → allowed τ → terminal σ = terminal τ) :
    ¬ ∃ read : State → ℝ, ∀ f : Bool, ∃ σ M, allowed σ ∧ Legal f (network f) M ∧
      read (terminal σ) = finalCash f M 2 := by
  rintro ⟨read,h⟩
  obtain ⟨σ,M,hs,hm,em⟩ := h true
  obtain ⟨τ,N,ht,hn,en⟩ := h false
  obtain ⟨_,a,c⟩ := D2.2.2.2 M N hm hn
  have eq := em.symm.trans ((congrArg read (confluent σ τ hs ht)).trans en)
  rw [a,c] at eq
  norm_num at eq

theorem d2_discrete_unique (first : Bool) : ∃! M, LegalN first M :=
  ⟨0,(d2_discrete first 0).1.mpr rfl,fun M h => (d2_discrete first M).1.mp h⟩

theorem D2_no_discrete_encoding {Schedule State : Type*}
    (allowed : Schedule → Prop) (terminal : Schedule → State)
    (confluent : ∀ σ τ, allowed σ → allowed τ → terminal σ = terminal τ) :
    ¬ ∃ read : State → ℕ, ∀ f : Bool, ∃ σ M, allowed σ ∧ LegalN f M ∧
      read (terminal σ) = netN f M 2 := by
  rintro ⟨read,h⟩
  obtain ⟨σ,M,hs,hm,em⟩ := h true
  obtain ⟨τ,N,ht,hn,en⟩ := h false
  have eq := em.symm.trans ((congrArg read (confluent σ τ hs ht)).trans en)
  rw [(d2_discrete _ _).2 hm,(d2_discrete _ _).2 hn] at eq
  norm_num at eq

theorem d1_tangent (h : s ∈ Set.Ioo (0:ℝ) 1) :
    (∀ i j, P s i j = 0 → delta s i j = 0) ∧
    (∀ i, delta s i i = 0) ∧ (∀ i, ∑ j, delta s i j = 0) := by
  have near := isOpen_Ioo.mem_nhds h
  have z (i j : Tri) (hz : i ≠ 0 ∨ j = 0) : delta s i j = 0 := by
    have f : HasDerivAt (fun t => P t i j) 0 s := by
      apply (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
      refine Filter.eventually_of_mem near fun t ht => ?_
      simp only [(d1_match ht).2.2]
      fin_cases i <;> fin_cases j <;> simp at hz ⊢
    exact f.deriv
  have f : HasDerivAt (fun t => P t 0 2) (-(1/(2-s)^2)) s := by
    apply ((d1_derivatives h).2.2.1.const_sub 1).congr_of_eventuallyEq
    refine Filter.eventually_of_mem near fun t ht => ?_
    have hn : 2-t ≠ 0 := by linarith [ht.2]
    simp [(d1_match ht).2.2]
    field_simp
    ring
  refine ⟨fun i j eq => z i j ?_,fun i => z i i (ne_or_eq i 0),?_⟩
  · by_contra! bad
    exact ((d1_stable h).1 i j |>.2 bad).ne' eq
  · intro i
    by_cases hi : i = 0
    · subst i
      rw [Fin.sum_univ_three,z 0 0 (.inr rfl)]
      simp [delta,(d1_derivatives h).2.2.1.deriv,f.deriv]
    · exact sum_eq_zero fun j _ => z i j (.inl hi)

end PriorSeparation
