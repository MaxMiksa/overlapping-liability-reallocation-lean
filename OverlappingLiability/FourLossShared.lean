import OverlappingLiability.StatutoryDichotomy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

noncomputable section
namespace FourLossShared
open StatutoryDichotomy Finset

abbrev Table := Fin 4 → ℝ

def Feasible (t : Table) : Prop :=
  t 0 ∈ Set.Icc (3 : ℝ) 4 ∧ t 1 ∈ Set.Icc (3 : ℝ) 4 ∧
  t 2 ∈ Set.Icc (1 : ℝ) (5/2) ∧ t 3 ∈ Set.Icc (1 : ℝ) (5/2) ∧
  ∑ i, t i = 11

def loss : Table := fun _ => 6
def target : Table := fun _ => 3
def dedicated (t : Table) : Table := fun i => loss i - t i
def claims (t : Table) := (3 - t 2) + (3 - t 3)

/-- Cash paid externally, plus internal payments, less internal receipts. -/
def burden (t : Table) : ℝ × Table :=
  ((∑ i, t i) - total t target + pay target t 11, cost loss target t 11)

theorem ledger {t : Table} (h : Feasible t) (i : Fin 4) :
    0 ≤ t i ∧ 0 ≤ dedicated t i ∧ t i + dedicated t i = 6 := by
  rcases h with ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,j⟩,_⟩
  fin_cases i <;> simp [dedicated, loss] <;> constructor <;> linarith

theorem matching {t : Table} (h : Feasible t) :
    debt target t = ![0, 0, 3 - t 2, 3 - t 3] ∧
    debt t target = ![t 0 - 3, t 1 - 3, 0, 0] := by
  rcases h with ⟨⟨a,_⟩,⟨b,_⟩,⟨_,c⟩,⟨_,d⟩,_⟩
  have u : t 2 ≤ 3 := by linarith
  have v : t 3 ≤ 3 := by linarith
  constructor <;> funext i <;> fin_cases i <;>
    simp [debt, target, max_eq_left (sub_nonneg.mpr a), max_eq_left (sub_nonneg.mpr b),
      max_eq_right (sub_nonpos.mpr a), max_eq_right (sub_nonpos.mpr b),
      max_eq_left (sub_nonneg.mpr u), max_eq_left (sub_nonneg.mpr v),
      max_eq_right (sub_nonpos.mpr u), max_eq_right (sub_nonpos.mpr v)]

theorem shortfall {t : Table} (h : Feasible t) :
    gap target 11 = 1 ∧ total target t = claims t ∧ 1 ≤ claims t ∧ 0 < claims t ∧
    pay target t 11 = (t 0 - 3) + (t 1 - 3) ∧ total target t - pay target t 11 = 1 := by
  have g : gap target 11 = 1 := by norm_num [gap, target, Fin.sum_univ_four]
  have s : total target t = claims t := by
    simp [total, (matching h).1, Fin.sum_univ_four, claims]
  have ht := h.2.2.2.2
  obtain ⟨b,p,_⟩ := K2 loss target t 11 ht.le
  rw [g,s] at b p
  refine ⟨g,s,b,by linarith,?_,by rw [s,p]; ring⟩
  rw [Fin.sum_univ_four] at ht
  rw [p,claims]
  linarith

/-- For any solvent leaves, the refunds and the common payment are forced. -/
theorem clearing {t : Table} (h : Feasible t) (W : Table)
    (advance : dedicated t ≤ W) (solvent : ∀ i, 3 ≤ W i) (p : ℝ) (q : Table) :
    starRoot loss target t W 11 p q ↔
      p = (t 0 - 3) + (t 1 - 3) ∧ q = ![t 0 - 3, t 1 - 3, 0, 0] := by
  rw [K2_clearing loss target t W 11 h.2.2.2.2.le advance
    (by intro i; unfold loss target; linarith [solvent i]) p q,
    (shortfall h).2.2.2.2.1, (matching h).2]

/-- Six per leaf suffices. Every clearing gives the same actual outlays. -/
theorem realized {t : Table} (h : Feasible t) :
    starRoot loss target t loss 11 (pay target t 11) (debt t target) ∧
    ∀ p q, starRoot loss target t loss 11 p q →
      ((∑ i, t i) - (∑ i, q i) + p,
        fun i => dedicated t i + q i - p * share target t i) = burden t := by
  have roots := K2_clearing loss target t loss 11 h.2.2.2.2.le
    (fun i => sub_le_self _ (ledger h i).1) (by intro i; norm_num [loss,target])
  refine ⟨(roots _ _).mpr ⟨rfl,rfl⟩, ?_⟩
  intro p q hr
  obtain ⟨rfl,rfl⟩ := (roots p q).mp hr
  rfl

theorem burdenFormula {t : Table} (h : Feasible t) :
    burden t = (11, ![3, 3, 3 + (3 - t 2) / claims t, 3 + (3 - t 3) / claims t]) := by
  obtain ⟨g,s,_,pos,_⟩ := shortfall h
  obtain ⟨_,_,_,hub,leaf⟩ := K2 loss target t 11 h.2.2.2.2.le
  refine Prod.ext ?_ ?_
  · change (∑ i, t i) - total t target + pay target t 11 = 11
    rw [hub]
    norm_num [target, Fin.sum_univ_four]
  · change cost loss target t 11 = _
    funext i
    rw [leaf, g, share, s, if_neg pos.ne', (matching h).1]
    fin_cases i <;> norm_num [target,loss]

theorem conserved {t : Table} (h : Feasible t) :
    (∑ i, (burden t).2 i) + (burden t).1 = 24 := by
  have e := div_self (shortfall h).2.2.2.1.ne'
  rw [burdenFormula h, Fin.sum_univ_four]
  simp
  unfold claims at e ⊢
  rw [add_div] at e
  linarith

/-- Each question names one of the two payment cells on a loss. -/
abbrev Cell := Bool × Fin 4

def raw (t : Table) (e : Cell) := if e.1 then t e.2 else dedicated t e.2

theorem rawEq (t u : Table) (e : Cell) :
    raw t e = raw u e ↔ t e.2 = u e.2 := by
  cases e with
  | mk b i => cases b <;> simp [raw, dedicated]

def Enough {Y : Type} (f : Table → Y) (Q : Finset Cell) : Prop :=
  ∀ t u, Feasible t → Feasible u → (∀ e ∈ Q, raw t e = raw u e) → f t = f u

def sizes {Y : Type} (f : Table → Y) : Set ℕ :=
  {n | ∃ Q, Enough f Q ∧ Q.card = n}

def center : Table := ![7/2, 7/2, 2, 2]

def move (i j : Fin 4) : Table := fun k =>
  center k + (if k = i then 1/4 else 0) - (if k = j then 1/4 else 0)

theorem centerFeasible : Feasible center := by
  simp [Feasible, Set.mem_Icc, center, Fin.sum_univ_four]
  norm_num

theorem moveFeasible (i j : Fin 4) : Feasible (move i j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  case refine_5 => simp [move, sum_sub_distrib, sum_add_distrib, centerFeasible.2.2.2.2]
  all_goals
    simp only [move, center, Set.mem_Icc, Matrix.cons_val]
    split_ifs <;> norm_num

/-- Perturb two unobserved losses, even when the menu mixes payer types. -/
theorem twoFail (Q : Finset Cell) (h : Q.card ≤ 2) :
    ∃ u, Feasible center ∧ Feasible u ∧ (∀ e ∈ Q, raw center e = raw u e) ∧ center ≠ u := by
  let S := Q.image Prod.snd
  have small : S.card ≤ 2 := card_image_le.trans h
  have large : 1 < Sᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp large
  refine ⟨move i j, centerFeasible, moveFeasible i j, ?_, ?_⟩
  · intro e he
    have mem : e.2 ∈ S := mem_image_of_mem Prod.snd he
    have ni : e.2 ≠ i := fun eq => mem_compl.mp hi (eq ▸ mem)
    have nj : e.2 ≠ j := fun eq => mem_compl.mp hj (eq ▸ mem)
    exact (rawEq _ _ _).mpr (by simp [move,ni,nj])
  · intro eq
    have bad := congrFun eq i
    norm_num [move,ne] at bad

/-- Three distinct losses suffice; two receipts on one loss do not count twice. -/
theorem threeSuffice (Q : Finset Cell) (h : 3 ≤ (Q.image Prod.snd).card) :
    Enough id Q := by
  intro t u ht hu same
  let S := Q.image Prod.snd
  have small : Sᶜ.card ≤ 1 := by
    rw [card_compl, Fintype.card_fin]
    change 3 ≤ S.card at h
    omega
  have known (i : Fin 4) (hi : i ∈ S) : t i = u i := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact (rawEq t u e).mp (same e he)
  funext i
  by_cases hi : i ∈ S
  · exact known i hi
  have rest : ∑ k ∈ univ.erase i, t k = ∑ k ∈ univ.erase i, u k := by
    apply sum_congr rfl
    intro k hk
    apply known
    by_contra miss
    exact (mem_erase.mp hk).1 (card_le_one.mp small k (mem_compl.mpr miss) i (mem_compl.mpr hi))
  have tot := ht.2.2.2.2.trans hu.2.2.2.2.symm
  rw [← sum_erase_add univ t (mem_univ i), ← sum_erase_add univ u (mem_univ i), rest] at tot
  exact add_left_cancel tot

theorem tableMinimum : IsLeast (sizes id) 3 := by
  constructor
  · exact ⟨{(true,0),(true,1),(true,2)}, threeSuffice _ (by decide), by decide⟩
  · rintro n ⟨Q,enough,rfl⟩
    by_contra! h
    obtain ⟨u,ht,hu,same,ne⟩ := twoFail Q (by omega)
    exact ne (enough _ _ ht hu same)

theorem lastTwo {t u : Table} (ht : Feasible t) (hu : Feasible u)
    (a : t 2 = u 2) (b : t 3 = u 3) : burden t = burden u := by
  rw [burdenFormula ht, burdenFormula hu, claims, claims, a, b]

theorem pairSuffices (b d : Bool) : Enough burden {(b,2),(d,3)} := by
  intro t u ht hu same
  exact lastTwo ht hu ((rawEq _ _ (b,2)).mp (same _ (by simp)))
    ((rawEq _ _ (d,3)).mp (same _ (by simp)))

theorem invisibleCycle {t : Table} (h : Feasible t) (eps : ℝ)
    (a : t 0 + eps ∈ Set.Icc (3 : ℝ) 4) (b : t 1 - eps ∈ Set.Icc (3 : ℝ) 4) :
    let u : Table := ![t 0 + eps, t 1 - eps, t 2, t 3]
    Feasible u ∧ burden u = burden t := by
  intro u
  have hu : Feasible u := by
    refine ⟨a,b,h.2.2.1,h.2.2.2.1,?_⟩
    have ht := h.2.2.2.2
    rw [Fin.sum_univ_four] at ht
    simp [u, Fin.sum_univ_four]
    linarith
  exact ⟨hu, lastTwo hu h rfl rfl⟩

theorem singleFail (e : Cell) :
    ∃ u, Feasible center ∧ Feasible u ∧ raw center e = raw u e ∧ burden center ≠ burden u := by
  by_cases h : e.2 = 0 ∨ e.2 = 2
  · refine ⟨move 1 3, centerFeasible, moveFeasible 1 3, (rawEq _ _ _).mpr ?_, ?_⟩
    · rcases h with h | h <;> simp +decide [move,h]
    · intro eq
      rw [burdenFormula centerFeasible, burdenFormula (moveFeasible 1 3)] at eq
      have bad := congrArg (fun b : ℝ × Table => b.2 2) eq
      simp +decide [claims, move, center] at bad
      norm_num at bad
  · push_neg at h
    refine ⟨move 0 2, centerFeasible, moveFeasible 0 2, (rawEq _ _ _).mpr ?_, ?_⟩
    · simp [move,h.1,h.2]
    · intro eq
      rw [burdenFormula centerFeasible, burdenFormula (moveFeasible 0 2)] at eq
      have bad := congrArg (fun b : ℝ × Table => b.2 2) eq
      simp +decide [claims, move, center] at bad
      norm_num at bad

theorem burdenMinimum : IsLeast (sizes burden) 2 := by
  constructor
  · exact ⟨_, pairSuffices true true, by decide⟩
  · rintro n ⟨Q,enough,rfl⟩
    by_contra! h
    obtain ⟨e,sub⟩ := card_le_one_iff_subset_singleton.mp (show Q.card ≤ 1 by omega)
    obtain ⟨u,ht,hu,same,ne⟩ := singleFail e
    apply ne (enough _ _ ht hu ?_)
    intro k hk
    rw [mem_singleton.mp (sub hk)]
    exact same

theorem strictSaving :
    IsLeast (sizes burden) 2 ∧ IsLeast (sizes id) 3 ∧ (2 : ℕ) < 3 :=
  ⟨burdenMinimum, tableMinimum, by decide⟩

end FourLossShared
end
