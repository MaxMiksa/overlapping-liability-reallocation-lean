import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
noncomputable section
namespace LedgerAndEnvelopes
variable {ι : Type} [DecidableEq ι]

abbrev Trace (α : Type) := List (α × ℝ)

def factor (i : ι) : Trace ι → ℝ
  | [] => 1
  | (j,q)::l => (if i = j then q else 1) * factor i l

def paid (i : ι) (D : ℝ) : Trace ι → ℝ
  | [] => 0
  | (j,q)::l => (if i = j then D * (1-q) else 0) + paid i (D*q) l

def balance (D : ℝ) : Trace ι → ℝ
  | [] => D
  | (_,q)::l => balance (D*q) l

theorem append_trace (i : ι) (D : ℝ) (l m : Trace ι) :
    factor i (l ++ m) = factor i l * factor i m ∧
    paid i D (l ++ m) = paid i D l + paid i (balance D l) m ∧
    balance D (l ++ m) = balance (balance D l) m := by
  induction l generalizing D with
  | nil => simp [factor, paid, balance]
  | cons a l ih =>
    rcases a with ⟨j,q⟩
    obtain ⟨h,k,e⟩ := ih (D*q)
    simp only [List.cons_append, factor, paid, balance, h, k, e, mul_assoc, add_assoc, and_self]

structure Base (S : Finset ι) (D : ℝ) (r x : ι → ℝ) : Prop where
  initial : 0 ≤ D
  bounds : ∀ i ∈ S, 0 ≤ r i ∧ r i ≤ 1 ∧ 0 ≤ x i
  cuts : ∀ V ⊆ S, ∑ i ∈ V, x i ≤ D * (1 - ∏ i ∈ V, r i)
  total : ∑ i ∈ S, x i = D * (1 - ∏ i ∈ S, r i)

def Realizes (S : Finset ι) (D : ℝ) (r x : ι → ℝ) : Prop :=
  ∃ l : Trace ι, (∀ a ∈ l, a.1 ∈ S ∧ 0 ≤ a.2 ∧ a.2 ≤ 1) ∧
    balance D l = D * ∏ i ∈ S, r i ∧
    ∀ i, factor i l = (if i ∈ S then r i else 1) ∧
      paid i D l = (if i ∈ S then x i else 0)

variable {S U : Finset ι} {D : ℝ} {r x : ι → ℝ}

theorem tight_split (b : Base S D r x) (hu : U ⊆ S)
    (eq : ∑ i ∈ U, x i = D * (1 - ∏ i ∈ U, r i)) :
    Base U D r x ∧ Base (S \ U) (D * ∏ i ∈ U, r i) r x := by
  have aux (V : Finset ι) (hv : V ⊆ S \ U) :
      Disjoint U V ∧ U ∪ V ⊆ S := by
    exact ⟨disjoint_left.mpr fun _ h k => (mem_sdiff.mp (hv k)).2 h,
      union_subset hu (hv.trans sdiff_subset)⟩
  refine ⟨⟨b.initial, fun i h => b.bounds i (hu h), fun V h => b.cuts V (h.trans hu), eq⟩,
    ⟨mul_nonneg b.initial (prod_nonneg fun i h => (b.bounds i (hu h)).1),
     fun i h => b.bounds i (mem_sdiff.mp h).1, ?_, ?_⟩⟩
  · intro V hv
    obtain ⟨hd, hs⟩ := aux V hv
    have h := b.cuts _ hs
    rw [sum_union hd, prod_union hd, eq] at h
    linarith
  · have h := b.total
    have hd := (aux _ (Subset.refl (S \ U))).1
    rw [← union_sdiff_of_subset hu, sum_union hd, prod_union hd, eq] at h
    linarith

theorem glue (hu : U ⊆ S) (a : Realizes U D r x)
    (b : Realizes (S \ U) (D * ∏ i ∈ U, r i) r x) : Realizes S D r x := by
  obtain ⟨l,hl,el,fl⟩ := a
  obtain ⟨m,hm,em,fm⟩ := b
  refine ⟨l ++ m, ?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact ⟨hu (hl a h).1, (hl a h).2⟩
    · exact ⟨(mem_sdiff.mp (hm a h).1).1, (hm a h).2⟩
  · have h : balance D (l ++ m) = balance (balance D l) m := by
      clear fl fm hl hm el em
      induction l generalizing D with
      | nil => rfl
      | cons a l ih => exact @ih (D*a.2)
    rw [h, el, em, mul_assoc, ← prod_union (disjoint_sdiff : Disjoint U (S \ U)),
      union_sdiff_of_subset hu]
  · intro i
    obtain ⟨f,p,_⟩ := append_trace i D l m
    rw [f,p,el,(fl i).1,(fm i).1,(fl i).2,(fm i).2]
    by_cases h : i ∈ U
    · simp [h, hu h]
    · simp [h]


def Tight (S : Finset ι) (D : ℝ) (r x : ι → ℝ) : Prop :=
  ∃ U ⊂ S, U.Nonempty ∧ ∑ i ∈ U, x i = D * (1 - ∏ i ∈ U, r i)

-- B is the largest residual demand / fractional loss over all cuts avoiding j.
theorem force_tight (b : Base S D r x) (nt : ¬ Tight S D r x)
    {j : ι} (hj : j ∈ S) (ne : (S.erase j).Nonempty) :
    ∃ B, 0 < B ∧ B ≤ D ∧ D * r j ≤ B ∧ D - B ≤ x j ∧
      (∀ V ⊆ S.erase j, ∑ i ∈ V, x i ≤ B * (1 - ∏ i ∈ V, r i)) ∧
      ∃ V ⊆ S.erase j, V.Nonempty ∧ ∑ i ∈ V, x i = B * (1 - ∏ i ∈ V, r i) := by
  have ss := erase_ssubset hj
  have strictCut (V : Finset ι) (h : V ⊂ S) (e : V.Nonempty) :
      ∑ i ∈ V, x i < D * (1 - ∏ i ∈ V, r i) :=
    lt_of_le_of_ne (b.cuts V h.1) (fun eq => nt ⟨V,h,e,eq⟩)
  have pos (V : Finset ι) (h : V ⊆ S.erase j) (e : V.Nonempty) :
      0 < 1 - ∏ i ∈ V, r i := by
    have t := strictCut V (Finset.ssubset_of_subset_of_ssubset h ss) e
    have z : 0 ≤ ∑ i ∈ V, x i := sum_nonneg fun i hi => (b.bounds i (ss.1 (h hi))).2.2
    exact pos_of_mul_pos_right (z.trans_lt t) b.initial
  let C := (S.erase j).powerset.filter fun V => V.Nonempty
  have mem (V : Finset ι) : V ∈ C ↔ V ⊆ S.erase j ∧ V.Nonempty := by simp [C]
  let ratio := fun V : Finset ι => (∑ i ∈ V, x i) / (1 - ∏ i ∈ V, r i)
  obtain ⟨U,hU,hm⟩ := exists_max_image C ratio ⟨S.erase j,(mem _).mpr ⟨Subset.refl _,ne⟩⟩
  obtain ⟨hu,eu⟩ := (mem U).mp hU
  let B := ratio U
  have eq : ∑ i ∈ U, x i = B * (1 - ∏ i ∈ U, r i) :=
    (div_eq_iff (pos U hu eu).ne').mp rfl
  have bd : B ≤ D := (div_le_iff₀ (pos U hu eu)).mpr (b.cuts U (hu.trans ss.1))
  have cut (V : Finset ι) (hv : V ⊆ S.erase j) :
      ∑ i ∈ V, x i ≤ B * (1 - ∏ i ∈ V, r i) := by
    rcases V.eq_empty_or_nonempty with e|e
    · simp [e]
    exact (div_le_iff₀ (pos V hv e)).mp (hm V ((mem V).mpr ⟨hv,e⟩))
  have js : ({j} : Finset ι) ⊂ S :=
    (ssubset_iff_of_subset (singleton_subset_iff.mpr hj)).mpr (by
      obtain ⟨i,hi⟩ := ne
      exact ⟨i,(mem_erase.mp hi).2,by simpa using (mem_erase.mp hi).1⟩)
  have small := strictCut _ js (singleton_nonempty j)
  simp only [sum_singleton,prod_singleton] at small
  have t := b.total
  rw [← sum_erase_add _ _ hj, ← prod_erase_mul _ _ hj] at t
  have c := cut _ (Subset.refl _)
  have br : D * r j < B := by
    apply lt_of_mul_lt_mul_right _ (pos _ (Subset.refl _) ne).le
    linarith
  have z := prod_nonneg (s := S.erase j) (f := r) fun i hi => (b.bounds i (ss.1 hi)).1
  exact ⟨B,lt_of_le_of_lt (mul_nonneg b.initial (b.bounds j hj).1) br, bd, br.le,
    by nlinarith [mul_le_mul_of_nonneg_right br.le z], cut,U,hu,eu,eq⟩

theorem multiplicative_split (b : Base S D r x) : Realizes S D r x := by
  induction S using Finset.strongInductionOn generalizing D r x with
  | _ S ih =>
    have solveT {E : ℝ} {u y : ι → ℝ} (a : Base S E u y)
        (t : Tight S E u y) : Realizes S E u y := by
      obtain ⟨U,h,e,eq⟩ := t
      obtain ⟨p,q⟩ := tight_split a h.1 eq
      exact glue h.1 (ih U h p) (ih _ (sdiff_ssubset h.1 e) q)
    rcases S.eq_empty_or_nonempty with h|⟨j,hj⟩
    · subst S
      exact ⟨[],by simp,by simp [balance],by simp [factor,paid]⟩
    rcases (S.erase j).eq_empty_or_nonempty with e|ne
    · have h := insert_erase hj
      rw [e] at h
      have s : S = {j} := h.symm
      rw [s] at b ⊢
      have t := b.total
      simp only [sum_singleton,prod_singleton] at t
      have z := b.bounds j (mem_singleton_self j)
      refine ⟨[(j,r j)],by simp [z.1,z.2.1],by simp [balance],?_⟩
      intro i
      by_cases hi : i = j <;> simp [hi,factor,paid,t]
    by_cases ht : Tight S D r x
    · exact solveT b ht
    obtain ⟨B,hB,bd,br,bx,cut,U,hu,eu,eq⟩ := force_tight b ht hj ne
    have d := hB.trans_le bd
    let u := fun i => if i = j then D * r j / B else r i
    let y := fun i => if i = j then x j - (D-B) else x i
    have out (V : Finset ι) (h : j ∉ V) :
        (∑ i ∈ V, y i) = ∑ i ∈ V, x i ∧ (∏ i ∈ V, u i) = ∏ i ∈ V, r i := by
      have n (i : ι) (hi : i ∈ V) : i ≠ j := by rintro rfl; contradiction
      exact ⟨sum_congr rfl fun i hi => if_neg (n i hi),
        prod_congr rfl fun i hi => if_neg (n i hi)⟩
    have inside (V : Finset ι) (h : j ∈ V) :
        (∑ i ∈ V, y i) = (∑ i ∈ V, x i) - (D-B) ∧
        B * (∏ i ∈ V, u i) = D * ∏ i ∈ V, r i := by
      obtain ⟨a,c⟩ := out (V.erase j) (not_mem_erase _ _)
      rw [← sum_erase_add V y h, ← sum_erase_add V x h, ← prod_erase_mul V u h,
        ← prod_erase_mul V r h,a,c]
      simp only [y,u,if_true]
      constructor
      · ring
      · field_simp
        ring
    have a : Base S B u y := by
      refine ⟨hB.le,?_,?_,?_⟩
      · intro i hi
        by_cases h : i = j
        · subst i
          simp only [u,y,if_true]
          exact ⟨div_nonneg (mul_nonneg d.le (b.bounds j hj).1) hB.le,
            (div_le_one hB).mpr br,sub_nonneg.mpr bx⟩
        simpa [u,y,h] using b.bounds i hi
      · intro V hv
        by_cases h : j ∈ V
        · obtain ⟨a,c⟩ := inside V h
          linarith [b.cuts V hv]
        obtain ⟨a,c⟩ := out V h
        rw [a,c]
        exact cut V (subset_erase.mpr ⟨hv,h⟩)
      · obtain ⟨a,c⟩ := inside S hj
        linarith [b.total]
    have t : Tight S B u y := by
      obtain ⟨a,c⟩ := out U (fun h => not_mem_erase j S (hu h))
      exact ⟨U,Finset.ssubset_of_subset_of_ssubset hu (erase_ssubset hj),eu,by rw [a,c,eq]⟩
    obtain ⟨l,hl,el,fl⟩ := solveT a t
    have db : D * (B / D) = B := mul_div_cancel₀ _ d.ne'
    refine ⟨(j,B/D)::l,?_,?_,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with h|h
      · subst v
        exact ⟨hj,div_nonneg hB.le d.le,(div_le_one d).mpr bd⟩
      exact hl v h
    · rw [balance,db,el,(inside S hj).2]
    · intro i
      rw [factor,paid,db,(fl i).1,(fl i).2]
      by_cases h : i = j
      · subst i
        simp only [hj,if_true,u,y]
        constructor
        · field_simp
          ring
        · rw [mul_sub,mul_one,db]
          ring
      simp [u,y,h]

def Valid (l : Trace ι) := ∀ a ∈ l, 0 ≤ a.2 ∧ a.2 ≤ 1

theorem factor_bounds {l : Trace ι} (h : Valid l) (i : ι) :
    0 ≤ factor i l ∧ factor i l ≤ 1 := by
  induction l with
  | nil => simp [factor]
  | cons a l ih =>
    obtain ⟨j,q⟩ := a
    obtain ⟨z,o⟩ := h (j,q) List.mem_cons_self
    obtain ⟨a,b⟩ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    rw [factor]
    split
    · exact ⟨mul_nonneg z a,mul_le_one₀ o a b⟩
    · simpa using And.intro a b

theorem trace_cuts {l : Trace ι} (h : Valid l) (d : 0 ≤ D) (V : Finset ι) :
    (∑ i ∈ V, paid i D l) ≤ D * (1 - ∏ i ∈ V, factor i l) ∧
    ((∀ a ∈ l, a.1 ∈ V) → (∑ i ∈ V, paid i D l) = D * (1 - ∏ i ∈ V, factor i l)) := by
  induction l generalizing D with
  | nil => simp [paid,factor]
  | cons a l ih =>
    obtain ⟨j,q⟩ := a
    obtain ⟨z,o⟩ := h (j,q) List.mem_cons_self
    have hl : Valid l := fun v hv => h v (List.mem_cons_of_mem _ hv)
    obtain ⟨a,b⟩ := ih hl (mul_nonneg d z)
    simp only [paid,factor,sum_add_distrib,prod_mul_distrib,sum_ite_eq',prod_ite_eq']
    by_cases hj : j ∈ V
    · rw [if_pos hj, if_pos hj]
      exact ⟨by linarith,fun k => by linarith [b fun v hv => k v (List.mem_cons_of_mem _ hv)]⟩
    rw [if_neg hj,if_neg hj,one_mul,zero_add]
    have p : (∏ i ∈ V, factor i l) ≤ 1 :=
      prod_le_one (fun i _ => (factor_bounds hl i).1) fun i _ => (factor_bounds hl i).2
    exact ⟨a.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right d o)
      (sub_nonneg.mpr p)),fun k => (hj (k (j,q) List.mem_cons_self)).elim⟩

theorem trace_base [Fintype ι] {l : Trace ι} (h : Valid l) (d : 0 ≤ D) :
    Base univ D (fun i => factor i l) (fun i => paid i D l) := by
  refine ⟨d,?_,fun V _ => (trace_cuts h d V).1,(trace_cuts h d univ).2 fun _ _ => mem_univ _⟩
  intro i _
  refine ⟨(factor_bounds h i).1,(factor_bounds h i).2,?_⟩
  induction l generalizing D with
  | nil => exact le_rfl
  | cons a l ih =>
    obtain ⟨j,q⟩ := a
    obtain ⟨z,o⟩ := h (j,q) List.mem_cons_self
    exact add_nonneg (by split; exact mul_nonneg d (sub_nonneg.mpr o); exact le_rfl)
      (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)) (mul_nonneg d z))

-- Physical transitions contain no formal factors, no zero payments.
def afterP (c : ι → ℝ) (j : ι) (D q : ℝ) (i : ι) :=
  if i = j then c i - D*(1-q) else c i * q

inductive HistoryP : ℝ → (ι → ℝ) → (ι → ℝ) → ℝ → (ι → ℝ) → Prop
  | stop (D c) : HistoryP D c (fun _ => 0) D c
  | step {D c x E p} (j : ι) (q : ℝ) (d : 0 < D) (z : 0 ≤ q) (o : q < 1)
      (legal : D*(1-q) ≤ c j)
      (tail : HistoryP (D*q) (afterP c j D q) x E p) :
      HistoryP D c (fun i => (if i = j then D*(1-q) else 0) + x i) E p

def Caps (D : ℝ) (c : ι → ℝ) := ∀ i, 0 ≤ c i ∧ c i ≤ D

theorem update_caps {c : ι → ℝ} {j : ι} {q : ℝ} (hc : Caps D c)
    (z : 0 ≤ q) (legal : D*(1-q) ≤ c j) :
    Caps (D*q) (afterP c j D q) := by
  intro i
  unfold afterP
  split
  · subst i
    exact ⟨sub_nonneg.mpr legal,by linarith [(hc j).2]⟩
  exact ⟨mul_nonneg (hc i).1 z,mul_le_mul_of_nonneg_right (hc i).2 z⟩

def Link (D : ℝ) (c : ι → ℝ) (l : Trace ι) (E : ℝ) (p : ι → ℝ) : Prop :=
  ∀ i, D - c i ≤ D * factor i l ∧
    (E ≠ 0 → (p i = 0 ↔ D - c i = D * factor i l))

variable {c p : ι → ℝ} {E q : ℝ} {j : ι} {l : Trace ι}

theorem link_step (z : 0 < q) :
    Link D c ((j,q)::l) E p ↔ Link (D*q) (afterP c j D q) l E p := by
  unfold Link
  apply forall_congr'
  intro i
  by_cases hi : i = j
  · simp only [factor,afterP,hi,if_true,← mul_assoc]
    rw [show D*q - (c j - D*(1-q)) = D - c j by ring]
  simp only [factor,afterP,if_neg hi,one_mul]
  rw [← sub_mul, mul_right_comm D q, mul_le_mul_iff_of_pos_right z]
  simp only [mul_left_inj' z.ne']

theorem zero_trace (i : ι) (l : Trace ι) : paid i 0 l = 0 ∧ balance 0 l = 0 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih => cases a; simp [paid,balance,ih.1,ih.2]

theorem history_factors (h : HistoryP D c x E p) (hc : Caps D c) :
    ∃ l : Trace ι, Valid l ∧ E = balance D l ∧ (∀ i, x i = paid i D l) ∧ Link D c l E p := by
  induction h with
  | stop D c =>
    refine ⟨[],by simp [Valid],rfl,fun i => rfl,?_⟩
    intro i
    rw [factor,mul_one]
    exact ⟨by linarith [(hc i).1],fun _ => by constructor <;> intro h <;> linarith⟩
  | @step D c x E p j q d z o legal tail ih =>
    rcases z.eq_or_lt with eq|pos
    · subst q
      cases tail with
      | stop =>
        refine ⟨[(j,0)],by simp [Valid],rfl,fun i => rfl,?_⟩
        intro i
        refine ⟨?_,fun h => (h (mul_zero D)).elim⟩
        by_cases hi : i = j
        · subst i; simp only [factor,if_true,zero_mul,mul_zero]; linarith
        simp only [factor,if_neg hi,one_mul,mul_one]
        linarith [(hc i).1]
      | step _ _ ht => simp at ht
    obtain ⟨l,hl,he,hx,link⟩ := ih (update_caps hc z legal)
    refine ⟨(j,q)::l,?_,he,fun i => by simp only [paid,hx],?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with e|e
      · subst a; exact ⟨z,o.le⟩
      exact hl a e
    exact (link_step pos).mpr link

theorem physical_trace (d : 0 ≤ D) (hc : Caps D c) (hl : Valid l)
    (f : ∀ i, D - c i ≤ D * factor i l) :
    ∃ p, HistoryP D c (fun i => paid i D l) (balance D l) p ∧ Link D c l (balance D l) p := by
  induction l generalizing D c with
  | nil =>
    refine ⟨c,HistoryP.stop D c,fun i => ⟨f i,fun _ => ?_⟩⟩
    rw [factor,mul_one]
    constructor <;> intro e <;> linarith
  | cons a l ih =>
    obtain ⟨j,q⟩ := a
    obtain ⟨z,o⟩ := hl (j,q) List.mem_cons_self
    change 0 ≤ q at z
    change q ≤ 1 at o
    have hv : Valid l := fun v h => hl v (List.mem_cons_of_mem _ h)
    rcases d.eq_or_lt with e|e
    · subst D
      have a := (zero_trace j ((j,q)::l)).2
      refine ⟨c,?_,fun i => ⟨f i,fun h => (h a).elim⟩⟩
      rw [a,show (fun i => paid i 0 ((j,q)::l)) = (fun _ => 0) from
        funext fun i => (zero_trace i _).1]
      exact .stop _ _
    have legal : D*(1-q) ≤ c j := by
      have fj := f j
      rw [factor,if_pos rfl,← mul_assoc] at fj
      linarith [mul_le_of_le_one_right (mul_nonneg e.le z) (factor_bounds hv j).2]
    rcases z.eq_or_lt with eq|pos
    · subst q
      have a : balance D ((j,0)::l) = 0 := by rw [balance,mul_zero,(zero_trace j l).2]
      refine ⟨afterP c j D 0,?_,fun i => ⟨f i,fun h => (h a).elim⟩⟩
      simpa only [paid,mul_zero,fun i => (zero_trace i l).1,balance,(zero_trace j l).2] using
        HistoryP.step j 0 e le_rfl zero_lt_one legal (HistoryP.stop _ _)
    have ft := (link_step (D := D) (c := c) (j := j) (l := l) (p := c) (E := 0) pos).mp
      (fun i => ⟨f i,fun h => (h rfl).elim⟩)
    obtain ⟨p,h,k⟩ := ih (mul_nonneg e.le z) (update_caps hc z legal) hv fun i => (ft i).1
    refine ⟨p,?_,(link_step pos).mpr k⟩
    rcases o.eq_or_lt with a|a
    · subst q
      have eq : afterP c j D 1 = c := by ext i; simp [afterP]
      simpa [paid,balance,eq] using h
    exact .step j q e z a legal h

theorem history_total [Fintype ι] (h : HistoryP D c x E p) : ∑ i, x i = D - E := by
  induction h with
  | stop => simp
  | step j q d z o legal tail ih =>
    rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ j),ih]
    ring

variable [Fintype ι]

def FeasibleP (D : ℝ) (c x r : ι → ℝ) (spent W : ι → ℝ) :=
  Base univ D r x ∧ ∀ i, D - c i ≤ D*r i ∧
    (spent i = W i ∨ (∑ j, x j) = D ∨ D - c i = D*r i)

theorem terminalP_iff (d : 0 ≤ D) (hc : Caps D c) (spent W : ι → ℝ) :
    (∃ E p, HistoryP D c x E p ∧ (∀ i, spent i = W i ∨ E = 0 ∨ p i = 0)) ↔
    ∃ r, FeasibleP D c x r spent W := by
  constructor
  · rintro ⟨E,p,h,s⟩
    obtain ⟨l,v,_,a,k⟩ := history_factors h hc
    refine ⟨fun i => factor i l,?_,fun i => ⟨(k i).1,?_⟩⟩
    · rw [funext a]
      exact trace_base v d
    rw [history_total h]
    by_cases e : E = 0
    · exact Or.inr (Or.inl (by simp [e]))
    exact (s i).imp_right fun g => Or.inr ((k i).2 e |>.mp (g.resolve_left e))
  rintro ⟨r,b,f⟩
  obtain ⟨l,hl,_,a⟩ := multiplicative_split b
  have eq (i : ι) : factor i l = r i := by simpa using (a i).1
  have ex : x = (fun i => paid i D l) := funext fun i => by simpa using (a i).2.symm
  obtain ⟨p,h,k⟩ := physical_trace d hc (l := l) (fun v hv => (hl v hv).2)
    (fun i => by rw [eq]; exact (f i).1)
  rw [← ex] at h
  refine ⟨_,p,h,fun i => ?_⟩
  by_cases e : balance D l = 0
  · exact Or.inr (Or.inl e)
  have n : ∑ j, x j ≠ D := by rw [history_total h]; exact fun t => e (by linarith)
  exact (f i).2.imp_right fun g => Or.inr (((k i).2 e).mpr (by rw [eq]; exact g.resolve_left n))

-- N: snoc induction mirrors the last-payment argument at a cutoff.
def bump (x : ι → ℝ) (j : ι) (a : ℝ) (i : ι) := x i + if i = j then a else 0

omit [Fintype ι] in
theorem sum_bump (S : Finset ι) (x : ι → ℝ) (j : ι) (a : ℝ) :
    ∑ i ∈ S, bump x j a i = ∑ i ∈ S, x i + if j ∈ S then a else 0 := by
  simp only [bump,sum_add_distrib,sum_ite_eq']

inductive HistoryN (c : ι → ℝ) : (ι → ℝ) → Prop
  | zero : HistoryN c 0
  | step {x} (h : HistoryN c x) (j : ι) (a : ℝ)
      (pos : 0 < a) (legal : (∑ i, x i) + a ≤ c j) : HistoryN c (bump x j a)

def CutN (c x : ι → ℝ) :=
  ∀ j, ∑ i ∈ univ.filter (fun i => c i ≤ c j), x i ≤ c j

theorem historyN_iff (hc : ∀ i, 0 ≤ c i) :
    HistoryN c x ↔ (∀ i, 0 ≤ x i) ∧ CutN c x := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨fun i => le_rfl,fun j => by simpa using hc j⟩
    | @step y h j a pos legal ih =>
      refine ⟨fun i => add_nonneg (ih.1 i) (by split; exact pos.le; exact le_rfl),?_⟩
      intro k
      rw [sum_bump]
      split
      next e =>
        have m := (mem_filter.mp e).2
        exact (add_le_add (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => ih.1 i)) le_rfl).trans (legal.trans m)
      next => rw [add_zero]; exact ih.2 k
  rintro ⟨z,h⟩
  suffices ∀ S : Finset ι, HistoryN c (fun i => if i ∈ S then x i else 0) by
    simpa using this univ
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|e
    · subst S; simpa using (HistoryN.zero (c := c))
    obtain ⟨j,hj,m⟩ := exists_max_image S c e
    have a := ih _ (erase_ssubset hj)
    have id : (fun i => if i ∈ S then x i else 0) =
        bump (fun i => if i ∈ S.erase j then x i else 0) j (x j) := by
      funext i
      by_cases hi : i = j <;> simp [hi,hj,bump]
    rw [id]
    rcases (z j).eq_or_lt with t|t
    · rw [← t]
      unfold bump
      simpa using a
    apply HistoryN.step a j _ t
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_erase_add _ _ hj]
    exact (sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_filter.mpr ⟨mem_univ _,m i hi⟩) (fun i _ _ => z i)).trans (h j)

-- Capacities use column-major indexing: x k i is the entry in row i, column k.
set_option linter.unusedSectionVars false
variable {κ : Type} [Fintype κ] [DecidableEq κ]

abbrev Table (ι κ : Type) := κ → ι → ℝ

def row (x : Table ι κ) (i : ι) := ∑ k, x k i
def col (x : Table ι κ) (k : κ) := ∑ i, x k i
def gross (x : Table ι κ) := ∑ k, col x k

structure Data (ι κ : Type) where
  W : ι → ℝ
  D : κ → ℝ
  C : Table ι κ
  cash : ∀ i, 0 ≤ W i
  loss : ∀ k, 0 ≤ D k
  cap : ∀ k, Caps (D k) (C k)

def Box (A : Data ι κ) (x : Table ι κ) : Prop :=
  (∀ k i, 0 ≤ x k i ∧ x k i ≤ A.C k i) ∧ (∀ i, row x i ≤ A.W i) ∧
    ∀ k, col x k ≤ A.D k

variable {A : Data ι κ} {X Y : Table ι κ}

theorem exchange (X : Table ι κ) : gross X = ∑ i, row X i := sum_comm

theorem zero_box (A : Data ι κ) : Box A 0 := by
  exact ⟨fun k i => ⟨le_rfl,(A.cap k i).1⟩,fun i => by simpa [row] using A.cash i,
    fun k => by simpa [col] using A.loss k⟩

theorem partial_box (h : Box A X) (z : 0 ≤ Y) (e : Y ≤ X) : Box A Y :=
  ⟨fun k i => ⟨z k i,(e k i).trans (h.1 k i).2⟩,
    fun i => (sum_le_sum fun k _ => e k i).trans (h.2.1 i),
    fun k => (sum_le_sum fun i _ => e k i).trans (h.2.2 k)⟩

theorem closed_all {α : Type} [TopologicalSpace α] {β : Type} [Finite β]
    {p : α → β → Prop} (h : ∀ b, IsClosed {x | p x b}) :
    IsClosed {x | ∀ b, p x b} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter h

theorem compact_box (A : Data ι κ) : IsCompact {x | Box A x} := by
  have a : IsCompact {x : Table ι κ | ∀ k i, 0 ≤ x k i ∧ x k i ≤ A.C k i} :=
    isCompact_pi_infinite (s := fun k => {x : ι → ℝ | ∀ i, x i ∈ Set.Icc 0 (A.C k i)})
      fun k => isCompact_pi_infinite (s := fun i => Set.Icc 0 (A.C k i)) fun i => isCompact_Icc
  refine a.inter_right (IsClosed.inter ?_ ?_)
  · exact closed_all fun i => isClosed_le (by unfold row; fun_prop) continuous_const
  · exact closed_all fun k => isClosed_le (by unfold col; fun_prop) continuous_const

def put (X : Table ι κ) (k : κ) (i : ι) (a : ℝ) :=
  fun h => if h = k then bump (X k) i a else X h

theorem col_put (X : Table ι κ) (k : κ) (i : ι) (a : ℝ) (h : κ) :
    col (put X k i a) h = col X h + if h = k then a else 0 := by
  by_cases e : h = k <;> simp [put,col,e,sum_bump]

theorem row_put (X : Table ι κ) (k : κ) (i : ι) (a : ℝ) (j : ι) :
    row (put X k i a) j = row X j + if j = i then a else 0 := by
  have e (h : κ) : put X k i a h j = X h j + if h = k then (if j = i then a else 0) else 0 := by
    by_cases t : h = k <;> simp [put,bump,t]
  simp only [row,e,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

theorem gross_put (X : Table ι κ) (k : κ) (i : ι) (a : ℝ) :
    gross (put X k i a) = gross X + a := by
  simp only [gross,col_put,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

def room (A : Data ι κ) (X : Table ι κ) (k : κ) (i : ι) :=
  min (A.W i - row X i) (min (A.C k i - X k i) (A.D k - col X k))

theorem put_iff (b : Box A X) {k : κ} {i : ι} {a : ℝ} (z : 0 ≤ a) :
    Box A (put X k i a) ↔ a ≤ room A X k i := by
  simp only [room,le_min_iff,le_sub_iff_add_le']
  constructor
  · intro h
    simpa [put,bump,row_put,col_put] using
      And.intro (show row (put X k i a) i ≤ _ from h.2.1 i)
        (And.intro (h.1 k i).2 (h.2.2 k))
  rintro ⟨w,c,d⟩
  refine ⟨?_,?_,?_⟩
  · intro h j
    by_cases t : h = k
    · subst h
      by_cases e : j = i
      · subst j; simpa [put,bump] using And.intro (add_nonneg (b.1 k i).1 z) c
      simpa [put,bump,e] using b.1 k j
    simpa [put,t] using b.1 h j
  · intro j
    rw [row_put]
    by_cases e : j = i
    · simpa [e] using w
    simpa [e] using b.2.1 j
  intro h
  rw [col_put]
  by_cases e : h = k
  · simpa [e] using d
  simpa [e] using b.2.2 h

def OpenP (A : Data ι κ) (X R : Table ι κ) :=
  Box A X ∧ ∀ k, Base univ (A.D k) (R k) (X k) ∧
    ∀ i, A.D k - A.C k i ≤ A.D k * R k i

def SatP (A : Data ι κ) (X R : Table ι κ) :=
  ∀ k i, row X i = A.W i ∨ col X k = A.D k ∨ A.D k - A.C k i = A.D k * R k i

def OpenN (A : Data ι κ) (X : Table ι κ) :=
  Box A X ∧ ∀ k, CutN (A.C k) (X k)

def SatN (A : Data ι κ) (X : Table ι κ) :=
  ∀ k i, row X i = A.W i ∨ A.C k i ≤ col X k

def EndP (A : Data ι κ) (X : Table ι κ) :=
  Box A X ∧ ∀ k, ∃ E p, HistoryP (A.D k) (A.C k) (X k) E p ∧
    ∀ i, row X i = A.W i ∨ E = 0 ∨ p i = 0

def EndN (A : Data ι κ) (X : Table ι κ) :=
  Box A X ∧ (∀ k, HistoryN (A.C k) (X k)) ∧ SatN A X

theorem endP_iff : EndP A X ↔ ∃ R, OpenP A X R ∧ SatP A X R := by
  constructor
  · rintro ⟨b,h⟩
    choose R f using fun k => (terminalP_iff (A.loss k) (A.cap k) (row X) A.W).mp (h k)
    exact ⟨R,⟨b,fun k => ⟨(f k).1,fun i => ((f k).2 i).1⟩⟩,fun k i => ((f k).2 i).2⟩
  rintro ⟨R,⟨b,h⟩,s⟩
  exact ⟨b,fun k => (terminalP_iff (A.loss k) (A.cap k) (row X) A.W).mpr
    ⟨R k,(h k).1,fun i => ⟨(h k).2 i,s k i⟩⟩⟩

theorem endN_iff : EndN A X ↔ OpenN A X ∧ SatN A X := by
  have t (k : κ) := @historyN_iff ι _ (X k) (A.C k) _ (fun i => (A.cap k i).1)
  exact ⟨fun ⟨b,h,s⟩ => ⟨⟨b,fun k => ((t k).mp (h k)).2⟩,s⟩,
    fun ⟨⟨b,h⟩,s⟩ => ⟨b,fun k => (t k).mpr ⟨fun i => (b.1 k i).1,h k⟩,s⟩⟩

theorem compactN (A : Data ι κ) : IsCompact {X | OpenN A X} := by
  refine (compact_box A).inter_right ?_
  exact closed_all fun k => closed_all fun i => isClosed_le (by fun_prop) continuous_const

theorem compactP (A : Data ι κ) : IsCompact {Z : Table ι κ × Table ι κ | OpenP A Z.1 Z.2} := by
  let cube := {R : Table ι κ | ∀ k i, 0 ≤ R k i ∧ R k i ≤ 1}
  have a : IsCompact cube :=
    isCompact_pi_infinite (s := fun _ : κ => {x : ι → ℝ | ∀ i, x i ∈ Set.Icc 0 1})
      fun _ => isCompact_pi_infinite (s := fun _ : ι => Set.Icc (0:ℝ) 1) fun _ => isCompact_Icc
  let H := fun Z : Table ι κ × Table ι κ => ∀ k,
    (∀ V : Finset ι, ∑ i ∈ V, Z.1 k i ≤ A.D k * (1 - ∏ i ∈ V, Z.2 k i)) ∧
    (∑ i, Z.1 k i = A.D k * (1 - ∏ i, Z.2 k i)) ∧
    ∀ i, A.D k - A.C k i ≤ A.D k * Z.2 k i
  have eq : {Z : Table ι κ × Table ι κ | OpenP A Z.1 Z.2} =
      ({X | Box A X} ×ˢ cube) ∩ {Z | H Z} := by
    ext Z
    constructor
    · rintro ⟨b,h⟩
      exact ⟨⟨b,fun k i => ⟨((h k).1.bounds i (mem_univ i)).1,
        ((h k).1.bounds i (mem_univ i)).2.1⟩⟩,
        fun k => ⟨fun V => (h k).1.cuts V (subset_univ _),(h k).1.total,(h k).2⟩⟩
    rintro ⟨⟨b,f⟩,h⟩
    exact ⟨b,fun k => ⟨⟨A.loss k,fun i _ => ⟨(f k i).1,(f k i).2,(b.1 k i).1⟩,
      fun V _ => (h k).1 V,(h k).2.1⟩,(h k).2.2⟩⟩
  rw [eq]
  refine ((compact_box A).prod a).inter_right ?_
  unfold H
  refine closed_all fun k => IsClosed.inter (closed_all fun V =>
    isClosed_le (by fun_prop) (by fun_prop)) (IsClosed.inter
      (isClosed_eq (by fun_prop) (by fun_prop)) (closed_all fun i =>
        isClosed_le continuous_const (by fun_prop)))

theorem extendP {R : Table ι κ} (h : OpenP A X R) (ns : ¬ SatP A X R) :
    ∃ Y T, OpenP A Y T ∧ gross X < gross Y := by
  unfold SatP at ns
  push_neg at ns
  obtain ⟨k,j,nw,nd,nr⟩ := ns
  have b := (h.2 k).1
  have w := lt_of_le_of_ne (h.1.2.1 j) nw
  have d := lt_of_le_of_ne (h.1.2.2 k) nd
  have f := lt_of_le_of_ne ((h.2 k).2 j) nr
  let D := A.D k
  let E := D - col X k
  have e : 0 < E := sub_pos.mpr d
  have g : 0 ≤ D - A.C k j := sub_nonneg.mpr (A.cap k j).2
  have m := g.trans_lt f
  let q := max ((D - A.C k j)/(D * R k j)) (1 - (A.W j - row X j)/E)
  have z : 0 ≤ q := (div_nonneg g m.le).trans (le_max_left _ _)
  have o : q < 1 := max_lt ((div_lt_one m).mpr f)
    (sub_lt_self _ (div_pos (sub_pos.mpr w) e))
  have lower : D - A.C k j ≤ D * (R k j * q) := by
    rw [← mul_assoc,mul_comm (D * _)]
    exact (div_le_iff₀ m).mp (le_max_left _ _)
  let a := E*(1-q)
  have pos : 0 < a := mul_pos e (sub_pos.mpr o)
  have cash : a ≤ A.W j - row X j := by
    rw [show a = (1-q)*E by unfold a; ring]
    exact (le_div_iff₀ e).mp (by linarith [show 1 - (A.W j-row X j)/E ≤ q from le_max_right _ _])
  let u := fun i => R k i * (if i = j then q else 1)
  have rule (V : Finset ι) :
      ∏ i ∈ V, u i = (∏ i ∈ V, R k i) * if j ∈ V then q else 1 := by
    simp only [u,prod_mul_distrib,prod_ite_eq']
  have et : E = D * ∏ i, R k i := by
    unfold E col D
    linarith [b.total]
  have newB : Base univ D u (bump (X k) j a) := by
    refine ⟨A.loss k,?_,?_,?_⟩
    · intro i hi
      obtain ⟨t,v,y⟩ := b.bounds i hi
      by_cases ij : i = j
      · simp only [u,bump,if_pos ij] at *
        exact ⟨mul_nonneg t z,mul_le_one₀ v z o.le,add_nonneg y pos.le⟩
      simpa [u,bump,ij] using b.bounds i hi
    · intro V hv
      rw [rule,sum_bump]
      have c := b.cuts V hv
      by_cases hj : j ∈ V
      · rw [if_pos hj,if_pos hj]
        have bound : E ≤ D * ∏ i ∈ V, R k i := by
          rw [et,← prod_sdiff hv]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (prod_nonneg fun i hi => (b.bounds i (hv hi)).1)
              (prod_le_one (fun i _ => (b.bounds i (mem_univ i)).1)
                fun i _ => (b.bounds i (mem_univ i)).2.1)) b.initial
        have add := mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr o.le)
        unfold a
        change _ ≤ D * _ at c
        linarith
      simpa [hj] using c
    rw [rule,sum_bump,if_pos (mem_univ j),if_pos (mem_univ j)]
    unfold a
    rw [et,b.total]
    unfold D
    ring
  have lowerAll (i : ι) : D - A.C k i ≤ D * u i := by
    by_cases ij : i = j
    · simpa [ij,u] using lower
    simpa [ij,u] using (h.2 k).2 i
  have cell := newB.cuts {j} (subset_univ _)
  simp only [sum_singleton,prod_singleton,bump,if_true] at cell
  have safe : a ≤ room A X k j := by
    refine le_min cash (le_min ?_ ?_)
    · change a ≤ A.C k j - X k j
      linarith [lowerAll j]
    change a ≤ E
    exact mul_le_of_le_one_right e.le (by linarith)
  refine ⟨put X k j a,Function.update R k u,
    ⟨(put_iff h.1 pos.le).mpr safe,?_⟩,by rw [gross_put]; exact lt_add_of_pos_right _ pos⟩
  intro t
  by_cases ht : t = k
  · subst t
    simpa [put] using And.intro newB lowerAll
  simpa [put,ht] using h.2 t

theorem extendN (h : OpenN A X) (ns : ¬ SatN A X) :
    ∃ Y, OpenN A Y ∧ gross X < gross Y := by
  unfold SatN at ns
  push_neg at ns
  obtain ⟨k,j,nw,nd⟩ := ns
  let a := min (A.W j - row X j) (A.C k j - col X k)
  have pos : 0 < a := lt_min (sub_pos.mpr (lt_of_le_of_ne (h.1.2.1 j) nw)) (sub_pos.mpr nd)
  have t : a ≤ A.C k j - col X k := min_le_right _ _
  have safe : a ≤ room A X k j :=
    le_min (min_le_left _ _) (le_min
      (t.trans (sub_le_sub_left (single_le_sum (f := X k) (fun i _ => (h.1.1 k i).1)
        (mem_univ j)) _)) (t.trans (sub_le_sub_right (A.cap k j).2 _)))
  refine ⟨put X k j a,⟨(put_iff h.1 pos.le).mpr safe,?_⟩,
    by rw [gross_put]; exact lt_add_of_pos_right _ pos⟩
  intro t'
  by_cases e : t' = k
  · subst t'
    have hn := (historyN_iff (c := A.C k) (x := X k) (fun i => (A.cap k i).1)).mpr
      ⟨fun i => (h.1.1 k i).1,h.2 k⟩
    have hn' := HistoryN.step hn j a pos (le_sub_iff_add_le'.mp t)
    simpa [put] using ((historyN_iff (fun i => (A.cap k i).1)).mp hn').2
  simpa [put,e] using h.2 t'

theorem extremaP (A : Data ι κ) (f : Table ι κ → ℝ) (hf : Continuous f) :
    ∃ L H, EndP A L ∧ EndP A H ∧
      ∀ X, (∃ R, OpenP A X R ∧ SatP A X R) → f L ≤ f X ∧ f X ≤ f H := by
  have start : OpenP A 0 1 := by
    refine ⟨zero_box A,fun k => ⟨⟨A.loss k,by simp,by simp,by simp⟩,fun i => ?_⟩⟩
    simpa using (A.cap k i).1
  have cont : Continuous (fun Z : Table ι κ × Table ι κ => gross Z.1) := by
    unfold gross col; fun_prop
  obtain ⟨Z,hZ,maxZ⟩ := (compactP A).exists_isMaxOn ⟨(0,1),start⟩ cont.continuousOn
  have sat : SatP A Z.1 Z.2 := by
    by_contra n
    obtain ⟨Y,T,h,e⟩ := extendP hZ n
    exact not_le_of_gt e (@maxZ (Y,T) h)
  have compact : IsCompact {z : Table ι κ × Table ι κ | OpenP A z.1 z.2 ∧ SatP A z.1 z.2} := by
    refine (compactP A).inter_right ?_
    exact closed_all fun k => closed_all fun i =>
      IsClosed.union (isClosed_eq (by unfold row; fun_prop) continuous_const)
        (IsClosed.union (isClosed_eq (by unfold col; fun_prop) continuous_const)
          (isClosed_eq continuous_const (by fun_prop)))
  have ne : {z : Table ι κ × Table ι κ | OpenP A z.1 z.2 ∧ SatP A z.1 z.2}.Nonempty :=
    ⟨Z,hZ,sat⟩
  obtain ⟨L,hL,lo⟩ := compact.exists_isMinOn ne (hf.comp continuous_fst).continuousOn
  obtain ⟨H,hH,hi⟩ := compact.exists_isMaxOn ne (hf.comp continuous_fst).continuousOn
  exact ⟨L.1,H.1,endP_iff.mpr ⟨L.2,hL⟩,endP_iff.mpr ⟨H.2,hH⟩,
    fun X ⟨R,h⟩ => ⟨@lo (X,R) h,@hi (X,R) h⟩⟩

theorem extremaN (A : Data ι κ) (f : Table ι κ → ℝ) (hf : Continuous f) :
    ∃ L H, EndN A L ∧ EndN A H ∧
      ∀ X, OpenN A X ∧ SatN A X → f L ≤ f X ∧ f X ≤ f H := by
  have start : OpenN A 0 :=
    ⟨zero_box A,fun k i => by simpa using (A.cap k i).1⟩
  have cont : Continuous (gross : Table ι κ → ℝ) := by unfold gross col; fun_prop
  obtain ⟨Z,hZ,maxZ⟩ := (compactN A).exists_isMaxOn ⟨0,start⟩ cont.continuousOn
  have sat : SatN A Z := by
    by_contra n
    obtain ⟨Y,h,e⟩ := extendN hZ n
    exact not_le_of_gt e (maxZ h)
  have compact : IsCompact {z | OpenN A z ∧ SatN A z} := by
    refine (compactN A).inter_right ?_
    exact closed_all fun k => closed_all fun i =>
      IsClosed.union (isClosed_eq (by unfold row; fun_prop) continuous_const)
        (isClosed_le (continuous_const (y := A.C k i)) (show Continuous (fun X : Table ι κ => col X k) by unfold col; fun_prop))
  obtain ⟨L,hL,lo⟩ := compact.exists_isMinOn ⟨Z,hZ,sat⟩ hf.continuousOn
  obtain ⟨H,hH,hi⟩ := compact.exists_isMaxOn ⟨Z,hZ,sat⟩ hf.continuousOn
  exact ⟨L,H,endN_iff.mpr hL,endN_iff.mpr hH,fun X h => ⟨lo h,hi h⟩⟩


def Stop (A : Data ι κ) (X : Table ι κ) := ∀ k i, room A X k i ≤ 0

inductive Walk (A : Data ι κ) (g : Bool) : Table ι κ → Table ι κ → ℕ → Prop
  | nil (X) : Walk A g X X 0
  | step {X Y n} (k : κ) (i : ι) (a : ℝ) (z : 0 < a) (v : a ≤ room A X k i)
      (e : g = true → a = room A X k i) (tail : Walk A g (put X k i a) Y n) :
      Walk A g X Y (n+1)

def Terminal (A : Data ι κ) (g : Bool) (X : Table ι κ) :=
  (∃ n, Walk A g 0 X n) ∧ Stop A X

variable {g : Bool} {n : ℕ}

theorem put_mono (X : Table ι κ) (k : κ) (i : ι) {a : ℝ} (h : 0 ≤ a) :
    X ≤ put X k i a := by
  intro t j
  by_cases e : t = k
  · subst t; by_cases s : j = i <;> simp [put,bump,s,h]
  simp [put,e]

theorem walk_sound (w : Walk A g X Y n) (b : Box A X) : X ≤ Y ∧ Box A Y := by
  induction w with
  | nil => exact ⟨le_rfl,b⟩
  | step k i a z v _ _ ih =>
    obtain ⟨u,t⟩ := ih ((put_iff b z.le).mpr v)
    exact ⟨(put_mono _ _ _ z.le).trans u,t⟩

theorem walk_append {Z : Table ι κ} {m : ℕ} (h : Walk A g X Y n) (w : Walk A g Y Z m) :
    Walk A g X Z (m+n) := by
  induction h with
  | nil => exact w
  | step k i a z v e _ ih => exact .step k i a z v e (ih w)

theorem relax (h : Walk A true X Y n) : Walk A g X Y n := by
  induction h with
  | nil => exact .nil _
  | step k i a z v e _ ih => exact .step k i a z v (fun _ => e rfl) ih

theorem room_anti (h : X ≤ Y) (k : κ) (i : ι) : room A Y k i ≤ room A X k i :=
  min_le_min (sub_le_sub_left (sum_le_sum fun t _ => h t i) _)
    (min_le_min (sub_le_sub_left (h k i) _) (sub_le_sub_left (sum_le_sum fun j _ => h k j) _))

theorem sealed (A : Data ι κ) (X : Table ι κ) (k : κ) (i : ι) :
    room A (put X k i (room A X k i)) k i ≤ 0 := by
  simp only [room,row_put,col_put,put,bump,if_true,min_le_iff]
  rcases le_total (A.W i-row X i) (min (A.C k i-X k i) (A.D k-col X k)) with e|e
  · rw [min_eq_left e]; left; linarith
  rw [min_eq_right e]
  right
  rcases le_total (A.C k i-X k i) (A.D k-col X k) with u|u
  · rw [min_eq_left u]; left; linarith
  rw [min_eq_right u]; right; linarith

def live (A : Data ι κ) (X : Table ι κ) :=
  univ.filter fun p : κ × ι => 0 < room A X p.1 p.2

theorem live_decreases {k : κ} {i : ι} (z : 0 < room A X k i) :
    (live A (put X k i (room A X k i))).card < (live A X).card := by
  apply card_lt_card
  refine (ssubset_iff_of_subset ?_).mpr ⟨(k,i),mem_filter.mpr ⟨mem_univ _,z⟩,?_⟩
  · exact fun p h => mem_filter.mpr ⟨mem_univ _,
      ((mem_filter.mp h).2).trans_le (room_anti (put_mono _ _ _ z.le) _ _)⟩
  exact fun h => not_lt_of_ge (sealed A X k i) (mem_filter.mp h).2

theorem greedy_length (w : Walk A true X Y n) : n ≤ Fintype.card ι * Fintype.card κ := by
  suffices n ≤ (live A X).card by
    exact this.trans (by simpa [Fintype.card_prod,Nat.mul_comm] using card_le_univ (live A X))
  induction w with
  | nil => exact Nat.zero_le _
  | step k i a z v e _ ih =>
    rw [e rfl] at z ih
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (live_decreases z))

theorem finish (A : Data ι κ) (X : Table ι κ) :
    ∃ Y n, Walk A true X Y n ∧ Stop A Y := by
  by_cases h : Stop A X
  · exact ⟨X,0,.nil _,h⟩
  unfold Stop at h
  push_neg at h
  obtain ⟨k,i,z⟩ := h
  obtain ⟨Y,n,w,t⟩ := finish A (put X k i (room A X k i))
  exact ⟨Y,n+1,.step k i _ z le_rfl (fun _ => rfl) w,t⟩
termination_by (live A X).card
decreasing_by exact live_decreases z

theorem fit (b : Box A Y) (e : X ≤ Y) (k : κ) (i : ι) :
    Y k i - X k i ≤ room A X k i := by
  refine le_min ?_ (le_min (sub_le_sub_right (b.1 k i).2 _) ?_)
  · have h := single_le_sum (f := fun t => Y t i-X t i)
      (fun t _ => sub_nonneg.mpr (e t i)) (mem_univ k)
    rw [sum_sub_distrib] at h
    exact h.trans (sub_le_sub_right (b.2.1 i) _)
  have h := single_le_sum (f := fun j => Y k j-X k j)
    (fun j _ => sub_nonneg.mpr (e k j)) (mem_univ i)
  rw [sum_sub_distrib] at h
  exact h.trans (sub_le_sub_right (b.2.2 k) _)

theorem maximal_iff (b : Box A X) :
    Stop A X ↔ ∀ Y, Box A Y → X ≤ Y → Y = X := by
  constructor
  · intro h Y t e
    exact le_antisymm (fun k i => sub_nonpos.mp ((fit t e k i).trans (h k i))) e
  intro h k i
  by_contra! z
  have eq := h _ ((put_iff b z.le).mpr le_rfl) (put_mono _ _ _ z.le)
  have t := gross_put X k i (room A X k i)
  rw [eq] at t
  linarith

def missing (X Y : Table ι κ) :=
  univ.filter fun p : κ × ι => X p.1 p.2 < Y p.1 p.2

theorem achieve {X : Table ι κ} {A : Data ι κ} (b : Box A Y) (e : X ≤ Y)
    (nn : 0 ≤ X) (choose : ∀ Z, 0 ≤ Z → Z ≤ Y → Z ≠ Y →
      ∃ k i, Z k i < Y k i ∧ (g = true → Y k i - Z k i = room A Z k i)) :
    ∃ n, Walk A g X Y n := by
  by_cases t : X = Y
  · subst X; exact ⟨0,.nil _⟩
  obtain ⟨k,i,s,v⟩ := choose X nn e t
  let a := Y k i - X k i
  have z : 0 < a := sub_pos.mpr s
  have u : put X k i a ≤ Y := by
    intro h j
    by_cases hk : h = k
    · subst h
      by_cases ji : j = i
      · subst j; simp [put,bump,a]
      simpa [put,bump,ji] using e k j
    simpa [put,hk] using e h j
  have dec : (missing (put X k i a) Y).card < (missing X Y).card := by
    apply card_lt_card
    refine (ssubset_iff_of_subset ?_).mpr ⟨(k,i),mem_filter.mpr ⟨mem_univ _,s⟩,?_⟩
    · exact fun p h => mem_filter.mpr ⟨mem_univ _,
        lt_of_le_of_lt (put_mono X k i z.le p.1 p.2) (mem_filter.mp h).2⟩
    simp [missing,put,bump,a]
  obtain ⟨n,w⟩ := achieve b u (nn.trans (put_mono _ _ _ z.le)) choose
  exact ⟨n+1,.step k i a z (fit b e k i) v w⟩
termination_by (missing X Y).card

theorem reachable (b : Box A Y) : ∃ n, Walk A false 0 Y n := by
  apply achieve b (fun k i => (b.1 k i).1)
  · exact le_rfl
  intro Z _ h n
  by_contra! t
  exact n (le_antisymm h (fun k i => le_of_not_gt fun e => by simpa using t k i e))

theorem terminalF_iff : Terminal A false X ↔ Box A X ∧ Stop A X :=
  ⟨fun ⟨⟨_,h⟩,s⟩ => ⟨(walk_sound h (zero_box _)).2,s⟩,fun ⟨b,s⟩ => ⟨reachable b,s⟩⟩



def deg (s : Finset ι) := s.card

def heavy (d : ι → ℕ) := univ.filter fun i => 2 ≤ d i

theorem degree_count (d : ι → ℕ) :
    2 * (heavy d).card ≤ ∑ i, d i ∧
    (2 * (heavy d).card = ∑ i, d i → ∀ i ∉ heavy d, d i = 0) := by
  let f := fun i => if i ∈ heavy d then 2 else 0
  have a (i : ι) (_ : i ∈ univ) : f i ≤ d i := by
    unfold f
    split
    next h => exact (mem_filter.mp h).2
    exact Nat.zero_le _
  have eq : ∑ i, f i = 2 * (heavy d).card := by
    unfold f
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,Nat.mul_comm]
  rw [← eq]
  refine ⟨sum_le_sum a,fun t i hi => ?_⟩
  by_contra n
  exact (sum_lt_sum a ⟨i,mem_univ _,by simp [f,hi,Nat.pos_of_ne_zero n]⟩).ne t

def rd (M : Finset (κ × ι)) (i : ι) := (univ.filter fun k => (k,i) ∈ M).card
def cd (M : Finset (κ × ι)) (k : κ) := (univ.filter fun i => (k,i) ∈ M).card

theorem degrees (M : Finset (κ × ι)) :
    ∑ i, rd M i = M.card ∧ ∑ k, cd M k = M.card := by
  have t : ∑ k, ∑ i, (if (k,i) ∈ M then 1 else 0 : ℕ) = M.card := by
    rw [← Fintype.sum_prod_type' (f := fun k i => if (k,i) ∈ M then (1:ℕ) else 0)]
    simp [sum_boole]
  constructor
  · rw [sum_comm] at t
    simpa only [rd,sum_boole,Nat.cast_id] using t
  simpa only [cd,sum_boole,Nat.cast_id] using t

theorem fewer_constraints (M : Finset (κ × ι)) (R : Finset ι) (C : Finset κ)
    (small : R.card + C.card < M.card) :
    ∃ H : Table ι κ, H ≠ 0 ∧ (∀ k i, (k,i) ∉ M → H k i = 0) ∧
      (∀ i ∈ R, row H i = 0) ∧ ∀ k ∈ C, col H k = 0 := by
  let L : Table ι κ →ₗ[ℝ] ((↥(Mᶜ) → ℝ) × (↥R → ℝ) × (↥C → ℝ)) :=
    { toFun := fun H => (fun p => H p.val.1 p.val.2, fun i => row H i, fun k => col H k)
      map_add' := by
        intro x y
        ext <;> simp [row,col,sum_add_distrib]
      map_smul' := by
        intro a x
        ext <;> simp [row,col,mul_sum] }
  have n : ¬ Function.Injective L := by
    intro h
    have t := LinearMap.finrank_le_finrank_of_injective h
    simp only [Table,Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_pi,
      Module.finrank_self,Fintype.card_coe,card_compl,Fintype.card_prod,sum_const,card_univ,
      smul_eq_mul,mul_one] at t
    have q := card_le_univ M
    rw [Fintype.card_prod] at q
    omega
  unfold Function.Injective at n
  push_neg at n
  obtain ⟨x,y,e,n⟩ := n
  have h : L (x-y) = 0 := by rw [map_sub,e,sub_self]
  exact ⟨x-y,sub_ne_zero.mpr n,
    fun k i t => congrFun (congrArg Prod.fst h) ⟨(k,i),mem_compl.mpr t⟩,
    fun i t => congrFun (congrArg (fun v => v.2.1) h) ⟨i,t⟩,
    fun k t => congrFun (congrArg (fun v => v.2.2) h) ⟨k,t⟩⟩

theorem forest_kernel (M : Finset (κ × ι)) (ne : M.Nonempty) :
    ∃ H : Table ι κ, H ≠ 0 ∧ (∀ k i, (k,i) ∉ M → H k i = 0) ∧
      (∀ i ∈ heavy (rd M), row H i = 0) ∧ ∀ k ∈ heavy (cd M), col H k = 0 := by
  obtain ⟨r,c⟩ := degrees M
  obtain ⟨a,u⟩ := degree_count (rd M)
  obtain ⟨b,v⟩ := degree_count (cd M)
  by_cases h : (heavy (rd M)).card + (heavy (cd M)).card < M.card
  · exact fewer_constraints _ _ _ h
  have e := u (by omega)
  have f := v (by omega)
  have pos := card_pos.mpr ne
  obtain ⟨j,hj⟩ := (card_pos.mp (show 0 < (heavy (rd M)).card by omega))
  obtain ⟨H,n,s,t,w⟩ := fewer_constraints M ((heavy (rd M)).erase j) (heavy (cd M))
    (by rw [card_erase_of_mem hj]; omega)
  have allc (k : κ) : col H k = 0 := by
    by_cases m : k ∈ heavy (cd M)
    · exact w k m
    have q := card_eq_zero.mp (f k m)
    exact sum_eq_zero fun i hi => s k i (fun g => by
      have l : i ∈ univ.filter (fun j => (k,j) ∈ M) := mem_filter.mpr ⟨hi,g⟩
      rw [q] at l
      exact not_mem_empty _ l)
  have allr (i : ι) (hi : i ≠ j) : row H i = 0 := by
    by_cases m : i ∈ heavy (rd M)
    · exact t i (mem_erase.mpr ⟨hi,m⟩)
    have q := card_eq_zero.mp (e i m)
    exact sum_eq_zero fun k hk => s k i (fun g => by
      have l : k ∈ univ.filter (fun t => (t,i) ∈ M) := mem_filter.mpr ⟨hk,g⟩
      rw [q] at l
      exact not_mem_empty _ l)
  refine ⟨H,n,s,?_,w⟩
  intro i hi
  by_cases ij : i = j
  · subst i
    rw [← sum_eq_single_of_mem j (mem_univ j) (f := row H) (fun i _ h => allr i h),← exchange]
    exact sum_eq_zero fun k _ => allc k
  exact allr i ij

open Filter Topology

def shift (X H : Table ι κ) (t : ℝ) : Table ι κ := fun k i => X k i + t * H k i

theorem shift_row (X H : Table ι κ) (t : ℝ) (i : ι) :
    row (shift X H t) i = row X i + t * row H i := by simp [row,shift,sum_add_distrib,mul_sum]

theorem shift_col (X H : Table ι κ) (t : ℝ) (k : κ) :
    col (shift X H t) k = col X k + t * col H k := by simp [col,shift,sum_add_distrib,mul_sum]

theorem shift_total (X H : Table ι κ) (t : ℝ) :
    gross (shift X H t) = gross X + t * gross H := by
  simp only [gross,shift_col,sum_add_distrib,mul_sum]

theorem local_bound {x u h : ℝ} (e : x ≤ u) (f : x = u → h = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t*h ≤ u := by
  rcases e.eq_or_lt with a|a
  · simp [f a,a]
  have p : Tendsto (fun t : ℝ => x+t*h) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x+t*h) by fun_prop).tendsto 0
  exact (p.eventually_lt_const a).mono fun _ ht => ht.le

theorem local_box {H : Table ι κ} (b : Box A X)
    (cell : ∀ k i, X k i = 0 ∨ X k i = A.C k i → H k i = 0)
    (rows : ∀ i, row X i = A.W i → row H i = 0)
    (cols : ∀ k, col X k = A.D k → col H k = 0) :
    ∀ᶠ t in 𝓝 0, Box A (shift X H t) := by
  unfold Box
  refine (eventually_all.mpr fun k => eventually_all.mpr fun i =>
    Eventually.and ?_ (local_bound (b.1 k i).2 (fun e => cell k i (.inr e)))).and
    ((eventually_all.mpr fun i => ?_).and (eventually_all.mpr fun k => ?_))
  · have a := local_bound (h := -(H k i)) (neg_nonpos.mpr (b.1 k i).1)
      (fun e => neg_eq_zero.mpr (cell k i (.inl (neg_eq_zero.mp e))))
    exact a.mono fun t h => by unfold shift; linarith
  · simp only [shift_row]
    exact local_bound (b.2.1 i) (rows i)
  simp only [shift_col]
  exact local_bound (b.2.2 k) (cols k)


def energy (X : Table ι κ) := ∑ k, ∑ i, (X k i)^2

def Best (A : Data ι κ) (X : Table ι κ) := Box A X ∧
  (∀ Y, Box A Y → gross Y ≤ gross X) ∧
  ∀ Y, Box A Y → gross Y = gross X → energy Y ≤ energy X

theorem best_exists (A : Data ι κ) : ∃ X, Best A X := by
  have cont : Continuous (gross : Table ι κ → ℝ) := by unfold gross col; fun_prop
  obtain ⟨X,b,h⟩ := (compact_box A).exists_isMaxOn ⟨0,zero_box A⟩ cont.continuousOn
  have q : IsCompact {Y | Box A Y ∧ gross Y = gross X} :=
    (compact_box A).inter_right (isClosed_eq cont continuous_const)
  obtain ⟨Y,⟨c,e⟩,u⟩ := q.exists_isMaxOn ⟨X,b,rfl⟩
    (show Continuous (energy : Table ι κ → ℝ) by unfold energy; fun_prop).continuousOn
  exact ⟨Y,c,fun Z a => (h a).trans e.ge,fun Z a g => u ⟨a,g.trans e⟩⟩

theorem rigid {H : Table ι κ} (best : Best A X)
    (localB : ∀ᶠ t in 𝓝 0, Box A (shift X H t)) : H = 0 := by
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => -t) by fun_prop).tendsto 0
  have rev := neg.eventually localB
  obtain ⟨t,⟨p,m⟩,z⟩ := (((localB.and rev).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  change 0 < t at z
  change Box A (shift X H (-t)) at m
  have a := best.2.1 _ p
  have b := best.2.1 _ m
  rw [shift_total] at a b
  have pa := best.2.2 _ p (by rw [shift_total]; linarith)
  have mb := best.2.2 _ m (by rw [shift_total]; linarith)
  by_contra n
  have nz : ∃ k i, H k i ≠ 0 := by
    by_contra! h
    exact n (funext fun k => funext fun i => h k i)
  obtain ⟨k,i,e⟩ := nz
  have mid (h : κ) (j : ι) :
      2*(X h j)^2 ≤ (shift X H t h j)^2 + (shift X H (-t) h j)^2 := by
    unfold shift
    nlinarith [sq_nonneg (t*H h j)]
  have strict : 2*(X k i)^2 < (shift X H t k i)^2 + (shift X H (-t) k i)^2 := by
    unfold shift
    nlinarith [sq_pos_of_ne_zero (mul_ne_zero z.ne' e)]
  have u : 2*energy X < energy (shift X H t) + energy (shift X H (-t)) := by
    simp only [energy,mul_sum,← sum_add_distrib]
    exact sum_lt_sum (fun h _ => sum_le_sum fun j _ => mid h j)
      ⟨k,mem_univ _,sum_lt_sum (fun j _ => mid k j) ⟨i,mem_univ _,strict⟩⟩
  linarith

theorem low_degree {x y h : ι → ℝ} (e : x ≤ y) (s : ∀ i, ¬ x i < y i → h i = 0)
    (large : 2 ≤ (univ.filter fun i => x i < y i).card → ∑ i, h i = 0)
    (n : ∑ i, h i ≠ 0) :
    ∃ j, x j < y j ∧ ∑ i, y i - ∑ i, x i = y j - x j := by
  obtain ⟨j,hj⟩ : ∃ j, x j < y j := by
    by_contra! a
    exact n (sum_eq_zero fun i _ => s i (not_lt_of_ge (a i)))
  refine ⟨j,hj,?_⟩
  rw [← sum_sub_distrib]
  apply sum_eq_single_of_mem j (mem_univ j)
  intro i hi ne
  apply sub_eq_zero.mpr
  exact le_antisymm (le_of_not_gt fun t => n (large
    (one_lt_card.mpr ⟨i,mem_filter.mpr ⟨hi,t⟩,j,mem_filter.mpr ⟨mem_univ _,hj⟩,ne⟩))) (e i)

theorem best_reachable (best : Best A Y) : ∃ n, Walk A true 0 Y n := by
  apply achieve best.1 (fun k i => (best.1.1 k i).1)
  · exact le_rfl
  intro X nn e ne
  have active : (missing X Y).Nonempty := by
    by_contra h
    exact ne (le_antisymm e fun k i => le_of_not_gt fun t =>
      h ⟨(k,i),mem_filter.mpr ⟨mem_univ _,t⟩⟩)
  obtain ⟨H,n,s,r,c⟩ := forest_kernel _ active
  by_contra no
  have strict (k : κ) (i : ι) (t : X k i < Y k i) : Y k i - X k i < room A X k i :=
    lt_of_le_of_ne (fit best.1 e k i) fun eq => no ⟨k,i,t,fun _ => eq⟩
  have sup (k : κ) (i : ι) (t : ¬ X k i < Y k i) : H k i = 0 :=
    s k i (fun h => t (mem_filter.mp h).2)
  apply n
  apply rigid best
  apply local_box best.1
  · intro k i a
    apply sup
    intro t
    have u := (lt_min_iff.mp (lt_min_iff.mp (strict k i t)).2).1
    rcases a with a|a
    · have z : 0 ≤ X k i := nn k i
      linarith
    linarith
  · intro i hi
    by_contra bad
    obtain ⟨k,t,b⟩ := low_degree (x := fun k => X k i) (y := fun k => Y k i)
      (h := fun k => H k i) (fun k => e k i) (fun k => sup k i)
      (fun d => r i (mem_filter.mpr ⟨mem_univ _,by simpa [rd,missing] using d⟩)) bad
    have q := (lt_min_iff.mp (strict k i t)).1
    change row Y i - row X i = _ at b
    linarith
  intro k hk
  by_contra bad
  obtain ⟨i,t,b⟩ := low_degree (e k) (sup k)
    (fun d => c k (mem_filter.mpr ⟨mem_univ _,by simpa [cd,missing] using d⟩)) bad
  have q := (lt_min_iff.mp (lt_min_iff.mp (strict k i t)).2).2
  change col Y k - col X k = _ at b
  linarith


theorem best_terminal (best : Best A X) : Terminal A true X := by
  refine ⟨best_reachable best,fun k i => ?_⟩
  by_contra! z
  have h := best.2.1 _ ((put_iff best.1 z.le).mpr le_rfl)
  rw [gross_put] at h
  linarith

def restrict (A : Data ι κ) (P : κ → ι → Prop) [∀ k i, Decidable (P k i)] :
    Data ι κ where
  W := A.W
  D := A.D
  C := fun k i => if P k i then A.C k i else 0
  cash := A.cash
  loss := A.loss
  cap := by
    intro k i
    dsimp
    split
    · exact A.cap k i
    exact ⟨le_rfl,A.loss k⟩

theorem lift_walk {P : κ → ι → Prop} [∀ k i, Decidable (P k i)]
    (w : Walk (restrict A P) true X Y n) (nn : 0 ≤ X) : Walk A true X Y n := by
  induction w with
  | nil => exact .nil _
  | @step X Y n k i a z v e tail ih =>
    have p : P k i := by
      by_contra h
      have u := (le_min_iff.mp (le_min_iff.mp v).2).1
      simp [restrict,h] at u
      have q : 0 ≤ X k i := nn k i
      linarith
    have eq : room (restrict A P) X k i = room A X k i := by simp [room,restrict,p]
    exact .step k i a z (v.trans eq.le) (fun _ => (e rfl).trans eq)
      (ih (nn.trans (put_mono _ _ _ z.le)))

theorem extend_restricted {P : κ → ι → Prop} [∀ k i, Decidable (P k i)]
    (w : Terminal (restrict A P) true X) : ∃ Y, Terminal A g Y ∧ X ≤ Y := by
  obtain ⟨⟨m,p⟩,_⟩ := w
  obtain ⟨Y,n,q,t⟩ := finish A X
  have l := lift_walk p le_rfl
  exact ⟨Y,⟨⟨_,relax (walk_append l q)⟩,t⟩,(walk_sound q (walk_sound l (zero_box _)).2).1⟩

theorem terminal_box (h : Terminal A g X) : Box A X := by
  obtain ⟨⟨n,w⟩,_⟩ := h
  exact (walk_sound w (zero_box _)).2

def other (X : Table ι κ) (k : κ) (i : ι) := row X i - X k i

theorem other_sum (X : Table ι κ) (k : κ) (i : ι) :
    other X k i = ∑ t ∈ univ.erase k, X t i := by
  unfold other row
  linarith [sum_erase_add univ (fun t => X t i) (mem_univ k)]

def ceiling (A : Data ι κ) (k : κ) := min (A.D k) (∑ i, min (A.C k i) (A.W i))

theorem col_upper (b : Box A X) (k : κ) : col X k ≤ ceiling A k := by
  refine le_min (b.2.2 k) (sum_le_sum fun i _ => le_min (b.1 k i).2 ?_)
  exact (single_le_sum (f := fun t => X t i) (fun t _ => (b.1 t i).1) (mem_univ k)).trans
    (b.2.1 i)

theorem residual_formula (t : Terminal A g X) (k : κ) :
    col X k = min (A.D k) (∑ i, min (A.C k i) (A.W i - other X k i)) := by
  have b := terminal_box t
  apply le_antisymm
  · refine le_min (b.2.2 k) (sum_le_sum fun i _ => le_min (b.1 k i).2 ?_)
    unfold other
    linarith [b.2.1 i]
  rcases (b.2.2 k).eq_or_lt with e|e
  · exact (min_le_left _ _).trans e.ge
  refine (min_le_right _ _).trans (sum_le_sum fun i _ => ?_)
  have s := t.2 k i
  unfold other
  simp only [room,min_le_iff] at s
  rw [min_le_iff]
  rcases s with h|(h|h)
  · right; linarith
  · left; linarith
  linarith

theorem attain_upper (A : Data ι κ) (k : κ) (g : Bool) :
    ∃ Y, Terminal A g Y ∧ col Y k = ceiling A k := by
  let B := restrict A (fun h _ => h = k)
  obtain ⟨X,b⟩ := best_exists B
  have t := best_terminal b
  obtain ⟨Y,y,e⟩ := extend_restricted (g := g) t
  have o (i : ι) : other X k i = 0 := by
    rw [other_sum]
    apply sum_eq_zero
    intro h m
    exact le_antisymm ((b.1.1 h i).2.trans (by simp [B,restrict,(mem_erase.mp m).1]))
      (b.1.1 h i).1
  have p : col X k = ceiling A k := by
    rw [residual_formula t]
    simp [ceiling,B,restrict,o]
  exact ⟨Y,y,le_antisymm (col_upper (terminal_box y) k)
    (p.ge.trans (sum_le_sum fun i _ => e k i))⟩

def deleted (A : Data ι κ) (k : κ) (U : Finset ι) :=
  restrict A (fun h i => h ≠ k ∧ i ∈ U)

def Fminus (A : Data ι κ) (k : κ) (U : Finset ι) :=
  gross (Classical.choose (best_exists (deleted A k U)))

def score (A : Data ι κ) (k : κ) (U : Finset ι) :=
  (∑ i ∈ Uᶜ, A.C k i) + (∑ i ∈ U, A.W i) - Fminus A k U

def mask (X : Table ι κ) (k : κ) (U : Finset ι) : Table ι κ :=
  fun h i => if h ≠ k ∧ i ∈ U then X h i else 0

theorem mask_gross (X : Table ι κ) (k : κ) (U : Finset ι) :
    gross (mask X k U) = ∑ i ∈ U, other X k i := by
  rw [exchange]
  conv_rhs => rw [← univ_inter U,← filter_mem_eq_inter,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ U
  · rw [if_pos hi,other_sum]
    change (∑ h, if h ≠ k ∧ i ∈ U then X h i else 0) = ∑ h ∈ univ.erase k, X h i
    simp only [hi,and_true]
    rw [← sum_filter]
    congr 1
    ext t
    simp [and_comm]
  simp [row,mask,hi]

theorem deleted_bound (b : Box A X) (k : κ) (U : Finset ι) :
    ∑ i ∈ U, other X k i ≤ Fminus A k U := by
  rw [← mask_gross]
  have sub : mask X k U ≤ X := by
    intro t i
    unfold mask
    split
    · exact le_rfl
    exact (b.1 t i).1
  have z : 0 ≤ mask X k U := by
    intro t i
    unfold mask
    split
    · exact (b.1 t i).1
    exact le_rfl
  refine (Classical.choose_spec (best_exists (deleted A k U))).2.1 _
    ⟨?_,(partial_box b z sub).2⟩
  intro t i
  by_cases h : t ≠ k ∧ i ∈ U
  · simpa [mask,deleted,restrict,h] using b.1 t i
  simp [mask,deleted,restrict,h]


def low (A : Data ι κ) (k : κ) :=
  min (A.D k) (univ.inf' univ_nonempty (score A k))

theorem low_iff {a : ℝ} (A : Data ι κ) (k : κ) :
    a ≤ low A k ↔ a ≤ A.D k ∧ ∀ U, a ≤ score A k U := by
  simp [low,le_min_iff,le_inf'_iff]

theorem col_lower (t : Terminal A g X) (k : κ) : low A k ≤ col X k := by
  let U := univ.filter fun i => A.W i - other X k i ≤ A.C k i
  let f := fun i => min (A.C k i) (A.W i - other X k i)
  have a : ∑ i ∈ U, f i = (∑ i ∈ U, A.W i) - ∑ i ∈ U, other X k i := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i hi => min_eq_right (mem_filter.mp hi).2
  have b : ∑ i ∈ Uᶜ, f i = ∑ i ∈ Uᶜ, A.C k i := by
    refine sum_congr rfl fun i hi => min_eq_left ?_
    exact le_of_not_ge fun h => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [residual_formula t]
  obtain ⟨d,s⟩ := (low_iff A k).mp (le_refl (low A k))
  refine le_min d ((s U).trans ?_)
  change score A k U ≤ ∑ i, f i
  rw [← sum_add_sum_compl U,a,b]
  unfold score
  linarith [deleted_bound (terminal_box t) k U]

theorem attain_score (A : Data ι κ) (k : κ) (U : Finset ι) (g : Bool) :
    ∃ Y, Terminal A g Y ∧ col Y k ≤ score A k U := by
  let X := Classical.choose (best_exists (deleted A k U))
  have b : Best (deleted A k U) X := Classical.choose_spec (best_exists _)
  obtain ⟨Y,y,e⟩ := extend_restricted (g := g) (best_terminal b)
  have z : Fminus A k U ≤ ∑ i ∈ U, other Y k i := by
    rw [← mask_gross]
    change gross X ≤ gross _
    apply sum_le_sum
    intro h _
    apply sum_le_sum
    intro i _
    unfold mask
    split
    · exact e h i
    next n => exact (b.1.1 h i).2.trans (by simp [deleted,restrict,n])
  have a : ∑ i ∈ U, Y k i ≤ (∑ i ∈ U, A.W i) - ∑ i ∈ U, other Y k i := by
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    unfold other
    linarith [(terminal_box y).2.1 i]
  have c := sum_le_sum (s := Uᶜ) fun i _ => ((terminal_box y).1 k i).2
  refine ⟨Y,y,?_⟩
  unfold col score
  rw [← sum_add_sum_compl U]
  linarith

theorem attain_lower (A : Data ι κ) (k : κ) (g : Bool) :
    ∃ Y, Terminal A g Y ∧ col Y k = low A k := by
  obtain ⟨U,hU,m⟩ := exists_min_image univ (score A k) univ_nonempty
  obtain ⟨Y,t,e⟩ := attain_score A k U g
  exact ⟨Y,t,le_antisymm ((low_iff A k).mpr ⟨(terminal_box t).2.2 k,
    fun V => e.trans (m V (mem_univ _))⟩) (col_lower t k)⟩

theorem T1 (A : Data ι κ) (k : κ) (g : Bool) :
    IsLeast {v | ∃ X, Terminal A g X ∧ col X k = v} (low A k) ∧
    IsGreatest {v | ∃ X, Terminal A g X ∧ col X k = v} (ceiling A k) := by
  refine ⟨⟨attain_lower A k g,?_⟩,⟨attain_upper A k g,?_⟩⟩
  · rintro _ ⟨X,t,rfl⟩
    exact col_lower t k
  rintro _ ⟨X,t,rfl⟩
  exact col_upper (terminal_box t) k


def UniqueCol (A : Data ι κ) (g : Bool) :=
  ∀ X Y, Terminal A g X → Terminal A g Y → col X = col Y

theorem unique_col_iff (A : Data ι κ) (g : Bool) :
    UniqueCol A g ↔ ∀ k, low A k = ceiling A k := by
  constructor
  · intro u k
    obtain ⟨X,t,a⟩ := attain_lower A k g
    obtain ⟨Y,w,b⟩ := attain_upper A k g
    exact a.symm.trans ((congrFun (u X Y t w) k).trans b)
  intro u X Y t w
  funext k
  exact le_antisymm ((col_upper (terminal_box t) k).trans ((u k).ge.trans (col_lower w k)))
    ((col_upper (terminal_box w) k).trans ((u k).ge.trans (col_lower t k)))

theorem collapse_test (A : Data ι κ) (g : Bool) :
    UniqueCol A g ↔ ∀ k U, Fminus A k U ≤
      (∑ i ∈ U, A.W i) + (∑ i ∈ Uᶜ, A.C k i) - ceiling A k := by
  rw [unique_col_iff]
  constructor
  · intro h k U
    have t := ((low_iff A k).mp (h k).ge).2 U
    unfold score at t
    linarith
  intro h k
  obtain ⟨X,t,e⟩ := attain_upper A k g
  refine le_antisymm ((col_lower t k).trans e.le)
    ((low_iff A k).mpr ⟨min_le_left _ _,fun U => ?_⟩)
  unfold score
  linarith [h k U]

theorem full_test (A : Data ι κ) (g : Bool) :
    (∀ X, Terminal A g X → col X = A.D) ↔ ∀ k U, Fminus A k U ≤
      (∑ i ∈ U, A.W i) + (∑ i ∈ Uᶜ, A.C k i) - A.D k := by
  constructor
  · intro h k U
    obtain ⟨X,t,e⟩ := attain_score A k U g
    rw [h X t] at e
    unfold score at e
    linarith
  intro h X t
  funext k
  refine le_antisymm ((terminal_box t).2.2 k)
    (le_trans ((low_iff A k).mpr ⟨le_rfl,fun U => ?_⟩) (col_lower t k))
  unfold score
  linarith [h k U]

theorem full_fiber (u : UniqueCol A g) (t : Terminal A g X)
    (e : col Y = col X) (b : Box A Y) : Terminal A false Y := by
  refine terminalF_iff.mpr ⟨b,fun k i => ?_⟩
  obtain ⟨Z,h,q⟩ := attain_upper A k g
  have key := congrFun (e.trans (u X Z t h)) k
  by_contra! z
  have s := col_upper ((put_iff b z.le).mpr le_rfl) k
  rw [col_put,if_pos rfl] at s
  linarith

def cellMax (A : Data ι κ) : Table ι κ := fun k i => min (A.W i) (min (A.C k i) (A.D k))

theorem cell_bound (b : Box A X) : X ≤ cellMax A := by
  intro k i
  simpa [room,row,col,cellMax] using fit b (X := 0) (fun t j => (b.1 t j).1) k i

theorem terminal_exists (A : Data ι κ) (g : Bool) : ∃ X, Terminal A g X := by
  obtain ⟨X,n,h,t⟩ := finish A 0
  exact ⟨X,⟨n,relax h⟩,t⟩

theorem cell_first (A : Data ι κ) (k : κ) (i : ι) (g : Bool) :
    ∃ X, Terminal A g X ∧ X k i = cellMax A k i := by
  have eq : room A 0 k i = cellMax A k i := by simp [room,cellMax,row,col]
  by_cases z : 0 < room A 0 k i
  · obtain ⟨X,n,w,s⟩ := finish A (put 0 k i (room A 0 k i))
    have v : Walk A true 0 X (n+1) := .step k i _ z le_rfl (fun _ => rfl) w
    have t : Terminal A g X := ⟨⟨_,relax v⟩,s⟩
    refine ⟨X,t,le_antisymm (cell_bound (terminal_box t) k i) ?_⟩
    simpa [put,bump,eq] using (walk_sound w ((put_iff (zero_box A) z.le).mpr le_rfl)).1 k i
  obtain ⟨X,t⟩ := terminal_exists A g
  exact ⟨X,t,le_antisymm (cell_bound (terminal_box t) k i)
    (eq.ge.trans ((le_of_not_gt z).trans ((terminal_box t).1 k i).1))⟩

theorem unique_table_iff (A : Data ι κ) (g : Bool) :
    (∀ X Y, Terminal A g X → Terminal A g Y → X = Y) ↔ Box A (cellMax A) := by
  constructor
  · intro h
    obtain ⟨X,t⟩ := terminal_exists A g
    have e : X = cellMax A := by
      funext k i
      obtain ⟨Y,w,q⟩ := cell_first A k i g
      rw [h X Y t w,q]
    rw [← e]
    exact terminal_box t
  intro b X Y t w
  have a {Z} (s : Terminal A g Z) :=
    (maximal_iff (terminal_box s)).mp s.2 _ b (cell_bound (terminal_box s))
  exact (a t).symm.trans (a w)





def NoFork (P : κ → ι → Prop) :=
  ∀ k h i, P k i → P h i → k = h

def Supports (A : Data ι κ) (P : κ → ι → Prop) :=
  (∀ i, 0 < A.W i) ∧ (∀ k, 0 < A.D k) ∧ (∀ k i, 0 < A.C k i ↔ P k i)

theorem no_fork_unique {P : κ → ι → Prop} (p : NoFork P) (s : Supports A P)
    (g : Bool) : UniqueCol A g := by
  have a (X : Table ι κ) (t : Terminal A g X) (k : κ) : col X k = ceiling A k := by
    rw [residual_formula t]
    unfold ceiling
    congr 1
    apply sum_congr rfl
    intro i _
    have b := terminal_box t
    by_cases h : P k i
    · have o : other X k i = 0 := by
        rw [other_sum]
        apply sum_eq_zero
        intro j hj
        exact le_antisymm ((b.1 j i).2.trans (le_of_not_gt fun e =>
          (mem_erase.mp hj).1 (p j k i ((s.2.2 j i).mp e) h))) (b.1 j i).1
      rw [o,sub_zero]
    have n := le_of_not_gt (mt (s.2.2 k i).mp h)
    have v : 0 ≤ A.W i - other X k i := by
      unfold other
      linarith [b.2.1 i,(b.1 k i).1]
    rw [min_eq_left (n.trans v),min_eq_left (n.trans (A.cash i))]
  exact fun X Y t w => funext fun k => (a X t k).trans (a Y w k).symm

theorem fork_criterion (P : κ → ι → Prop) (g : Bool) :
    (∀ A, Supports A P → UniqueCol A g) ↔ NoFork P := by
  classical
  refine ⟨?_,fun p _ s => no_fork_unique p s g⟩
  intro u k h j pk ph
  by_contra ne
  let ε : ℝ := 1 / ((Fintype.card ι : ℝ) + 1)
  have pos : 0 < ε := by unfold ε; positivity
  let A : Data ι κ := {
    W := fun i => if i = j then 1 else ε
    D := fun _ => 1
    C := fun t i => if P t i then 1 else 0
    cash := fun i => by split <;> linarith
    loss := fun _ => zero_le_one
    cap := fun t i => by dsimp; split <;> simp }
  have s : Supports A P := by
    refine ⟨fun i => ?_,fun _ => zero_lt_one,fun t i => ?_⟩
    · dsimp [A]; split <;> linarith
    by_cases b : P t i <;> simp [A,b]
  obtain ⟨X,x,e⟩ := cell_first A k j g
  obtain ⟨Y,y,f⟩ := cell_first A h j g
  have one : X k j = 1 := by simpa [cellMax,A,pk] using e
  have one' : Y h j = 1 := by simpa [cellMax,A,ph] using f
  have a : 1 ≤ col Y k := by
    rw [← u A s X Y x y,← one]
    exact single_le_sum (f := X k) (fun i _ => ((terminal_box x).1 k i).1) (mem_univ j)
  have b := terminal_box y
  have bound (i : ι) (_ : i ∈ univ) : Y k i ≤ ε := by
    by_cases ij : i = j
    · subst i
      have l := single_le_sum (f := fun t => Y t j) (fun t _ => (b.1 t j).1)
        (mem_erase.mpr ⟨ne,mem_univ k⟩ : k ∈ univ.erase h)
      have w : row Y j ≤ 1 := by simpa [A] using b.2.1 j
      rw [← other_sum] at l
      unfold other at l
      linarith
    have w : row Y i ≤ ε := by simpa [A,ij] using b.2.1 i
    exact (single_le_sum (f := fun t => Y t i) (fun t _ => (b.1 t i).1)
      (mem_univ k)).trans w
  have z := a.trans (sum_le_sum bound)
  rw [sum_const,card_univ,nsmul_eq_mul] at z
  unfold ε at z
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)] at z
  linarith


-- Same payment list for the three regimes; R is residual damage, x past payments.
def ncap (D R c : ℝ) := max 0 (c - (D-R))
def scap (R c x : ℝ) := min (c-x) R

def Chain (D R : ℝ) (c x p : ι → ℝ) :=
  ∀ i, ncap D R (c i) ≤ p i ∧ p i ≤ scap R (c i) (x i)

theorem chain_initial (a : Caps D c) : Chain D D c 0 c := by
  intro i
  simp [ncap,scap,(a i).1,(a i).2]

theorem compare_step {R : ℝ} (h : Chain D R c x p) (z : 0 ≤ q) (o : q ≤ 1)
    (legal : R*(1-q) ≤ p j) :
    Chain D (R*q) c (bump x j (R*(1-q))) (afterP p j R q) := by
  intro i
  obtain ⟨a,b⟩ := h i
  simp only [ncap,max_le_iff,scap,le_min_iff] at a b
  simp only [afterP,bump,ncap,max_le_iff,scap,le_min_iff]
  by_cases ij : i = j
  · subst i
    simp only [if_true]
    constructor <;> constructor <;> linarith
  simp only [if_neg ij,add_zero]
  exact ⟨⟨mul_nonneg a.1 z,by nlinarith [mul_nonneg (sub_nonneg.mpr b.2) (sub_nonneg.mpr o)]⟩,
    (mul_le_of_le_one_right a.1 o).trans b.1,mul_le_mul_of_nonneg_right b.2 z⟩

inductive Rule | N | P | S

def allowance (m : Rule) (D R c x p : ℝ) : ℝ :=
  match m with
  | .N => ncap D R c
  | .P => p
  | .S => scap R c x

def PrefixOK (m : Rule) (D : ℝ) (c : ι → ℝ) (R : ℝ) (x p : ι → ℝ) : Trace ι → Prop
  | [] => True
  | (j,q)::l => 0 < R ∧ 0 ≤ q ∧ q < 1 ∧
    R*(1-q) ≤ allowance m D R (c j) (x j) (p j) ∧
    PrefixOK m D c (R*q) (bump x j (R*(1-q))) (afterP p j R q) l

theorem prefix_compare {R : ℝ} (h : Chain D R c x p) (l : Trace ι) :
    (PrefixOK .N D c R x p l → PrefixOK .P D c R x p l) ∧
    (PrefixOK .P D c R x p l → PrefixOK .S D c R x p l) := by
  induction l generalizing R x p with
  | nil => exact ⟨id,id⟩
  | cons a l ih =>
    obtain ⟨j,q⟩ := a
    simp only [PrefixOK,allowance]
    constructor
    · rintro ⟨r,z,o,e,w⟩
      have k := e.trans (h j).1
      exact ⟨r,z,o,k,(ih (compare_step h z o.le k)).1 w⟩
    rintro ⟨r,z,o,e,w⟩
    exact ⟨r,z,o,e.trans (h j).2,(ih (compare_step h z o.le e)).2 w⟩

theorem first_strict {c d : ℝ} (c0 : 0 < c) (cD : c < D) (d0 : 0 < d) (dD : d < D) :
    ncap D (D-d) c < c * ((D-d)/D) ∧ c * ((D-d)/D) < scap (D-d) c 0 := by
  have z := c0.trans cD
  rw [← mul_div_assoc]
  simp only [ncap,scap,max_lt_iff,lt_min_iff,sub_zero]
  simp only [
    lt_div_iff₀ z,div_lt_iff₀ z]
  constructor <;> constructor <;> nlinarith [mul_pos (sub_pos.mpr cD) (sub_pos.mpr dD)]

theorem first_endpoints {c d : ℝ} (z : 0 < D) (a : 0 ≤ c) (b : c ≤ D)
    (s : 0 ≤ d) (t : d ≤ D) (e : d = 0 ∨ d = D ∨ c = 0 ∨ c = D) :
    ncap D (D-d) c = c * ((D-d)/D) ∧ c * ((D-d)/D) = scap (D-d) c 0 := by
  rcases e with h|h|h|h
  · subst d; simp [ncap,scap,z.ne',a,b]
  · subst d; simp [ncap,scap,a,sub_nonpos.mpr b]
  · subst c; simp [ncap,scap,s,sub_nonneg.mpr t]
  subst c
  simp [ncap,scap,mul_div_cancel₀ _ z.ne',sub_nonneg.mpr t,sub_le_self D s]

theorem example100 :
    (ncap 100 20 25,ncap 100 20 15) = (0,0) ∧
    ((25:ℝ)*(20/100),(15:ℝ)*(20/100)) = (5,3) ∧
    (scap 20 25 0,scap 20 15 0) = (20,15) := by
  norm_num [ncap,scap,max_def,min_def]

theorem example10 :
    3 + ncap 10 7 6 = 6 ∧ (3:ℝ) + 6*(7/10) = 36/5 ∧ 3 + scap 7 6 0 = 9 := by
  norm_num [ncap,scap,max_def,min_def]


-- Whole columns: a block is a coordinatewise increase confined to one column.
-- Its finite payment implementation follows from achieve.
structure Block (A : Data ι κ) (k : κ) (X Y : Table ι κ) : Prop where
  mono : X ≤ Y
  box : Box A Y
  fixed : ∀ t, t ≠ k → Y t = X t
  done : ∀ i, room A Y k i ≤ 0

inductive Whole (A : Data ι κ) : Finset κ → Table ι κ → Table ι κ → Prop
  | empty (X) : Whole A ∅ X X
  | next {k S X Y Z} (fresh : k ∉ S) (pay : Block A k X Y)
      (tail : Whole A S Y Z) : Whole A (insert k S) X Z

theorem whole_sound {T : Finset κ} (h : Whole A T X Y) (b : Box A X) :
    X ≤ Y ∧ Box A Y ∧ (∀ t ∉ T, Y t = X t) ∧ ∀ t ∈ T, ∀ i, room A Y t i ≤ 0 := by
  induction h with
  | empty => exact ⟨le_rfl,b,by simp,by simp⟩
  | @next k S X Y Z fresh pay tail ih =>
    obtain ⟨e,a,f,s⟩ := ih pay.box
    refine ⟨pay.mono.trans e,a,fun t ht => ?_,?_⟩
    · simp only [mem_insert,not_or] at ht
      exact (f t ht.2).trans (pay.fixed t ht.1)
    intro t ht i
    rcases mem_insert.mp ht with rfl|m
    · exact (room_anti e t i).trans (pay.done i)
    exact s t m i

theorem block_walk {k : κ} (h : Block A k X Y) (b : Box A X) :
    ∃ n, Walk A false X Y n := by
  apply achieve h.box h.mono (fun t j => (b.1 t j).1)
  intro Z _ e n
  by_contra! t
  exact n (le_antisymm e (fun k i => le_of_not_gt fun p => by simpa using t k i p))

theorem saturate (b : Box A X) (k : κ) : ∃ Y, Block A k X Y := by
  let B : Data ι κ := {
    A with
    C := fun h i => if h = k then A.C h i else X h i
    cap := by
      intro h i
      dsimp
      split
      · exact A.cap h i
      exact ⟨(b.1 h i).1,(b.1 h i).2.trans (A.cap h i).2⟩ }
  have a : Box B X := by
    refine ⟨fun h i => ⟨(b.1 h i).1,?_⟩,b.2⟩
    by_cases e : h = k <;> simp [B,e,(b.1 k i).2]
  obtain ⟨Y,n,w,t⟩ := finish B X
  obtain ⟨e,u⟩ := walk_sound w a
  have f (h : κ) (n : h ≠ k) : Y h = X h := by
    exact le_antisymm (fun i => by simpa [B,n] using (u.1 h i).2) (e h)
  refine ⟨Y,e,⟨?_,u.2⟩,f,fun i => by simpa [B,room] using t k i⟩
  intro h i
  by_cases hk : h = k
  · simpa [B,hk] using u.1 h i
  rw [f h hk]
  exact b.1 h i

theorem plan_scale {s t w : ℝ} (u : s ≤ w) (v : 0 ≤ t) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ s+a*t = min w (s+t) := by
  rcases le_total (s+t) w with h|h
  · exact ⟨1,zero_le_one,le_rfl,by rw [min_eq_right h,one_mul]⟩
  rcases v.eq_or_lt with ht|ht
  · exact ⟨0,le_rfl,zero_le_one,by rw [min_eq_left h]; linarith⟩
  exact ⟨(w-s)/t,div_nonneg (sub_nonneg.mpr u) v,(div_le_one ht).mpr (by linarith),
    by rw [div_mul_cancel₀ _ ht.ne',min_eq_left h]; ring⟩


theorem repair {T : Table ι κ} {k : κ} (b : Box A T) (e : X ≤ T) (eq : X k = T k)
    (p : Block A k X Y) :
    ∃ V, Box A V ∧ Y ≤ V ∧ (∀ t, X t = T t → V t = Y t) ∧
      (∀ t, t ≠ k → V t ≤ T t) ∧ ∀ i, row T i ≤ row V i := by
  choose a ha using fun i => plan_scale (p.box.2.1 i)
    (sub_nonneg.mpr (show row X i ≤ row T i from sum_le_sum fun t _ => e t i))
  let V : Table ι κ := fun t i => Y t i + a i*(T t i-X t i)
  have u : Y ≤ V := fun t i => le_add_of_nonneg_right
    (mul_nonneg (ha i).1 (sub_nonneg.mpr (e t i)))
  have f (t : κ) (h : X t = T t) : V t = Y t := by funext i; simp [V,h]
  have l (t : κ) (h : t ≠ k) : V t ≤ T t := by
    intro i
    unfold V
    rw [p.fixed t h]
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr (e t i)) (ha i).2.1]
  have r (i : ι) : row V i = min (A.W i) (row Y i + (row T i-row X i)) := by
    unfold row V
    rw [sum_add_distrib,← mul_sum,sum_sub_distrib]
    exact (ha i).2.2
  refine ⟨V,⟨?_,fun i => (r i).le.trans (min_le_left _ _),?_⟩,u,f,l,?_⟩
  · intro t i
    by_cases n : t = k
    · subst t; rw [f k eq]; exact p.box.1 k i
    exact ⟨(p.box.1 t i).1.trans (u t i),(l t n i).trans (b.1 t i).2⟩
  · intro t
    by_cases n : t = k
    · subst t; unfold col; rw [f k eq]; exact p.box.2.2 k
    exact (sum_le_sum fun i _ => l t n i).trans (b.2.2 t)
  intro i
  rw [r]
  have m : row X i ≤ row Y i := sum_le_sum fun t _ => p.mono t i
  exact le_min (b.2.1 i) (by linarith)

theorem pay_plan {T : Table ι κ} (b : Box A T) (e : X ≤ T) (z : 0 ≤ X) (k : κ) :
    ∃ Y V, Block A k X Y ∧ T k ≤ Y k ∧ Box A V ∧ Y ≤ V ∧ V k = Y k ∧
      (∀ h, h ≠ k → X h = T h → V h = Y h) ∧ ∀ i, row T i ≤ row V i := by
  let L := fun h => if h = k then T k else X h
  have f : X ≤ L := by
    intro t
    by_cases h : t = k
    · subst t; simpa [L] using e k
    simp [L,h]
  have g : L ≤ T := by
    intro t
    by_cases h : t = k
    · simp [L,h]
    simpa [L,h] using e t
  obtain ⟨Y,p⟩ := saturate (partial_box b (z.trans f) g) k
  have a : L k = T k := by simp [L]
  obtain ⟨V,c,d,h,_,r⟩ := repair b g a p
  exact ⟨Y,V,⟨f.trans p.mono,p.box,fun t n => by rw [p.fixed t n]; simp [L,n],p.done⟩,
    a ▸ p.mono k,c,d,h k a,fun t n u => h t (by simp [L,n,u]),r⟩

theorem whole_plan (S : Finset κ) {T : Table ι κ} (b : Box A T) (e : X ≤ T)
    (z : 0 ≤ X) (f : ∀ k ∉ S, X k = T k) :
    ∃ Y, Whole A S X Y ∧ ∀ i, row T i ≤ row Y i := by
  induction S using Finset.induction_on generalizing X T with
  | empty =>
    have h : X = T := funext fun k => f k (not_mem_empty _)
    exact ⟨X,.empty _,fun i => by rw [h]⟩
  | @insert k S n ih =>
    obtain ⟨Y,V,p,_,c,d,a,u,r⟩ := pay_plan b e z k
    have m (h : κ) (t : h ∉ S) : Y h = V h := by
      by_cases s : h = k
      · rw [s,a]
      exact (u h s (f h (by simp [s,t]))).symm
    obtain ⟨Z,w,q⟩ := ih c d (z.trans p.mono) m
    exact ⟨Z,.next n p w,fun i => (r i).trans (q i)⟩

theorem whole_snoc {S : Finset κ} {k : κ} {Z : Table ι κ}
    (h : Whole A S X Y) (n : k ∉ S) (p : Block A k Y Z) :
    Whole A (insert k S) X Z := by
  induction h with
  | empty => exact .next n p (.empty _)
  | @next j S X L Y f b w ih =>
    simp only [mem_insert,not_or] at n
    rw [insert_comm]
    exact .next (by simp [Ne.symm n.1,f]) b (ih n.2 p)

theorem whole_terminal (h : Whole A univ 0 Y) : Terminal A false Y := by
  obtain ⟨_,b,_,s⟩ := whole_sound h (zero_box _)
  exact terminalF_iff.mpr ⟨b,fun t => s t (mem_univ _)⟩

theorem whole_upper (A : Data ι κ) (k : κ) :
    ∃ Y, Whole A univ 0 Y ∧ col Y k = ceiling A k := by
  obtain ⟨T,t,u⟩ := attain_upper A k false
  have b := terminal_box t
  obtain ⟨X,V,p,m,c,d,e,_,_⟩ := pay_plan b (X := 0) (fun t i => (b.1 t i).1) le_rfl k
  obtain ⟨Y,h,_⟩ := whole_plan (univ.erase k) c d (fun t i => (p.box.1 t i).1)
    (fun j n => by simp at n; rw [n,e])
  have w : Whole A univ 0 Y := by
    simpa using Whole.next (not_mem_erase _ _) p h
  have a := (whole_sound h p.box).1
  exact ⟨Y,w,le_antisymm (col_upper (terminal_box (whole_terminal w)) k)
    (u.ge.trans (sum_le_sum fun i _ => (m i).trans (a k i)))⟩

theorem whole_lower (A : Data ι κ) (k : κ) :
    ∃ Y, Whole A univ 0 Y ∧ col Y k = low A k := by
  obtain ⟨U,_,m⟩ := exists_min_image univ (score A k) univ_nonempty
  let T := Classical.choose (best_exists (deleted A k U))
  have b : Best (deleted A k U) T := Classical.choose_spec (best_exists _)
  have a : Box A T := by
    refine ⟨fun t i => ⟨(b.1.1 t i).1,(b.1.1 t i).2.trans ?_⟩,b.1.2⟩
    simp only [deleted,restrict]
    split
    · exact le_rfl
    exact (A.cap t i).1
  have zero (t : κ) (i : ι) (h : ¬ (t ≠ k ∧ i ∈ U)) : T t i = 0 :=
    le_antisymm ((b.1.1 t i).2.trans (by simp [deleted,restrict,h])) (a.1 t i).1
  obtain ⟨X,w,r⟩ := whole_plan (univ.erase k) a (X := 0) (fun t i => (a.1 t i).1)
    le_rfl (fun t n => by simp at n; subst t; exact funext fun i => (zero k i (by simp)).symm)
  obtain ⟨_,bx,fx,_⟩ := whole_sound w (zero_box A)
  obtain ⟨Y,p⟩ := saturate bx k
  have y : Whole A univ 0 Y := by simpa using whole_snoc w (not_mem_erase _ _) p
  have q (i : ι) : other Y k i = row X i := by
    rw [other_sum]
    have eq : ∑ j ∈ univ.erase k, Y j i = ∑ j ∈ univ.erase k, X j i :=
      sum_congr rfl fun j hj => congrFun (p.fixed j (mem_erase.mp hj).1) i
    rw [eq,← other_sum]
    simp [other,fx k (not_mem_erase _ _)]
  have key : Fminus A k U ≤ ∑ i ∈ U, other Y k i := by
    change gross T ≤ _
    rw [exchange,← sum_subset (subset_univ U) (f := row T)
      (fun i _ n => sum_eq_zero fun t _ => zero t i (by simp [n]))]
    exact sum_le_sum fun i _ => (r i).trans (q i).ge
  have s : col Y k ≤ score A k U := by
    have u : ∑ i ∈ U, Y k i ≤ (∑ i ∈ U, A.W i) - ∑ i ∈ U, other Y k i := by
      rw [← sum_sub_distrib]
      apply sum_le_sum
      intro i _
      unfold other
      linarith [p.box.2.1 i]
    have v := sum_le_sum (s := Uᶜ) fun i _ => (p.box.1 k i).2
    unfold col score
    rw [← sum_add_sum_compl U]
    linarith
  exact ⟨Y,y,le_antisymm ((low_iff A k).mpr ⟨p.box.2.2 k,fun V =>
    s.trans (m V (mem_univ _))⟩) (col_lower (whole_terminal y) k)⟩


-- A second list representation carries amounts, not multiplicative factors.
def receipts : Trace ι → ι → ℝ
  | [] => 0
  | (j,a)::l => fun i => (if i = j then a else 0) + receipts l i

theorem receipts_snoc (l : Trace ι) (j : ι) (a : ℝ) :
    receipts (l ++ [(j,a)]) = bump (receipts l) j a := by
  funext i
  induction l with
  | nil => simp [bump,receipts]
  | cons e l ih =>
    cases e
    simp only [List.cons_append,receipts,ih,bump,add_assoc]

inductive LogN (c : ι → ℝ) : Trace ι → Prop
  | nil : LogN c []
  | snoc {l} (h : LogN c l) (j : ι) (a : ℝ) (z : 0 < a)
      (legal : (∑ i, receipts l i) + a ≤ c j) : LogN c (l ++ [(j,a)])

inductive LogP : ℝ → (ι → ℝ) → Trace ι → ℝ → (ι → ℝ) → Prop
  | nil (D c) : LogP D c [] D c
  | cons {D c l E p} (j : ι) (q : ℝ) (d : 0 < D) (z : 0 ≤ q) (o : q < 1)
      (legal : D*(1-q) ≤ c j)
      (tail : LogP (D*q) (afterP c j D q) l E p) :
      LogP D c ((j,D*(1-q))::l) E p

theorem logN_iff : HistoryN c x ↔ ∃ l, LogN c l ∧ receipts l = x := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨[],.nil,rfl⟩
    | step h j a z legal ih =>
      obtain ⟨l,w,rfl⟩ := ih
      exact ⟨_,.snoc w j a z legal,receipts_snoc ..⟩
  rintro ⟨l,w,rfl⟩
  induction w with
  | nil => exact .zero
  | snoc h j a z legal ih => rw [receipts_snoc]; exact .step ih j a z legal

theorem logP_iff : HistoryP D c x E p ↔ ∃ l, LogP D c l E p ∧ receipts l = x := by
  constructor
  · intro h
    induction h with
    | stop => exact ⟨[],.nil _ _,rfl⟩
    | step j q d z o legal tail ih =>
      obtain ⟨l,w,rfl⟩ := ih
      exact ⟨_,.cons j q d z o legal w,rfl⟩
  rintro ⟨l,w,rfl⟩
  induction w with
  | nil => exact .stop _ _
  | cons j q d z o legal tail ih => exact .step j q d z o legal ih

theorem logN_positive (h : LogN c l) : ∀ a ∈ l, 0 < a.2 := by
  induction h with
  | nil => simp
  | snoc h j a z _ ih =>
    intro b hb
    rcases List.mem_append.mp hb with t|t
    · exact ih b t
    rw [List.mem_singleton.mp t]; exact z

theorem logP_positive (h : LogP D c l E p) : ∀ a ∈ l, 0 < a.2 := by
  induction h with
  | nil => simp
  | cons j q d z o _ _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with t|t
    · subst b; exact mul_pos d (sub_pos.mpr o)
    exact ih b t

abbrev Events (ι κ : Type) := List (κ × ι × ℝ)

def tally : Events ι κ → Table ι κ
  | [] => 0
  | (k,j,a)::l => put (tally l) k j a

def joinLogs (L : κ → Trace ι) : List κ → Events ι κ
  | [] => []
  | k::ks => (L k).map (fun e => (k,e)) ++ joinLogs L ks

theorem tally_block (k : κ) (l : Trace ι) (m : Events ι κ) (t : κ) (i : ι) :
    tally (l.map (fun e => (k,e)) ++ m) t i =
      (if t = k then receipts l i else 0) + tally m t i := by
  induction l with
  | nil => simp [receipts]
  | cons e l ih =>
    obtain ⟨j,a⟩ := e
    by_cases u : t = k
    · subst t
      simp only [List.map_cons,List.cons_append,tally,put,if_true,bump,receipts] at *
      rw [ih]
      ring
    simpa [tally,put,u] using ih

theorem tally_join (L : κ → Trace ι) (ks : List κ) (nd : ks.Nodup) (k : κ) (i : ι) :
    tally (joinLogs L ks) k i = if k ∈ ks then receipts (L k) i else 0 := by
  induction ks with
  | nil => simp [joinLogs,tally]
  | cons t ts ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    rw [joinLogs,tally_block,ih d]
    by_cases u : k = t <;> simp [u,n]

theorem tally_prefix (m n : Events ι κ) (z : ∀ a ∈ n, 0 < a.2.2) :
    tally m ≤ tally (m ++ n) := by
  induction m with
  | nil =>
    simp only [List.nil_append,tally]
    induction n with
    | nil => exact le_rfl
    | cons a n ih =>
      obtain ⟨k,i,x⟩ := a
      exact (ih fun e he => z e (List.mem_cons_of_mem _ he)).trans
        (put_mono _ k i (z (k,i,x) List.mem_cons_self).le)
  | cons a m ih =>
    obtain ⟨k,i,x⟩ := a
    intro t j
    by_cases e : t = k
    · subst t
      simp only [List.cons_append,tally,put,if_true,bump]
      exact add_le_add (ih k j) le_rfl
    simpa [tally,put,e] using ih t j


def Budgeted (A : Data ι κ) (X : Table ι κ) (L : κ → Trace ι) :=
  ∀ ks : List κ, ks.Nodup → (∀ k, k ∈ ks) →
    tally (joinLogs L ks) = X ∧
    ∀ m n, m ++ n = joinLogs L ks → Box A (tally m)

theorem join_budget (b : Box A X) (L : κ → Trace ι)
    (eq : ∀ k, receipts (L k) = X k) (pos : ∀ k a, a ∈ L k → 0 < a.2) :
    Budgeted A X L := by
  have z (ks : List κ) : ∀ a ∈ joinLogs L ks, 0 < a.2.2 := by
    induction ks with
    | nil => simp [joinLogs]
    | cons k ks ih =>
      intro a ha
      rw [joinLogs] at ha
      rcases List.mem_append.mp ha with h|h
      · obtain ⟨v,t,rfl⟩ := List.mem_map.mp h
        exact pos k v t
      exact ih a h
  intro ks nd all
  have e : tally (joinLogs L ks) = X := by
    funext k i
    rw [tally_join L ks nd,if_pos (all k),eq]
  refine ⟨e,fun m n h => partial_box b ?_ ?_⟩
  · have v : ∀ a ∈ m, 0 < a.2.2 :=
      fun a t => z ks a (by rw [← h]; exact List.mem_append.mpr (.inl t))
    simpa [tally] using tally_prefix [] m v
  have v : ∀ a ∈ n, 0 < a.2.2 :=
    fun a t => z ks a (by rw [← h]; exact List.mem_append.mpr (.inr t))
  rw [← e,← h]
  exact tally_prefix m n v

theorem concatenateN (h : OpenN A X) :
    ∃ L, (∀ k, LogN (A.C k) (L k)) ∧ Budgeted A X L := by
  choose L w f using fun k => logN_iff.mp ((historyN_iff (fun i => (A.cap k i).1)).mpr
    ⟨fun i => (h.1.1 k i).1,h.2 k⟩)
  exact ⟨L,w,join_budget h.1 L f fun k => logN_positive (w k)⟩

theorem concatenateP {R : Table ι κ} (h : OpenP A X R) (s : SatP A X R) :
    ∃ L, (∀ k, ∃ E p, LogP (A.D k) (A.C k) (L k) E p ∧
      ∀ i, row X i = A.W i ∨ E = 0 ∨ p i = 0) ∧ Budgeted A X L := by
  choose E p w t using (endP_iff.mpr ⟨R,h,s⟩).2
  choose L v f using fun k => logP_iff.mp (w k)
  exact ⟨L,fun k => ⟨E k,p k,v k,t k⟩,join_budget h.1 L f fun k => logP_positive (v k)⟩

-- Pool ownership changes rows, never column totals; combine each owner's budget once.
variable {α : Type} [Fintype α] [DecidableEq α]

def byOwner (owner : ι → α) (X : Table ι κ) : Table α κ :=
  fun k a => ∑ i, if owner i = a then X k i else 0

theorem owner_preserves (owner : ι → α) (X : Table ι κ) :
    col (byOwner owner X) = col X ∧
    ∀ a, row (byOwner owner X) a = ∑ i, if owner i = a then row X i else 0 := by
  constructor
  · funext k
    unfold col byOwner
    rw [sum_comm]
    simp
  intro a
  unfold row byOwner
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases e : owner i = a <;> simp [e]

theorem owner_cash (owner : ι → α) (b : Box A X) (a : α) :
    row (byOwner owner X) a ≤ ∑ i, if owner i = a then A.W i else 0 := by
  rw [(owner_preserves owner X).2 a]
  apply sum_le_sum
  intro i _
  by_cases e : owner i = a <;> simp [e,b.2.1 i]

theorem ratio_bounds {D c r : ℝ} (d : 0 < D) :
    (D-c ≤ D*r ↔ 1-c/D ≤ r) ∧ (D-c = D*r ↔ r = 1-c/D) := by
  rw [← div_self d.ne',← sub_div,div_le_iff₀ d,eq_div_iff d.ne',mul_comm r]
  exact ⟨Iff.rfl,eq_comm⟩

theorem residual_factor {D R c p r : ℝ} (d : 0 < D) (e : 0 < R) (a : 0 < r) :
    (1-p/R = (1-c/D)/r ↔ D*r*(R-p) = R*(D-c)) := by
  field_simp
  constructor <;> intro h <;> linarith




def finalCap (R : ℝ) (p : ι → ℝ) : Trace ι → ι → ℝ
  | [] => p
  | (j,q)::l => finalCap (R*q) (afterP p j R q) l

theorem prefix_invariant {R : ℝ} (h : PrefixOK .P D c R x p l)
    (pos : 0 < balance R l) (i : ι) :
    0 < R ∧ 0 < factor i l ∧
      R * factor i l * (balance R l - finalCap R p l i) = balance R l * (R - p i) := by
  induction l generalizing R x p with
  | nil => exact ⟨pos,one_pos,by simp [balance,factor,finalCap]⟩
  | cons a l ih =>
    obtain ⟨j,q⟩ := a
    obtain ⟨d,z,o,_,w⟩ := h
    rw [balance] at pos
    obtain ⟨e,u,v⟩ := ih w pos
    have s := pos_of_mul_pos_right e d.le
    rw [factor,balance,finalCap]
    refine ⟨d,?_,?_⟩
    · split
      · exact mul_pos s u
      exact mul_pos one_pos u
    by_cases ij : i = j
    · simp only [afterP,if_pos ij] at v ⊢
      linarith
    simp only [afterP,if_neg ij,one_mul] at v ⊢
    apply mul_right_cancel₀ s.ne'
    linarith

theorem prefix_ratio (h : PrefixOK .P D c D 0 c l) (pos : 0 < balance D l) (i : ι) :
    1 - finalCap D c l i / balance D l = (1 - c i / D) / factor i l := by
  obtain ⟨d,r,t⟩ := prefix_invariant h pos i
  exact (residual_factor d pos r).mpr t

theorem prefix_realized {R : ℝ} (h : PrefixOK .P D c R x p l) :
    HistoryP R p (fun i => paid i R l) (balance R l) (finalCap R p l) := by
  induction l generalizing R x p with
  | nil => exact .stop _ _
  | cons a l ih =>
    obtain ⟨j,q⟩ := a
    obtain ⟨d,z,o,m,w⟩ := h
    exact .step j q d z o m (ih w)

theorem actual_prefix (h : HistoryP D c x E p) :
    ∃ l, PrefixOK .P D c D 0 c l ∧ E = balance D l ∧ p = finalCap D c l ∧
      ∀ i, x i = paid i D l := by
  suffices ∀ D₀ c₀ y, ∃ l, PrefixOK .P D₀ c₀ D y c l ∧ E = balance D l ∧
    p = finalCap D c l ∧ ∀ i, x i = paid i D l from this D c 0
  induction h with
  | stop D c => exact fun _ _ _ => ⟨[],True.intro,rfl,rfl,fun _ => rfl⟩
  | @step R c x E p j q d z o legal tail ih =>
    intro D₀ c₀ y
    obtain ⟨l,w,a,b,f⟩ := ih D₀ c₀ (bump y j (R*(1-q)))
    exact ⟨(j,q)::l,⟨d,z,o,legal,w⟩,a,b,fun i => by simp only [paid,f]⟩

theorem zero_factor_requires_full {R : ℝ} (h : PrefixOK .P D c D 0 c l)
    (hr : balance D l = R) (e : 0 < R) (i : ι) (a : c i ≤ D)
    (f : R ≤ finalCap D c l i) : c i = D := by
  obtain ⟨d,r,t⟩ := prefix_invariant h (hr.symm ▸ e) i
  rw [hr] at t
  have b : R * (D-c i) ≤ 0 := t ▸ mul_nonpos_of_nonneg_of_nonpos (mul_pos d r).le (sub_nonpos.mpr f)
  exact le_antisymm a (le_of_not_gt fun s => not_lt_of_ge b (mul_pos e (sub_pos.mpr s)))

theorem collapse_iff {β γ : Type} {Q : β → Prop} (f : β → γ) [PartialOrder γ]
    {L H : β} (u : Q L) (v : Q H) (bound : ∀ x, Q x → f L ≤ f x ∧ f x ≤ f H) :
    (∀ x y, Q x → Q y → f x = f y) ↔ f L = f H := by
  refine ⟨fun h => h L H u v,fun e x y a b => ?_⟩
  exact le_antisymm ((bound x a).2.trans (e.ge.trans (bound y b).1))
    ((bound y b).2.trans (e.ge.trans (bound x a).1))

theorem column_extrema (A : Data ι κ) (k : κ) :
    (∃ L H, EndN A L ∧ EndN A H ∧
      ∀ X, OpenN A X ∧ SatN A X → col L k ≤ col X k ∧ col X k ≤ col H k) ∧
    (∃ L H, EndP A L ∧ EndP A H ∧
      ∀ X, (∃ R, OpenP A X R ∧ SatP A X R) → col L k ≤ col X k ∧ col X k ≤ col H k) := by
  have c : Continuous (fun X : Table ι κ => col X k) := by unfold col; fun_prop
  exact ⟨extremaN A _ c,extremaP A _ c⟩




/- A single statement rules out every cycle and every path with two
slack endpoints (even or odd). M need not be a whole component. -/
theorem tight_leaf (best : Best A X) (M : Finset (κ × ι)) (ne : M.Nonempty)
    (mid : ∀ k i, (k,i) ∈ M → 0 < X k i ∧ X k i < A.C k i) :
    (∃ i, rd M i = 1 ∧ row X i = A.W i) ∨
    (∃ k, cd M k = 1 ∧ col X k = A.D k) := by
  obtain ⟨H,hn,hs,hr,hc⟩ := forest_kernel M ne
  by_contra h
  apply hn
  apply rigid best
  apply local_box best.1
  · intro k i he
    apply hs
    intro hm
    exact he.elim (mid k i hm).1.ne' (mid k i hm).2.ne
  · intro i hi
    by_cases hp : 2 ≤ rd M i
    · exact hr i (mem_filter.mpr ⟨mem_univ _,hp⟩)
    have hz : rd M i = 0 := by
      have h1 : rd M i ≠ 1 := fun he => h (.inl ⟨i,he,hi⟩)
      omega
    exact sum_eq_zero fun k hk => hs k i fun hm => by
      have hm' : k ∈ univ.filter (fun j => (j,i) ∈ M) := mem_filter.mpr ⟨hk,hm⟩
      rw [show univ.filter (fun j => (j,i) ∈ M) = ∅ from card_eq_zero.mp hz] at hm'
      exact not_mem_empty _ hm'
  · intro k hk
    by_cases hp : 2 ≤ cd M k
    · exact hc k (mem_filter.mpr ⟨mem_univ _,hp⟩)
    have hz : cd M k = 0 := by
      have h1 : cd M k ≠ 1 := fun he => h (.inr ⟨k,he,hk⟩)
      omega
    exact sum_eq_zero fun i hi => hs k i fun hm => by
      have hm' : i ∈ univ.filter (fun j => (k,j) ∈ M) := mem_filter.mpr ⟨hi,hm⟩
      rw [show univ.filter (fun j => (k,j) ∈ M) = ∅ from card_eq_zero.mp hz] at hm'
      exact not_mem_empty _ hm'

theorem fractional_forest (best : Best A X) (M : Finset (κ × ι))
    (mid : ∀ k i, (k,i) ∈ M → 0 < X k i ∧ X k i < A.C k i)
    (rows : ∀ i, rd M i = 1 → row X i < A.W i)
    (cols : ∀ k, cd M k = 1 → col X k < A.D k) : M = ∅ := by
  by_contra ne
  rcases tight_leaf best M (nonempty_iff_ne_empty.mpr ne) mid with ⟨i,hi,he⟩|⟨k,hk,he⟩
  · exact (rows i hi).ne he
  · exact (cols k hk).ne he

end LedgerAndEnvelopes
