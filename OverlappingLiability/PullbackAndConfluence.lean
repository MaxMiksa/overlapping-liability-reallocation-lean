import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open Finset Set Filter Topology
open scoped Classical
namespace PullbackAndConfluence

/-- Finite exceptional values may include both endpoints and any number of ties. -/
theorem glue (f : ℝ → ℝ) (s : Finset ℝ) {a b : ℝ} (ab : a < b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ s → HasDerivAt f 0 t) : f a = f b := by
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f ab hc
      (fun x hx => (hd x hx (by simp)).differentiableAt.differentiableWithinAt)
    rw [(hd t ht (by simp)).deriv, eq_comm, div_eq_zero_iff] at he
    exact (sub_eq_zero.mp (he.resolve_right (sub_ne_zero.mpr ab.ne'))).symm
  | @insert c s _ ih =>
    by_cases h : c ∈ Ioo a b
    · exact (ih h.1 (hc.mono (Icc_subset_Icc_right h.2.le))
        (fun x hx hn => hd x ⟨hx.1, hx.2.trans h.2⟩ (by simp [hx.2.ne, hn]))).trans
        (ih h.2 (hc.mono (Icc_subset_Icc_left h.1.le))
        (fun x hx hn => hd x ⟨h.1.trans hx.1, hx.2⟩ (by simp [hx.1.ne', hn])))
    · exact ih ab hc (fun x hx hn => hd x hx (by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun e => h (e ▸ hx), hn⟩))

variable {E : Type} [Fintype E]

def ray (x v : E → ℝ) (t : ℝ) := x + t • v

def Chord (D : Set (E → ℝ)) (x v : E → ℝ) (b : ℝ) :=
  0 < b ∧ ∀ t ∈ Icc 0 b, ray x v t ∈ D

def Visible (D : Set (E → ℝ)) (C : Set (E → ℝ)) (Y : (E → ℝ) → ℝ) :=
  ∃ x v b, v ∈ C ∧ Chord D x v b ∧ ∃ t ∈ Ioo 0 b, deriv (Y ∘ ray x v) t ≠ 0

def Regular (D : Set (E → ℝ)) (C : Set (E → ℝ)) (Y : (E → ℝ) → ℝ) :=
  ∀ x v b, v ∈ C → Chord D x v b →
    ContinuousOn (Y ∘ ray x v) (Icc 0 b) ∧
    ∃ s : Finset ℝ, ∀ t ∈ Ioo 0 b, t ∉ s → DifferentiableAt ℝ (Y ∘ ray x v) t

omit [Fintype E] in
theorem noVisible {D C : Set (E → ℝ)} {Y : (E → ℝ) → ℝ}
    (h : ∀ x ∈ D, ∀ y ∈ D, Y x = Y y) : ¬ Visible D C Y := by
  rintro ⟨x,v,b,_,hb,t,ht,hn⟩
  apply hn
  apply HasDerivAt.deriv
  apply (hasDerivAt_const t (Y (ray x v t))).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz
  exact h _ (hb.2 z (Ioo_subset_Icc_self hz)) _ (hb.2 t (Ioo_subset_Icc_self ht))

def supp (v : E → ℝ) := Finset.univ.filter fun e => v e ≠ 0

def Aligned (v d : E → ℝ) := ∀ e, v e ≠ 0 → 0 < d e / v e

theorem push {v d : E → ℝ} (hv : v ≠ 0) (ha : Aligned v d) :
    ∃ b : ℝ, 0 < b ∧ supp (d - b • v) ⊂ supp d ∧
      ∀ t ∈ Icc 0 b, ∀ e, (0 ≤ t * v e ∧ t * v e ≤ d e) ∨
                             (d e ≤ t * v e ∧ t * v e ≤ 0) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  obtain ⟨j,hj,hm⟩ := Finset.exists_min_image (supp v) (fun e => d e / v e)
    ⟨i, by simpa [supp] using hi⟩
  have hj' : v j ≠ 0 := (Finset.mem_filter.mp hj).2
  refine ⟨_, ha j hj', ⟨?_, ?_⟩, ?_⟩
  · intro e he
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at he ⊢
    intro h
    by_cases he' : v e = 0
    · exact he (by simp [h, he'])
    · simpa [h] using ha e he'
  · intro hs
    have hn := hs (show j ∈ supp d from Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun h => by simpa [h] using ha j hj'⟩)
    simp [supp, div_mul_cancel₀ _ hj'] at hn
  · intro t ht e
    rcases lt_trichotomy (v e) 0 with h|h|h
    · exact Or.inr ⟨(le_div_iff_of_neg h).mp
        (ht.2.trans (hm e (by simp [supp, h.ne]))), mul_nonpos_of_nonneg_of_nonpos ht.1 h.le⟩
    · simp only [h, mul_zero, le_refl, true_and, and_true]
      exact le_total _ _
    · exact Or.inl ⟨mul_nonneg ht.1 h.le, (le_div_iff₀ h).mp
        (ht.2.trans (hm e (by simp [supp, h.ne'])))⟩


def Slice (K : Submodule ℝ (E → ℝ)) (o l u : E → ℝ) :=
  {x | x - o ∈ K ∧ l ≤ x ∧ x ≤ u}

def Generates (K : Submodule ℝ (E → ℝ)) (C : Set (E → ℝ)) :=
  ∀ d ∈ K, d ≠ 0 → ∃ v ∈ C, v ∈ K ∧ v ≠ 0 ∧ Aligned v d

/-- One conformal step eliminates at least one discrepancy, including in a frozen face. -/
theorem descend {K : Submodule ℝ (E → ℝ)} {C : Set (E → ℝ)}
    {o l u x y : E → ℝ} (gen : Generates K C)
    (hx : x ∈ Slice K o l u) (hy : y ∈ Slice K o l u) (hne : y ≠ x) :
    ∃ v ∈ C, ∃ b, Chord (Slice K o l u) x v b ∧
      supp (y - ray x v b) ⊂ supp (y - x) := by
  obtain ⟨v,hc,hk,hv,ha⟩ := gen (y-x) (by
    simpa using K.sub_mem hy.1 hx.1) (sub_ne_zero.mpr hne)
  obtain ⟨b,hb,hs,ht⟩ := push hv ha
  refine ⟨v,hc,b,⟨hb,?_⟩,by simpa [ray, ← sub_sub] using hs⟩
  intro t h
  have bound : ∀ e, l e ≤ ray x v t e ∧ ray x v t e ≤ u e := by
    intro e
    change l e ≤ x e + t * v e ∧ x e + t * v e ≤ u e
    have he := ht t h e
    rw [Pi.sub_apply] at he
    rcases he with he|he <;> constructor <;>
      linarith [hx.2.1 e, hx.2.2 e, hy.2.1 e, hy.2.2 e]
  exact ⟨by rw [ray, add_sub_right_comm]; exact K.add_mem hx.1 (K.smul_mem t hk),
    fun e => (bound e).1, fun e => (bound e).2⟩

theorem confluence {K : Submodule ℝ (E → ℝ)} {C : Set (E → ℝ)}
    {o l u : E → ℝ} {Y : (E → ℝ) → ℝ} (gen : Generates K C)
    (reg : Regular (Slice K o l u) C Y) :
    (∀ x ∈ Slice K o l u, ∀ y ∈ Slice K o l u, Y x = Y y) ↔
    ¬ Visible (Slice K o l u) C Y := by
  refine ⟨noVisible, ?_⟩
  intro hn x hx y hy
  generalize he : supp (y-x) = s
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases h : y = x
    · rw [h]
    obtain ⟨v,hc,b,hb,hs⟩ := descend gen hx hy h
    obtain ⟨cont,w,diff⟩ := reg x v b hc hb
    have hh := glue (Y ∘ ray x v) w hb.1 cont (fun t ht hw => by
      have hz : deriv (Y ∘ ray x v) t = 0 := by
        by_contra hne
        exact hn ⟨x,v,b,hc,hb,t,ht,hne⟩
      exact hz ▸ (diff t ht hw).hasDerivAt)
    rw [he] at hs 
    exact (show Y x = Y (ray x v b) by simpa [ray] using hh).trans
      (ih _ hs _ (hb.2 b ⟨hb.1.le,le_rfl⟩) rfl)

def Circuits (K : Submodule ℝ (E → ℝ)) : Set (E → ℝ) :=
  {v | v ∈ K ∧ v ≠ 0 ∧ ∀ w ∈ K, w ≠ 0 → ¬ supp w ⊂ supp v}

theorem circuitUnique {K : Submodule ℝ (E → ℝ)} {v w : E → ℝ}
    (hv : v ∈ Circuits K) (hw : w ∈ K) (hs : supp w ⊆ supp v) :
    ∃ c : ℝ, w = c • v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv.2.1
  change v i ≠ 0 at hi
  refine ⟨w i / v i, sub_eq_zero.mp ?_⟩
  by_contra hn
  apply hv.2.2 _ (K.sub_mem hw (K.smul_mem _ hv.1)) hn
  constructor
  · intro e he
    by_contra h
    have h' : e ∉ supp w := fun hh => h (hs hh)
    simp [supp] at h h'
    simp [supp,h,h'] at he
  · intro h
    have hh := h (show i ∈ supp v by simp [supp,hi])
    simp [supp,div_mul_cancel₀ _ hi] at hh

theorem circuitExtraction (K : Submodule ℝ (E → ℝ)) : Generates K (Circuits K) := by
  intro d hd hn
  let good := fun s : Finset E => ∃ v ∈ K, v ≠ 0 ∧ Aligned v d ∧ supp v = s
  obtain ⟨s,hs,hm⟩ := Finset.exists_min_image (Finset.univ.filter good) Finset.card
    ⟨supp d,Finset.mem_filter.mpr ⟨Finset.mem_univ _, d,hd,hn,
      fun i hi => by simp [div_self hi],rfl⟩⟩
  obtain ⟨v,hv,hvn,ha,rfl⟩ := (Finset.mem_filter.mp hs).2
  refine ⟨v,⟨hv,hvn,?_⟩,hv,hvn,ha⟩
  intro w hw hwn hsub
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hwn
  change w i ≠ 0 at hi
  have vi : v i ≠ 0 := (Finset.mem_filter.mp (hsub.1 (by simp [supp,hi]))).2
  obtain ⟨z,hz,hzs,hp⟩ : ∃ z ∈ K, supp z = supp w ∧ 0 < z i / v i := by
    rcases lt_or_gt_of_ne (div_ne_zero hi vi) with h|h
    · exact ⟨-w,K.neg_mem hw,by simp [supp],by simpa [neg_div] using neg_pos.mpr h⟩
    · exact ⟨w,hw,rfl,h⟩
  rw [← hzs] at hsub
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image Finset.univ (fun e => z e / v e)
    ⟨i,Finset.mem_univ _⟩
  let r := z j / v j
  have hr : 0 < r := hp.trans_le (hmax i (Finset.mem_univ _))
  let a := r • v - z
  have ae (e : E) : a e = r * v e - z e := rfl
  have av (e : E) (h : a e ≠ 0) : v e ≠ 0 := by
    intro he
    have he' : e ∉ supp z := fun hh => (Finset.mem_filter.mp (hsub.1 hh)).2 he
    simp [supp] at he'
    exact h (by simp [ae,he,he'])
  have an : a ≠ 0 := by
    intro h
    apply hsub.2
    intro e he
    have eq := congrFun (sub_eq_zero.mp h : r • v = z) e
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸
      (show (r • v) e ≠ 0 from mul_ne_zero hr.ne' (Finset.mem_filter.mp he).2)⟩
  have aa : Aligned a d := by
    intro e he
    have ve := av e he
    have h : 0 < a e / v e := by
      apply lt_of_le_of_ne _ (div_ne_zero he ve).symm
      rw [ae,sub_div,mul_div_cancel_right₀ _ ve]
      exact sub_nonneg.mpr (hmax e (Finset.mem_univ _))
    simpa [div_div_div_cancel_right₀ ve] using div_pos (ha e ve) h
  apply (not_lt.mpr (hm (supp a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    a,K.sub_mem (K.smul_mem r hv) hz,an,aa,rfl⟩)))
  apply Finset.card_lt_card
  refine ⟨fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,av e
    (Finset.mem_filter.mp he).2⟩, ?_⟩
  intro H
  have vj : v j ≠ 0 := by intro h; simp [r,h] at hr
  have hh := H (show j ∈ supp v by simp [supp,vj])
  simp [supp,ae,r,div_mul_cancel₀ _ vj] at hh


section Transport
variable {I J : Type} [Fintype I] [Fintype J]

def balanced (I J : Type) [Fintype I] [Fintype J] : Submodule ℝ (I × J → ℝ) where
  carrier := {d | (∀ i, ∑ j, d (i,j) = 0) ∧ (∀ j, ∑ i, d (i,j) = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    simp [sum_add_distrib,hx,hx',hy,hy']
  smul_mem' := by
    rintro a x ⟨hx,hx'⟩
    simp [← mul_sum,hx,hx']

/-- A single orbit of distinct rows, with distinct intervening columns.
The positive edge at i goes to p i, the negative one back to f i. -/
def Orbit (s : Finset I) (f : I → I) :=
  s.Nonempty ∧ s.image f = s ∧
  ∀ t : Finset I, t.Nonempty → t ⊆ s → t.image f ⊆ t → t = s

def turn (s : Finset I) (p : I → J) (f : I → I) (e : I × J) : ℝ :=
  ∑ i ∈ s, ((if e = (i,p i) then (1:ℝ) else 0) -
             (if e = (f i,p i) then (1:ℝ) else 0))

def cycles (I J : Type) : Set (I × J → ℝ) :=
  {v | ∃ (s : Finset I) (p : I → J) (f : I → I), Orbit s f ∧
    Set.InjOn p ↑s ∧ (∀ i ∈ s, f i ≠ i) ∧ v = turn s p f}

theorem orbitInside {s : Finset I} (hs : s.Nonempty) {f : I → I}
    (hf : s.image f ⊆ s) : ∃ t ⊆ s, Orbit t f := by
  let good := fun t : Finset I => t.Nonempty ∧ t ⊆ s ∧ t.image f ⊆ t
  obtain ⟨t,ht,hm⟩ := Finset.exists_min_image (Finset.univ.filter good) Finset.card
    ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,Finset.Subset.rfl,hf⟩⟩
  obtain ⟨tn,ts,tf⟩ := (Finset.mem_filter.mp ht).2
  have minimal : ∀ u : Finset I, u.Nonempty → u ⊆ t → u.image f ⊆ u → u = t :=
    fun u un ut uf => Finset.eq_of_subset_of_card_le ut
      (hm u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,un,ut.trans ts,uf⟩))
  exact ⟨t,ts,tn,minimal _ (tn.image f) tf (Finset.image_mono f tf),minimal⟩

theorem turnBalanced {s : Finset I} {f : I → I} (p : I → J) (h : Orbit s f) :
    turn s p f ∈ balanced I J := by
  have inj : Set.InjOn f ↑s := Finset.card_image_iff.mp (by rw [h.2.1])
  constructor
  · intro i
    unfold turn
    rw [sum_comm]
    have he : (∑ k ∈ s, if i = f k then (1:ℝ) else 0) =
        ∑ k ∈ s, if i = k then (1:ℝ) else 0 := by
      exact (Finset.sum_image (f := fun k => if i = k then (1:ℝ) else 0)
        (fun _ a _ b e => inj a b e)).symm.trans (by rw [h.2.1])
    simp [Prod.mk.injEq,ite_and,sum_ite_irrel,sum_sub_distrib,he]
  · intro j
    unfold turn
    rw [sum_comm]
    simp [Prod.mk.injEq,ite_and,sum_sub_distrib]

theorem signs {a : J → ℝ} (h : ∑ j, a j = 0) {i : J} (hn : a i ≠ 0) :
    ∃ j, 0 < a j := by
  by_contra! hh
  have lt := Finset.sum_lt_sum (s := Finset.univ) (f := a) (g := fun _ => (0:ℝ))
    (fun j _ => hh j) ⟨i,Finset.mem_univ _,lt_of_le_of_ne (hh i) hn⟩
  simp [h] at lt

theorem cycleExtraction : Generates (balanced I J) (cycles I J) := by
  intro d hd hn
  obtain ⟨⟨i₀,j₀⟩,h₀⟩ := Function.ne_iff.mp hn
  change d (i₀,j₀) ≠ 0 at h₀
  let s := Finset.univ.filter fun i => ∃ j, d (i,j) ≠ 0
  have hs : s.Nonempty := ⟨i₀, by simp [s]; exact ⟨j₀,h₀⟩⟩
  have pos (i : I) : ∃ j, i ∈ s → 0 < d (i,j) := by
    by_cases hi : i ∈ s
    · obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨k,hk⟩ := signs (a := fun j => d (i,j)) (hd.1 i) hj
      exact ⟨k,fun _ => hk⟩
    · exact ⟨j₀,fun h => (hi h).elim⟩
  have neg (j : J) : ∃ i, (∃ k, 0 < d (k,j)) → d (i,j) < 0 := by
    by_cases h : ∃ k, 0 < d (k,j)
    · obtain ⟨k,hk⟩ := h
      obtain ⟨i,hi⟩ := signs (a := fun i => -d (i,j))
        (by simp [hd.2 j]) (neg_ne_zero.mpr hk.ne')
      exact ⟨i,fun _ => neg_pos.mp hi⟩
    · exact ⟨i₀,fun hh => (h hh).elim⟩
  choose p hp using pos
  choose q hq using neg
  let f := fun i => q (p i)
  have hf (i : I) (hi : i ∈ s) : d (f i,p i) < 0 := hq _ ⟨i,hp i hi⟩
  obtain ⟨t,ht,ho⟩ := orbitInside hs (f := f) (by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,p i,(hf i hi).ne⟩)
  have fi : Set.InjOn f ↑t := Finset.card_image_iff.mp (by rw [ho.2.1])
  have pi : Set.InjOn p ↑t := fun _ a _ b e => fi a b (congrArg q e)
  have ne (i : I) (hi : i ∈ t) : f i ≠ i := by
    intro he
    have h := hf i (ht hi)
    rw [he] at h
    exact not_le.mpr (hp i (ht hi)) h.le
  have eval (i : I) (hi : i ∈ t) (k : I) :
      turn t p f (k,p i) = (if k = i then (1:ℝ) else 0) -
        (if k = f i then (1:ℝ) else 0) := by
    unfold turn
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp
    · intro j hj hji
      have h : p i ≠ p j := fun hh => hji (pi hj hi hh.symm)
      simp [h]
  refine ⟨turn t p f,⟨t,p,f,ho,pi,ne,rfl⟩,turnBalanced p ho,?_,?_⟩
  · obtain ⟨i,hi⟩ := ho.1
    intro he
    have h := congrFun he (i,p i)
    simp [eval i hi,(ne i hi).symm] at h
  · rintro ⟨k,j⟩ h
    by_cases hj : ∃ i ∈ t, j = p i
    · obtain ⟨i,hi,rfl⟩ := hj
      rw [eval i hi] at h ⊢
      by_cases hk : k = i
      · subst k
        simpa [(ne i hi).symm] using hp i (ht hi)
      by_cases hk' : k = f i
      · subst k
        simpa [ne i hi,div_neg] using hf i (ht hi)
      simp [hk,hk'] at h
    · apply False.elim (h _)
      apply Finset.sum_eq_zero
      intro i hi
      have he : j ≠ p i := fun hh => hj ⟨i,hi,hh⟩
      simp [he]

theorem T4 {o l u : I × J → ℝ} {Y : (I × J → ℝ) → ℝ}
    (reg : Regular (Slice (balanced I J) o l u) (cycles I J) Y) :
    (∀ x ∈ Slice (balanced I J) o l u, ∀ y ∈ Slice (balanced I J) o l u, Y x = Y y) ↔
    ¬ Visible (Slice (balanced I J) o l u) (cycles I J) Y :=
  confluence cycleExtraction reg

end Transport

section Lift
variable {I J : Type} [Fintype I] [Fintype J]

def liftTable (W : I → ℝ) (D : J → ℝ) (x : I × J → ℝ) :
    Option I × Option J → ℝ
  | (some i, some j) => x (i,j)
  | (none, some j) => D j - ∑ i, x (i,j)
  | (some i, none) => W i - ∑ j, x (i,j)
  | (none, none) => ∑ j, ∑ i, x (i,j)

def Margins (W : I → ℝ) (D : J → ℝ) (y : Option I × Option J → ℝ) :=
  (∀ i, ∑ j, y (some i,j) = W i) ∧ (∀ j, ∑ i, y (i,some j) = D j) ∧
  (∑ j, y (none,j) = ∑ j, D j) ∧ (∑ i, y (i,none) = ∑ i, W i)

theorem liftMargins (W : I → ℝ) (D : J → ℝ) (x : I × J → ℝ) :
    Margins W D (liftTable W D x) := by
  simp [Margins,Fintype.sum_option,liftTable,sum_sub_distrib]
  rw [sum_comm]
  ring

theorem liftInverse {W : I → ℝ} {D : J → ℝ} {y : Option I × Option J → ℝ}
    (h : Margins W D y) : liftTable W D (fun e => y (some e.1,some e.2)) = y := by
  obtain ⟨hr,hc,h0,_⟩ := h
  simp only [Fintype.sum_option] at hr hc h0
  have c (j : J) : D j - ∑ i, y (some i,some j) = y (none,some j) :=
    sub_eq_of_eq_add (hc j).symm
  funext e
  rcases e with ⟨_|i,_|j⟩
  · simp only [liftTable]
    simp_rw [← c,sum_sub_distrib] at h0
    linarith
  · exact c j
  · exact sub_eq_of_eq_add (hr i).symm
  · rfl

theorem liftBound {W : I → ℝ} {D : J → ℝ} {x : I × J → ℝ}
    (nn : ∀ e, 0 ≤ x e) :
    ((∀ i, ∑ j, x (i,j) ≤ W i) ∧ (∀ j, ∑ i, x (i,j) ≤ D j)) ↔
    ((∀ i, liftTable W D x (some i,none) ∈ Icc 0 (W i)) ∧
     (∀ j, liftTable W D x (none,some j) ∈ Icc 0 (D j)) ∧
     liftTable W D x (none,none) ∈ Icc 0 (min (∑ i, W i) (∑ j, D j))) := by
  simp only [liftTable,Set.mem_Icc,sub_nonneg,sub_le_self_iff,le_min_iff]
  constructor
  · rintro ⟨hr,hc⟩
    exact ⟨fun i => ⟨hr i,sum_nonneg fun _ _ => nn _⟩,
      fun j => ⟨hc j,sum_nonneg fun _ _ => nn _⟩,
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _,
      by rw [sum_comm]; exact sum_le_sum fun i _ => hr i,
      sum_le_sum fun j _ => hc j⟩
  · exact fun h => ⟨fun i => (h.1 i).1,fun j => (h.2.1 j).1⟩

end Lift

/-- Only stable points are tested; the discarded set can be larger than the
actual nondifferentiability set, including isolated differentiable switches. -/
theorem stableConfluence {K : Submodule ℝ (E → ℝ)} {C : Set (E → ℝ)}
    {o l u : E → ℝ} {Y : (E → ℝ) → ℝ} (gen : Generates K C)
    (cuts : (E → ℝ) → (E → ℝ) → ℝ → Finset ℝ)
    (reg : ∀ x v b, v ∈ C → Chord (Slice K o l u) x v b →
      ContinuousOn (Y ∘ ray x v) (Icc 0 b) ∧
      ∀ t ∈ Ioo 0 b, t ∉ cuts x v b → DifferentiableAt ℝ (Y ∘ ray x v) t) :
    (∀ x ∈ Slice K o l u, ∀ y ∈ Slice K o l u, Y x = Y y) ↔
    ¬ ∃ x v b, v ∈ C ∧ Chord (Slice K o l u) x v b ∧
       ∃ t ∈ Ioo 0 b, t ∉ cuts x v b ∧ deriv (Y ∘ ray x v) t ≠ 0 := by
  constructor
  · rintro h ⟨x,v,b,hv,hb,t,ht,_,hn⟩
    exact noVisible (C := C) h ⟨x,v,b,hv,hb,t,ht,hn⟩
  intro hn x hx y hy
  generalize he : supp (y-x) = s
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases h : y = x
    · rw [h]
    obtain ⟨v,hc,b,hb,hs⟩ := descend gen hx hy h
    obtain ⟨cont,diff⟩ := reg x v b hc hb
    have hh := glue (Y ∘ ray x v) (cuts x v b) hb.1 cont (fun t ht hw => by
      have hz : deriv (Y ∘ ray x v) t = 0 := by
        by_contra hne
        exact hn ⟨x,v,b,hc,hb,t,ht,hw,hne⟩
      exact hz ▸ (diff t ht hw).hasDerivAt)
    rw [he] at hs
    exact (show Y x = Y (ray x v b) by simpa [ray] using hh).trans
      (ih _ hs _ (hb.2 b ⟨hb.1.le,le_rfl⟩) rfl)


section Sensitivity
variable {I : Type} [Fintype I]

def rate (L : I → I → ℝ) (u : I → ℝ) (i : I) := u i / ∑ j, L i j

def burden (L : I → I → ℝ) (b u : I → ℝ) (i : I) :=
  b i + (∑ j, L j i / (∑ k, L j k) * u j) - u i

theorem projectBurden (L : I → I → ℝ) (b u H : I → ℝ)
    (zero : ∀ i, (∑ j, L i j) = 0 → u i = 0) :
    ∑ i, H i * burden L b u i =
      (∑ i, H i * b i) + ∑ i, rate L u i * ∑ j, L i j * (H j - H i) := by
  have eq (i : I) : rate L u i * (∑ j, L i j) = u i := by
    by_cases h : (∑ j, L i j) = 0
    · simp [h,zero i h]
    · exact div_mul_cancel₀ _ h
  simp only [burden,mul_sub,mul_add,mul_sum,sum_sub_distrib,sum_add_distrib]
  rw [sum_comm (f := fun i j => H i * (L j i / (∑ k, L j k) * u j)),add_sub_assoc]
  congr 1
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  congr 1
  · apply sum_congr rfl
    intro j _
    unfold rate
    ring
  · rw [← mul_sum,← sum_mul,← mul_assoc,eq,mul_comm]

/-- (13), scalar output k. The harmonic row is evaluated only at t.
On the complement of strict default, zero unpaid amounts persist locally. -/
theorem T3 (L : I → I → ℝ → ℝ) (b u : I → ℝ → ℝ) (H : I → ℝ) (k : I) (t : ℝ)
    (dL : I → I → ℝ) (db : I → ℝ)
    (hL : ∀ i j, HasDerivAt (L i j) (dL i j) t)
    (hb : ∀ i, HasDerivAt (b i) (db i) t)
    (hu : ∀ i, DifferentiableAt ℝ (u i) t)
    (zero : ∀ᶠ s in 𝓝 t, ∀ i, (∑ j, L i j s) = 0 → u i s = 0)
    (hk : u k t = 0)
    (solvent : ∀ i, u i t = 0 → H i = (if k = i then 1 else 0) ∧
      ∀ᶠ s in 𝓝 t, u i s = 0)
    (harmonic : ∀ i, u i t ≠ 0 →
      (∑ j, L i j t / (∑ r, L i r t) * H j) = H i)
    (fixed : ∀ i, u i t ≠ 0 → ∀ᶠ s in 𝓝 t,
      burden (fun a c => L a c s) (fun a => b a s) (fun a => u a s) i =
      burden (fun a c => L a c t) (fun a => b a t) (fun a => u a t) i) :
    HasDerivAt (fun s => burden (fun a c => L a c s) (fun a => b a s) (fun a => u a s) k)
      ((∑ i, H i * db i) + ∑ i, ∑ j, u i t / (∑ r, L i r t) * dL i j * (H j - H i)) t := by
  let B := fun s => burden (fun a c => L a c s) (fun a => b a s) (fun a => u a s)
  let A := fun i s => u i s / ∑ j, L i j s
  let F := fun i s => ∑ j, L i j s * (H j - H i)
  have row (i : I) : HasDerivAt (fun s => A i s * F i s)
      (∑ j, A i t * dL i j * (H j - H i)) t := by
    by_cases h : u i t = 0
    · have hz : A i t = 0 := by simp [A,h]
      simp only [hz,zero_mul,sum_const_zero]
      apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [(solvent i h).2] with s hs
      simp [A,hs]
    have hn : (∑ j, L i j t) ≠ 0 := fun e => h (zero.self_of_nhds i e)
    have hf : F i t = 0 := by
      have hh := harmonic i h
      simp only [div_mul_eq_mul_div] at hh
      simp only [div_eq_mul_inv,← sum_mul] at hh
      rw [← div_eq_mul_inv] at hh
      simp only [F,mul_sub,sum_sub_distrib,← sum_mul]
      rw [(div_eq_iff hn).mp hh,mul_comm (H i),sub_self]
    have da := (hu i).hasDerivAt.div (HasDerivAt.sum (u := Finset.univ)
      (fun j _ => hL i j)) hn
    have df : HasDerivAt (F i) (∑ j, dL i j * (H j - H i)) t :=
      HasDerivAt.sum fun j _ => (hL i j).mul_const _
    simpa only [hf,mul_zero,zero_add,mul_sum,← mul_assoc,A] using da.mul df
  have hp := (HasDerivAt.sum (u := Finset.univ) (fun i _ => (hb i).const_mul (H i))).add
    (HasDerivAt.sum (u := Finset.univ) (fun i _ => row i))
  have proj : HasDerivAt (fun s => ∑ i, H i * B s i)
      ((∑ i, H i * db i) + ∑ i, ∑ j, A i t * dL i j * (H j - H i)) t := by
    apply hp.congr_of_eventuallyEq
    filter_upwards [zero] with s hs
    exact projectBurden _ _ _ _ hs
  have const : ∀ᶠ s in 𝓝 t, ∀ i, u i t ≠ 0 → B s i = B t i := by
    apply eventually_all.mpr
    intro i
    by_cases h : u i t = 0
    · simp [h]
    · exact (fixed i h).mono fun s hs _ => hs
  have der := (proj.sub_const (∑ i, H i * B t i)).add_const (B t k)
  apply der.congr_of_eventuallyEq
  filter_upwards [const] with s hs
  change B s k = (∑ i, H i * B s i) - (∑ i, H i * B t i) + B t k
  rw [← sum_sub_distrib,Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · simp [(solvent k hk).1]
  · intro i _ hi
    by_cases h : u i t = 0
    · simp [(solvent i h).1,hi.symm]
    · simp [hs i h]

end Sensitivity

section Match
variable {I : Type} [Fintype I]

def matched (d a : I → ℝ) (i j : I) := d i * a j / ∑ r, a r

def mean (a H : I → ℝ) := (∑ i, a i * H i) / ∑ i, a i

theorem matchLevel (d a H α : I → ℝ) (ht : (∑ i, a i) ≠ 0) :
    (∑ i, ∑ j, α i * matched d a i j * (H j - H i)) =
      ∑ i, α i * d i * (mean a H - H i) := by
  apply sum_congr rfl
  intro i _
  calc
    _ = ∑ j, (α i * d i / (∑ r, a r)) * (a j * H j - a j * H i) := by
      apply sum_congr rfl
      intro j _
      unfold matched
      ring
    _ = _ := by
      rw [← mul_sum,sum_sub_distrib,← sum_mul]
      unfold mean
      field_simp

theorem matchDerivative (d a : I → ℝ → ℝ) (H α dd da : I → ℝ) (t : ℝ)
    (hd : ∀ i, HasDerivAt (d i) (dd i) t)
    (ha : ∀ i, HasDerivAt (a i) (da i) t)
    (ht : (∑ i, a i t) ≠ 0) :
    HasDerivAt (fun s => ∑ i, ∑ j, α i *
        matched (fun r => d r s) (fun r => a r s) i j * (H j - H i))
      (∑ i, (((∑ r, α r * d r t) / ∑ r, a r t) * da i - α i * dd i) *
        (H i - mean (fun r => a r t) H)) t := by
  let T := fun s => ∑ r, a r s
  let M := fun s => mean (fun r => a r s) H
  let dm := (∑ i, da i * (H i - M t)) / T t
  have dt : HasDerivAt T (∑ r, da r) t := HasDerivAt.sum fun i _ => ha i
  have hm : HasDerivAt M dm t := by
    have h := (HasDerivAt.sum (u := Finset.univ)
      (fun i _ => (ha i).mul_const (H i))).div dt ht
    convert h using 1
    simp only [dm,M,mean,T,mul_sub,sum_sub_distrib,← sum_mul]
    field_simp
    ring
  have der := HasDerivAt.sum (u := Finset.univ) fun i _ =>
    ((hd i).const_mul (α i)).mul (hm.sub_const (H i))
  have eq : (∑ i, (α i * dd i * (M t - H i) + α i * d i t * dm)) =
      ∑ i, (((∑ r, α r * d r t) / ∑ r, a r t) * da i - α i * dd i) * (H i - M t) := by
    simp only [dm,T,sub_mul,sum_sub_distrib,sum_add_distrib,← sum_mul]
    simp only [mul_assoc,← mul_sum]
    have aux : (∑ i, α i * (dd i * (M t - H i))) =
        -∑ i, α i * (dd i * (H i - M t)) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [aux]
    ring
  rw [eq] at der
  apply der.congr_of_eventuallyEq
  filter_upwards [dt.continuousAt.eventually_ne ht] with s hs
  exact matchLevel _ _ _ _ hs

def weight (x β α H : I → ℝ) (i : I) : ℝ :=
  let a := fun r => max 0 (x r - β r)
  let d := fun r => max 0 (β r - x r)
  if (∑ r, a r) = 0 then 0 else
  if x i < β i then α i * (H i - mean a H) else
  if β i < x i then ((∑ r, α r * d r) / ∑ r, a r) * (H i - mean a H) else 0

/-- A stable sign includes a genuine zero interval, not just equality at one point. -/
theorem positivePart (x y : ℝ → ℝ) (dx dy t : ℝ)
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t)
    (tie : x t = y t → x =ᶠ[𝓝 t] y) :
    HasDerivAt (fun s => max 0 (x s - y s)) (if y t < x t then dx - dy else 0) t := by
  split
  next h =>
    apply (hx.sub hy).congr_of_eventuallyEq
    filter_upwards [hy.continuousAt.eventually_lt hx.continuousAt h] with s hs
    exact max_eq_right (sub_nonneg.mpr hs.le)
  next h =>
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    rcases (not_lt.mp h).eq_or_lt with he|hl
    · filter_upwards [tie he] with s hs
      simp [hs]
    · filter_upwards [hx.continuousAt.eventually_lt hy.continuousAt hl] with s hs
      exact max_eq_left (sub_nonpos.mpr hs.le)

def transfer (x β : I → ℝ) :=
  matched (fun i => max 0 (β i - x i)) (fun i => max 0 (x i - β i))

theorem pullbackColumn (x β : I → ℝ → ℝ) (α H dx db : I → ℝ) (t : ℝ)
    (hx : ∀ i, HasDerivAt (x i) (dx i) t)
    (hb : ∀ i, HasDerivAt (β i) (db i) t)
    (tie : ∀ i, x i t = β i t → x i =ᶠ[𝓝 t] β i)
    (flat : (∑ i, max 0 (x i t - β i t)) = 0 →
      ∀ᶠ s in 𝓝 t, (∑ i, max 0 (x i s - β i s)) = 0) :
    HasDerivAt (fun s => ∑ i, ∑ j, α i *
        transfer (fun r => x r s) (fun r => β r s) i j * (H j - H i))
      (∑ i, weight (fun r => x r t) (fun r => β r t) α H i * (dx i - db i)) t := by
  by_cases h : (∑ i, max 0 (x i t - β i t)) = 0
  · simp only [weight,h,if_true,zero_mul,sum_const_zero]
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [flat h] with s hs
    simp [transfer,matched,hs]
  have der := matchDerivative (fun i s => max 0 (β i s - x i s))
    (fun i s => max 0 (x i s - β i s)) H α
    (fun i => if x i t < β i t then db i - dx i else 0)
    (fun i => if β i t < x i t then dx i - db i else 0) t
    (fun i => positivePart _ _ _ _ _ (hb i) (hx i) (fun e => (tie i e.symm).symm))
    (fun i => positivePart _ _ _ _ _ (hx i) (hb i) (tie i)) h
  unfold transfer
  convert der using 1
  apply sum_congr rfl
  intro i _
  rcases lt_trichotomy (x i t) (β i t) with hi|hi|hi
  · simp [weight,h,hi,not_lt.mpr hi.le]
    ring
  · simp [weight,h,hi]
  · simp [weight,h,hi,not_lt.mpr hi.le]
    ring

/-- (15) per item, including the endogenous share term even on zero columns. -/
theorem pullback (x β : I → ℝ → ℝ) (α H dx db : I → ℝ) (t : ℝ)
    (hx : ∀ i, HasDerivAt (x i) (dx i) t)
    (hb : ∀ i, HasDerivAt (β i) (db i) t)
    (tie : ∀ i, x i t = β i t → x i =ᶠ[𝓝 t] β i)
    (flat : (∑ i, max 0 (x i t - β i t)) = 0 →
      ∀ᶠ s in 𝓝 t, (∑ i, max 0 (x i s - β i s)) = 0)
    (g : I → ℝ) (hg : g = weight (fun r => x r t) (fun r => β r t) α H) :
    HasDerivAt (fun s => (∑ i, H i * β i s) + ∑ i, ∑ j, α i *
        transfer (fun r => x r s) (fun r => β r s) i j * (H j - H i))
      ((∑ i, g i * dx i) + ∑ i, (H i - g i) * db i) t := by
  subst g
  have der := (HasDerivAt.sum (u := Finset.univ)
    (fun i _ => (hb i).const_mul (H i))).add (pullbackColumn x β α H dx db t hx hb tie flat)
  convert der using 1
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem rawChain (g H dx db : I → ℝ) (X Q : I → E → ℝ) (dy : E → ℝ)
    (hx : ∀ i, dx i = ∑ e, X i e * dy e)
    (hb : ∀ i, db i = ∑ e, Q i e * dy e) :
    (∑ i, g i * dx i) + (∑ i, (H i - g i) * db i) =
      ∑ e, (∑ i, (g i * X i e + (H i - g i) * Q i e)) * dy e := by
  simp only [hx,hb,mul_sum,sum_mul,add_mul,sum_add_distrib,mul_assoc]
  congr 1 <;> exact sum_comm

theorem fourCells (a b hi hj hk hl : ℝ) :
    a * (hk - hi) + b * (hl - hj) - a * (hl - hi) - b * (hk - hj) =
      (a-b) * (hk-hl) := by ring

end Match


namespace Whole
abbrev Person := Fin 3
abbrev Item := Fin 2
abbrev Table := Item → Person → ℝ

def table (i j a b c d : ℝ) : Table := ![![i,a,c],![j,b,d]]
def cap : Table := table 1 1 1 2 1 1
def share : Table := table 1 1 (1/2) (3/2) (1/2) (1/2)
def wealth : Person → ℝ := ![1,3,2]
def demand : Item → ℝ := ![2,3]
def baseline (i : Person) := ∑ k, share k i
def debt (x : Table) (i j : Person) := ∑ k, transfer (x k) (share k) i j
def due (x : Table) (i : Person) := ∑ j, debt x i j
def cash (x : Table) (i : Person) := ∑ k, x k i
def paid (x : Table) (k : Item) := ∑ i, x k i
def spare (x : Table) (k : Item) (i : Person) :=
  min (cap k i - x k i) (min (wealth i - cash x i) (demand k - paid x k))

def Feasible (x : Table) :=
  (∀ k i, 0 ≤ x k i ∧ x k i ≤ cap k i) ∧ (∀ i, cash x i ≤ wealth i) ∧
  ∀ k, paid x k ≤ demand k

def Terminal (x : Table) := Feasible x ∧ ∀ k i, spare x k i ≤ 0

def unpaid : Person → ℝ := ![1,0,0]

def Root (x : Table) (v : Person → ℝ) :=
  ∀ i, 0 ≤ v i ∧ v i ≤ due x i ∧
    v i = max 0 (baseline i - wealth i + ∑ j, debt x j i / due x j * v j)

def Outcome (x : Table) (y : Person → ℝ) :=
  ∃ u, Root x u ∧ (∀ v, Root x v → u ≤ v) ∧ burden (debt x) baseline u = y

theorem debtNN (x : Table) (i j : Person) : 0 ≤ debt x i j :=
  sum_nonneg fun _ _ => div_nonneg
    (mul_nonneg (le_max_left _ _) (le_max_left _ _))
    (sum_nonneg fun _ _ => le_max_left _ _)

@[simp] theorem valueTwo (a b c : ℝ) : ![a,b,c] (2 : Fin 3) = c := rfl

theorem persons (i : Person) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
theorem items (k : Item) : k = 0 ∨ k = 1 := by fin_cases k <;> decide

theorem certify (x : Table) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 1 ≤ a+b) (hr : debt x 0 0 = 0 ∧ debt x 0 1 = a ∧ debt x 0 2 = b) :
    Outcome x ![1,2+a/(a+b),1+b/(a+b)] := by
  have dn (i : Person) : 0 ≤ due x i := sum_nonneg fun _ _ => debtNN x _ _
  have d0 : due x 0 = a + b := by simp [due,Fin.sum_univ_three,hr.1,hr.2.1,hr.2.2]
  have hp : 0 < a+b := by linarith
  have aa : a / (a+b) ≤ 1 := (div_le_one hp).mpr (by linarith)
  have bb : b / (a+b) ≤ 1 := (div_le_one hp).mpr (by linarith)
  refine ⟨unpaid,?_,?_,?_⟩
  · intro i
    have hi := dn i
    rcases persons i with rfl|rfl|rfl <;>
      norm_num [unpaid,baseline,share,wealth,table,Fin.sum_univ_two,Fin.sum_univ_three,
        hr.1,hr.2.1,hr.2.2,d0,max_def] at hi ⊢ <;>
      (try split_ifs) <;> (try constructor) <;> linarith
  · intro v hv i
    have low : 1 ≤ v 0 := by
      have pos : 0 ≤ ∑ j, debt x j 0 / due x j * v j :=
        sum_nonneg fun j _ => mul_nonneg (div_nonneg (debtNN x _ _) (dn _)) (hv j).1
      have le := (le_max_right _ _).trans (hv 0).2.2.ge
      norm_num [baseline,share,wealth,table,Fin.sum_univ_two] at le
      linarith
    fin_cases i
    · exact low
    · exact (hv 1).1
    · exact (hv 2).1
  · funext i
    rcases persons i with rfl|rfl|rfl <;> norm_num [burden,baseline,unpaid,share,table,Fin.sum_univ_two,
      Fin.sum_univ_three,hr.1,hr.2.1,hr.2.2]

theorem full {x : Table} (ht : Terminal x) : ∀ k, paid x k = demand k := by
  intro k
  have h (i : Person) (hi : i ≠ 0) (hl : paid x k < demand k) : x k i = cap k i := by
    have e := ht.2 k i
    have h0 := (ht.1.1 0 i).2
    have h1 := (ht.1.1 1 i).2
    simp only [spare,min_le_iff] at e
    rcases items k with rfl|rfl <;> rcases persons i with rfl|rfl|rfl <;>
      norm_num [cash,Fin.sum_univ_two,wealth,cap,table] at e hi h0 h1 hl ⊢ <;>
      rcases e with e|e|e <;> linarith
  apply le_antisymm (ht.1.2.2 k)
  apply le_of_not_gt
  intro hl
  have h1 := h 1 (by decide) hl
  have h2 := h 2 (by decide) hl
  have h0 := (ht.1.1 k 0).1
  rcases items k with rfl|rfl <;>
    norm_num [paid,Fin.sum_univ_three,cap,table,demand] at hl h1 h2 h0 <;> linarith

end Whole

namespace Whole

def put (x : Table) (k : Item) (i : Person) (r : ℝ) : Table :=
  fun h j => x h j + if h = k ∧ j = i then r else 0

inductive History (whole : Bool) : Table → Prop
  | start : History whole 0
  | step {x : Table} (k : Item) (i : Person) (r : ℝ) :
      History whole x → 0 < r → r ≤ spare x k i →
      (whole = true → r = spare x k i) → History whole (put x k i r)

def Integral (x : Table) := ∀ k i, ∃ n : ℤ, x k i = n

theorem integral {x : Table} (h : History true x) : Integral x := by
  induction h with
  | start => exact fun _ _ => ⟨0,by simp⟩
  | @step x k i r _ _ _ he ih =>
    have c : ∃ z : ℤ, cap k i = z := by
      rcases items k with rfl|rfl <;> rcases persons i with rfl|rfl|rfl <;>
        first | (refine ⟨1,?_⟩; norm_num [cap,table]; done) | exact ⟨2,by norm_num [cap,table]⟩
    have w : ∃ z : ℤ, wealth i = z := by
      rcases persons i with rfl|rfl|rfl
      · exact ⟨1,by norm_num [wealth]⟩
      · exact ⟨3,by norm_num [wealth]⟩
      · exact ⟨2,by norm_num [wealth]⟩
    have d : ∃ z : ℤ, demand k = z := by
      rcases items k with rfl|rfl
      · exact ⟨2,by norm_num [demand]⟩
      · exact ⟨3,by norm_num [demand]⟩
    obtain ⟨C,hc⟩ := c
    obtain ⟨W,hw⟩ := w
    obtain ⟨D,hd⟩ := d
    choose z hz using ih
    have hr : ∃ n : ℤ, r = n := by
      rw [he rfl,spare,hc,hw,hd,cash,paid]
      simp_rw [hz]
      rw [min_def]
      split
      · exact ⟨C-z k i,by simp⟩
      · rw [min_def]
        split
        · exact ⟨W-∑ j, z j i,by simp⟩
        · exact ⟨D-∑ j, z k j,by simp⟩
    obtain ⟨n,hn⟩ := hr
    intro a b
    exact ⟨z a b + if a = k ∧ b = i then n else 0,by simp [put,hz,hn]⟩

theorem casesG {x : Table} (ht : Terminal x) (hi : Integral x) :
    x = table 0 0 1 2 1 1 ∨ x = table 1 0 0 2 1 1 ∨
    x = table 1 0 1 2 0 1 ∨ x = table 0 1 1 1 1 1 ∨ x = table 0 1 1 2 1 0 := by
  choose z hz using hi
  have h0 := full ht 0
  have h1 := full ht 1
  have hw := ht.1.2.1 0
  have ha := ht.1.1 0 1
  have hb := ht.1.1 1 1
  have hc := ht.1.1 0 2
  have hd := ht.1.1 1 2
  have hi₀ := (ht.1.1 0 0).1
  have hi₁ := (ht.1.1 1 0).1
  norm_num [paid,cash,Fin.sum_univ_three,Fin.sum_univ_two,cap,demand,wealth,table,hz]
    at h0 h1 hw ha hb hc hd hi₀ hi₁
  norm_cast at h0 h1 hw ha hb hc hd hi₀ hi₁
  have e : (z 0 0 = 0 ∧ z 1 0 = 0 ∧ z 0 1 = 1 ∧ z 1 1 = 2 ∧ z 0 2 = 1 ∧ z 1 2 = 1) ∨
      (z 0 0 = 1 ∧ z 1 0 = 0 ∧ z 0 1 = 0 ∧ z 1 1 = 2 ∧ z 0 2 = 1 ∧ z 1 2 = 1) ∨
      (z 0 0 = 1 ∧ z 1 0 = 0 ∧ z 0 1 = 1 ∧ z 1 1 = 2 ∧ z 0 2 = 0 ∧ z 1 2 = 1) ∨
      (z 0 0 = 0 ∧ z 1 0 = 1 ∧ z 0 1 = 1 ∧ z 1 1 = 1 ∧ z 0 2 = 1 ∧ z 1 2 = 1) ∨
      (z 0 0 = 0 ∧ z 1 0 = 1 ∧ z 0 1 = 1 ∧ z 1 1 = 2 ∧ z 0 2 = 1 ∧ z 1 2 = 0) := by omega
  rcases e with e|e|e|e|e
  · left
    funext k i
    rcases items k with rfl|rfl <;> rcases persons i with rfl|rfl|rfl <;> simp [hz,table,e]
  · right; left
    funext k i
    rcases items k with rfl|rfl <;> rcases persons i with rfl|rfl|rfl <;> simp [hz,table,e]
  · right; right; left
    funext k i
    rcases items k with rfl|rfl <;> rcases persons i with rfl|rfl|rfl <;> simp [hz,table,e]
  · right; right; right; left
    funext k i
    rcases items k with rfl|rfl <;> rcases persons i with rfl|rfl|rfl <;> simp [hz,table,e]
  · right; right; right; right
    funext k i
    rcases items k with rfl|rfl <;> rcases persons i with rfl|rfl|rfl <;> simp [hz,table,e]

set_option maxHeartbeats 1000000 in
theorem Gconstant {x : Table} (ht : Terminal x) (hg : History true x) :
    Outcome x ![1,5/2,3/2] := by
  have h := casesG ht (integral hg)
  rcases h with h|h
  · subst x
    convert certify (table 0 0 1 2 1 1) 1 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [debt,transfer,matched,table,share,Fin.sum_univ_two,
        Fin.sum_univ_three,max_def]) using 1
    norm_num
  · have hr : debt x 0 0 = 0 ∧ debt x 0 1 = 1/2 ∧ debt x 0 2 = 1/2 := by
      rcases h with rfl|rfl|rfl|rfl <;>
        norm_num [debt,transfer,matched,table,share,Fin.sum_univ_two,Fin.sum_univ_three,max_def]
    convert certify x (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) hr using 1
    norm_num

def splitTable := table (1/2) (1/2) 1 2 (1/2) (1/2)

theorem Fdifferent : Terminal splitTable ∧ Outcome splitTable ![1,3,1] := by
  constructor
  · norm_num [Terminal,Feasible,spare,cash,paid,Fin.sum_univ_two,Fin.sum_univ_three,
      Fin.forall_fin_succ,cap,wealth,demand,splitTable,table,min_def]
  · convert certify splitTable 1 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [debt,transfer,matched,table,share,splitTable,Fin.sum_univ_two,
        Fin.sum_univ_three,max_def]) using 1
    norm_num

end Whole


namespace Whole

theorem reachF {x : Table} (h : Feasible x) : History false x := by
  let part := fun (s : Finset (Item × Person)) (k : Item) (i : Person) =>
    if (k,i) ∈ s then x k i else 0
  have bound (s : Finset (Item × Person)) (k : Item) (i : Person) : part s k i ≤ x k i := by
    unfold part
    split
    · exact le_rfl
    · exact (h.1 k i).1
  have reach (s : Finset (Item × Person)) : History false (part s) := by
    induction s using Finset.induction_on with
    | empty =>
      have eq : part ∅ = 0 := by funext k i; simp [part]
      rw [eq]
      exact History.start
    | @insert e s hn ih =>
      obtain ⟨k,i⟩ := e
      have eq : part (insert (k,i) s) = put (part s) k i (x k i) := by
        funext a b
        by_cases he : (a,b) = (k,i)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          simp [part,put,hn]
        · simp [part,put,show ¬ (a = k ∧ b = i) from fun hh => he (Prod.ext hh.1 hh.2),he]
      rw [eq]
      rcases (h.1 k i).1.eq_or_lt with hz|hp
      · rw [← hz]
        simpa [show put (part s) k i 0 = part s by funext a b; simp [put]] using ih
      apply History.step k i _ ih hp _ (by simp)
      have row : cash (put (part s) k i (x k i)) i ≤ wealth i := by
        rw [← eq]
        exact le_trans (sum_le_sum fun j _ => bound _ j i) (h.2.1 i)
      have col : paid (put (part s) k i (x k i)) k ≤ demand k := by
        rw [← eq]
        exact le_trans (sum_le_sum fun j _ => bound _ k j) (h.2.2 k)
      simp [cash,paid,put,sum_add_distrib] at row col
      simp only [spare,le_min_iff,cash,paid]
      have z : part s k i = 0 := if_neg hn
      exact ⟨by rw [z,sub_zero]; exact (h.1 k i).2,
        by rw [Fin.sum_univ_two]; linarith only [row],by linarith only [col]⟩
  simpa [part] using reach Finset.univ

def solid := table 0 0 1 2 1 1

theorem solidTerminal : Terminal solid := by
  norm_num [Terminal,Feasible,spare,cash,paid,Fin.sum_univ_two,Fin.sum_univ_three,
    Fin.forall_fin_succ,cap,wealth,demand,solid,table,min_def]

theorem solidG : History true solid := by
  have twoOne : (2 : Person) ≠ 1 := by decide
  have zeroTwo : (0 : Person) ≠ 2 := by decide
  have h₀ : History true 0 := History.start
  have h₁ := History.step 0 1 1 h₀ (by norm_num)
    (by norm_num [spare,cap,table,wealth,demand,cash,paid,min_def])
    (by norm_num [spare,cap,table,wealth,demand,cash,paid,min_def])
  have h₂ := History.step 1 1 2 h₁ (by norm_num)
    (by norm_num [spare,cap,table,wealth,demand,cash,paid,put,twoOne,min_def,
      Fin.sum_univ_two,Fin.sum_univ_three])
    (by norm_num [spare,cap,table,wealth,demand,cash,paid,put,twoOne,min_def,
      Fin.sum_univ_two,Fin.sum_univ_three])
  have h₃ := History.step 0 2 1 h₂ (by norm_num)
    (by norm_num [spare,cap,table,wealth,demand,cash,paid,put,twoOne,min_def,
      Fin.sum_univ_two,Fin.sum_univ_three])
    (by norm_num [spare,cap,table,wealth,demand,cash,paid,put,twoOne,min_def,
      Fin.sum_univ_two,Fin.sum_univ_three])
  have h₄ := History.step 1 2 1 h₃ (by norm_num)
    (by norm_num [spare,cap,table,wealth,demand,cash,paid,put,twoOne,min_def,
      Fin.sum_univ_two,Fin.sum_univ_three])
    (by norm_num [spare,cap,table,wealth,demand,cash,paid,put,twoOne,min_def,
      Fin.sum_univ_two,Fin.sum_univ_three])
  convert h₄ using 1
  funext k i
  rcases items k with rfl|rfl <;> rcases persons i with rfl|rfl|rfl <;>
    norm_num [solid,table,put,twoOne,twoOne.symm,zeroTwo]

theorem separation :
    (∃ x, History true x ∧ Terminal x) ∧
    (∀ x, History true x → Terminal x → Outcome x ![1,5/2,3/2]) ∧
    ∃ x y, History false x ∧ Terminal x ∧ History false y ∧ Terminal y ∧
      (∀ k, paid x k = paid y k) ∧ Outcome x ![1,5/2,3/2] ∧ Outcome y ![1,3,1] ∧
      (![1,5/2,3/2] : Person → ℝ) ≠ ![1,3,1] := by
  exact ⟨⟨solid,solidG,solidTerminal⟩,fun _ hg ht => Gconstant ht hg,
    solid,splitTable,reachF solidTerminal.1,solidTerminal,reachF Fdifferent.1.1,Fdifferent.1,
    fun k => (full solidTerminal k).trans (full Fdifferent.1 k).symm,
    Gconstant solidTerminal solidG,Fdifferent.2,fun e => by
      have h := congrFun e 1
      norm_num at h⟩

end Whole


section FullPullback
variable {I K : Type} [Fintype I] [Fintype K]

def combine (x β : K → I → ℝ → ℝ) (i j : I) (s : ℝ) :=
  ∑ k, transfer (fun r => x k r s) (fun r => β k r s) i j

def totalShare (β : K → I → ℝ → ℝ) (i : I) (s : ℝ) := ∑ k, β k i s

def totalBurden (x β : K → I → ℝ → ℝ) (u : I → ℝ → ℝ) (i : I) (s : ℝ) :=
  burden (fun a c => combine x β a c s) (fun a => totalShare β a s) (fun a => u a s) i

structure Branch (x β : K → I → ℝ → ℝ) (dx db : K → I → ℝ) (t : ℝ) : Prop where
  hx : ∀ k i, HasDerivAt (x k i) (dx k i) t
  hb : ∀ k i, HasDerivAt (β k i) (db k i) t
  tie : ∀ k i, x k i t = β k i t → x k i =ᶠ[𝓝 t] β k i
  flat : ∀ k, (∑ i, max 0 (x k i t - β k i t)) = 0 →
      ∀ᶠ s in 𝓝 t, (∑ i, max 0 (x k i s - β k i s)) = 0

variable {x β : K → I → ℝ → ℝ} {dx db : K → I → ℝ} {t : ℝ}

theorem combineDiff (h : Branch x β dx db t) (i j : I) :
    DifferentiableAt ℝ (combine x β i j) t := by
  unfold combine
  apply DifferentiableAt.sum
  intro k _
  by_cases ht : (∑ i, max 0 (x k i t - β k i t)) = 0
  · apply (differentiableAt_const (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [h.flat k ht] with s hs
    simp [transfer,matched,hs]
  have da (r : I) := (positivePart _ _ _ _ _ (h.hx k r) (h.hb k r)
    (h.tie k r)).differentiableAt
  have dd := (positivePart _ _ _ _ _ (h.hb k i) (h.hx k i)
    (fun e => (h.tie k i e.symm).symm)).differentiableAt
  exact (dd.mul (da j)).div (DifferentiableAt.sum (fun r _ => da r)) ht

def gradient (x β : K → I → ℝ → ℝ) (α H : I → ℝ) (t : ℝ) (k : K) :=
  weight (fun i => x k i t) (fun i => β k i t) α H

theorem assemble (h : Branch x β dx db t) (α H : I → ℝ) :
    ((∑ i, H i * ∑ k, db k i) + ∑ i, ∑ j, α i * deriv (combine x β i j) t * (H j - H i)) =
    (∑ k, ∑ i, gradient x β α H t k i * dx k i) +
      ∑ k, ∑ i, (H i - gradient x β α H t k i) * db k i := by
  have hd := (HasDerivAt.sum (u := Finset.univ) fun i _ =>
    (HasDerivAt.sum (u := Finset.univ) fun k _ => h.hb k i).const_mul (H i)).add
    (HasDerivAt.sum (u := Finset.univ) fun i _ =>
      HasDerivAt.sum (u := Finset.univ) fun j _ =>
        ((combineDiff h i j).hasDerivAt.const_mul (α i)).mul_const (H j - H i))
  have hc := HasDerivAt.sum (u := Finset.univ) fun k _ =>
    pullback (x k) (β k) α H (dx k) (db k) t (h.hx k) (h.hb k) (h.tie k) (h.flat k)
      (gradient x β α H t k) rfl
  rw [sum_add_distrib] at hc
  apply hd.unique
  apply hc.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro s
  simp only [combine,mul_sum,sum_mul,sum_add_distrib]
  congr 1
  · exact sum_comm
  · rw [sum_comm (s := (Finset.univ : Finset K))]
    apply sum_congr rfl
    intro i _
    exact sum_comm

def channel (x β : K → I → ℝ → ℝ) (s : ℝ) (i j : I) :=
  combine x β i j s / ∑ r, combine x β i r s

def fraction (x β : K → I → ℝ → ℝ) (u : I → ℝ → ℝ) (t : ℝ) (i : I) :=
  u i t / ∑ r, combine x β i r t

/-- Stable segment input: the box root, not the differentiated fixed point.
H is one column of the harmonic matrix (zero column for a defaulted output). -/
theorem fullT3 (h : Branch x β dx db t) (W H : I → ℝ) (u : I → ℝ → ℝ) (k : I)
    (hu : ∀ i, DifferentiableAt ℝ (u i) t)
    (root : ∀ᶠ s in 𝓝 t, ∀ i, u i s ≤ (∑ j, combine x β i j s) ∧
      u i s = max 0 (totalShare β i s - W i + ∑ j, channel x β s j i * u j s))
    (stable : ∀ i, u i t = 0 → ∀ᶠ s in 𝓝 t, u i s = 0)
    (solvent : ∀ i, u i t = 0 → H i = if k = i then 1 else 0)
    (harmonic : ∀ i, u i t ≠ 0 → (∑ j, channel x β t i j * H j) = H i)
    (nullCol : u k t ≠ 0 → ∀ i, H i = 0) :
    HasDerivAt (totalBurden x β u k)
      ((∑ k', ∑ i, gradient x β (fraction x β u t) H t k' i * dx k' i) +
      ∑ k', ∑ i, (H i - gradient x β (fraction x β u t) H t k' i) * db k' i) t := by
  have fixed (i : I) (hi : u i t ≠ 0) :
      ∀ᶠ s in 𝓝 t, totalBurden x β u i s = W i := by
    filter_upwards [root,(hu i).continuousAt.eventually_ne hi] with s hs hn
    have e := (hs i).2
    rw [max_eq_right (show 0 ≤ totalShare β i s - W i +
        ∑ j, channel x β s j i * u j s by
      by_contra! hh
      exact hn (e.trans (max_eq_left hh.le)))] at e
    change totalShare β i s + (∑ j, channel x β s j i * u j s) - u i s = W i
    linarith only [e]
  rw [← assemble h]
  by_cases hk : u k t = 0
  · apply T3 (combine x β) (totalShare β) u H k t
      (fun i j => deriv (combine x β i j) t) (fun i => ∑ k', db k' i)
      (fun i j => (combineDiff h i j).hasDerivAt)
      (fun i => HasDerivAt.sum fun k' _ => h.hb k' i) hu _ hk
      (fun i hi => ⟨solvent i hi,stable i hi⟩) harmonic
    · intro i hi
      exact (fixed i hi).mono fun s hs => hs.trans (fixed i hi).self_of_nhds.symm
    · filter_upwards [root] with s hs
      intro i he
      exact le_antisymm ((hs i).1.trans_eq he)
        ((le_max_left _ _).trans_eq (hs i).2.symm)
  · simp only [nullCol hk,sub_self,mul_zero,zero_mul,sum_const_zero,add_zero]
    exact (hasDerivAt_const t (W k)).congr_of_eventuallyEq (fixed k hk)

end FullPullback


section Extra
variable {I : Type} [Fintype I]

theorem coordinateChain (g H : I → ℝ) (x β : I → (E → ℝ) → ℝ) (y : ℝ → E → ℝ)
    (t : ℝ) (dy : E → ℝ) (X Q : I → (E → ℝ) →L[ℝ] ℝ)
    (hy : HasDerivAt y dy t)
    (hx : ∀ i, HasFDerivAt (x i) (X i) (y t)) (hb : ∀ i, HasFDerivAt (β i) (Q i) (y t)) :
    (∑ i, g i * deriv (x i ∘ y) t) + (∑ i, (H i - g i) * deriv (β i ∘ y) t) =
      ∑ e, (∑ i, (g i * X i (Pi.single e 1) + (H i - g i) * Q i (Pi.single e 1))) * dy e := by
  have expand (L : (E → ℝ) →L[ℝ] ℝ) : L dy = ∑ e, L (Pi.single e 1) * dy e := by
    have he : dy = ∑ e, dy e • (Pi.single e 1 : E → ℝ) := by
      funext i
      simp [sum_apply,Pi.single_apply]
    conv => lhs; rw [he]
    rw [map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  apply rawChain
  · intro i
    rw [((hx i).comp_hasDerivAt t hy).deriv,expand]
  · intro i
    rw [((hb i).comp_hasDerivAt t hy).deriv,expand]

omit [Fintype I] in
theorem waterDerivative (M R : Finset I) (ρ : I → ℝ) (h : I → ℝ → ℝ)
    (U θ : ℝ → ℝ) (t du : ℝ) (dh : I → ℝ)
    (hu : HasDerivAt U du t) (hh : ∀ i ∈ M, HasDerivAt (h i) (dh i) t)
    (nr : (∑ i ∈ R, ρ i) ≠ 0)
    (eq : ∀ᶠ s in 𝓝 t, (∑ i ∈ M, h i s) + (∑ i ∈ R, ρ i * θ s) = U s) :
    HasDerivAt θ ((du - ∑ i ∈ M, dh i) / ∑ i ∈ R, ρ i) t := by
  apply ((hu.sub (HasDerivAt.sum hh)).div_const _).congr_of_eventuallyEq
  filter_upwards [eq] with s hs
  rw [← sum_mul] at hs
  rw [eq_div_iff nr,mul_comm]
  linarith only [hs]

theorem finiteRays (K : Submodule ℝ (E → ℝ)) :
    ∃ reps : Finset (E → ℝ), (∀ v ∈ reps, v ∈ Circuits K) ∧
    ∀ w ∈ Circuits K, ∃ v ∈ reps, ∃ c : ℝ, w = c • v := by
  let S := Finset.univ.filter fun s : Finset E => ∃ v ∈ Circuits K, supp v = s
  have ex (s : S) : ∃ v ∈ Circuits K, supp v = s.val := (Finset.mem_filter.mp s.property).2
  choose v hv hs using ex
  refine ⟨Finset.univ.image v,?_,?_⟩
  · intro w hw
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hw
    exact hv s
  · intro w hw
    let s : S := ⟨supp w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,rfl⟩⟩
    exact ⟨v s,Finset.mem_image_of_mem _ (Finset.mem_univ _),
      circuitUnique (hv s) hw.1 (by rw [hs])⟩
end Extra


/-- An explicit finite decomposition with no overshoot at any intermediate point. -/
inductive Walk (D C : Set (E → ℝ)) (y : E → ℝ) : (E → ℝ) → ℕ → Prop
  | done (hy : y ∈ D) : Walk D C y y 0
  | step {x v : E → ℝ} {b : ℝ} {n : ℕ} (hv : v ∈ C) (hc : Chord D x v b)
      (box : ∀ t ∈ Icc 0 b, ∀ e, ray x v t e ∈ Set.uIcc (x e) (y e))
      (drop : supp (y - ray x v b) ⊂ supp (y - x))
      (tail : Walk D C y (ray x v b) n) : Walk D C y x (n+1)

theorem decompose {K : Submodule ℝ (E → ℝ)} {C : Set (E → ℝ)}
    {o l u x y : E → ℝ} (gen : Generates K C)
    (hx : x ∈ Slice K o l u) (hy : y ∈ Slice K o l u) :
    ∃ n ≤ (supp (y - x)).card, Walk (Slice K o l u) C y x n := by
  generalize he : supp (y-x) = s
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases h : y = x
    · subst x
      exact ⟨0,Nat.zero_le _,Walk.done hy⟩
    let lo := fun e => min (x e) (y e)
    let hi := fun e => max (x e) (y e)
    have hx' : x ∈ Slice K o lo hi := ⟨hx.1,fun _ => min_le_left _ _,fun _ => le_max_left _ _⟩
    have hy' : y ∈ Slice K o lo hi := ⟨hy.1,fun _ => min_le_right _ _,fun _ => le_max_right _ _⟩
    obtain ⟨v,hc,b,small,hs⟩ := descend gen hx' hy' h
    have hb : Chord (Slice K o l u) x v b := by
      refine ⟨small.1,?_⟩
      intro t ht
      have a := small.2 t ht
      exact ⟨a.1,fun e => (le_min (hx.2.1 e) (hy.2.1 e)).trans (a.2.1 e),
        fun e => (a.2.2 e).trans (max_le (hx.2.2 e) (hy.2.2 e))⟩
    obtain ⟨n,hn,hw⟩ := ih _ (show supp (y-ray x v b) ⊂ s by rw [← he]; exact hs)
      (hb.2 b ⟨hb.1.le,le_rfl⟩) rfl
    refine ⟨n+1,by rw [← he]; exact Nat.succ_le_of_lt (lt_of_le_of_lt hn
      (Finset.card_lt_card hs)),Walk.step hc hb ?_ hs hw⟩
    intro t ht e
    exact ⟨(small.2 t ht).2.1 e,(small.2 t ht).2.2 e⟩

section FixedLift
variable {I J : Type} [Fintype I] [Fintype J]

def addUnused (W : I → ℝ) (x : I × J → ℝ) : I × Option J → ℝ
  | (i,none) => W i - ∑ j, x (i,j)
  | (i,some j) => x (i,j)

theorem unusedMargins (W : I → ℝ) (x : I × J → ℝ) :
    (∀ i, ∑ j, addUnused W x (i,j) = W i) ∧
    (∑ i, addUnused W x (i,none)) = (∑ i, W i) - ∑ j, ∑ i, x (i,j) := by
  simp [Fintype.sum_option,addUnused,sum_sub_distrib,sum_comm (f := fun i j => x (i,j))]

omit [Fintype I] in
theorem unusedInverse (W : I → ℝ) (y : I × Option J → ℝ)
    (h : ∀ i, ∑ j, y (i,j) = W i) :
    addUnused W (fun e => y (e.1,some e.2)) = y := by
  funext e
  rcases e with ⟨i,_|j⟩
  · simp only [Fintype.sum_option] at h
    exact sub_eq_of_eq_add (h i).symm
  · rfl

theorem marginEquiv (x y : I × J → ℝ) :
    y - x ∈ balanced I J ↔
    (∀ i, ∑ j, y (i,j) = ∑ j, x (i,j)) ∧ (∀ j, ∑ i, y (i,j) = ∑ i, x (i,j)) := by
  change ((∀ i, ∑ j, (y - x) (i,j) = 0) ∧ (∀ j, ∑ i, (y - x) (i,j) = 0)) ↔ _
  simp only [Pi.sub_apply,sum_sub_distrib,sub_eq_zero]

end FixedLift


section VectorOutput
variable {I J O : Type} [Fintype I] [Fintype J]

theorem vectorT4 {o l u : I × J → ℝ} {Y : (I × J → ℝ) → O → ℝ}
    (reg : ∀ i, Regular (Slice (balanced I J) o l u) (cycles I J) (fun x => Y x i)) :
    (∀ x ∈ Slice (balanced I J) o l u, ∀ y ∈ Slice (balanced I J) o l u, Y x = Y y) ↔
    ¬ ∃ i, Visible (Slice (balanced I J) o l u) (cycles I J) (fun x => Y x i) := by
  constructor
  · rintro h ⟨i,hi⟩
    exact (T4 (reg i)).mp (fun x hx y hy => congrFun (h x hx y hy) i) hi
  · exact fun h x hx y hy => funext fun i =>
      (T4 (reg i)).mpr (fun hh => h ⟨i,hh⟩) x hx y hy

/-- The two interfaces from the exterior ledger are attained extrema and
full realization of the unique-margin fibre. No assumption on Y is used
other than continuity and finite exceptional differentiability along cycles. -/
theorem terminalT4 {Z : Type} {A : Set Z} {z : Z → J → ℝ} {a b : J → ℝ}
    {o l u : I × Option J → ℝ} {lift : Z → I × Option J → ℝ}
    {Y : (I × Option J → ℝ) → O → ℝ}
    (bounds : ∀ x ∈ A, ∀ j, z x j ∈ Icc (a j) (b j))
    (attain : ∀ j, (∃ x ∈ A, z x j = a j) ∧ (∃ x ∈ A, z x j = b j))
    (fibre : a = b → lift '' A = Slice (balanced I (Option J)) o l u)
    (reg : a = b → ∀ i, Regular (Slice (balanced I (Option J)) o l u)
      (cycles I (Option J)) (fun x => Y x i)) :
    (∀ x ∈ A, ∀ y ∈ A, (z x,Y (lift x)) = (z y,Y (lift y))) ↔
    a = b ∧ ¬ ∃ i, Visible (Slice (balanced I (Option J)) o l u)
      (cycles I (Option J)) (fun x => Y x i) := by
  constructor
  · intro h
    have he : a = b := by
      funext j
      obtain ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩ := attain j
      exact ex.symm.trans ((congrFun (Prod.mk.inj (h x hx y hy)).1 j).trans ey)
    refine ⟨he,(vectorT4 (reg he)).mp ?_⟩
    rw [← fibre he]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (Prod.mk.inj (h x hx y hy)).2
  · rintro ⟨he,hn⟩ x hx y hy
    have c := (vectorT4 (reg he)).mpr hn
    rw [← fibre he] at c
    refine Prod.ext ?_ (c _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩)
    funext j
    have h₁ := bounds x hx j
    have h₂ := bounds y hy j
    rw [he,Set.mem_Icc] at h₁ h₂
    exact (le_antisymm h₁.2 h₁.1).trans (le_antisymm h₂.2 h₂.1).symm

end VectorOutput

/-- K-C: the same two directional effects from a moving debt row
and from a moving final allocation. -/
theorem KCderivative (t hB hC : ℝ) :
    let hA := (3-t) * hB + (t-2) * hC
    HasDerivAt (fun s => 3-s) (-1) t ∧ HasDerivAt (fun s => s-2) 1 t ∧
    (-1) * (hB-hA) + 1 * (hC-hA) = -hB+hC ∧
    HasDerivAt (fun s => (6-s)*hB + (1+s)*hC) (-hB+hC) t ∧
    HasDerivAt (fun s => s + (5-s)) 0 t := by
  dsimp only
  refine ⟨(hasDerivAt_id' t).const_sub _,(hasDerivAt_id' t).sub_const _,by ring,?_,?_⟩
  · simpa using (((hasDerivAt_id' t).const_sub 6).mul_const hB).add
      (((hasDerivAt_id' t).const_add 1).mul_const hC)
  · simpa using (hasDerivAt_id' t).add ((hasDerivAt_id' t).const_sub 5)

end PullbackAndConfluence


namespace PullbackAndConfluence
section FixedFibre
variable {I J : Type} [Fintype I] [Fintype J]

def extCap (W : I → ℝ) (C : I × J → ℝ) : I × Option J → ℝ
  | (i,none) => W i
  | (i,some j) => C (i,j)

/-- Exact image in fixed-margin coordinates; no extra constraint on the
unused column is lost when a row budget is binding or zero. -/
theorem fixedFibre (W : I → ℝ) (C x : I × J → ℝ) :
    addUnused W '' {y | (∀ e, y e ∈ Icc 0 (C e)) ∧
      (∀ i, ∑ j, y (i,j) ≤ W i) ∧ (∀ j, ∑ i, y (i,j) = ∑ i, x (i,j))} =
    Slice (balanced I (Option J)) (addUnused W x) 0 (extCap W C) := by
  ext z
  constructor
  · rintro ⟨y,⟨hc,hw,hz⟩,rfl⟩
    refine ⟨(marginEquiv _ _).mpr ⟨?_,?_⟩,?_,?_⟩
    · exact fun i => ((unusedMargins W y).1 i).trans ((unusedMargins W x).1 i).symm
    · rintro (_|j)
      · rw [(unusedMargins W y).2,(unusedMargins W x).2]
        simp_rw [hz]
      · exact hz j
    · rintro ⟨i,_|j⟩
      · exact sub_nonneg.mpr (hw i)
      · exact (hc (i,j)).1
    · rintro ⟨i,_|j⟩
      · exact sub_le_self _ (sum_nonneg fun j _ => (hc (i,j)).1)
      · exact (hc (i,j)).2
  · rintro ⟨h,hz,hc⟩
    obtain ⟨hr,hs⟩ := (marginEquiv _ _).mp h
    have row (i : I) := (hr i).trans ((unusedMargins W x).1 i)
    refine ⟨fun e => z (e.1,some e.2),⟨?_,?_,fun j => hs (some j)⟩,unusedInverse W z row⟩
    · rintro ⟨i,j⟩
      exact ⟨hz (i,some j),hc (i,some j)⟩
    · intro i
      have a := row i
      rw [Fintype.sum_option] at a
      exact le_trans (le_add_of_nonneg_left (hz (i,none))) a.le

end FixedFibre

section Slack
variable {E M : Type} [Fintype E]

def slack (A : M → E → ℝ) (b : M → ℝ) (x : E → ℝ) (i : M) :=
  b i - ∑ j, A i j * x j

def slackCap (A : M → E → ℝ) (b : M → ℝ) (l u : E → ℝ) (i : M) :=
  |b i| + ∑ j, |A i j| * max |l j| |u j|

theorem slackEquiv (A : M → E → ℝ) (b : M → ℝ) (l u x : E → ℝ)
    (hx : x ∈ Icc l u) :
    (∀ i, ∑ j, A i j * x j ≤ b i) ↔
    ∃! s : M → ℝ, (∀ i, (∑ j, A i j * x j) + s i = b i) ∧
        s ∈ Icc 0 (slackCap A b l u) := by
  constructor
  · intro h
    refine ⟨slack A b x,⟨fun i => by simp [slack],fun i => sub_nonneg.mpr (h i),?_⟩,?_⟩
    · intro i
      unfold slack slackCap
      apply le_trans (le_abs_self _)
      apply le_trans (abs_sub _ _)
      apply add_le_add le_rfl
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact abs_le.mpr ⟨le_trans (neg_le_neg (le_max_left _ _))
        ((neg_abs_le _).trans (hx.1 j)),(hx.2 j).trans
        ((le_abs_self _).trans (le_max_right _ _))⟩
    · intro s hs
      funext i
      exact eq_sub_of_add_eq' (hs.1 i)
  · rintro ⟨s,⟨h,hb⟩,_⟩ i
    exact (le_add_of_nonneg_right (hb.1 i)).trans_eq (h i)
end Slack
end PullbackAndConfluence
