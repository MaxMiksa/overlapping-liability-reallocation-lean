import Mathlib.Data.Real.Archimedean
import Mathlib.Order.LatticeIntervals
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic
import Mathlib.Order.FixedPoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset Matrix
noncomputable section
namespace Absorption

variable {I : Type} [Fintype I]

def incoming (P : I → I → ℝ) (u : I → ℝ) (i : I) := ∑ j, P j i * u j

def net (P : I → I → ℝ) (b u : I → ℝ) (i : I) :=
  b i + incoming P u i - u i

/-- The last inequality follows from (5) and X ≤ W. -/
structure Data (P : I → I → ℝ) (c q : I → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ P i j
  rows : ∀ i, ∑ j, P i j ≤ 1
  full : ∀ i, 0 < c i → ∑ j, P i j = 1
  cap : ∀ i, 0 ≤ c i
  feasible : ∀ i, q i + incoming P c i ≤ c i

structure Root (P : I → I → ℝ) (c q u : I → ℝ) : Prop where
  nn : ∀ i, 0 ≤ u i
  cap : ∀ i, u i ≤ c i
  eqn : ∀ i, u i = max 0 (q i + incoming P u i)

variable {P : I → I → ℝ} {c q u v b W : I → ℝ}

theorem incoming_mono (hp : ∀ i j, 0 ≤ P i j) (h : u ≤ v) :
    incoming P u ≤ incoming P v :=
  fun i => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hp j i)

theorem incoming_sub (P : I → I → ℝ) (u v : I → ℝ) (i : I) :
    incoming P (u-v) i = incoming P u i - incoming P v i := by
  simp [incoming, mul_sub, sum_sub_distrib]

theorem root_pos (r : Root P c q u) {i : I} (h : 0 < u i) :
    q i + incoming P u i = u i := by
  have := r.eqn i
  rcases max_choice (0:ℝ) (q i + incoming P u i) with h'|h' <;> linarith

theorem least_exists (d : Data P c q) :
    ∃ u, Root P c q u ∧ ∀ v, Root P c q v → u ≤ v := by
  letI : ∀ i, Fact ((0:ℝ) ≤ c i) := fun i => ⟨d.cap i⟩
  let Box := (i : I) → Set.Icc (0:ℝ) (c i)
  let val : Box → I → ℝ := fun x i => (x i).val
  let T : Box →o Box :=
    { toFun := fun x i => ⟨max 0 (q i + incoming P (val x) i), le_max_left _ _,
        max_le (d.cap i) ((add_le_add_left
          (incoming_mono d.nn (show val x ≤ c from fun j => (x j).property.2) i) _).trans
            (d.feasible i))⟩
      monotone' := fun x y h i => show max 0 (q i + incoming P (val x) i) ≤
          max 0 (q i + incoming P (val y) i) from
        max_le_max le_rfl (add_le_add_left
          (incoming_mono d.nn (show val x ≤ val y from fun j => h j) i) _) }
  let z := T.lfp
  refine ⟨val z, ⟨fun i => (z i).property.1, fun i => (z i).property.2, ?_⟩, ?_⟩
  · exact fun i => congrArg (fun x => val x i) T.map_lfp.symm
  · intro v r
    let x : Box := fun i => ⟨v i, r.nn i, r.cap i⟩
    have hx : T x ≤ x := fun i => (r.eqn i).ge
    exact fun i => T.lfp_le hx i

/-- A nonnegative subinvariant vector cannot leak mass. -/
theorem no_leak (d : Data P c q) (hn : ∀ i, 0 ≤ v i) (h : v ≤ incoming P v) :
    v = incoming P v := by
  have ht : ∑ i, incoming P v i ≤ ∑ i, v i := by
    unfold incoming
    rw [sum_comm]
    exact sum_le_sum fun i _ => by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (hn i) (d.rows i)
  have he := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => h i)).mp
    (le_antisymm (sum_le_sum fun i _ => h i) ht)
  exact funext fun i => he i (mem_univ i)

theorem strict_reduction (r : Root P c q u) (least : ∀ x, Root P c q x → u ≤ x)
    (hn : ∀ i, 0 ≤ v i) (hv : v = incoming P v)
    (hs : ∀ i, 0 < v i → 0 < u i) : v = 0 := by
  classical
  by_contra h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  have hj' : 0 < v j := lt_of_le_of_ne (hn j) (Ne.symm hj)
  obtain ⟨k,hk,hm⟩ := exists_min_image (univ.filter fun i => 0 < v i)
    (fun i => u i / v i) ⟨j, mem_filter.mpr ⟨mem_univ _,hj'⟩⟩
  let ε := u k / v k
  have hk' := (mem_filter.mp hk).2
  have ep : 0 < ε := div_pos (hs k hk') hk'
  let z := fun i => u i - ε * v i
  have zn : ∀ i, 0 ≤ z i := by
    intro i
    rcases (hn i).eq_or_lt with hi|hi
    · simpa [z, ← hi] using r.nn i
    · exact sub_nonneg.mpr ((le_div_iff₀ hi).mp (hm i (mem_filter.mpr ⟨mem_univ _, hi⟩)))
  have rz : Root P c q z := by
    refine ⟨zn, fun i => (sub_le_self _ (mul_nonneg ep.le (hn i))).trans (r.cap i), ?_⟩
    intro i
    have hz : incoming P z i = incoming P u i - ε * v i := by
      conv_rhs => rw [congrFun hv i]
      simp only [incoming,z,mul_sub,sum_sub_distrib,mul_sum]
      congr 1
      exact sum_congr rfl fun j _ => by ring
    rw [hz]
    by_cases hi : 0 < u i
    · rw [← add_sub_assoc, root_pos r hi, max_eq_right (zn i)]
    · have vi := le_antisymm (le_of_not_gt (mt (hs i) hi)) (hn i)
      simpa [z,vi] using r.eqn i
  exact (not_lt_of_ge (least z rz j)) (sub_lt_self _ (mul_pos ep hj'))

variable [DecidableEq I]

/-- Row mask: I - D P. On the complementary rows the equation is identity.
The transpose kernel projects onto the strict principal block. -/
def active (P : I → I → ℝ) (u : I → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => if 0 < u i then P i j else 0

def block (P : I → I → ℝ) (u : I → ℝ) : Matrix I I ℝ := 1 - active P u

def mask (u x : I → ℝ) (i : I) := if 0 < u i then x i else 0

theorem kernel_iff (x : I → ℝ) :
    (block P u)ᵀ *ᵥ x = 0 ↔ x = incoming P (mask u x) := by
  rw [block, transpose_sub, transpose_one, sub_mulVec, one_mulVec, sub_eq_zero]
  have he : (active P u)ᵀ *ᵥ x = incoming P (mask u x) := by
    ext i
    apply sum_congr rfl
    intro j _
    simp [active, mask, ite_mul, mul_ite]
  rw [he]

theorem nonsingular (d : Data P c q) (r : Root P c q u)
    (least : ∀ x, Root P c q x → u ≤ x) : IsUnit (block P u) := by
  rw [← isUnit_transpose, ← mulVec_injective_iff_isUnit]
  intro x y he
  let z := x - y
  have hz := (kernel_iff (P:=P) (u:=u) z).mp (by rw [show z = x-y from rfl,
    mulVec_sub, he, sub_self])
  let w := fun i => |mask u z i|
  have hn : ∀ i, 0 ≤ w i := fun i => abs_nonneg _
  have hw : w ≤ incoming P w := by
    intro i
    calc
      w i ≤ |z i| := by simp [w, mask]; split <;> simp
      _ = |∑ j, P j i * mask u z j| := congrArg abs (congrFun hz i)
      _ ≤ ∑ j, |P j i * mask u z j| := abs_sum_le_sum_abs _ _
      _ = incoming P w i := sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (d.nn j i)]
  have zero := strict_reduction r least hn (no_leak d hn hw) (by
    intro i h
    by_contra hi
    simp [w,mask,hi] at h)
  have zm : mask u z = 0 := funext fun i => abs_eq_zero.mp (congrFun zero i)
  exact sub_eq_zero.mp (show z = 0 by rw [hz, zm]; simp [incoming,funext_iff])

theorem certificate (d : Data P c q) (r : Root P c q u) :
    IsUnit (block P u) ↔ ∀ x, Root P c q x → u ≤ x := by
  refine ⟨?_,nonsingular d r⟩
  intro hu
  obtain ⟨v,rv,least⟩ := least_exists d
  have vu := least u r
  have h : u-v ≤ incoming P (u-v) := by
    intro i
    rw [incoming_sub, Pi.sub_apply]
    have hmon := incoming_mono d.nn vu i
    have hv := (le_max_right (0:ℝ) (q i + incoming P v i)).trans (rv.eqn i).ge
    rcases (r.nn i).eq_or_lt with h|h
    · linarith [rv.nn i]
    · linarith [root_pos r h]
  have he := no_leak d (v:=u-v) (fun i => sub_nonneg.mpr (vu i)) h
  have hm : mask u (u-v) = u-v := by
    ext i
    simp only [mask,Pi.sub_apply]
    split
    · rfl
    · linarith [vu i,rv.nn i]
  have hker := (kernel_iff (P:=P) (u:=u) (u-v)).mpr (by rw [hm]; exact he)
  have hi := mulVec_injective_iff_isUnit.mpr ((isUnit_transpose _).mpr hu)
  have huv := sub_eq_zero.mp (hi (hker.trans (mulVec_zero _).symm))
  exact huv.symm ▸ least

/-- Equivalence to the two-sided full-space principal block. -/
def principal (P : I → I → ℝ) (u : I → ℝ) : Matrix I I ℝ :=
  1 - Matrix.of fun i j => if 0 < u i then (if 0 < u j then P j i else 0) else 0

theorem principal_kernel (x : I → ℝ) :
    principal P u *ᵥ x = 0 ↔ x = mask u (incoming P (mask u x)) := by
  rw [principal, sub_mulVec, one_mulVec, sub_eq_zero]
  apply iff_of_eq
  apply congrArg (Eq x)
  ext i
  by_cases hi : 0 < u i
  · simp [mulVec, dotProduct, mask, incoming, hi, ite_mul, mul_ite]
  · simp [mulVec, dotProduct, mask, hi]

theorem principal_equiv : IsUnit (principal P u) ↔ IsUnit (block P u) := by
  rw [← isUnit_transpose (block P u), ← mulVec_injective_iff_isUnit,
    ← mulVec_injective_iff_isUnit]
  constructor
  · intro hi x y h
    have he := (kernel_iff (P:=P) (u:=u) (x-y)).mp (by rw [mulVec_sub,h,sub_self])
    have hm : mask u (mask u (x-y)) = mask u (x-y) := by ext i; by_cases hp : 0 < u i <;> simp [mask,hp]
    have hk := (principal_kernel (P:=P) (u:=u) (mask u (x-y))).mpr (by
      rw [hm, ← he])
    have hz := hi (hk.trans (mulVec_zero _).symm)
    exact sub_eq_zero.mp (he.trans (by rw [hz]; ext i; simp [incoming]))
  · intro hi x y h
    have he := (principal_kernel (P:=P) (u:=u) (x-y)).mp (by rw [mulVec_sub,h,sub_self])
    have hm : mask u (x-y) = x-y := by
      ext i
      by_cases hp : 0 < u i
      · simp [mask,hp]
      · exact (if_neg hp).trans (by simpa [mask,hp] using (congrFun he i).symm)
    have hk := (kernel_iff (P:=P) (u:=u) (incoming P (mask u (x-y)))).mpr (by rw [← he, hm])
    have hz := hi (hk.trans (mulVec_zero _).symm)
    exact sub_eq_zero.mp (he.trans (by rw [hz]; ext i; simp [mask]))

theorem block_apply (P : I → I → ℝ) (u x : I → ℝ) (i : I) :
    (block P u *ᵥ x) i = x i - (if 0 < u i then ∑ j, P i j * x j else 0) := by
  rw [block, sub_mulVec, one_mulVec, Pi.sub_apply]
  by_cases hi : 0 < u i <;> simp [mulVec,dotProduct,active,hi]

theorem solve (h : IsUnit (block P u)) (f : I → ℝ) :
    block P u *ᵥ ((block P u)⁻¹ *ᵥ f) = f := by
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h), one_mulVec]

omit [DecidableEq I] in
theorem row_one (d : Data P c q) (r : Root P c q u) {i : I} (hi : 0 < u i) :
    ∑ j, P i j = 1 := d.full i (hi.trans_le (r.cap i))

/-- Solve the unit-cost Poisson equation; a minimum on a closed class
would equal one plus an average at least as large as that minimum. -/
theorem reaches_boundary (d : Data P c q) (r : Root P c q u) (h : IsUnit (block P u))
    (i : I) : ∃ j, Relation.ReflTransGen (fun a b => 0 < P a b) i j ∧ ¬ 0 < u j := by
  classical
  by_contra hbad
  let A := univ.filter fun j => Relation.ReflTransGen (fun a b => 0 < P a b) i j
  let x := (block P u)⁻¹ *ᵥ (fun _ => 1)
  obtain ⟨k,hk,hmin⟩ := exists_min_image A x ⟨i, mem_filter.mpr ⟨mem_univ _,.refl⟩⟩
  have path := (mem_filter.mp hk).2
  have hp : 0 < u k := Classical.byContradiction fun hh => hbad ⟨k,path,hh⟩
  have hx : (block P u *ᵥ x) k = 1 := congrFun (solve h (fun _ => 1)) k
  rw [block_apply,if_pos hp] at hx
  have hl : x k ≤ ∑ j, P k j * x j := by
    calc
      x k = ∑ j, P k j * x k := by rw [← sum_mul,row_one d r hp,one_mul]
      _ ≤ _ := sum_le_sum fun j _ => by
        rcases (d.nn k j).eq_or_lt with he|he
        · simp [← he]
        · exact mul_le_mul_of_nonneg_left (hmin j (mem_filter.mpr
            ⟨mem_univ _,path.tail he⟩)) he.le
  linarith

def boundary (u : I → ℝ) (k i : I) : ℝ :=
  if 0 < u i then 0 else if i = k then 1 else 0

def H (P : I → I → ℝ) (u : I → ℝ) (i k : I) :=
  ((block P u)⁻¹ *ᵥ boundary u k) i

def Harmonic (P : I → I → ℝ) (u : I → ℝ) (A : I → I → ℝ) :=
  ∀ i k, A i k = if 0 < u i then ∑ j, P i j * A j k else if i = k then 1 else 0

theorem harmonic (h : IsUnit (block P u)) : Harmonic P u (H P u) := by
  intro i k
  have he := congrFun (solve h (boundary u k)) i
  rw [block_apply] at he
  unfold H
  by_cases hi : 0 < u i <;> simp [boundary,hi] at he ⊢ <;> linarith

theorem harmonic_unique (h : IsUnit (block P u)) {A : I → I → ℝ}
    (ha : Harmonic P u A) : A = H P u := by
  ext i k
  suffices hs : (fun j => A j k) = (block P u)⁻¹ *ᵥ boundary u k from congrFun hs i
  apply mulVec_injective_iff_isUnit.mpr h
  rw [solve h]
  ext j
  rw [block_apply]
  by_cases hj : 0 < u j
  · simp [boundary,hj,show A j k = ∑ l, P j l * A l k by simpa [hj] using ha j k]
  · simpa [boundary,hj] using ha j k

theorem harmonic_nonneg (d : Data P c q) (r : Root P c q u)
    (h : IsUnit (block P u)) (i k : I) : 0 ≤ H P u i k := by
  by_contra! hi
  let x := fun l => H P u l k
  obtain ⟨m,_,hm⟩ := exists_min_image univ x ⟨i,mem_univ _⟩
  have neg : x m < 0 := (hm i (mem_univ _)).trans_lt hi
  have pos : ∀ a, x a = x m → 0 < u a := by
    intro a ha
    by_contra hn
    have he : x a = if a=k then 1 else 0 := by simpa [hn,x] using harmonic h a k
    split at he <;> linarith
  obtain ⟨s,hs,hzero⟩ := reaches_boundary d r h m
  apply hzero
  apply pos
  clear hzero
  induction hs with
  | refl => rfl
  | @tail a b _ edge ih =>
    have hp := pos a ih
    have avg : x a = ∑ j, P a j * x j := by simpa [hp,x] using harmonic h a k
    have same : (∑ j, P a j * x m) = ∑ j, P a j * x j := by
      rw [← sum_mul,row_one d r hp,one_mul,← avg,ih]
    have coord := (sum_eq_sum_iff_of_le (s:=univ) (fun j _ =>
      mul_le_mul_of_nonneg_left (hm j (mem_univ _)) (d.nn a j))).mp same b (mem_univ _)
    exact (mul_left_cancel₀ edge.ne' coord).symm

theorem harmonic_sum (d : Data P c q) (r : Root P c q u)
    (h : IsUnit (block P u)) (i : I) : ∑ k, H P u i k = 1 := by
  suffices he : (fun j => ∑ k, H P u j k) = fun _ => 1 from congrFun he i
  apply mulVec_injective_iff_isUnit.mpr h
  ext j
  rw [block_apply,block_apply]
  by_cases hj : 0 < u j
  · have hav : ∀ k, H P u j k = ∑ l, P j l * H P u l k := fun k => by
      simpa [hj] using harmonic h j k
    simp only [if_pos hj,mul_one,row_one d r hj, mul_sum]
    conv_lhs => lhs; arg 2; ext k; rw [hav k]
    rw [sum_comm, sub_self, sub_self]
  · have hb : ∀ k, H P u j k = if j=k then 1 else 0 := fun k => by
      simpa [hj] using harmonic h j k
    simp [hj,hb]

theorem harmonic_null (P : I → I → ℝ) (i k : I) (hk : 0 < u k) :
    H P u i k = 0 := by
  have hb : boundary u k = 0 := by
    ext j
    by_cases he : j = k
    · simp [boundary,he,hk]
    · simp [boundary,he]
  simp [H,hb]

theorem absorption (d : Data P c q) :
    ∃ u, Root P c q u ∧ (∀ x, Root P c q x → u ≤ x) ∧ IsUnit (principal P u) ∧
      (∃! A, Harmonic P u A) ∧ (∀ i k, 0 ≤ H P u i k) ∧
      (∀ i, ∑ k, H P u i k = 1) ∧ (∀ i k, 0 < u k → H P u i k = 0) := by
  obtain ⟨u,r,hl⟩ := least_exists d
  have h := nonsingular d r hl
  exact ⟨u,r,hl,principal_equiv.mpr h,⟨H P u,harmonic h,fun _ => harmonic_unique h⟩,
    harmonic_nonneg d r h,harmonic_sum d r h,harmonic_null P⟩

theorem projection (hn : ∀ i, 0 ≤ u i) (h : IsUnit (block P u)) (k : I) :
    ∑ i, H P u i k * incoming P u i = ∑ i, H P u i k * u i := by
  simp only [incoming,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hj : 0 < u j
  · have he := harmonic h j k
    rw [if_pos hj] at he
    rw [he,sum_mul]
    exact sum_congr rfl fun i _ => by ring
  · have ht : H P u j k = if j=k then 1 else 0 := by simpa [hj] using harmonic h j k
    have hz : u j = 0 := le_antisymm (le_of_not_gt hj) (hn j)
    simp [hz]

theorem level (r : Root P c (b-W) u) (h : IsUnit (block P u)) (k : I) :
    net P b u k = W k + incoming (H P u) (b-W) k := by
  have fixed : ∑ i, H P u i k * (net P b u i - W i) = net P b u k - W k := by
    calc
      _ = ∑ i, if i=k then net P b u i - W i else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases hi : 0 < u i
        · have he := root_pos r hi
          simp only [Pi.sub_apply] at he
          have hz : net P b u i - W i = 0 := by unfold net; linarith
          simp [hz]
        · rw [harmonic h i k, if_neg hi]
          split <;> simp
      _ = _ := by simp
  have he : ∑ i, H P u i k * (net P b u i - W i) =
      (∑ i, H P u i k * (b i - W i)) + (∑ i, H P u i k * incoming P u i) -
      ∑ i, H P u i k * u i := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold net; ring
  rw [fixed, projection r.nn h, add_sub_cancel_right] at he
  exact (sub_eq_iff_eq_add'.mp he)

theorem K3 {P' : I → I → ℝ} {c' b' : I → ℝ}
    (r : Root P c (b-W) u) (h : IsUnit (block P u))
    (r' : Root P' c' (b'-W) v) (h' : IsUnit (block P' v)) :
    net P b u = net P' b' v ↔ incoming (H P u) (W-b) = incoming (H P' v) (W-b') := by
  rw [funext_iff,funext_iff]
  apply forall_congr'
  intro k
  rw [level r h,level r' h']
  simp only [incoming_sub]
  constructor <;> intro he <;> linarith

end Absorption

namespace Absorption

variable {I K : Type} [Fintype I] [Fintype K]

def dist1 (x y : I → ℝ) := ∑ i, |x i - y i|

theorem mass_diff (x y : I → ℝ) : |∑ i, x i - ∑ i, y i| ≤ dist1 x y := by
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

theorem split_iso (a b : ℝ) :
    |max 0 a - max 0 b| + |max 0 (-a) - max 0 (-b)| = |a-b| := by
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  · rw [max_eq_right ha,max_eq_right hb,max_eq_left (neg_nonpos.mpr ha),
        max_eq_left (neg_nonpos.mpr hb)]
    simp
  · rw [max_eq_right ha,max_eq_left hb,max_eq_left (neg_nonpos.mpr ha),
        max_eq_right (neg_nonneg.mpr hb),abs_of_nonneg (sub_nonneg.mpr ha),
        abs_of_nonpos (by linarith : (0:ℝ) - -b ≤ 0),abs_of_nonneg (by linarith : 0 ≤ a-b)]
    ring
  · rw [max_eq_left ha,max_eq_right hb,max_eq_right (neg_nonneg.mpr ha),
        max_eq_left (neg_nonpos.mpr hb),abs_of_nonpos (by linarith : (0:ℝ) - b ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ -a-0),abs_of_nonpos (by linarith : a-b ≤ 0)]
    ring
  · rw [max_eq_left ha,max_eq_left hb,max_eq_right (neg_nonneg.mpr ha),
        max_eq_right (neg_nonneg.mpr hb), show -a - -b = -(a-b) by ring,abs_neg]
    simp

theorem mix_bound {p p' : I → ℝ} {a a' : ℝ} (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i ≤ 1) (ha : 0 ≤ a') :
    dist1 (fun i => a*p i) (fun i => a'*p' i) ≤ |a-a'| + a' * dist1 p p' := by
  calc
    _ ≤ ∑ i, (|a-a'| * p i + a' * |p i - p' i|) := by
      apply sum_le_sum
      intro i _
      rw [show a*p i - a'*p' i = (a-a') * p i + a' * (p i - p' i) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (hp i),abs_of_nonneg ha]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) hs) _

theorem normalized_bound {p p' x y : I → ℝ} {a a' : ℝ} (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i ≤ 1) (ha : 0 ≤ a')
    (hx : ∀ i, a*p i = x i) (hy : ∀ i, a'*p' i = y i) :
    a' * dist1 p p' ≤ |a-a'| + dist1 x y := by
  calc
    _ = dist1 (fun i => a' * p i) y := by
      unfold dist1
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [← hy i, ← mul_sub, abs_mul,abs_of_nonneg ha]
    _ ≤ ∑ i, (|a-a'| * p i + |x i - y i|) := by
      apply sum_le_sum
      intro i _
      rw [show a' * p i - y i = (a'-a)*p i + (x i-y i) by rw [← hx i]; ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg (hp i),abs_sub_comm a' a]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) hs) _

theorem sum_dist (x y : I → K → ℝ) :
    dist1 (fun k => ∑ i, x i k) (fun k => ∑ i, y i k) ≤ ∑ i, dist1 (x i) (y i) := by
  unfold dist1
  rw [sum_comm (s := (univ : Finset I))]
  exact sum_le_sum fun k _ => mass_diff (fun i => x i k) (fun i => y i k)

variable {P R L M : I → I → ℝ} {c d b f W u v : I → ℝ}

theorem complementary (r : Root P c (b-W) u) (i : I) :
    W i - net P b u i = max 0 (-((b-W) i + incoming P u i)) := by
  have he := r.eqn i
  unfold net
  simp only [Pi.sub_apply] at he ⊢
  rcases le_total 0 (b i - W i + incoming P u i) with h|h
  · rw [max_eq_right h] at he
    rw [max_eq_left (neg_nonpos.mpr h)]
    linarith
  · rw [max_eq_left h] at he
    rw [max_eq_right (neg_nonneg.mpr h)]
    linarith

theorem stability (dp : Data P c (b-W)) (r : Root P c (b-W) u)
    (s : Root R d (f-W) v)
    (hc : ∀ i, c i = ∑ j, L i j) (hd : ∀ i, d i = ∑ j, M i j)
    (hl : ∀ i j, c i * P i j = L i j) (hm : ∀ i j, d i * R i j = M i j) :
    dist1 (net P b u) (net R f v) ≤ dist1 b f + 2 * ∑ i, dist1 (L i) (M i) := by
  have hr : ∀ i, dist1 (fun j => u i * P i j) (fun j => v i * R i j) ≤
      |u i - v i| + 2 * dist1 (L i) (M i) := by
    intro i
    apply (mix_bound (dp.nn i) (dp.rows i) (s.nn i)).trans
    apply add_le_add le_rfl
    have han : 0 ≤ d i := (s.nn i).trans (s.cap i)
    have hs := normalized_bound (dp.nn i) (dp.rows i) han (hl i) (hm i)
    have ha : |c i - d i| ≤ dist1 (L i) (M i) := by
      rw [hc i,hd i]
      exact mass_diff _ _
    exact (mul_le_mul_of_nonneg_right (s.cap i) (show 0 ≤ dist1 (P i) (R i) from
      sum_nonneg fun _ _ => abs_nonneg _)).trans (by linarith)
  have hinc : dist1 (incoming P u) (incoming R v) ≤
      dist1 u v + 2 * ∑ i, dist1 (L i) (M i) := by
    have hh := (sum_dist (fun i j => u i * P i j) (fun i j => v i * R i j)).trans
      (sum_le_sum fun i _ => hr i)
    rw [sum_add_distrib,← mul_sum] at hh
    simpa only [incoming,dist1,mul_comm] using hh
  have he : dist1 u v + dist1 (net P b u) (net R f v) ≤
      dist1 b f + dist1 (incoming P u) (incoming R v) := by
    unfold dist1
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h := split_iso ((b-W) i + incoming P u i) ((f-W) i + incoming R v i)
    rw [← r.eqn, ← s.eqn, ← complementary r, ← complementary s,
        show W i - net P b u i - (W i - net R f v i) = -(net P b u i - net R f v i)
          by ring, abs_neg] at h
    rw [h,Pi.sub_apply,Pi.sub_apply,
        show b i - W i + incoming P u i - (f i - W i + incoming R v i) =
          b i - f i + (incoming P u i - incoming R v i) by ring]
    exact abs_add_le _ _
  linarith

def excess (x : I → ℝ) (i : I) := max 0 (x i)
def shortfall (x : I → ℝ) (i : I) := max 0 (-x i)
def total (x : I → ℝ) := ∑ i, excess x i
def fractions (x : I → ℝ) (i : I) := if total x = 0 then 0 else excess x i / total x
def paired (x : I → ℝ) (i j : I) := shortfall x i * fractions x j

theorem balanced (x : I → ℝ) (hx : ∑ i, x i = 0) : ∑ i, shortfall x i = total x := by
  have he : ∀ i, shortfall x i = excess x i - x i := by
    intro i
    unfold shortfall excess
    rcases le_total 0 (x i) with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),sub_self]
    · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),zero_sub]
  simp [he,sum_sub_distrib,hx,total]

theorem fractions_properties (x : I → ℝ) :
    (∀ i, 0 ≤ fractions x i) ∧ ∑ i, fractions x i ≤ 1 ∧
    (∀ i, total x * fractions x i = excess x i) := by
  have hn : ∀ i, 0 ≤ excess x i := fun _ => le_max_left _ _
  have ht : 0 ≤ total x := sum_nonneg fun i _ => hn i
  rcases ht.eq_or_lt with h|h
  · have hz := (sum_eq_zero_iff_of_nonneg (s:=univ) (fun i _ => hn i)).mp h.symm
    simp [fractions,← h,fun i => hz i (mem_univ _)]
  · simp only [fractions,if_neg h.ne']
    refine ⟨fun i => div_nonneg (hn i) h.le, ?_, fun i => ?_⟩
    · simp only [div_eq_mul_inv,← sum_mul]
      exact (mul_inv_cancel₀ h.ne').le
    · field_simp

theorem paired_bound (x y : I → ℝ) (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) :
    2 * ∑ i, dist1 (paired x i) (paired y i) ≤ 3 * dist1 x y := by
  obtain ⟨hp,hs,hl⟩ := fractions_properties x
  have hy' : 0 ≤ total y := sum_nonneg fun _ _ => le_max_left _ _
  have hnorm := normalized_bound hp hs hy' hl (fractions_properties y).2.2
  have hm := sum_le_sum (s:=univ) (fun i _ =>
    mix_bound (a:=shortfall x i) (a':=shortfall y i) (p':=fractions y)
      hp hs (le_max_left _ _))
  rw [sum_add_distrib,← sum_mul,balanced y hy] at hm
  have hd : |total x - total y| ≤ dist1 (shortfall x) (shortfall y) := by
    rw [← balanced x hx,← balanced y hy]
    exact mass_diff _ _
  have ha : |total x - total y| ≤ dist1 (excess x) (excess y) := mass_diff _ _
  have he : dist1 (excess x) (excess y) + dist1 (shortfall x) (shortfall y) = dist1 x y := by
    unfold dist1
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => split_iso _ _
  change (∑ i, dist1 (paired x i) (paired y i)) ≤ dist1 (shortfall x) (shortfall y) +
    total y * dist1 (fractions x) (fractions y) at hm
  linarith

def matched (x : K → I → ℝ) (i j : I) := ∑ k, paired (x k) i j

theorem matching_bound (x y : K → I → ℝ) (hx : ∀ k, ∑ i, x k i = 0)
    (hy : ∀ k, ∑ i, y k i = 0) :
    2 * ∑ i, dist1 (matched x i) (matched y i) ≤ 3 * ∑ k, dist1 (x k) (y k) := by
  have h := sum_le_sum (s:=univ) (fun i _ =>
    sum_dist (fun k => paired (x k) i) (fun k => paired (y k) i))
  conv_rhs at h => rw [sum_comm]
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun k _ => paired_bound _ _ (hx k) (hy k)

theorem stability_R (x y : K → I → ℝ) (hx : ∀ k, ∑ i, x k i = 0)
    (hy : ∀ k, ∑ i, y k i = 0) (dp : Data P c (b-W))
    (r : Root P c (b-W) u) (s : Root R d (f-W) v)
    (hc : ∀ i, c i = ∑ j, matched x i j) (hd : ∀ i, d i = ∑ j, matched y i j)
    (hl : ∀ i j, c i * P i j = matched x i j)
    (hm : ∀ i j, d i * R i j = matched y i j) :
    dist1 (net P b u) (net R f v) ≤ dist1 b f + 3 * ∑ k, dist1 (x k) (y k) :=
  (stability dp r s hc hd hl hm).trans (add_le_add le_rfl (matching_bound x y hx hy))

end Absorption
