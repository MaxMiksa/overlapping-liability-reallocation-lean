import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Real.Archimedean
import Mathlib.Order.LatticeIntervals
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic
import Mathlib.Order.FixedPoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Finset Polynomial Matrix Set Filter Topology
open scoped Classical
noncomputable section
namespace Segments

abbrev Formula := Polynomial ℝ × Polynomial ℝ

def Represents (r : Formula) (f : ℝ → ℝ) (s : Set ℝ) :=
  ∀ t ∈ s, r.2.eval t ≠ 0 ∧ f t = r.1.eval t / r.2.eval t

def Avoids (s : Set ℝ) (D : Finset ℝ) := ∀ t ∈ s, t ∉ D

def Piece (f : ℝ → ℝ) :=
  ∃ (D : Finset ℝ) (R : Finset Formula), ∀ s : Set ℝ, IsPreconnected s → Avoids s D →
    ∃ r ∈ R, Represents r f s

def Test (p : ℝ → Prop) :=
  ∃ D : Finset ℝ, ∀ s : Set ℝ, IsPreconnected s → Avoids s D →
    (∀ t ∈ s, p t) ∨ (∀ t ∈ s, ¬p t)

variable {D E : Finset ℝ} {s : Set ℝ} {f g : ℝ → ℝ} {p q : ℝ → Prop}

theorem Avoids.left (h : Avoids s (D ∪ E)) : Avoids s D :=
  fun t ht hd => h t ht (Finset.mem_union_left _ hd)

theorem Avoids.right (h : Avoids s (D ∪ E)) : Avoids s E :=
  fun t ht he => h t ht (Finset.mem_union_right _ he)

theorem Piece.const (a : ℝ) : Piece (fun _ => a) := by
  exact ⟨∅,{(C a,1)},fun _ _ _ => ⟨_,Finset.mem_singleton_self _,fun _ _ => by simp⟩⟩

theorem Piece.param : Piece (fun x => x) := by
  exact ⟨∅,{(X,1)},fun _ _ _ => ⟨_,Finset.mem_singleton_self _,fun _ _ => by simp⟩⟩

theorem Piece.combine (hf : Piece f) (hg : Piece g) (op : Formula → Formula → Formula)
    (k : ℝ → ℝ → ℝ)
    (h : ∀ (x y : Formula) (t : ℝ), x.2.eval t ≠ 0 → y.2.eval t ≠ 0 →
      (op x y).2.eval t ≠ 0 ∧ k (x.1.eval t / x.2.eval t) (y.1.eval t / y.2.eval t) =
        (op x y).1.eval t / (op x y).2.eval t) : Piece (fun t => k (f t) (g t)) := by
  obtain ⟨D,R,hR⟩ := hf
  obtain ⟨E,S,hS⟩ := hg
  refine ⟨D ∪ E,(R ×ˢ S).image (fun a => op a.1 a.2),fun s hs hd => ?_⟩
  obtain ⟨x,hx,ex⟩ := hR s hs hd.left
  obtain ⟨y,hy,ey⟩ := hS s hs hd.right
  refine ⟨_,mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩, fun t ht => ?_⟩
  dsimp only
  rw [(ex t ht).2,(ey t ht).2]
  exact h x y t (ex t ht).1 (ey t ht).1

theorem Piece.add (hf : Piece f) (hg : Piece g) : Piece (fun t => f t + g t) := by
  apply hf.combine hg (fun x y => (x.1*y.2 + y.1*x.2,x.2*y.2)) (· + ·)
  intro x y t hx hy
  simp only [eval_mul,eval_add]
  exact ⟨mul_ne_zero hx hy, by field_simp⟩

theorem Piece.mul (hf : Piece f) (hg : Piece g) : Piece (fun t => f t * g t) := by
  apply hf.combine hg (fun x y => (x.1*y.1,x.2*y.2)) (· * ·)
  intro x y t hx hy
  simp only [eval_mul]
  exact ⟨mul_ne_zero hx hy,div_mul_div_comm _ _ _ _⟩

theorem Piece.sub (hf : Piece f) (hg : Piece g) : Piece (fun t => f t - g t) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((Piece.const (-1)).mul hg)

def extra (R : Finset Formula) := R.biUnion (fun r => r.1.roots.toFinset)

theorem refine_zero (hf : Piece f) :
    ∃ (D : Finset ℝ) (R : Finset Formula), ∀ s : Set ℝ, IsPreconnected s → Avoids s D →
      ∃ r ∈ R, Represents r f s ∧ ((∀ t ∈ s, f t = 0) ∨ ∀ t ∈ s, r.1.eval t ≠ 0) := by
  obtain ⟨D,R,H⟩ := hf
  refine ⟨D ∪ extra R,R,fun s hs hd => ?_⟩
  obtain ⟨r,hr,he⟩ := H s hs hd.left
  refine ⟨r,hr,he,?_⟩
  by_cases hz : r.1 = 0
  · exact Or.inl fun t ht => by rw [(he t ht).2,hz,eval_zero,zero_div]
  · exact Or.inr fun t ht h => hd.right t ht (mem_biUnion.mpr
      ⟨r,hr,Multiset.mem_toFinset.mpr ((mem_roots hz).mpr h)⟩)

theorem Piece.inv (hf : Piece f) : Piece (fun t => (f t)⁻¹) := by
  obtain ⟨D,R,H⟩ := refine_zero hf
  refine ⟨D,insert (0,1) (R.image Prod.swap),fun s hs hd => ?_⟩
  obtain ⟨r,hr,he,hz|hz⟩ := H s hs hd
  · exact ⟨_,Finset.mem_insert_self _ _,fun t ht => by simp [hz t ht]⟩
  · exact ⟨_,Finset.mem_insert_of_mem (mem_image_of_mem Prod.swap hr),
      fun t ht => ⟨hz t ht,by simp [(he t ht).2,inv_div]⟩⟩

theorem Piece.div (hf : Piece f) (hg : Piece g) : Piece (fun t => f t / g t) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

theorem Piece.positive (hf : Piece f) : Test (fun t => 0 < f t) := by
  obtain ⟨D,R,H⟩ := refine_zero hf
  refine ⟨D,fun s hs hd => ?_⟩
  obtain ⟨r,_,he,hz|hz⟩ := H s hs hd
  · exact Or.inr fun t ht => by simp [hz t ht]
  · have hc : ContinuousOn f s := by
      have cp (p : Polynomial ℝ) : ContinuousOn (fun t => p.eval t) s :=
        fun _ _ => p.differentiableAt.continuousAt.continuousWithinAt
      exact ((cp r.1).div (cp r.2) (fun t ht => (he t ht).1)).congr fun t ht => (he t ht).2
    by_cases hp : ∀ t ∈ s, 0 < f t
    · exact Or.inl hp
    push_neg at hp
    obtain ⟨t,ht,ht'⟩ := hp
    right
    intro x hx hx'
    obtain ⟨y,hy,hy'⟩ := hs.intermediate_value ht hx hc ⟨ht',hx'.le⟩
    exact div_ne_zero (hz y hy) (he y hy).1 ((he y hy).2.symm.trans hy')

theorem Test.not (hp : Test p) : Test (fun t => ¬p t) := by
  obtain ⟨D,h⟩ := hp
  exact ⟨D,fun s hs hd => (h s hs hd).elim (fun h' => .inr fun t ht => not_not.mpr (h' t ht)) Or.inl⟩

theorem Test.and (hp : Test p) (hq : Test q) : Test (fun t => p t ∧ q t) := by
  obtain ⟨D,h⟩ := hp
  obtain ⟨E,k⟩ := hq
  refine ⟨D ∪ E,fun s hs hd => ?_⟩
  rcases h s hs hd.left with a|a
  · rcases k s hs hd.right with b|b
    · exact Or.inl fun t ht => ⟨a t ht,b t ht⟩
    · exact Or.inr fun t ht h' => b t ht h'.2
  · exact Or.inr fun t ht h' => a t ht h'.1

theorem Piece.lt (hf : Piece f) (hg : Piece g) : Test (fun t => f t < g t) := by
  simpa only [sub_pos] using (hg.sub hf).positive

theorem Piece.le (hf : Piece f) (hg : Piece g) : Test (fun t => f t ≤ g t) := by
  simpa only [not_lt] using (hg.lt hf).not

theorem Piece.eq (hf : Piece f) (hg : Piece g) : Test (fun t => f t = g t) := by
  simpa only [le_antisymm_iff.symm] using (hf.le hg).and (hg.le hf)

theorem Test.branch (hp : Test p) [DecidablePred p] (hf : Piece f) (hg : Piece g) :
    Piece (fun t => if p t then f t else g t) := by
  obtain ⟨D,h⟩ := hp
  obtain ⟨E,R,a⟩ := hf
  obtain ⟨F,S,b⟩ := hg
  refine ⟨D ∪ (E ∪ F),R ∪ S,fun s hs hd => ?_⟩
  rcases h s hs hd.left with h'|h'
  · obtain ⟨r,hr,he⟩ := a s hs hd.right.left
    exact ⟨r,Finset.mem_union_left _ hr,fun t ht => by dsimp only; rw [if_pos (h' t ht)]; exact he t ht⟩
  · obtain ⟨r,hr,he⟩ := b s hs hd.right.right
    exact ⟨r,Finset.mem_union_right _ hr,fun t ht => by dsimp only; rw [if_neg (h' t ht)]; exact he t ht⟩

variable {I : Type}

theorem Piece.sum (s : Finset I) {a : ℝ → I → ℝ} (ha : ∀ i, Piece (fun t => a t i)) :
    Piece (fun t => ∑ i ∈ s, a t i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Piece.const 0
  | @insert i s hi ih => simpa only [sum_insert hi] using (ha i).add ih

theorem Piece.prod (s : Finset I) {a : ℝ → I → ℝ} (ha : ∀ i, Piece (fun t => a t i)) :
    Piece (fun t => ∏ i ∈ s, a t i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Piece.const 1
  | @insert i s hi ih => simpa only [prod_insert hi] using (ha i).mul ih

variable [Fintype I]

theorem Test.all {a : ℝ → I → Prop} (ha : ∀ i, Test fun t => a t i) :
    Test (fun t => ∀ i, a t i) := by
  suffices ∀ s : Finset I, Test (fun t => ∀ i ∈ s, a t i) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, fun _ _ _ => Or.inl fun _ _ => by simp⟩
  | @insert i s hi ih => simpa only [Finset.forall_mem_insert] using (ha i).and ih

theorem Piece.max (hf : Piece f) (hg : Piece g) : Piece (fun t => max (f t) (g t)) := by
  simpa only [max_def] using (hf.le hg).branch hg hf

theorem Piece.diff (hf : Piece f) :
    ∃ D : Finset ℝ, ∀ t ∉ D, DifferentiableAt ℝ f t := by
  obtain ⟨D,R,h⟩ := hf
  refine ⟨D,fun t ht => ?_⟩
  obtain ⟨a,b,⟨ha,hb⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (D.isClosed.isOpen_compl.mem_nhds (show t ∈ (D : Set ℝ)ᶜ from ht))
  obtain ⟨r,_,hr⟩ := h _ isPreconnected_Ioo (fun _ hx => hsub hx)
  apply (r.1.differentiableAt.div r.2.differentiableAt (hr t ⟨ha,hb⟩).1).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ha hb] with x hx
  exact (hr x hx).2

variable [DecidableEq I] {A : ℝ → Matrix I I ℝ}

theorem Piece.det (h : ∀ i j, Piece (fun t => A t i j)) : Piece (fun t => (A t).det) := by
  simp only [Matrix.det_apply]
  apply Piece.sum
  intro σ
  have hv := Piece.prod Finset.univ (a:=fun t i => A t (σ i) i) (fun i => h _ _)
  simpa only [Units.smul_def, zsmul_eq_mul] using
    (Piece.const ((Equiv.Perm.sign σ : ℤ) : ℝ)).mul hv

theorem Piece.inverse (h : ∀ i j, Piece (fun t => A t i j)) (i j : I) :
    Piece (fun t => (A t)⁻¹ i j) := by
  simp only [Matrix.inv_def, Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,
    Matrix.adjugate_apply]
  apply (Piece.det h).inv.mul
  apply Piece.det
  intro k l
  by_cases hk : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact Piece.const _
  · simp only [Matrix.updateRow_ne hk]
    exact h _ _

end Segments
