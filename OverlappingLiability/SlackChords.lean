import OverlappingLiability.ChordDisclosure

open PullbackAndConfluence MinimalDisclosureAndApps Finset
open scoped Classical
noncomputable section
namespace SlackChords

variable {E M : Type} [Fintype E] {O : Type*}
  (A : M → E → ℝ) (b : M → ℝ) (l u : E → ℝ)

def kernel : Submodule ℝ (E ⊕ M → ℝ) where
  carrier := {d | ∀ i, (∑ j, A i j * d (.inl j)) + d (.inr i) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
    linarith [hx i,hy i]
  smul_mem' := by
    intro r x hx i
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (A i _) r,← mul_sum,← mul_add]
    rw [hx i,mul_zero]

def original := {x | x ∈ Set.Icc l u ∧ ∀ i, ∑ j, A i j * x j ≤ b i}

def lifted := Slice (kernel A) (Sum.elim 0 b) (Sum.elim l 0) (Sum.elim u (slackCap A b l u))

def project (z : E ⊕ M → ℝ) (j : E) := z (.inl j)

theorem lifted_iff (z : E ⊕ M → ℝ) :
    z ∈ lifted A b l u ↔ project z ∈ Set.Icc l u ∧
      (∀ i, (∑ j, A i j * project z j) + z (.inr i) = b i) ∧
      (fun i => z (.inr i)) ∈ Set.Icc 0 (slackCap A b l u) := by
  have eq : z - Sum.elim (0 : E → ℝ) b ∈ kernel A ↔
      ∀ i, (∑ j, A i j * project z j) + z (.inr i) = b i := by
    change (∀ i, (∑ j, A i j * (z (.inl j) - 0)) + (z (.inr i) - b i) = 0) ↔ _
    simp only [sub_zero,← add_sub_assoc,sub_eq_zero,project]
  constructor
  · rintro ⟨k,h,g⟩
    exact ⟨⟨fun i => h (.inl i),fun i => g (.inl i)⟩,eq.mp k,
      fun i => h (.inr i),fun i => g (.inr i)⟩
  · rintro ⟨⟨a,c⟩,k,h,g⟩
    exact ⟨eq.mpr k,Sum.rec a h,Sum.rec c g⟩

theorem unique_lift (x : E → ℝ) :
    x ∈ original A b l u ↔ ∃! s : M → ℝ, Sum.elim x s ∈ lifted A b l u := by
  constructor
  · rintro ⟨hx,f⟩
    obtain ⟨s,hs,h⟩ := (slackEquiv A b l u x hx).mp f
    exact ⟨s,(lifted_iff A b l u _).mpr ⟨hx,hs⟩,
      fun t ht => h t ((lifted_iff A b l u _).mp ht).2⟩
  · rintro ⟨s,hs,_⟩
    obtain ⟨hx,eq,h,_⟩ := (lifted_iff A b l u _).mp hs
    exact ⟨hx,fun i => (le_add_of_nonneg_right (h i)).trans_eq (eq i)⟩

theorem projection (z : E ⊕ M → ℝ) (hz : z ∈ lifted A b l u) :
    project z ∈ original A b l u := by
  obtain ⟨hx,eq,h,_⟩ := (lifted_iff A b l u _).mp hz
  exact ⟨hx,fun i => (le_add_of_nonneg_right (h i)).trans_eq (eq i)⟩

variable [Fintype M]

theorem slackT4 (Y : (E → ℝ) → O) :
    (∀ x ∈ original A b l u, ∀ y ∈ original A b l u, Y x = Y y) ↔
      ¬ ChordVisible (lifted A b l u) (Circuits (kernel A)) (Y ∘ project) := by
  unfold lifted
  rw [← circuitT4]
  constructor
  · exact fun h x hx y hy => h _ (projection A b l u x hx) _ (projection A b l u y hy)
  · intro h x hx y hy
    obtain ⟨s,hs,_⟩ := (unique_lift A b l u x).mp hx
    obtain ⟨t,ht,_⟩ := (unique_lift A b l u y).mp hy
    exact h _ hs _ ht

theorem slackT5a [DecidableEq E] [DecidableEq M] (Y : (E → ℝ) → O) {Q U : Finset E} (sub : Q ⊆ U) :
    Enough (fun x : original A b l u => x.val) (fun x => Y x.val) Q ↔
      Hits (chordEdge (lifted A b l u) (Circuits (kernel A)) (Y ∘ project)
        (U.image Sum.inl)) (Q.image Sum.inl) := by
  unfold lifted
  rw [← circuitT5a (image_subset_image sub)]
  constructor
  · intro h x y e
    exact h ⟨_,projection A b l u _ x.property⟩ ⟨_,projection A b l u _ y.property⟩
      (fun i hi => e _ (mem_image_of_mem Sum.inl hi))
  · intro h x y e
    obtain ⟨s,hs,_⟩ := (unique_lift A b l u _).mp x.property
    obtain ⟨t,ht,_⟩ := (unique_lift A b l u _).mp y.property
    apply h ⟨_,hs⟩ ⟨_,ht⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact e j hj

end SlackChords

namespace SlackExample
-- The original menu sees only a locked second coordinate. The varying
-- amount x and the unreportable slack s satisfy x+s=1.
open SlackChords
def coeff (_ : Unit) (i : Bool) : ℝ := if i then 0 else 1
def cap (i : Bool) : ℝ := if i then 0 else 1
def output (x : Bool → ℝ) := x false
abbrev D := original coeff 1 0 cap
abbrev L := lifted coeff 1 0 cap

theorem feasible (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (fun i : Bool => if i then 0 else s) ∈ D := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i; cases i <;> simp [hs.1]
  · intro i; cases i <;> simp [cap,hs.2]
  · intro i; simp [Fintype.sum_bool,coeff,hs.2]

theorem slack_value (z : Bool ⊕ Unit → ℝ) (hz : z ∈ L) :
    z (.inl false) + z (.inr ()) = 1 ∧ z (.inl true) = 0 := by
  obtain ⟨⟨a,c⟩,e,_⟩ := (lifted_iff coeff 1 0 cap z).mp hz
  exact ⟨by simpa [coeff,Fintype.sum_bool,project] using e (),le_antisymm (c true) (a true)⟩

theorem slack_menu :
    chordEdge L (Circuits (kernel coeff)) (output ∘ project) {Sum.inl true} ∅ ∧
    ChordVisible L (Circuits (kernel coeff)) (output ∘ project) ∧
    Enough (fun x : D => x.val) (fun x => output x.val) {false} := by
  have miss : ¬ Enough (fun x : D => x.val) (fun x => output x.val) {true} := by
    intro h
    have eq := h ⟨_,feasible 0 ⟨le_rfl,zero_le_one⟩⟩ ⟨_,feasible 1 ⟨zero_le_one,le_rfl⟩⟩
      (by intro i hi; rw [mem_singleton.mp hi]; rfl)
    exact zero_ne_one eq
  have bad := mt (slackT5a coeff 1 0 cap output (Subset.refl ({true} : Finset Bool))).mpr miss
  rw [image_singleton] at bad
  have he : chordEdge L (Circuits (kernel coeff)) (output ∘ project) {Sum.inl true} ∅ := by
    by_contra none
    apply bad
    rintro _ ⟨v,hv,vis,rfl⟩
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr
      (show supp v ∩ {Sum.inl true} ≠ ∅ from fun e => none ⟨v,hv,vis,e⟩)
    exact ⟨i,(mem_inter.mp hi).2,hi⟩
  refine ⟨he,?_,fun x y h => h false (mem_singleton_self _)⟩
  obtain ⟨v,hv,⟨x,w,c,hw,rest⟩,_⟩ := he
  change w = v at hw
  subst w
  exact ⟨x,v,c,hv,rest⟩

end SlackExample
