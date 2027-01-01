import OverlappingLiability.AbsorptionAndStability
import OverlappingLiability.RationalSegments
open Finset Matrix Absorption
open scoped Classical
noncomputable section
namespace Segments

variable {I : Type} [Fintype I] [DecidableEq I]
variable {P : I → I → ℝ} {c q u : I → ℝ}

def flags (A : Finset I) (i : I) : ℝ := if i ∈ A then 1 else 0

def support (x : I → ℝ) : Finset I := univ.filter fun i => 0 < x i

omit [DecidableEq I] in
theorem support_iff {A : Finset I} :
    support u = A ↔ ∀ i, 0 < u i ↔ i ∈ A := by
  simp [support,Finset.ext_iff]

theorem active_support (P : I → I → ℝ) (x : I → ℝ) :
    block P (flags (support x)) = block P x := by
  ext i j
  by_cases h : 0 < x i <;> simp [block,active,flags,support,h]

def candidate (P : I → I → ℝ) (q : I → ℝ) (A : Finset I) :=
  mask (flags A) (((block P (flags A))ᵀ)⁻¹ *ᵥ q)

theorem candidate_complete (r : Root P c q u) (h : IsUnit (block P u)) :
    candidate P q (support u) = u := by
  let w := q + incoming P u
  have hw : ∀ i, 0 < u i → w i = u i := fun i hi => root_pos r hi
  have hm : mask (flags (support u)) w = u := by
    ext i
    by_cases hi : 0 < u i
    · simp [mask,flags,support,hi,hw i hi]
    · have hz := le_antisymm (le_of_not_gt hi) (r.nn i)
      simp [mask,flags,support,hz]
  have he : (block P u)ᵀ *ᵥ w = q := by
    rw [block,transpose_sub,transpose_one,sub_mulVec,one_mulVec]
    have hj : (active P u)ᵀ *ᵥ w = incoming P u := by
      ext i
      apply sum_congr rfl
      intro j _
      by_cases hk : 0 < u j
      · simp [active,hk,hw j hk]
      · have hz := le_antisymm (le_of_not_gt hk) (r.nn j)
        simp [active,hz]
    rw [hj]
    exact add_sub_cancel_right _ _
  have inv : ((block P u)ᵀ)⁻¹ *ᵥ q = w := by
    rw [← he,mulVec_mulVec,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp
      ((isUnit_transpose _).mpr h)),one_mulVec]
  rw [candidate,active_support,inv,hm]

def Pass (P : I → I → ℝ) (c q : I → ℝ) (A : Finset I) :=
  IsUnit (block P (flags A)) ∧ support (candidate P q A) = A ∧
    Root P c q (candidate P q A)

theorem pass_iff (d : Data P c q) (r : Root P c q u) (hl : ∀ x, Root P c q x → u ≤ x)
    (A : Finset I) : Pass P c q A ↔ A = support u := by
  constructor
  · rintro ⟨h,ha,hr⟩
    have hi : IsUnit (block P (candidate P q A)) := by
      rw [← active_support,ha]
      exact h
    have he := le_antisymm ((certificate d hr).mp hi u r) (hl _ hr)
    exact ha.symm.trans (congrArg support he)
  · rintro rfl
    have h := nonsingular d r hl
    unfold Pass
    rw [active_support,candidate_complete r h]
    exact ⟨h,rfl,r⟩

def selectRoot (P : I → I → ℝ) (c q : I → ℝ) (i : I) :=
  ∑ A : Finset I, if Pass P c q A then candidate P q A i else 0

theorem select_correct (d : Data P c q) : Root P c q (selectRoot P c q) ∧
    ∀ v, Root P c q v → selectRoot P c q ≤ v := by
  obtain ⟨u,r,hl⟩ := least_exists d
  have he : selectRoot P c q = u := by
    ext i
    simp [selectRoot,pass_iff d r hl,candidate_complete r (nonsingular d r hl)]
  rw [he]
  exact ⟨r,hl⟩

variable {F : ℝ → I → I → ℝ} {x y z : ℝ → I → ℝ}

omit [Fintype I] in
theorem pieceBlock (h : ∀ i j, Piece (fun t => F t i j))
    (hu : ∀ i, Piece (fun t => x t i)) (i j : I) :
    Piece (fun t => block (F t) (x t) i j) := by
  simp only [block, Matrix.sub_apply,active, Matrix.of_apply]
  exact (Piece.const _).sub ((hu i).positive.branch (h i j) (Piece.const _))

theorem pieceCandidate (h : ∀ i j, Piece (fun t => F t i j))
    (hq : ∀ i, Piece (fun t => x t i)) (A : Finset I) (i : I) :
    Piece (fun t => candidate (F t) (x t) A i) := by
  unfold candidate mask
  by_cases hi : 0 < flags A i
  · simp only [if_pos hi,Matrix.mulVec,dotProduct]
    apply Piece.sum
    intro j
    apply Piece.mul _ (hq j)
    apply Piece.inverse
    exact fun k l => pieceBlock h (x:=fun _ => flags A) (fun _ => Piece.const _) l k
  · simp only [if_neg hi]
    exact Piece.const _

omit [DecidableEq I] in
theorem Root_iff : Root P c q u ↔ (∀ i, 0 ≤ u i) ∧ (∀ i, u i ≤ c i) ∧
    ∀ i, u i = max 0 (q i + incoming P u i) :=
  ⟨fun r => ⟨r.nn,r.cap,r.eqn⟩,fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

omit [DecidableEq I] in
theorem testRoot (h : ∀ i j, Piece (fun t => F t i j))
    (hx : ∀ i, Piece (fun t => x t i)) (hy : ∀ i, Piece (fun t => y t i))
    (hz : ∀ i, Piece (fun t => z t i)) :
    Test (fun t => Root (F t) (x t) (y t) (z t)) := by
  simp only [Root_iff]
  exact (Test.all fun i => (Piece.const _).le (hz i)).and
    ((Test.all fun i => (hz i).le (hx i)).and
      (Test.all fun i => (hz i).eq ((Piece.const _).max
        ((hy i).add (Piece.sum univ fun j => (h j i).mul (hz j))))))

theorem pieceRoot (h : ∀ i j, Piece (fun t => F t i j))
    (hx : ∀ i, Piece (fun t => x t i)) (hy : ∀ i, Piece (fun t => y t i)) (i : I) :
    Piece (fun t => selectRoot (F t) (x t) (y t) i) := by
  unfold selectRoot
  apply Piece.sum
  intro A
  have hv := pieceCandidate h hy A
  refine Test.branch ?_ (hv i) (Piece.const _)
  simp only [Pass,support_iff,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  apply Test.and
  · exact ((Piece.det (A:=fun t => block (F t) (flags A))
      (pieceBlock h (fun _ => Piece.const _))).eq (Piece.const 0)).not
  apply Test.and _ (testRoot h hx hy hv)
  apply Test.all
  intro j
  by_cases hj : j ∈ A
  · simpa only [hj,iff_true] using (hv j).positive
  · simpa only [hj,iff_false] using (hv j).positive.not

theorem pieceH (h : ∀ i j, Piece (fun t => F t i j))
    (hu : ∀ i, Piece (fun t => x t i)) (i k : I) :
    Piece (fun t => H (F t) (x t) i k) := by
  unfold H Matrix.mulVec dotProduct
  apply Piece.sum
  intro j
  apply (Piece.inverse (pieceBlock h hu) i j).mul
  exact (hu j).positive.branch (Piece.const _) (Piece.const _)

omit [DecidableEq I] in
theorem pieceNet (h : ∀ i j, Piece (fun t => F t i j))
    (hb : ∀ i, Piece (fun t => x t i)) (hu : ∀ i, Piece (fun t => y t i)) (i : I) :
    Piece (fun t => net (F t) (x t) (y t) i) := by
  unfold net incoming
  exact ((hb i).add (Piece.sum univ fun j => (h j i).mul (hu j))).sub (hu i)

omit [DecidableEq I] in
theorem common_refinement {a : ℝ → I → ℝ} (h : ∀ i, Piece fun t => a t i) (l r : ℝ) :
    ∃ D : Finset ℝ, l ∈ D ∧ r ∈ D ∧ ∀ s : Set ℝ, IsPreconnected s → Avoids s D →
      ∀ i, (∃ f, Represents f (fun t => a t i) s) ∧
      ((∀ t ∈ s, a t i = 0) ∨ (∀ t ∈ s, 0 < a t i) ∨ (∀ t ∈ s, a t i < 0)) := by
  choose B R hb using fun i => h i
  choose C hc using fun i => (h i).positive
  choose E he using fun i => (h i).lt (Piece.const 0)
  refine ⟨{l,r} ∪ (univ.biUnion fun i => B i ∪ (C i ∪ E i)),by simp,by simp,
    fun s hs hd i => ?_⟩
  have hi : Avoids s (B i ∪ (C i ∪ E i)) := fun t ht hit =>
    hd.right t ht (mem_biUnion.mpr ⟨i,mem_univ _,hit⟩)
  obtain ⟨f,_,hf⟩ := hb i s hs hi.left
  refine ⟨⟨f,hf⟩,?_⟩
  rcases hc i s hs hi.right.left with pos|np
  · exact Or.inr (Or.inl pos)
  rcases he i s hs hi.right.right with neg|nn
  · exact Or.inr (Or.inr neg)
  exact Or.inl fun t ht => le_antisymm (le_of_not_gt (np t ht)) (le_of_not_gt (nn t ht))

end Segments
