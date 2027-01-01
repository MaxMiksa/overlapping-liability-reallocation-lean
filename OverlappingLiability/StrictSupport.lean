import OverlappingLiability.AbsorptionAndStability

open Matrix Finset
noncomputable section
namespace Absorption
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev J (u : I → ℝ) := {i : I // 0 < u i}

/-- The principal default matrix, with no padding coordinates. -/
def restricted (P : I → I → ℝ) (u : I → ℝ) : Matrix (J u) (J u) ℝ :=
  1 - Matrix.of (fun i j => P i.val j.val)

def extend (u : I → ℝ) (x : J u → ℝ) (i : I) : ℝ :=
  if h : 0 < u i then x ⟨i,h⟩ else 0

variable {P : I → I → ℝ} {u : I → ℝ}

omit [Fintype I] [DecidableEq I] in
theorem extend_injective : Function.Injective (extend u) := by
  intro x y h
  ext i
  simpa [extend,i.property] using congrFun h i.val

theorem extend_mul (x : J u → ℝ) :
    block P u *ᵥ extend u x = extend u (restricted P u *ᵥ x) := by
  ext i
  rw [block_apply]
  by_cases hi : 0 < u i
  · have hs := Fintype.sum_subtype_add_sum_subtype (fun j => 0 < u j)
      (fun j => P i j * extend u x j)
    have hz : (∑ j : {j // ¬ 0 < u j}, P i j.val * extend u x j.val) = 0 :=
      sum_eq_zero fun j _ => by simp [extend,j.property]
    rw [hz,add_zero] at hs
    rw [if_pos hi, ← hs, restricted,sub_mulVec,one_mulVec]
    simp [extend,hi,Matrix.mulVec,dotProduct]
    exact sum_congr rfl fun j _ => if_pos j.property
  · simp [extend,hi]

theorem restricted_equiv : IsUnit (restricted P u) ↔ IsUnit (block P u) := by
  rw [← mulVec_injective_iff_isUnit, ← mulVec_injective_iff_isUnit]
  constructor
  · intro hi x y h
    let z := x-y
    have he : block P u *ᵥ z = 0 := by rw [show z = x-y from rfl,mulVec_sub,h,sub_self]
    let w := fun j : J u => z j.val
    have ez : extend u w = z := by
      ext i
      by_cases hp : 0 < u i
      · simp [extend,hp,w]
      · have hh := congrFun he i
        rw [block_apply,if_neg hp,sub_zero,Pi.zero_apply] at hh
        simp [extend,hp,hh]
    rw [← ez,extend_mul] at he
    have hn : extend u (0 : J u → ℝ) = 0 := by
      ext i
      by_cases hp : 0 < u i <;> simp [extend,hp]
    have hw : w = 0 := hi ((extend_injective (he.trans hn.symm)).trans (mulVec_zero _).symm)
    exact sub_eq_zero.mp (show z = 0 by rw [← ez, hw, hn])
  · intro hi x y h
    apply extend_injective
    apply hi
    rw [extend_mul,extend_mul,h]

theorem default_block_iff : IsUnit (restricted P u)ᵀ ↔ IsUnit (principal P u) := by
  rw [isUnit_transpose,restricted_equiv,principal_equiv]

theorem lemma31 (P : I → I → ℝ) {c q : I → ℝ} (d : Data P c q) :
    ∃ u, Root P c q u ∧ (∀ v, Root P c q v → u ≤ v) ∧
        IsUnit (restricted P u)ᵀ := by
  obtain ⟨v,r,h⟩ := least_exists d
  exact ⟨v,r,h,(isUnit_transpose _).mpr (restricted_equiv.mpr (nonsingular d r h))⟩

end Absorption
