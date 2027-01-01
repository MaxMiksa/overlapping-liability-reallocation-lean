import OverlappingLiability.PullbackAndConfluence
import OverlappingLiability.MinimalDisclosureAndApps

open Set Finset
open scoped Classical
noncomputable section
namespace PullbackAndConfluence

variable {E : Type} {O : Type*}

/-- Visibility by observations, including at endpoints. No topology on O. -/
def ChordVisible (D C : Set (E → ℝ)) (Y : (E → ℝ) → O) :=
  ∃ x v b, v ∈ C ∧ Chord D x v b ∧
    ∃ s ∈ Set.Icc 0 b, ∃ t ∈ Set.Icc 0 b, Y (ray x v s) ≠ Y (ray x v t)

theorem chord_constant {D C : Set (E → ℝ)} {Y : (E → ℝ) → O}
    (h : ∀ x ∈ D, ∀ y ∈ D, Y x = Y y) : ¬ ChordVisible D C Y := by
  rintro ⟨x,v,b,_,hc,s,hs,t,ht,ne⟩
  exact ne (h _ (hc.2 s hs) _ (hc.2 t ht))

theorem ray_disagrees {x v : E → ℝ} {s t : ℝ} (ne : s ≠ t) (i : E) :
    ray x v s i ≠ ray x v t i ↔ v i ≠ 0 := by
  simp only [ray,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ne_eq,add_right_inj]
  exact not_congr ⟨fun h => (mul_eq_zero.mp (by rw [sub_mul,h,sub_self] :
    (s-t)*v i = 0)).resolve_left (sub_ne_zero.mpr ne),fun h => by rw [h,mul_zero,mul_zero]⟩

end PullbackAndConfluence
