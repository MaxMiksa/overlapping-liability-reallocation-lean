import OverlappingLiability.StatutoryDichotomy

noncomputable section
namespace ActionCheck
open StatutoryDichotomy

/-- The argument is the first loss's share of the common payer's five. -/
def offset (t : ℝ) := cost (both 6) (both 3) (pair t (5-t)) 5 true

def receipts (t : ℝ) := (t + (6-t)) + ((5-t) + (1+t))

/-- With probability p the first loss comes first, so its share is three. -/
def expected (f : ℝ → ℝ) (p : ℝ) := p * f 3 + (1-p) * f 2

def saving (f : ℝ → ℝ) (p delta : ℝ) := expected f p - expected f (p+delta)

theorem endpoints : offset 3 = 3 ∧ offset 2 = 4 ∧
    separate 3 = 10/3 ∧ separate 2 = 11/3 ∧
    offset 2 - offset 3 = 1 ∧ separate 2 - separate 3 = 1/3 := by
  have h (t : ℝ) (ht : t ∈ ({2,3} : Set ℝ)) : offset t = 6-t :=
    KC_paths.2.2.1 t ht
  norm_num [h 3 (by simp), h 2 (by simp), KC_separate_ends.1, KC_separate_ends.2.1]

theorem fullRecovery (p delta : ℝ) :
    expected receipts p = 12 ∧ saving receipts p delta = 0 := by
  unfold saving expected receipts
  constructor <;> ring

theorem savingFormula (f : ℝ → ℝ) (p delta : ℝ) :
    saving f p delta = delta * (f 2 - f 3) := by
  unfold saving expected
  ring

theorem cashSavings (p delta : ℝ) :
    saving offset p delta = delta ∧ saving separate p delta = delta / 3 := by
  rw [savingFormula, savingFormula, endpoints.2.2.2.2.1, endpoints.2.2.2.2.2]
  constructor <;> ring

/-- Strict signs exclude indifference at either boundary. -/
theorem separation (p delta c : ℝ) :
    delta / 3 < c ∧ c < delta ↔
      0 < saving offset p delta - c ∧ saving separate p delta - c < 0 := by
  rw [(cashSavings p delta).1, (cashSavings p delta).2, sub_pos, sub_neg, and_comm]

/-- A feasible probability shift has a nonempty interval of positive costs. -/
theorem feasibleAction (p delta : ℝ) (hp : 0 ≤ p) (hd : 0 < delta) (hu : p+delta ≤ 1) :
    p ∈ Set.Icc (0 : ℝ) 1 ∧ p+delta ∈ Set.Icc (0 : ℝ) 1 ∧
    ∃ c : ℝ, 0 < c ∧ 0 < saving offset p delta - c ∧ saving separate p delta - c < 0 := by
  refine ⟨⟨hp, by linarith⟩, ⟨by linarith, hu⟩, delta / 2, by linarith,
    (separation p delta _).mp ?_⟩
  constructor <;> linarith

end ActionCheck
end
