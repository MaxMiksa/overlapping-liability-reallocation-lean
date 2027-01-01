import OverlappingLiability.StatutoryDichotomy

/-! The 40/60 cap-priority example, distinct from the preceding 1/6 example.
Unit indexes only the issue payer: exclusion of A is a scenario choice.
The increment is collected in cash; there is no recourse. -/
noncomputable section

namespace CapPriority

open StatutoryDichotomy

def normalized (x : ℝ) := relative (40-x) (fun _ : Unit => 60) (fun _ => 60/2) ()
def original (x : ℝ) := absolute (40-x) (fun _ : Unit => 60/100) (fun _ => 60/2) ()
def burden (add : ℝ → ℝ) (x : ℝ) := 60 + add x
def cash (add : ℝ → ℝ) (x : ℝ) := receipt 100 (40-x) (fun _ : Unit => add x)
def full (add : ℝ → ℝ) (x y : ℝ) := cash add x = 100 ∧ cash add y = 100
def incidence (add : ℝ → ℝ) (x y : ℝ) := (x+y, burden add x, burden add y)

theorem cash_balance (add : ℝ → ℝ) (x : ℝ) : cash add x = x + burden add x := by
  simp [cash, receipt, burden]
  ring

theorem normalized_increment (x : ℝ) : normalized x = min 30 (40-x) := by
  norm_num [normalized, relative]

theorem original_increment (x : ℝ) (hx : 0 ≤ x) : original x = (40-x) * (3/5) := by
  unfold original absolute
  rw [min_eq_right (by linarith)]
  ring

theorem normalized_full (x : ℝ) : cash normalized x = 100 ↔ 10 ≤ x := by
  rw [cash_balance, burden, normalized_increment]
  rcases le_total 30 (40-x) with h | h
  · rw [min_eq_left h]
    constructor <;> intro <;> linarith
  · rw [min_eq_right h]
    exact iff_of_true (by ring) (by linarith)

theorem cap_binding (x : ℝ) : normalized x = 30 ↔ x ≤ 10 := by
  rw [normalized_increment, min_eq_left_iff]
  constructor <;> intro <;> linarith

theorem original_full (x : ℝ) (hx : 0 ≤ x) : cash original x = 100 ↔ x = 40 := by
  rw [cash_balance, burden, original_increment x hx]
  constructor <;> intro <;> linarith

theorem split_cash (add : ℝ → ℝ) (W t : ℝ) :
    (cash add t, cash add (W-t)) = (t + 60 + add t, W-t + 60 + add (W-t)) ∧
    incidence add t (W-t) = (W, 60 + add t, 60 + add (W-t)) := by
  simp [cash_balance, burden, incidence, add_assoc]

theorem split_increments (W t : ℝ) (ht : 0 ≤ t) (hw : t ≤ W) :
    (normalized t, normalized (W-t)) = (min 30 (40-t), min 30 (40-(W-t))) ∧
    (original t, original (W-t)) = ((40-t)*(3/5), (40-(W-t))*(3/5)) := by
  rw [normalized_increment, normalized_increment, original_increment t ht,
    original_increment _ (sub_nonneg.mpr hw)]
  exact ⟨rfl, rfl⟩

def feasible (W t : ℝ) := 0 ≤ t ∧ t ≤ 40 ∧ 0 ≤ W-t ∧ W-t ≤ 40

theorem split_full_iff (W t : ℝ) :
    feasible W t ∧ full normalized t (W-t) ↔ max 10 (W-40) ≤ t ∧ t ≤ min 40 (W-10) := by
  simp only [feasible, full, normalized_full, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨_, a, _, b⟩, c, d⟩
    exact ⟨⟨c, by linarith⟩, a, by linarith⟩
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨⟨by linarith,c,by linarith,by linarith⟩,a,by linarith⟩

theorem split_exists_iff (W : ℝ) :
    (∃ t, feasible W t ∧ full normalized t (W-t)) ↔ 20 ≤ W ∧ W ≤ 80 := by
  simp only [split_full_iff]
  constructor
  · rintro ⟨t,h,k⟩
    obtain ⟨a,b⟩ := max_le_iff.mp h
    obtain ⟨c,d⟩ := le_min_iff.mp k
    constructor <;> linarith
  · rintro ⟨a,b⟩
    exact ⟨W/2, max_le (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩

theorem original_split_iff (W t : ℝ) (h : feasible W t) :
    full original t (W-t) ↔ W = 80 ∧ t = 40 := by
  rw [full, original_full t h.1, original_full _ h.2.2.1]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

def early (W : ℝ) := min W 40
def late (W : ℝ) := min W 80 - early W

theorem priority_payments (W : ℝ) (hw : 0 ≤ W) :
    feasible (min W 80) (early W) ∧ late W = min (W-early W) 40 := by
  unfold feasible late early
  rcases le_total W 40 with h | h
  · rw [min_eq_left h, min_eq_left (show W ≤ 80 by linarith), sub_self,
      min_eq_left (show (0:ℝ) ≤ 40 by norm_num)]
    exact ⟨⟨hw,h,le_rfl,by norm_num⟩,rfl⟩
  · rw [min_eq_right h]
    rcases le_total W 80 with k | k
    · rw [min_eq_left k, min_eq_left (show W-40 ≤ 40 by linarith)]
      exact ⟨⟨by norm_num,le_rfl,by linarith,by linarith⟩,rfl⟩
    · rw [min_eq_right k, min_eq_right (show 40 ≤ W-40 by linarith)]
      norm_num

theorem saturated (W : ℝ) (hw : 80 ≤ W) : early W = 40 ∧ late W = 40 := by
  unfold late early
  rw [min_eq_right hw, min_eq_right (show 40 ≤ W by linarith)]
  norm_num

theorem priority_original_iff (W : ℝ) (hw : 0 ≤ W) :
    full original (early W) (late W) ∧ full original (late W) (early W) ↔ 80 ≤ W := by
  have h := (priority_payments W hw).1
  have hl : 0 ≤ late W := h.2.2.1
  simp only [full, original_full _ h.1, original_full _ hl]
  constructor
  · rintro ⟨⟨a,b⟩,_⟩
    unfold late at b
    linarith [min_le_left W 80]
  · intro k
    obtain ⟨a,b⟩ := saturated W k
    exact ⟨⟨a,b⟩,b,a⟩

theorem priority_early_iff (W : ℝ) : cash normalized (early W) = 100 ↔ 10 ≤ W := by
  norm_num [normalized_full, early, le_min_iff]

theorem priority_full_iff (W : ℝ) :
    full normalized (early W) (late W) ∧ full normalized (late W) (early W) ↔ 50 ≤ W := by
  simp only [full, normalized_full, early, late]
  rcases le_total W 40 with h | h
  · rw [min_eq_left h, min_eq_left (show W ≤ 80 by linarith)]
    simp only [sub_self]
    constructor
    · rintro ⟨⟨_,k⟩,_⟩
      linarith
    · intro k
      linarith
  · rw [min_eq_right h]
    have e : 10 ≤ min W 80 - 40 ↔ 50 ≤ W := by
      rw [le_sub_iff_add_le, le_min_iff]
      constructor
      · rintro ⟨a,_⟩
        linarith
      · intro a
        constructor <;> linarith
    norm_num [e]

theorem full_incidence (x y : ℝ) (h : full normalized x y) :
    incidence normalized x y = (x+y,100-x,100-y) := by
  rw [full, cash_balance, cash_balance] at h
  obtain ⟨a,b⟩ := h
  unfold incidence
  rw [show burden normalized x = 100-x by linarith,
      show burden normalized y = 100-y by linarith]

theorem priority_incidence (W : ℝ) (hw : 50 ≤ W) :
    incidence normalized (early W) (late W) = (min W 80,60,140-min W 80) ∧
    incidence normalized (late W) (early W) = (min W 80,140-min W 80,60) := by
  obtain ⟨a,b⟩ := (priority_full_iff W).mpr hw
  rw [full_incidence _ _ a, full_incidence _ _ b]
  unfold late early
  rw [min_eq_right (show 40 ≤ W by linarith)]
  constructor <;> congr 1 <;> first | ring1 | (congr 1 <;> ring)

theorem priority_distinct_iff (W : ℝ) :
    full normalized (early W) (late W) ∧ full normalized (late W) (early W) ∧
    incidence normalized (early W) (late W) ≠ incidence normalized (late W) (early W) ↔
    50 ≤ W ∧ W < 80 := by
  rw [← and_assoc, priority_full_iff]
  refine and_congr_right fun hw => ?_
  obtain ⟨a,b⟩ := priority_incidence W hw
  rw [a,b]
  constructor
  · intro h
    by_contra! k
    rw [min_eq_right k] at h
    norm_num at h
  · intro k e
    rw [min_eq_left k.le] at e
    have eq := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    dsimp at eq
    linarith

theorem priority_49 :
    early 49 = 40 ∧ late 49 = 9 ∧ 40 - late 49 = 31 ∧
    normalized (late 49) = 30 ∧ original (late 49) = 18.6 ∧
    cash normalized (early 49) = 100 ∧ cash normalized (late 49) = 99 ∧
    cash original (early 49) = 100 ∧ cash original (late 49) = 87.6 ∧
    incidence normalized (early 49) (late 49) = (49,60,90) ∧
    incidence normalized (late 49) (early 49) = (49,90,60) ∧
    incidence original (early 49) (late 49) = (49,60,78.6) ∧
    incidence original (late 49) (early 49) = (49,78.6,60) := by
  norm_num [early, late, incidence, cash_balance, burden, normalized_increment, original, absolute]

theorem equal_split_49 :
    (49:ℝ)/2 = 24.5 ∧ feasible 49 24.5 ∧ full normalized 24.5 (49-24.5) ∧
    incidence normalized 24.5 (49-24.5) = (49,75.5,75.5) := by
  norm_num [feasible, full, cash_balance, incidence, burden, normalized_increment]

theorem original_ten_receipts (t : ℝ) (lo : 1 ≤ t) (hi : t ≤ 4) :
    let add := fun s => absolute (4-s) (fun _ : Unit => (0.6:ℝ)) (fun _ => 6/2) ()
    add t = (4-t)*0.6 ∧ add (5-t) = (t-1)*0.6 ∧
    (t + (6 + add t)) + ((5-t) + (6 + add (5-t))) = 18.8 := by
  dsimp only [absolute]
  rw [min_eq_right (by linarith : (4-t)*0.6 ≤ 6/2),
      min_eq_right (by linarith : (4-(5-t))*0.6 ≤ 6/2)]
  exact ⟨rfl,by ring,by ring⟩

end CapPriority
