import OverlappingLiability.ClearingAndReallocation

noncomputable section
namespace ClearingAndReallocation.Feedback

/-- Feasible joint states, in manuscript order (p,r). -/
def jointStates : Set (Guess × Guess) :=
  {z | Fixed z.2 ∧ ∃ hr : 0 ≤ z.2, z.1 = payment hr}

def paymentImage : Set Guess := Prod.fst '' jointStates

def issuerPayment (a : ℝ) : Guess := ![0, 0, a]

theorem fixed_payment {r : Guess} (h : Fixed r) (hr : 0 ≤ r) :
    payment hr = issuerPayment (r 0 + r 1) := by
  obtain ⟨_, he⟩ := h
  have hf : ![first r, second r, (0 : ℝ)] = r := (formula hr).symm.trans he
  have hs : first r = r 0 := congrFun hf 0
  have ht : second r = r 1 := congrFun hf 1
  obtain ⟨a, _, _, b, _, _, _, c, _⟩ := external hr
  rw [all_paid]
  funext i
  change nominal (book hr).L i = _
  rw [(book hr).rows]
  simp only [Fintype.sum_unique, Book.d]
  fin_cases i <;> simp [book, W, paid, issuerPayment, max_eq_left (neg_nonpos.mpr a),
    max_eq_left (neg_nonpos.mpr b), max_eq_right (sub_nonneg.mpr c)]
  unfold last
  linarith

theorem joint_of_fixed {r : Guess} (h : Fixed r) :
    (issuerPayment (r 0 + r 1), r) ∈ jointStates :=
  ⟨h, (triangle.mp h).1, (fixed_payment h (triangle.mp h).1).symm⟩

theorem diagonal_joint {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (issuerPayment a, ![a / 2, a / 2, 0]) ∈ jointStates := by
  have h : Fixed ![a / 2, a / 2, 0] := by
    apply triangle.mpr
    have hn : 0 ≤ a := ha.1
    have hu : a ≤ 1 := ha.2
    refine ⟨?_, rfl, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp <;> linarith
    all_goals
      simp
      linarith
  simpa using joint_of_fixed h

theorem payment_image_eq :
    paymentImage = {p | ∃ a ∈ Set.Icc (0 : ℝ) 1, p = issuerPayment a} := by
  ext p
  constructor
  · rintro ⟨⟨q, r⟩, ⟨h, hr, hq⟩, rfl⟩
    refine ⟨r 0 + r 1, ⟨add_nonneg (hr 0) (hr 1), (triangle.mp h).2.2.2.2⟩, ?_⟩
    exact hq.trans (fixed_payment h hr)
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, diagonal_joint ha, rfl⟩

theorem issuerPayment_le_iff {a b : ℝ} : issuerPayment a ≤ issuerPayment b ↔ a ≤ b := by
  refine ⟨fun h => h 2, fun h i => ?_⟩
  fin_cases i <;> simp [issuerPayment, h]

theorem payment_coordinates {p : Guess} (hp : p ∈ paymentImage) :
    p 2 ∈ Set.Icc (0 : ℝ) 1 ∧ issuerPayment (p 2) = p := by
  rw [payment_image_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hp
  exact ⟨ha, rfl⟩

def paymentOrderIso : paymentImage ≃o Set.Icc (0 : ℝ) 1 where
  toFun p := ⟨p.val 2, (payment_coordinates p.property).1⟩
  invFun a := ⟨issuerPayment a, _, diagonal_joint a.property, rfl⟩
  left_inv p := Subtype.ext (payment_coordinates p.property).2
  right_inv _ := rfl
  map_rel_iff' := by
    intro p q
    change p.val 2 ≤ q.val 2 ↔ p.val ≤ q.val
    rw [← issuerPayment_le_iff, (payment_coordinates p.property).2,
      (payment_coordinates q.property).2]

/-- Bounds are taken inside the payment image, including for the empty subset. -/
theorem payment_complete_chain :
    (∀ p q : paymentImage, p ≤ q ∨ q ≤ p) ∧
    ∀ S : Set paymentImage, (∃ p, IsLUB S p) ∧ (∃ q, IsGLB S q) := by
  let e := paymentOrderIso
  haveI : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  constructor
  · intro p q
    exact (le_total (e p) (e q)).imp e.le_iff_le.mp e.le_iff_le.mp
  · intro S
    exact ⟨⟨_, e.isLUB_image.mp (isLUB_sSup (e '' S))⟩,
      ⟨_, e.isGLB_image.mp (isGLB_sInf (e '' S))⟩⟩

theorem joint_no_upper :
    (issuerPayment (3/4), axisA) ∈ jointStates ∧
    (issuerPayment (3/4), axisC) ∈ jointStates ∧
    ¬ ∃ z ∈ jointStates, (issuerPayment (3/4), axisA) ≤ z ∧
      (issuerPayment (3/4), axisC) ≤ z := by
  obtain ⟨ha, hc, hn⟩ := no_upper
  refine ⟨?_, ?_, ?_⟩
  · simpa [axisA] using joint_of_fixed ha
  · simpa [axisC] using joint_of_fixed hc
  · rintro ⟨z, hz, a, c⟩
    exact hn ⟨z.2, hz.1, a.2, c.2⟩

end ClearingAndReallocation.Feedback
