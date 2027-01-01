import OverlappingLiability.RationalSegments

/-! Finite value queries on a single nondegenerate chord. -/

open Segments
noncomputable section
namespace ValueOracle

variable {a b : ℝ}

def NonconstantOn (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ x ∈ Set.Icc a b, ∃ y ∈ Set.Icc a b, f x ≠ f y

def tent (l r x : ℝ) : ℝ := max 0 (0 - max (l - x) (x - r))

theorem tent_continuous (l r : ℝ) : Continuous (tent l r) :=
  continuous_const.max (continuous_const.sub
    ((continuous_const.sub continuous_id).max (continuous_id.sub continuous_const)))

theorem tent_piece (l r : ℝ) : Piece (tent l r) :=
  (Piece.const 0).max ((Piece.const 0).sub
    (((Piece.const l).sub Piece.param).max (Piece.param.sub (Piece.const r))))

theorem tent_zero {l r x : ℝ} (hx : x ≤ l ∨ r ≤ x) : tent l r x = 0 := by
  unfold tent
  apply max_eq_left
  apply sub_le_self
  exact hx.elim (fun h => le_max_of_le_left (sub_nonneg.mpr h))
    (fun h => le_max_of_le_right (sub_nonneg.mpr h))

theorem tent_nonconstant {l r : ℝ} (ha : a < l) (hl : l < r) (hb : r < b) :
    NonconstantOn a b (tent l r) := by
  obtain ⟨x, hx, hy⟩ := exists_between hl
  refine ⟨l, ⟨ha.le, (hl.trans hb).le⟩, x, ⟨(ha.trans hx).le, (hy.trans hb).le⟩, ?_⟩
  rw [tent_zero (.inl le_rfl)]
  exact ne_of_lt (lt_max_of_lt_right (sub_pos.mpr
    (max_lt (sub_neg.mpr hx) (sub_neg.mpr hy))))

theorem initial_gap (hab : a < b) (Q : Finset ℝ) :
    ∃ c, a < c ∧ c ≤ b ∧ ∀ x ∈ Q, x ≤ a ∨ c ≤ x := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨b, hab, le_rfl, by simp⟩
  | @insert y Q _ ih =>
    obtain ⟨c, hc, hb, hQ⟩ := ih
    rcases le_or_gt y a with h | h
    · refine ⟨c, hc, hb, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact .inl h
      · exact hQ x hx
    · refine ⟨min c y, lt_min hc h, (min_le_left _ _).trans hb, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact .inr (min_le_right _ _)
      · exact (hQ x hx).imp_right ((min_le_left _ _).trans ·)

theorem hidden_tent (hab : a < b) (Q : Finset ℝ) :
    ∃ l r, a < l ∧ l < r ∧ r < b ∧ Continuous (tent l r) ∧ Piece (tent l r) ∧
      (∀ x ∈ Q, tent l r x = 0) ∧ NonconstantOn a b (tent l r) := by
  obtain ⟨c, hc, hb, hQ⟩ := initial_gap hab Q
  obtain ⟨l, ha, hl⟩ := exists_between hc
  obtain ⟨r, hr, hrc⟩ := exists_between hl
  exact ⟨l, r, ha, hr, hrc.trans_le hb, tent_continuous l r, tent_piece l r,
    fun x hx => tent_zero ((hQ x hx).imp (·.trans ha.le) (hrc.le.trans ·)),
    tent_nonconstant ha hr (hrc.trans_le hb)⟩

/-- Only the zero run must have a finite determining set, even allowing off-chord queries. -/
def FiniteZeroTrace (A : (ℝ → ℝ) → Bool) : Prop :=
  ∃ Q : Finset ℝ, ∀ f : ℝ → ℝ, Continuous f → Piece f →
    (∀ x ∈ Q, f x = 0) → A f = A (fun _ => 0)

def Correct (a b : ℝ) (A : (ℝ → ℝ) → Bool) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → Piece f → (A f = true ↔ NonconstantOn a b f)

theorem no_finite_value_oracle (hab : a < b) :
    ¬ ∃ A, FiniteZeroTrace A ∧ Correct a b A := by
  rintro ⟨A, ⟨Q, hQ⟩, hA⟩
  obtain ⟨l, r, _, _, _, hc, hp, hz, hn⟩ := hidden_tent hab Q
  have h := (hA _ hc hp).mpr hn
  rw [hQ _ hc hp hz] at h
  obtain ⟨_, _, _, _, hne⟩ := (hA _ continuous_const (Piece.const 0)).mp h
  exact hne rfl

/-- A strategy reads prior answers (newest first) and either stops or queries a point. -/
abbrev Strategy := List ℝ → Bool ⊕ ℝ

inductive Run (S : Strategy) (f : ℝ → ℝ) : List ℝ → Bool → Prop where
  | stop {h v} : S h = Sum.inl v → Run S f h v
  | ask {h x v} : S h = Sum.inr x → Run S f (f x :: h) v → Run S f h v

theorem Run.unique {S : Strategy} {f : ℝ → ℝ} {h : List ℝ} {v w : Bool}
    (hv : Run S f h v) (hw : Run S f h w) : v = w := by
  induction hv with
  | stop e =>
    cases hw with
    | stop d => exact Sum.inl.inj (e.symm.trans d)
    | ask d _ => cases e.symm.trans d
  | ask e _ ih =>
    cases hw with
    | stop d => cases e.symm.trans d
    | ask d rest =>
      cases Sum.inr.inj (e.symm.trans d)
      exact ih rest

theorem Run.replay_zero {S : Strategy} {h : List ℝ} {v : Bool}
    (run : Run S (fun _ => 0) h v) :
    ∃ Q : Finset ℝ, ∀ f : ℝ → ℝ, (∀ x ∈ Q, f x = 0) → Run S f h v := by
  induction run with
  | stop e => exact ⟨∅, fun _ _ => .stop e⟩
  | @ask h x v e _ ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨insert x Q, fun f hf => .ask e ?_⟩
    rw [hf x (Finset.mem_insert_self _ _)]
    exact hQ f (fun y hy => hf y (Finset.mem_insert_of_mem hy))

theorem adaptive_finite_zero_trace {S : Strategy} {A : (ℝ → ℝ) → Bool}
    (runs : ∀ f, Continuous f → Piece f → Run S f [] (A f)) : FiniteZeroTrace A := by
  obtain ⟨Q, hQ⟩ := (runs _ continuous_const (Piece.const 0)).replay_zero
  exact ⟨Q, fun f hc hp hz => (runs f hc hp).unique (hQ f hz)⟩

theorem no_adaptive_value_oracle (hab : a < b) :
    ¬ ∃ (S : Strategy) (A : (ℝ → ℝ) → Bool),
      (∀ f, Continuous f → Piece f → Run S f [] (A f)) ∧ Correct a b A := by
  rintro ⟨_, A, runs, hA⟩
  exact no_finite_value_oracle hab ⟨A, adaptive_finite_zero_trace runs, hA⟩

end ValueOracle
