import OverlappingLiability.MinimalDisclosureAndApps

namespace MinimalDisclosureAndApps.TwoSources
noncomputable section

inductive Entry where
  | c₁ | c₂ | m₁ | m₂ | d₁ | d₂

instance entryEq : DecidableEq Entry := by
  intro a b
  cases a <;> cases b <;> first
    | exact isTrue rfl
    | exact isFalse (by intro h; cases h)

open Entry

/-- Fixed totals and loss amounts. The extreme corners certify all six caps. -/
structure Book where
  C : ℝ
  M : ℝ
  D₁ : ℝ
  D₂ : ℝ
  l : ℝ
  u : ℝ
  p : ℝ
  q : ℝ
  cap : Entry → ℝ
  rWidth : l < u
  aWidth : p < q
  rRange : 0 ≤ l ∧ u ≤ C
  aRange : 0 ≤ p ∧ q ≤ M
  cCaps : C - l ≤ cap c₁ ∧ u ≤ cap c₂
  mCaps : M - p ≤ cap m₁ ∧ q ≤ cap m₂
  first : C - l + (M - p) ≤ D₁ ∧ D₁ - C - M + u + q ≤ cap d₁
  second : u + q ≤ D₂ ∧ D₂ - l - p ≤ cap d₂

variable (B : Book)

abbrev Split := Set.Icc B.l B.u × Set.Icc B.p B.q

/-- Each dedicated party pays exactly the loss left after both credits. -/
def raw (x : Split B) : Entry → ℝ
  | c₁ => B.C - x.1.val
  | c₂ => x.1.val
  | m₁ => B.M - x.2.val
  | m₂ => x.2.val
  | d₁ => B.D₁ - (B.C - x.1.val) - (B.M - x.2.val)
  | d₂ => B.D₂ - x.1.val - x.2.val

/-- No further realizable recourse: actual payments are final burdens. -/
def balances (x : Split B) : ℝ × ℝ := (raw B x d₁, raw B x d₂)

theorem ledger (x : Split B) :
    raw B x c₁ + raw B x c₂ = B.C ∧ raw B x m₁ + raw B x m₂ = B.M ∧
    raw B x c₁ + raw B x m₁ + raw B x d₁ = B.D₁ ∧
    raw B x c₂ + raw B x m₂ + raw B x d₂ = B.D₂ := by
  unfold raw
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem withinCaps (x : Split B) (e : Entry) : 0 ≤ raw B x e ∧ raw B x e ≤ B.cap e := by
  have hr := x.1.property
  have ha := x.2.property
  cases e <;> simp only [raw] <;> constructor <;>
    linarith [hr.1, hr.2, ha.1, ha.2, B.rRange, B.aRange, B.cCaps, B.mCaps, B.first, B.second]

theorem balanceFormula (x : Split B) :
    balances B x = (B.D₁ - B.C - B.M + x.1.val + x.2.val, B.D₂ - x.1.val - x.2.val) := by
  unfold balances raw
  exact Prod.ext (by dsimp; ring) rfl

theorem fixedSum (x : Split B) :
    (balances B x).1 + (balances B x).2 = B.D₁ + B.D₂ - B.C - B.M := by
  rw [balanceFormula]
  dsimp
  ring

theorem balanceEq (x y : Split B) :
    balances B x = balances B y ↔ x.1.val + x.2.val = y.1.val + y.2.val := by
  rw [balanceFormula, balanceFormula, Prod.mk.injEq]
  constructor
  · rintro ⟨h, _⟩
    linarith
  · intro h
    constructor <;> linarith

def base : Split B := (⟨B.l, le_rfl, B.rWidth.le⟩, ⟨B.p, le_rfl, B.aWidth.le⟩)
def moveC : Split B := (⟨B.u, B.rWidth.le, le_rfl⟩, (base B).2)
def moveM : Split B := ((base B).1, ⟨B.q, B.aWidth.le, le_rfl⟩)

theorem bothChange (x y : Split B) (h : x.1.val + x.2.val ≠ y.1.val + y.2.val) :
    (balances B x).1 ≠ (balances B y).1 ∧ (balances B x).2 ≠ (balances B y).2 := by
  rw [balanceFormula, balanceFormula]
  dsimp
  constructor <;> intro he <;> apply h <;> linarith

def sources : Finset Entry := {c₁, c₂, m₁, m₂}
def expanded : Finset Entry := insert d₁ (insert d₂ sources)

theorem sourceEnoughIff (Q : Finset Entry) (hq : Q ⊆ sources) :
    Enough (raw B) (balances B) Q ↔ (c₁ ∈ Q ∨ c₂ ∈ Q) ∧ (m₁ ∈ Q ∨ m₂ ∈ Q) := by
  constructor
  · intro h
    constructor
    · by_contra hn
      have bad := h (base B) (moveC B) (by
        intro e he
        have hs := hq he
        cases e <;> simp_all only [sources, Finset.mem_insert, Finset.mem_singleton,
          reduceCtorEq, or_self, not_or, raw, moveC])
      exact (bothChange B (base B) (moveC B) (by
        dsimp [moveC, base]
        linarith [B.rWidth])).1 (congrArg Prod.fst bad)
    · by_contra hn
      have bad := h (base B) (moveM B) (by
        intro e he
        have hs := hq he
        cases e <;> simp_all only [sources, Finset.mem_insert, Finset.mem_singleton,
          reduceCtorEq, or_self, not_or, raw, moveM])
      exact (bothChange B (base B) (moveM B) (by
        dsimp [moveM, base]
        linarith [B.aWidth])).1 (congrArg Prod.fst bad)
  · rintro ⟨hc, hm⟩ x y same
    apply (balanceEq B x y).2
    apply congrArg₂ (· + ·)
    · rcases hc with h | h
      · exact sub_right_inj.mp (same c₁ h : B.C - x.1.val = B.C - y.1.val)
      · exact same c₂ h
    · rcases hm with h | h
      · exact sub_right_inj.mp (same m₁ h : B.M - x.2.val = B.M - y.2.val)
      · exact same m₂ h

def sizes (menu : Finset Entry) : Set ℕ :=
  {n | ∃ Q ⊆ menu, Enough (raw B) (balances B) Q ∧ Q.card = n}

theorem sourceMinimum : IsLeast (sizes B sources) 2 := by
  constructor
  · have hs : ({c₂, m₂} : Finset Entry) ⊆ sources := by decide
    exact ⟨_, hs, (sourceEnoughIff B _ hs).2 (by simp), by decide⟩
  · rintro n ⟨Q, hq, h, rfl⟩
    obtain ⟨hc, hm⟩ := (sourceEnoughIff B Q hq).1 h
    have pair (i j : Entry) (hi : i ∈ Q) (hj : j ∈ Q) (ne : i ≠ j) : 2 ≤ Q.card := by
      have sub : ({i, j} : Finset Entry) ⊆ Q := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact hi
        · exact hj
      simpa [ne] using Finset.card_le_card sub
    rcases hc with hc | hc <;> rcases hm with hm | hm <;> exact pair _ _ hc hm (by decide)

theorem eitherDedicated (e : Entry) (he : e = d₁ ∨ e = d₂) :
    Enough (raw B) (balances B) {e} := by
  intro x y same
  have h := same e (Finset.mem_singleton_self e)
  apply (balanceEq B x y).2
  rcases he with rfl | rfl <;> simp only [raw] at h <;> linarith

theorem emptyFails : ¬ Enough (raw B) (balances B) ∅ := by
  intro h
  have bad := (balanceEq B (base B) (moveC B)).1 (h _ _ (by simp))
  dsimp [base, moveC] at bad
  linarith [B.rWidth]

theorem dedicatedMinimum (menu : Finset Entry) (hm : d₁ ∈ menu ∨ d₂ ∈ menu) :
    IsLeast (sizes B menu) 1 := by
  constructor
  · rcases hm with h | h
    · exact ⟨{d₁}, Finset.singleton_subset_iff.mpr h, eitherDedicated B _ (.inl rfl), by simp⟩
    · exact ⟨{d₂}, Finset.singleton_subset_iff.mpr h, eitherDedicated B _ (.inr rfl), by simp⟩
  · rintro n ⟨Q, _, h, rfl⟩
    apply Finset.card_pos.mpr
    exact Finset.nonempty_iff_ne_empty.mpr fun eq => emptyFails B (eq ▸ h)

theorem expandedMinimum : IsLeast (sizes B expanded) 1 :=
  dedicatedMinimum B expanded (by simp [expanded])

end
end MinimalDisclosureAndApps.TwoSources
