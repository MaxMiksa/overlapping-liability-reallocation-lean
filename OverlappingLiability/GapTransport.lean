import OverlappingLiability.GapBooks
import OverlappingLiability.PullbackAndConfluence

/-! The full fixed-margin transport instance for the six-cycle and n squares. -/
noncomputable section
namespace GapTransport
open GapBooks ApplicationBooks
open PullbackAndConfluence (Slice balanced marginEquiv)
open MinimalDisclosureAndApps (Enough)

variable {n : ℕ}

def mainCap : Fin 4 → Fin 2 → ℝ :=
  ![![0,0], ![3,3], ![6,0], ![0,6]]

def upper : Field n → ℝ
  | (i, none) => stack ![0,0,6,6] (fun _ _ => 0) i
  | (i, some k) => GapBooks.join mainCap (fun _ _ _ => 1) i k

def wealth : Row n → ℝ := stack ![0,5,6,6] (fun _ _ => 1)

def demand : Option (Item n) → ℝ
  | none => 5
  | some (.inl _) => 6
  | some (.inr _) => 1

def origin : Field n → ℝ := table (n := n) (fun _ => ⟨0, by simp⟩)

abbrev domain (n : ℕ) :=
  Slice (balanced (Row n) (Option (Item n))) origin 0 upper

theorem rows (x : State n) (i : Row n) :
    ∑ k, table x (i,k) = wealth i := (totals x i).2

theorem cols (x : State n) (k : Option (Item n)) :
    ∑ i, table x (i,k) = demand k := by
  cases k with
  | none =>
    simp [GapBooks.slack, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fin.sum_univ_four, stack, demand]
  | some k =>
    simp only [table, ledger, combine, col_sum]
    rcases k with k|⟨j,k⟩
    · change ∑ i, (six (x none)).x i k = 6
      rw [Fin.sum_univ_four]
      fin_cases k
      · change 0 + time (x none) + (6 - time (x none)) + 0 = 6
        ring
      · change 0 + (5 - time (x none)) + 0 + (6 - (5 - time (x none))) = 6
        ring
    · fin_cases k <;> norm_num [square, Fin.sum_univ_two, demand]

theorem mem_iff (y : Field n → ℝ) :
    y ∈ domain n ↔
      ((∀ i, ∑ k, y (i,k) = wealth i) ∧ (∀ k, ∑ i, y (i,k) = demand k)) ∧
      0 ≤ y ∧ y ≤ upper := by
  simp only [domain, Slice, Set.mem_setOf_eq, marginEquiv, origin, rows, cols]

theorem table_mem (x : State n) : table x ∈ domain n := by
  refine (mem_iff _).mpr ⟨⟨rows x, cols x⟩, ?_, ?_⟩
  · rintro ⟨i,_|k⟩
    · exact (totals x i).1
    · exact (ledger x).hx i k
  · obtain ⟨a,b⟩ := time_range (x none)
    rintro ⟨i,_|k⟩
    · rw [GapBooks.slack]
      rcases i with i|⟨j,i⟩
      · fin_cases i <;> norm_num [upper, stack] <;> linarith
      · exact le_rfl
    · rcases i with i|⟨j,i⟩ <;> rcases k with k|⟨l,k⟩
      · fin_cases i <;> fin_cases k <;>
          norm_num [upper, table, ledger, combine, GapBooks.join, six, book, crossed,
            mainCap] <;> linarith
      · exact le_rfl
      · exact le_rfl
      · simp only [upper, table, ledger, combine, GapBooks.join, square]
        split
        · split
          · exact (x (some j)).property.2
          · linarith [(x (some j)).property.1]
        · exact le_rfl

theorem recoverMain (a : Fin 4 → Fin 2 → ℝ)
    (bound : ∀ i k, 0 ≤ a i k ∧ a i k ≤ mainCap i k)
    (row : ∑ k, a 1 k = 5) (col : ∀ k, ∑ i, a i k = 6) :
    ∃ s : Rate, a = (six s).x := by
  have zero (i k) (h : mainCap i k = 0) : a i k = 0 :=
    le_antisymm ((bound i k).2.trans_eq h) (bound i k).1
  have z₀ := zero 0 0 rfl
  have z₁ := zero 0 1 rfl
  have z₂ := zero 2 1 rfl
  have z₃ := zero 3 0 rfl
  have c₀ := col 0
  have c₁ := col 1
  rw [Fin.sum_univ_two] at row
  simp only [Fin.sum_univ_four, z₀, z₁, z₂, z₃] at c₀ c₁
  have b₀ : a 1 0 ≤ 3 := (bound 1 0).2
  have b₁ : a 1 1 ≤ 3 := (bound 1 1).2
  refine ⟨⟨a 1 0 - 2, by constructor <;> linarith⟩, ?_⟩
  funext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [six, book, crossed, time] <;> linarith!

theorem recoverSquare (b : Fin 2 → Fin 2 → ℝ)
    (bound : 0 ≤ b 0 0 ∧ b 0 0 ≤ 1)
    (row : ∀ i, ∑ k, b i k = 1) (col : ∀ k, ∑ i, b i k = 1) :
    ∃ s : Rate, b = (square s).x := by
  refine ⟨⟨b 0 0,bound⟩, ?_⟩
  simp only [Fin.sum_univ_two] at row col
  funext i k
  fin_cases i <;> fin_cases k <;> norm_num [square] <;>
    linarith [row 0, row 1, col 0]

theorem range_table (n : ℕ) : Set.range (@table n) = domain n := by
  ext y
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨x,rfl⟩
    exact table_mem x
  obtain ⟨⟨hr,hc⟩,hl,hu⟩ := (mem_iff _).mp hy
  have zero (e) (h : upper e = 0) : y e = 0 :=
    le_antisymm ((hu e).trans_eq h) (hl e)
  let a := fun i k => y (.inl i, some (.inl k))
  let b := fun j i k => y (.inr (j,i), some (.inr (j,k)))
  have block (i k) : y (i, some k) = GapBooks.join a b i k := by
    rcases i with i|⟨j,i⟩ <;> rcases k with k|⟨l,k⟩
    · rfl
    · exact zero _ rfl
    · exact zero _ rfl
    · by_cases h : j = l
      · subst l
        simp [GapBooks.join, b]
      · simp only [GapBooks.join, if_neg h]
        apply zero
        simp [upper, GapBooks.join, h]
  have row (i) (h : upper (i,none) = 0) :
      stack (fun l => ∑ k, a l k) (fun j l => ∑ k, b j l k) i = wealth i := by
    simpa only [Fintype.sum_option, zero _ h, zero_add, block, row_sum] using hr i
  have col (k) := hc (some k)
  simp only [block, col_sum] at col
  obtain ⟨s,hs⟩ := recoverMain a (fun i k =>
    ⟨hl (.inl i,some (.inl k)),hu (.inl i,some (.inl k))⟩)
    (row (.inl 1) rfl) (fun k => col (.inl k))
  have sq (j : Fin n) : ∃ t : Rate, b j = (square t).x := by
    have cap := hu (.inr (j,0),some (.inr (j,0)))
    simp only [upper, GapBooks.join, if_true] at cap
    exact recoverSquare (b j) ⟨hl (.inr (j,0),some (.inr (j,0))),cap⟩
      (fun i => row (.inr (j,i)) rfl) (fun k => col (.inr (j,k)))
  choose t ht using sq
  let x : State n := fun j => match j with
    | none => s
    | some l => t l
  have realCell (i k) : table x (i,some k) = y (i,some k) := by
    rw [block, hs, funext ht]
    rfl
  refine ⟨x, ?_⟩
  funext ⟨i,k⟩
  cases k with
  | some k => exact realCell i k
  | none =>
    have h := (rows x i).trans (hr i).symm
    simp only [Fintype.sum_option, realCell] at h
    exact add_right_cancel h

/-- The inverse reads the unique parameters of a feasible lifted ledger. -/
def parametrization (n : ℕ) : State n ≃ domain n :=
  Equiv.ofBijective (fun x => ⟨table x, table_mem x⟩) (by
    constructor
    · intro x y h
      exact (full_eq x y).mp (congrArg Subtype.val h)
    · intro y
      obtain ⟨x,hx⟩ := (show y.val ∈ Set.range (@table n) by
        rw [range_table]
        exact y.property)
      exact ⟨x, Subtype.ext hx⟩)

def bookAt (y : domain n) := ledger ((parametrization n).symm y)

theorem table_decode (y : domain n) :
    table ((parametrization n).symm y) = y.val :=
  congrArg Subtype.val ((parametrization n).apply_symm_apply y)

theorem cashAt (y : domain n) :
    (bookAt y).network.Root 0 ∧ ∀ p, (bookAt y).network.Root p →
      (bookAt y).network.burden p = net ((parametrization n).symm y) :=
  cash _

/-- Counts allow every raw field, including constant and unused-cash cells. -/
def counts {Z : Type} (Y : domain n → Z) : Set ℕ :=
  {c | ∃ Q : Finset (Field n), Enough (fun y : domain n => y.val) Y Q ∧ Q.card = c}

theorem counts_eq {Z : Type} (Y : domain n → Z) :
    counts Y = {c | ∃ Q : Finset (Field n),
      Enough table (fun x => Y (parametrization n x)) Q ∧ Q.card = c} := by
  ext c
  constructor
  · rintro ⟨Q,h,hc⟩
    exact ⟨Q, fun x y => h (parametrization n x) (parametrization n y), hc⟩
  · rintro ⟨Q,h,hc⟩
    refine ⟨Q, ?_, hc⟩
    intro u v
    obtain ⟨x,rfl⟩ := (parametrization n).surjective u
    obtain ⟨y,rfl⟩ := (parametrization n).surjective v
    exact h x y

theorem table_min (n : ℕ) : IsLeast (counts (id : domain n → domain n)) (n+1) := by
  rw [counts_eq]
  have e (Q : Finset (Field n)) :
      Enough table (fun x => id (parametrization n x)) Q ↔ Enough table table Q := by
    simp only [Enough, id_eq, Equiv.apply_eq_iff_eq, full_eq]
  simp only [e]
  exact GapBooks.table_min n

theorem burden_min (n : ℕ) (p : domain n → Row n → ℝ)
    (hp : ∀ y, (bookAt y).network.Root (p y)) :
    IsLeast (counts (fun y => (bookAt y).network.burden (p y))) 1 := by
  rw [counts_eq]
  have e : (fun x => (bookAt (parametrization n x)).network.burden
      (p (parametrization n x))) = net := by
    funext x
    rw [(cashAt _).2 _ (hp _), Equiv.symm_apply_apply]
  rw [e]
  exact GapBooks.net_min n

theorem arbitrary_gap (n : ℕ) :
    (∀ y : domain n, (bookAt y).network.Root 0) ∧
    IsLeast (counts (id : domain n → domain n)) (n+1) ∧
    IsLeast (counts (fun y : domain n => (bookAt y).network.burden 0)) 1 :=
  ⟨fun y => (cashAt y).1, table_min n, burden_min n (fun _ => 0) fun y => (cashAt y).1⟩

theorem six_only :
    IsLeast (counts (id : domain 0 → domain 0)) 1 ∧
    IsLeast (counts (fun y : domain 0 => (bookAt y).network.burden 0)) 1 :=
  (arbitrary_gap 0).2

theorem one_square :
    IsLeast (counts (id : domain 1 → domain 1)) 2 ∧
    IsLeast (counts (fun y : domain 1 => (bookAt y).network.burden 0)) 1 :=
  (arbitrary_gap 1).2

end GapTransport
