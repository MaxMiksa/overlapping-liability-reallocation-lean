import OverlappingLiability.ApplicationBooks
import OverlappingLiability.MinimalDisclosureAndApps

/-! §7.2: a visible six-cycle and n invisible squares, in one R ledger. -/
noncomputable section
namespace GapBooks
open Finset ClearingAndReallocation ApplicationBooks
open MinimalDisclosureAndApps (Enough)

abbrev Rate := Set.Icc (0 : ℝ) 1
abbrev Block (n : ℕ) := Option (Fin n)
abbrev State (n : ℕ) := Block n → Rate
abbrev Row (n : ℕ) := Fin 4 ⊕ (Fin n × Fin 2)
abbrev Item (n : ℕ) := Fin 2 ⊕ (Fin n × Fin 2)
abbrev Field (n : ℕ) := Row n × Option (Item n)

variable {n : ℕ}

def time (s : Rate) := 2 + s.val
theorem time_range (s : Rate) : 2 ≤ time s ∧ time s ≤ 3 := by
  unfold time
  constructor <;> linarith [s.property.1,s.property.2]

def six (s : Rate) : Book (Fin 4) (Fin 2) :=
  book 6 5 (time s) (by linarith [(time_range s).1])
    (by linarith [(time_range s).2]) (by linarith [(time_range s).2])
    (by linarith [(time_range s).1])

theorem six_cash (s : Rate) :
    (six s).network.Root 0 ∧ ∀ p, (six s).network.Root p →
      (six s).network.burden p = ![0,5,6-time s,1+time s] := by
  obtain ⟨a,b⟩ := time_range s
  have h := crossed_net 6 5 (time s) (by linarith) (by linarith)
    (by linarith) (by linarith)
  rw [show 6 - (5 - time s) = 1 + time s by ring] at h
  exact h

def square (s : Rate) : Book (Fin 2) (Fin 2) where
  x i k := if i = k then s.val else 1 - s.val
  b _ _ := 1/2
  W _ := 1
  hx _ _ := by split; exact s.property.1; exact sub_nonneg.mpr s.property.2
  hb _ _ := by norm_num
  cash i := by fin_cases i <;> norm_num [Fin.sum_univ_two]
  col k := by fin_cases k <;> norm_num [Fin.sum_univ_two]

theorem square_spent (s : Rate) (i : Fin 2) : ∑ k, (square s).x i k = 1 := by
  fin_cases i <;> norm_num [square, Fin.sum_univ_two]

theorem square_cash (s : Rate) :
    (square s).network.Root 0 ∧ ∀ p, (square s).network.Root p →
      (square s).network.burden p = fun _ => 1 := by
  have h := spent (square s) fun i => Or.inl (square_spent s i)
  exact ⟨h.1, fun p hp => (h.2 p hp).trans (funext (square_spent s))⟩

/-- Off-diagonal blocks are actual constant fields, not removed coordinates. -/
def join (a : Fin 4 → Fin 2 → ℝ) (b : Fin n → Fin 2 → Fin 2 → ℝ) :
    Row n → Item n → ℝ
  | .inl i, .inl k => a i k
  | .inr (j,i), .inr (l,k) => if j = l then b j i k else 0
  | _, _ => 0

def stack {D : Type} (a : Fin 4 → D) (b : Fin n → Fin 2 → D) : Row n → D
  | .inl i => a i
  | .inr (j,i) => b j i

theorem row_sum (a : Fin 4 → Fin 2 → ℝ) (b : Fin n → Fin 2 → Fin 2 → ℝ)
    (i : Row n) : ∑ k, join a b i k =
    stack (fun l => ∑ k, a l k) (fun j l => ∑ k, b j l k) i := by
  rcases i with i|⟨j,i⟩
  · simp [Fintype.sum_sum_type,Fintype.sum_prod_type,join,stack]
  · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [sum_eq_single j (s := (univ : Finset (Fin n)))]
    · simp [join,stack]
    · intro l _ h
      simp [join, Ne.symm h]
    · simp

theorem col_sum (a : Fin 4 → Fin 2 → ℝ) (b : Fin n → Fin 2 → Fin 2 → ℝ)
    (k : Item n) : ∑ i, join a b i k =
    Sum.elim (fun l => ∑ i, a i l) (fun p => ∑ i, b p.1 i p.2) k := by
  rcases k with k|⟨j,k⟩
  · simp [Fintype.sum_sum_type,Fintype.sum_prod_type,join]
  · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [sum_eq_single j (s := (univ : Finset (Fin n)))]
    · simp [join]
    · intro l _ h
      simp [join,h]
    · simp

def combine (A : Book (Fin 4) (Fin 2)) (B : Fin n → Book (Fin 2) (Fin 2)) :
    Book (Row n) (Item n) where
  x := join A.x (fun j => (B j).x)
  b := join A.b (fun j => (B j).b)
  W := stack A.W (fun j => (B j).W)
  hx := by
    rintro (i|⟨j,i⟩) (k|⟨l,k⟩)
    · exact A.hx _ _
    · exact le_rfl
    · exact le_rfl
    · rw [join]; split; exact (B j).hx _ _; exact le_rfl
  hb := by
    rintro (i|⟨j,i⟩) (k|⟨l,k⟩)
    · exact A.hb _ _
    · exact le_rfl
    · exact le_rfl
    · rw [join]; split; exact (B j).hb _ _; exact le_rfl
  cash i := by
    rw [row_sum]
    rcases i with i|⟨j,i⟩
    · exact A.cash _
    · exact (B j).cash _
  col k := by
    rw [col_sum, col_sum]
    rcases k with k|⟨j,k⟩
    · exact A.col _
    · exact (B j).col _

def ledger (x : State n) := combine (six (x none)) (fun j => square (x (some j)))
def net (x : State n) : Row n → ℝ :=
  stack ![0,5,6-time (x none),1+time (x none)] (fun _ _ => 1)

theorem cash (x : State n) : (ledger x).network.Root 0 ∧
    ∀ p, (ledger x).network.Root p → (ledger x).network.burden p = net x := by
  have h : ∀ i, (∑ k, (ledger x).x i k) = (ledger x).W i ∨
      ∀ k, (ledger x).b i k ≤ (ledger x).x i k := by
    intro i
    simp only [ledger, combine, row_sum]
    rcases i with i|⟨j,i⟩
    · obtain ⟨a,b⟩ := time_range (x none)
      fin_cases i
      · left; norm_num [stack,six,book,crossed,Fin.sum_univ_two]
      · left; norm_num [stack,six,book,crossed,Fin.sum_univ_two]
      · right
        rintro (k|⟨l,k⟩)
        · fin_cases k <;> norm_num [join,six,book,crossed]; linarith
        · exact le_rfl
      · right
        rintro (k|⟨l,k⟩)
        · fin_cases k <;> norm_num [join,six,book,crossed]; linarith
        · exact le_rfl
    · exact Or.inl (square_spent _ _)
  have e : (ledger x).network.X = net x := by
    funext i
    change ∑ k, (ledger x).x i k = _
    simp only [ledger, combine, row_sum, net]
    rcases i with i|⟨j,i⟩
    · fin_cases i <;> norm_num [stack,six,book,crossed,Fin.sum_univ_two]; ring
    · exact square_spent _ _
  exact ⟨(spent _ h).1, fun p hp => ((spent _ h).2 p hp).trans e⟩


/-- The none column is the shared unused-cash column of the transport lift. -/
def table (x : State n) : Field n → ℝ
  | (i, some k) => (ledger x).x i k
  | (i, none) => (ledger x).W i - ∑ k, (ledger x).x i k

theorem slack (x : State n) (i : Row n) :
    table x (i,none) = stack ![0,0,time (x none),5-time (x none)] (fun _ _ => 0) i := by
  simp only [table,ledger,combine,row_sum]
  rcases i with i|⟨j,i⟩
  · fin_cases i <;> norm_num [stack,six,book,crossed,Fin.sum_univ_two]
  · change (1 : ℝ) - ∑ k, (square (x (some j))).x i k = 0
    rw [square_spent, sub_self]

theorem totals (x : State n) (i : Row n) :
    0 ≤ table x (i,none) ∧ ∑ k : Option (Item n), table x (i,k) = (ledger x).W i := by
  refine ⟨sub_nonneg.mpr ((ledger x).cash i), ?_⟩
  rw [Fintype.sum_option]
  simp only [table, sub_add_cancel]

/-- Outer none labels fixed cells; some none labels the six-cycle.
    The only other labels are the n independent square indices. -/
def owner : Field n → Option (Block n)
  | (.inl i, some (.inl k)) =>
    if i = 1 ∨ (i = 2 ∧ k = 0) ∨ (i = 3 ∧ k = 1) then some none else none
  | (.inl i, none) => if i = 2 ∨ i = 3 then some none else none
  | (.inr (j,_), some (.inr (l,_))) => if j = l then some (some j) else none
  | _ => none

theorem field_eq (x y : State n) (e : Field n) :
    table x e = table y e ↔ ∀ j, owner e = some j → x j = y j := by
  rcases e with ⟨i,k⟩
  rcases i with i|⟨j,i⟩
  · rcases k with _|k
    · rw [slack,slack]
      fin_cases i <;> norm_num [stack, owner, time, Subtype.ext_iff, Fin.ext_iff, show (3 : Fin 4).val = 3 by rfl] <;> simp
    · rcases k with k|⟨l,k⟩
      · fin_cases i <;> fin_cases k <;>
          norm_num [table,ledger,combine,join,six,book,crossed,owner,time,Subtype.ext_iff,Fin.ext_iff, show (3 : Fin 4).val = 3 by rfl] <;> simp
      · simp [table,ledger,combine,join,owner]
  · rcases k with _|k
    · rw [slack,slack]
      simp [owner,stack]
    · rcases k with k|⟨l,k⟩
      · simp [table,ledger,combine,join,owner]
      · by_cases h : j = l
        · subst l
          by_cases he : i = k <;>
            simp [table,ledger,combine,join,square,owner,he,Subtype.ext_iff]
        · simp [table,ledger,combine,join,owner,h]

def probe : Block n → Field n
  | none => (.inl 1, some (.inl 0))
  | some j => (.inr (j,0), some (.inr (j,0)))

theorem probe_owner (j : Block n) : owner (probe j) = some j := by
  cases j <;> simp [owner,probe]

theorem probe_eq (x y : State n) (j : Block n) :
    table x (probe j) = table y (probe j) ↔ x j = y j := by
  simp [field_eq, probe_owner]

theorem net_eq (x y : State n) : net x = net y ↔ x none = y none := by
  constructor
  · intro h
    have he : 6 - time (x none) = 6 - time (y none) := congrFun h (.inl 2)
    exact Subtype.ext (add_left_cancel (sub_right_inj.mp he))
  · intro h
    rw [net,net,h]

theorem full_eq (x y : State n) : table x = table y ↔ x = y := by
  refine ⟨fun h => funext fun j => (probe_eq x y j).mp (congrFun h (probe j)), ?_⟩
  exact fun h => congrArg table h


/-- Endpoints in exactly one block separate any field set missing that block. -/
theorem missing (Q : Finset (Field n)) (j : Block n) (miss : some j ∉ Q.image owner) :
    ∃ x y : State n, (∀ e ∈ Q, table x e = table y e) ∧ x j ≠ y j := by
  let a : Rate := ⟨0, le_rfl, zero_le_one⟩
  let b : Rate := ⟨1, zero_le_one, le_rfl⟩
  refine ⟨fun _ => a, fun k => if k = j then b else a, ?_, ?_⟩
  · intro e he
    apply (field_eq _ _ _).mpr
    intro k hk
    have hkj : k ≠ j := by
      rintro rfl
      exact miss (mem_image.mpr ⟨e,he,hk⟩)
    exact (if_neg hkj).symm
  · simp only [if_true]
    exact fun h => zero_ne_one (congrArg Subtype.val h)

theorem table_iff (Q : Finset (Field n)) :
    Enough table table Q ↔ ∀ j : Block n, some j ∈ Q.image owner := by
  constructor
  · intro h j
    by_contra hm
    obtain ⟨x,y,he,hn⟩ := missing Q j hm
    exact hn (congrFun ((full_eq x y).mp (h x y he)) j)
  · intro h x y he
    apply (full_eq x y).mpr
    funext j
    obtain ⟨e,hq,ho⟩ := mem_image.mp (h j)
    exact (field_eq x y e).mp (he e hq) j ho

theorem net_iff (Q : Finset (Field n)) :
    Enough table net Q ↔ some none ∈ Q.image owner := by
  constructor
  · intro h
    by_contra hm
    obtain ⟨x,y,he,hn⟩ := missing Q none hm
    exact hn ((net_eq x y).mp (h x y he))
  · intro h x y he
    obtain ⟨e,hq,ho⟩ := mem_image.mp h
    exact (net_eq x y).mpr ((field_eq x y e).mp (he e hq) none ho)

theorem table_min (n : ℕ) :
    IsLeast {c : ℕ | ∃ Q : Finset (Field n), Enough table table Q ∧ Q.card = c} (n+1) := by
  have inj : Function.Injective (@probe n) := by
    intro i j h
    exact Option.some.inj (by simpa only [probe_owner] using congrArg owner h)
  constructor
  · refine ⟨univ.image probe, (table_iff _).mpr ?_, ?_⟩
    · intro j
      exact mem_image.mpr ⟨probe j,mem_image_of_mem _ (mem_univ j),probe_owner j⟩
    · rw [card_image_of_injective _ inj]
      simp [Block]
  · rintro _ ⟨Q,h,rfl⟩
    have sub : (univ : Finset (Block n)).image some ⊆ Q.image owner := by
      intro a ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      exact (table_iff Q).mp h j
    have bound := (card_le_card sub).trans card_image_le
    rw [card_image_of_injective _ (fun _ _ h => Option.some.inj h)] at bound
    simpa [Block] using bound

theorem net_min (n : ℕ) :
    IsLeast {c : ℕ | ∃ Q : Finset (Field n), Enough table net Q ∧ Q.card = c} 1 := by
  constructor
  · refine ⟨{probe none}, (net_iff _).mpr ?_, card_singleton _⟩
    exact mem_image.mpr ⟨_,mem_singleton_self _,probe_owner _⟩
  · rintro _ ⟨Q,h,rfl⟩
    obtain ⟨e,he,_⟩ := mem_image.mp ((net_iff _).mp h)
    exact card_pos.mpr ⟨e,he⟩

/-- Exact minima for all raw cells, with the output taken from any choice
    of clearing roots of the combined ledger, including the n = 0 case. -/
theorem arbitrary_gap (n : ℕ) (p : State n → Row n → ℝ)
    (hp : ∀ x, (ledger x).network.Root (p x)) :
    IsLeast {c : ℕ | ∃ Q : Finset (Field n), Enough table table Q ∧ Q.card = c} (n+1) ∧
    IsLeast {c : ℕ | ∃ Q : Finset (Field n),
      Enough table (fun x => (ledger x).network.burden (p x)) Q ∧ Q.card = c} 1 := by
  have e : (fun x => (ledger x).network.burden (p x)) = net :=
    funext fun x => (cash x).2 _ (hp x)
  rw [e]
  exact ⟨table_min n, net_min n⟩

theorem witness (n : ℕ) :
    (∀ x : State n, (ledger x).network.Root 0) ∧
    IsLeast {c : ℕ | ∃ Q : Finset (Field n), Enough table table Q ∧ Q.card = c} (n+1) ∧
    IsLeast {c : ℕ | ∃ Q : Finset (Field n),
      Enough table (fun x => (ledger x).network.burden 0) Q ∧ Q.card = c} 1 :=
  ⟨fun x => (cash x).1, arbitrary_gap n (fun _ => 0) fun x => (cash x).1⟩

end GapBooks
