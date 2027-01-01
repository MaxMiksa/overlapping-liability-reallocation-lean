import OverlappingLiability.ClearingAndReallocation

noncomputable section
namespace ApplicationBooks
open ClearingAndReallocation Finset

variable {I K : Type} [Fintype I] [Fintype K]

/-- Zero payment is a clearing vector when every row either has no cash
left or is not short in any item. This does not require a unique root. -/
theorem spent (A : Book I K) (h : ∀ i, (∑ k, A.x i k) = A.W i ∨ ∀ k, A.b i k ≤ A.x i k) :
    A.network.Root 0 ∧ ∀ p, A.network.Root p → A.network.burden p = A.network.X := by
  have hr : A.network.Root 0 := by
    refine ⟨fun i => ⟨le_rfl,A.network.cap i⟩,?_⟩
    ext i
    simp only [Net.pay,Net.e,incoming,Pi.zero_apply,mul_zero,sum_const_zero,add_zero]
    rcases h i with e|e
    · have he : A.network.X i = A.network.W i := e
      rw [he,sub_self,min_eq_right (A.network.cap i)]
    · have he : A.network.l i = 0 :=
        (A.rows i).trans (sum_eq_zero fun k _ => max_eq_left (sub_nonpos.mpr (e k)))
      rw [he,min_eq_left (sub_nonneg.mpr (A.network.cash i))]
  refine ⟨hr,fun p hp => ?_⟩
  rw [A.network.unique hp hr]
  ext i
  simp [Net.burden,incoming]

/-- Two separate losses. Index 0 is an already frozen row, 1 is the
common payer and rows 2,3 the two exclusive payers. -/
def crossed (a w t : ℝ) : Fin 4 → Fin 2 → ℝ :=
  ![![0,0], ![t,w-t], ![a-t,0], ![0,a-(w-t)]]

def book (a w t : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ w-t)
    (ha : t ≤ a/2) (hb : w-t ≤ a/2) : Book (Fin 4) (Fin 2) where
  x := crossed a w t
  b := crossed a a (a/2)
  W := ![0,w,a,a]
  hx := by
    intro i k
    fin_cases i <;> fin_cases k <;> norm_num [crossed] <;> linarith
  hb := by
    intro i k
    fin_cases i <;> fin_cases k <;> norm_num [crossed] <;> linarith
  cash := by
    intro i
    fin_cases i <;> norm_num [crossed,Fin.sum_univ_two] <;> linarith
  col := by
    intro k
    fin_cases k <;> norm_num [crossed,Fin.sum_univ_succ]

theorem crossed_net (a w t : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ w-t)
    (ha : t ≤ a/2) (hb : w-t ≤ a/2) :
    let N := (book a w t ht hs ha hb).network
    N.Root 0 ∧ ∀ p, N.Root p → N.burden p = ![0,w,a-t,a-(w-t)] := by
  let A := book a w t ht hs ha hb
  have h : ∀ i, (∑ k, A.x i k) = A.W i ∨ ∀ k, A.b i k ≤ A.x i k := by
    intro i
    fin_cases i
    · left; norm_num [A,book,crossed,Fin.sum_univ_two]
    · left; norm_num [A,book,crossed,Fin.sum_univ_two]
    · right; intro k; fin_cases k <;> norm_num [A,book,crossed]; linarith
    · right; intro k; fin_cases k <;> norm_num [A,book,crossed]; linarith
  have he : A.network.X = ![0,w,a-t,a-(w-t)] := by
    ext i
    change (∑ k, crossed a w t i k) = _
    fin_cases i <;> norm_num [crossed,Fin.sum_univ_two]
  exact ⟨(spent A h).1,fun p hp => ((spent A h).2 p hp).trans he⟩

theorem credit_R (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 2) :
    ∃ A : Book (Fin 4) (Fin 2), A.x = crossed 4 2 t ∧ A.b = crossed 4 4 2 ∧
      A.network.Root 0 ∧ ∀ p, A.network.Root p → A.network.burden p = ![0,2,4-t,2+t] := by
  have h := crossed_net 4 2 t ht (by linarith) (by linarith) (by linarith)
  rw [show 4-(2-t) = 2+t by ring] at h
  exact ⟨_,rfl,by norm_num [book],h⟩

theorem KC_R (t : ℝ) (ht : 2 ≤ t) (hu : t ≤ 3) :
    ∃ A : Book (Fin 4) (Fin 2), A.x = crossed 6 5 t ∧ A.b = crossed 6 6 3 ∧
      A.network.Root 0 ∧ ∀ p, A.network.Root p → A.network.burden p = ![0,5,6-t,1+t] := by
  have h := crossed_net 6 5 t (by linarith) (by linarith) (by linarith) (by linarith)
  rw [show 6-(5-t) = 1+t by ring] at h
  exact ⟨_,rfl,by norm_num [book],h⟩

def pairL (t : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0,0,t,2-t],![0,0,2-t,t],![0,0,0,0],![0,0,0,0]]

def pairNet (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 2) : Net (Fin 4) :=
  fromMatrix (pairL t) ![2,2,0,0] ![0,0,2,2] ![0,2,2,2]
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [pairL] <;> linarith)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num [nominal,pairL,Fin.sum_univ_succ])

theorem matching_net (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 2) :
    let N := pairNet t ht hu
    N.Root ![0,2,0,0] ∧ ∀ p, N.Root p → N.burden p = ![0,2,t,2-t] := by
  let N := pairNet t ht hu
  let p : Fin 4 → ℝ := ![0,2,0,0]
  have nom : nominal (pairL t) = ![2,2,0,0] := by
    ext i
    fin_cases i <;> norm_num [nominal,pairL,Fin.sum_univ_succ]
  unfold pairL at nom
  have h : N.Root p := by
    constructor
    · intro i
      fin_cases i <;> norm_num [N,p,pairNet,fromMatrix,nominal,pairL,Fin.sum_univ_succ]
    · ext i
      fin_cases i <;> norm_num [N,p,Net.pay,Net.e,pairNet,fromMatrix,nom,routing,
        incoming,pairL,Fin.sum_univ_succ,min_def] <;> intro he <;> linarith
  refine ⟨h,fun r hr => (N.unique hr h).trans ?_⟩
  ext i
  fin_cases i <;> norm_num [N,p,Net.burden,pairNet,fromMatrix,nom,routing,
    incoming,pairL,Fin.sum_univ_succ]

def facts : Book (Fin 4) Unit where
  x := fun i _ => ![0,0,2,2] i
  b := fun i _ => ![2,2,0,0] i
  W := ![0,2,2,2]
  hx := by intro i k; fin_cases i <;> norm_num
  hb := by intro i k; fin_cases i <;> norm_num
  cash := by intro i; fin_cases i <;> norm_num
  col := by intro k; norm_num [Fin.sum_univ_succ]

theorem proportional_pair : facts.L = pairL 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Book.L,Book.item,share,Book.T,Book.d,Book.a,facts,pairL,Fin.sum_univ_succ]


theorem equal_facts (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 2) :
    (pairNet t ht hu).X = facts.network.X ∧
    (pairNet t ht hu).b = facts.network.b ∧
    (pairNet t ht hu).W = facts.network.W := by
  refine ⟨?_,?_,rfl⟩
  all_goals ext i; fin_cases i <;> norm_num [pairNet,fromMatrix,Book.network,facts]

theorem facts_R (p : Fin 4 → ℝ) (hp : facts.network.Root p) :
    facts.network.burden p = ![0,2,1,1] := by
  let N := pairNet 1 zero_le_one (by norm_num)
  obtain ⟨hx,_,hw⟩ := equal_facts 1 zero_le_one (by norm_num)
  have hl : N.l = facts.network.l := congrArg nominal proportional_pair.symm
  have hP : N.P = facts.network.P := congrArg routing proportional_pair.symm
  have hn : N.Root p := by
    unfold Net.Root Net.within Net.pay Net.e
    change N.X = facts.network.X at hx
    change N.W = facts.network.W at hw
    rw [hl,hP,hx,hw]
    exact hp
  have he := (matching_net 1 zero_le_one (by norm_num)).2 p hn
  change N.burden p = _ at he
  unfold Net.burden at he
  change N.X = facts.network.X at hx
  rw [hx,hP] at he
  simpa only [show (2:ℝ)-1=1 by norm_num] using he

end ApplicationBooks
