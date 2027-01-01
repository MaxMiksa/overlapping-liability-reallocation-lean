import OverlappingLiability.ChordCore

open PullbackAndConfluence MinimalDisclosureAndApps
noncomputable section

namespace SquareJump

abbrev Cell := Bool × Bool
abbrev Table := Cell → ℝ

def table (s : ℝ) (e : Cell) : ℝ := if e.1 = e.2 then s else 1 - s

def domain := Slice (balanced Bool Bool) (table 0) 0 1

def loopDir : Table := turn Finset.univ id Bool.not

def jump (x : Table) : ℝ := if 1 / 2 ≤ x (false,false) then 1 else 0

theorem loop_cycle : loopDir ∈ cycles Bool Bool := by
  refine ⟨Finset.univ, id, Bool.not, ?_, fun _ _ _ _ h => h, ?_, rfl⟩
  · refine ⟨Finset.univ_nonempty, ?_, ?_⟩
    · ext i
      cases i <;> simp [Finset.mem_image, Bool.exists_bool]
    · rintro t ⟨i,hi⟩ _ h
      have hn : Bool.not i ∈ t := h (by simp only [Finset.mem_image]; exact ⟨i,hi,rfl⟩)
      apply Finset.eq_univ_of_forall
      intro j
      cases i <;> cases j <;> first | exact hi | exact hn
  · intro i _
    cases i <;> decide

theorem loop_apply (e : Cell) : loopDir e = if e.1 = e.2 then 1 else -1 := by
  obtain ⟨i,j⟩ := e
  cases i <;> cases j <;> norm_num [loopDir, turn, Fintype.sum_bool]

theorem loop_support : supp loopDir = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro e
  simp [supp, loop_apply]
  split <;> norm_num

theorem loop_ray (s : ℝ) : ray (table 0) loopDir s = table s := by
  funext e
  simp only [ray, Pi.add_apply, Pi.smul_apply, smul_eq_mul, loop_apply, table]
  split <;> ring

theorem unit_margins (s : ℝ) :
    (∀ i, ∑ j, table s (i,j) = 1) ∧ (∀ j, ∑ i, table s (i,j) = 1) := by
  constructor <;> intro i <;> cases i <;> simp [Fintype.sum_bool, table]

theorem domain_iff (x : Table) : x ∈ domain ↔
    (∀ i, ∑ j, x (i,j) = 1) ∧ (∀ j, ∑ i, x (i,j) = 1) ∧
    (∀ e, 0 ≤ x e) ∧ (∀ e, x e ≤ 1) := by
  simp only [domain, Slice, Set.mem_setOf_eq, marginEquiv, (unit_margins 0).1,
    (unit_margins 0).2, and_assoc]
  rfl

theorem feasible {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : table s ∈ domain := by
  refine (domain_iff _).mpr ⟨(unit_margins s).1, (unit_margins s).2, ?_, ?_⟩
  all_goals
    intro e
    unfold table
    split <;> linarith [hs.1, hs.2]

theorem normal_form {x : Table} (hx : x ∈ domain) : x = table (x (false,false)) := by
  obtain ⟨r,c,_,_⟩ := (domain_iff x).mp hx
  simp only [Fintype.sum_bool] at r c
  funext ⟨i,j⟩
  cases i <;> cases j <;> simp [table] <;> linarith [r false, r true, c false]

theorem loop_chord : Chord domain (table 0) loopDir 1 := by
  refine ⟨zero_lt_one, fun t ht => ?_⟩
  rw [loop_ray]
  exact feasible ht

theorem jump_ray (s : ℝ) :
    (jump ∘ ray (table 0) loopDir) s = if 1 / 2 ≤ s then 1 else 0 := by
  simp [loop_ray, jump, table]

theorem jump_chordVisible : ChordVisible domain (cycles Bool Bool) jump := by
  refine ⟨table 0, loopDir, 1, loop_cycle, loop_chord, 0, Set.left_mem_Icc.mpr zero_le_one,
    1, Set.right_mem_Icc.mpr zero_le_one, ?_⟩
  norm_num [loop_ray, jump, table]

theorem jump_not_continuous : ¬ ContinuousAt (jump ∘ ray (table 0) loopDir) (1 / 2) := by
  intro hc
  have h := hc.preimage_mem_nhds (Ioi_mem_nhds (a := (0 : ℝ)) (by rw [jump_ray]; norm_num))
  obtain ⟨l,u,⟨hl,hu⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨s,ls,sh⟩ := exists_between hl
  have hs : 0 < (jump ∘ ray (table 0) loopDir) s := sub ⟨ls, sh.trans hu⟩
  rw [jump_ray, if_neg (not_le.mpr sh)] at hs
  exact lt_irrefl _ hs

theorem jump_not_differentiable :
    ¬ DifferentiableAt ℝ (jump ∘ ray (table 0) loopDir) (1 / 2) :=
  fun h => jump_not_continuous h.continuousAt

theorem jump_not_regular : ¬ Regular domain (cycles Bool Bool) jump := by
  intro h
  have hc := (h _ _ _ loop_cycle loop_chord).1
  exact jump_not_continuous (hc.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num)))

/-- Idempotence forces zero slope wherever a derivative exists. -/
theorem jump_deriv_zero (x v : Table) (t : ℝ) : deriv (jump ∘ ray x v) t = 0 := by
  let f := jump ∘ ray x v
  have binary (s : ℝ) : f s = 0 ∨ f s = 1 := by
    simp only [f, Function.comp_apply, jump]
    split <;> simp
  have sq : (fun s => f s * f s) = f := by
    funext s
    rcases binary s with h | h <;> simp [h]
  change deriv f t = 0
  by_cases hd : DifferentiableAt ℝ f t
  · have hm := hd.hasDerivAt.mul hd.hasDerivAt
    change HasDerivAt (fun s => f s * f s) _ t at hm
    rw [sq] at hm
    have he := hm.deriv
    rcases binary t with h | h <;> rw [h] at he <;> linarith
  · exact deriv_zero_of_not_differentiableAt hd

theorem jump_not_visible (D C : Set Table) : ¬ Visible D C jump := by
  rintro ⟨x,v,_,_,_,t,_,hne⟩
  exact hne (jump_deriv_zero x v t)

def record (x : domain) : Table := x.val

theorem one_cell_enough (e : Cell) : Enough record (jump ∘ record) {e} := by
  intro x y h
  have he := h e (Finset.mem_singleton_self e)
  change x.val e = y.val e at he
  rw [normal_form x.property, normal_form y.property] at he
  apply congrArg jump
  change x.val = y.val
  rw [normal_form x.property, normal_form y.property]
  apply congrArg table
  unfold table at he
  split at he <;> linarith

theorem empty_not_enough : ¬ Enough record (jump ∘ record) ∅ := by
  intro h
  have he := h ⟨table 0, feasible (Set.left_mem_Icc.mpr zero_le_one)⟩
    ⟨table 1, feasible (Set.right_mem_Icc.mpr zero_le_one)⟩ (by simp)
  norm_num [record, jump, table] at he

theorem enough_iff_hits (U Q : Finset Cell) (hQ : Q ⊆ U) :
    Enough record (jump ∘ record) Q ↔ ∃ e ∈ Q, e ∈ supp loopDir ∩ U := by
  constructor
  · intro h
    obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr
      (show Q ≠ ∅ from fun eq => empty_not_enough (eq ▸ h))
    exact ⟨e, he, Finset.mem_inter.mpr ⟨by rw [loop_support]; simp, hQ he⟩⟩
  · rintro ⟨e,he,_⟩ x y agree
    apply one_cell_enough e x y
    intro i hi
    rw [Finset.mem_singleton.mp hi]
    exact agree e he

theorem missed_menu (U : Finset Cell) (miss : supp loopDir ∩ U = ∅) :
    ∀ Q ⊆ U, ¬ Enough record (jump ∘ record) Q := by
  rw [loop_support, Finset.univ_inter] at miss
  intro Q hQ
  rw [miss] at hQ
  rw [Finset.subset_empty.mp hQ]
  exact empty_not_enough

theorem constant_case {O : Type*} (c : O) :
    ¬ ChordVisible domain (cycles Bool Bool) (fun _ => c) ∧
    Enough record (fun _ => c) ∅ := by
  refine ⟨?_, fun _ _ _ => rfl⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,hne⟩
  exact hne rfl

end SquareJump
