import OverlappingLiability.ReallocationSegments

/-! Equations (8)–(9), Appendix B. Eligibility restricts recipients, never the
population on which a failure is assessed. Only the positive subtype runs Water. -/
noncomputable section
open Finset ClearingAndReallocation ReallocationSegments
open scoped Classical

namespace EligibleWater
variable {I : Type}

/-- Scalar convention, not a certificate that the amount is payable. -/
def guardedLevel (r : I → ℝ) (s : Finset I) (V : ℝ) : ℝ :=
  if (∑ i ∈ s, r i) = 0 then 0 else V / ∑ i ∈ s, r i

theorem level_eq_guarded (r : I → ℝ) (s : Finset I) (V : ℝ) :
    Water.level r s V = guardedLevel r s V := by
  unfold guardedLevel Water.level
  split
  · rename_i h
    rw [h, div_zero]
  · rfl

structure Pool (I : Type) where
  eligible : I → Prop
  r : I → ℝ
  nonneg : ∀ i, 0 ≤ r i

namespace Pool
variable (P : Pool I)

def active (i : I) := P.eligible i ∧ 0 < P.r i
abbrev E := {i // P.active i}
def restrict (x : I → ℝ) (i : P.E) := x i.val
def extend (x : P.E → ℝ) (i : I) := if h : P.active i then x ⟨i,h⟩ else 0

theorem positive (i : P.E) : 0 < P.restrict P.r i := i.property.2

theorem restrict_extend (x : P.E → ℝ) : P.restrict (P.extend x) = x := by
  funext i
  simp [restrict, extend, i.property]

theorem extend_restrict (y : I → ℝ) :
    P.extend (P.restrict y) = y ↔ ∀ i, ¬ P.active i → y i = 0 := by
  constructor
  · intro h i hi
    simpa [extend, hi] using (congrFun h i).symm
  · intro h
    funext i
    by_cases hi : P.active i <;> simp [extend, restrict, hi, h]

variable [Fintype I]

theorem sum_extend (x : P.E → ℝ) : ∑ i, P.extend x i = ∑ i, x i := by
  rw [← Fintype.sum_subtype_add_sum_subtype P.active]
  have h : ∀ i : {i // ¬ P.active i}, P.extend x i.val = 0 :=
    fun i => dif_neg i.property
  simp only [h, sum_const_zero, add_zero]
  exact congrArg (fun f : P.E → ℝ => ∑ i, f i) (P.restrict_extend x)

def capacity (m : I → ℝ) := ∑ i, P.restrict m i

def Pays (m : I → ℝ) (V : ℝ) (y : I → ℝ) :=
  ∃ x, Water.Solution (P.restrict P.r) (P.restrict m) V x ∧ y = P.extend x

variable {m y z : I → ℝ} {V : ℝ}

theorem pays_iff : P.Pays m V y ↔
    Water.Solution (P.restrict P.r) (P.restrict m) V (P.restrict y) ∧
    (∀ i, ¬ P.active i → y i = 0) := by
  rw [← P.extend_restrict]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [P.restrict_extend]
    exact ⟨hx,rfl⟩
  · exact fun h => ⟨_,h.1,h.2.symm⟩

theorem total (h : P.Pays m V y) : ∑ i, y i = V := by
  obtain ⟨x,⟨_,_,_,hs⟩,rfl⟩ := h
  exact (P.sum_extend x).trans hs

theorem formula : P.Pays m V y ↔ ∃ t : ℝ, 0 ≤ t ∧
    (∀ i, y i = if P.active i then min (m i) (t * P.r i) else 0) ∧ ∑ i, y i = V := by
  constructor
  · intro h
    have hs := P.total h
    obtain ⟨_,⟨t,ht,rfl,_⟩,rfl⟩ := h
    refine ⟨t,ht,fun i => ?_,hs⟩
    by_cases hi : P.active i <;> simp [extend, hi, Water.fill, restrict]
  · rintro ⟨t,ht,hy,hs⟩
    have e : y = P.extend (Water.fill (P.restrict P.r) (P.restrict m) t) := by
      funext i
      rw [hy]
      by_cases hi : P.active i <;> simp [extend, hi, Water.fill, restrict]
    rw [e, P.sum_extend] at hs
    exact ⟨_,⟨t,ht,rfl,hs⟩,e⟩

theorem unique (hy : P.Pays m V y) (hz : P.Pays m V z) : y = z := by
  obtain ⟨_,hx,rfl⟩ := hy
  obtain ⟨_,hw,rfl⟩ := hz
  exact congrArg P.extend (Water.unique P.positive hx hw)

theorem feasible (hm : ∀ i, 0 ≤ m i) :
    (∃ y, P.Pays m V y) ↔ 0 ≤ V ∧ V ≤ P.capacity m := by
  unfold capacity
  rw [← Water.feasible_iff P.positive (show ∀ i, 0 ≤ P.restrict m i from fun i => hm i.val)]
  constructor
  · rintro ⟨_,x,hx,_⟩
    exact ⟨x,hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨_,x,hx,rfl⟩

theorem zero (hm : ∀ i, 0 ≤ m i) : P.Pays m 0 0 := by
  apply P.formula.mpr
  refine ⟨0,le_rfl,fun i => ?_,by simp⟩
  simp [min_eq_right (hm i)]

theorem no_weight (hw : P.capacity P.r = 0) : P.Pays m V y ↔ V = 0 ∧ y = 0 := by
  have hn : ∀ i, ¬ P.active i := by
    intro i hi
    exact (Water.weights P.positive (s := univ) ⟨⟨i,hi⟩,mem_univ _⟩).ne' hw
  rw [P.formula]
  constructor
  · rintro ⟨_,_,h,hs⟩
    have e : y = 0 := funext fun i => by simpa [hn i] using h i
    exact ⟨by simpa [e] using hs.symm,e⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨0,le_rfl,fun i => by simp [hn i],by simp⟩

/-- Stop before computing a level for zero demand or no weight. -/
def Execute (m : I → ℝ) (V : ℝ) (y : I → ℝ) : Prop :=
  if V = 0 then y = 0
  else if P.capacity P.r = 0 then False
  else ∃ t, Water.Runs (P.restrict P.r) (P.restrict m) univ V t ∧
    y = P.extend (Water.fill (P.restrict P.r) (P.restrict m) t)

theorem execute_iff (hm : ∀ i, 0 ≤ m i) : P.Execute m V y ↔ P.Pays m V y := by
  unfold Execute
  split
  · subst V
    exact ⟨fun e => e.symm ▸ P.zero hm, fun h => P.unique h (P.zero hm)⟩
  · rename_i hv
    split
    · rename_i hw
      simp [P.no_weight hw, hv]
    · constructor
      · rintro ⟨t,ht,rfl⟩
        exact ⟨_,(Water.run_iff P.positive (fun i => hm i.val)).mpr ⟨t,ht,rfl⟩,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨t,ht,rfl⟩ := (Water.run_iff P.positive (fun i => hm i.val)).mp hx
        exact ⟨t,ht,rfl⟩

theorem assessment {b f : I → ℝ} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ b i)
    (hm : ∀ i, 0 ≤ m i) (hc : ∑ i, f i ≤ P.capacity m) :
    ∃! y, P.Execute m (∑ i, f i) y ∧ (∀ i, 0 ≤ b i - f i + y i) ∧
      ∑ i, (b i - f i + y i) = ∑ i, b i := by
  obtain ⟨x,hx⟩ := (P.feasible hm).mpr ⟨sum_nonneg fun i _ => (hf i).1,hc⟩
  refine ⟨x,⟨(P.execute_iff hm).mpr hx,fun i => add_nonneg (sub_nonneg.mpr (hf i).2) ?_,
    by rw [sum_add_distrib, sum_sub_distrib, P.total hx, sub_add_cancel]⟩,
    fun _ h => P.unique ((P.execute_iff hm).mp h.1) hx⟩
  obtain ⟨t,ht,e,_⟩ := P.formula.mp hx
  rw [e]
  split
  · exact le_min (hm i) (mul_nonneg ht (P.nonneg i))
  · exact le_rfl

/-- Any positive dummy weight works at a zeroed excluded cap. -/
theorem masked_iff (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (he : ∀ i, P.active i → w i = P.r i) :
    P.Pays m V y ↔ Water.Solution w (P.extend (P.restrict m)) V y := by
  have e (t : ℝ) (ht : 0 ≤ t) (i : I) :
      Water.fill w (P.extend (P.restrict m)) t i =
        if P.active i then min (m i) (t * P.r i) else 0 := by
    by_cases hi : P.active i
    · simp [Water.fill, extend, restrict, hi, he i hi]
    · simp [Water.fill, extend, hi, min_eq_left (mul_nonneg ht (hw i).le)]
  rw [P.formula]
  constructor
  · rintro ⟨t,ht,h,hs⟩
    exact ⟨t,ht,funext fun i => (h i).trans (e t ht i).symm,hs⟩
  · rintro ⟨t,ht,rfl,hs⟩
    exact ⟨t,ht,e t ht,hs⟩

theorem insufficient (hm : ∀ i, 0 ≤ m i) (hc : P.capacity m < V) :
    (¬ ∃ y, P.Execute m V y) ∧
    IsLeast {gap : ℝ | ∃ u y, P.Execute m u y ∧ gap = V - u} (V - P.capacity m) := by
  simp only [P.execute_iff hm]
  refine ⟨fun h => (not_le.mpr hc) ((P.feasible hm).mp h).2, ?_⟩
  obtain ⟨x,hx⟩ := (P.feasible hm (V := P.capacity m)).mpr
    ⟨sum_nonneg fun i _ => hm i.val,le_rfl⟩
  refine ⟨⟨_,x,hx,rfl⟩,?_⟩
  rintro _ ⟨u,y,hy,rfl⟩
  exact sub_le_sub_left ((P.feasible hm).mp ⟨y,hy⟩).2 _

/-! A common pool, unlike an arbitrary assessment, induces its own loss and
remaining capacity. The initial ratio is guarded even on an empty subtype. -/
def initial (V : ℝ) :=
  P.extend (fun i => guardedLevel (P.restrict P.r) univ V * P.restrict P.r i)

def retained (m : I → ℝ) (V : ℝ) := P.extend (P.restrict (fun i => min (m i) (P.initial V i)))
def loss (m : I → ℝ) (V : ℝ) := P.initial V - P.retained m V
def headroom (m : I → ℝ) (V : ℝ) := m - P.retained m V

theorem initial_eq (V : ℝ) :
    P.initial V = P.extend (Reserve.initial (P.restrict P.r) V) := by
  unfold initial
  rw [← level_eq_guarded]
  rfl

theorem retained_eq (m : I → ℝ) (V : ℝ) :
    P.retained m V = P.extend (Reserve.retained (P.restrict P.r) (P.restrict m) V) := by
  unfold retained
  rw [P.initial_eq]
  apply congrArg P.extend
  funext i
  change min (m i.val) (P.restrict (P.extend _) i) = _
  rw [P.restrict_extend]
  rfl

theorem loss_eq (m : I → ℝ) (V : ℝ) :
    P.loss m V = P.extend (Reserve.loss (P.restrict P.r) (P.restrict m) V) := by
  rw [loss, P.initial_eq, P.retained_eq]
  funext i
  by_cases hi : P.active i <;> simp [extend, hi, Reserve.loss]

theorem headroom_eq (m : I → ℝ) (V : ℝ) :
    P.restrict (P.headroom m V) = Reserve.headroom (P.restrict P.r) (P.restrict m) V := by
  rw [headroom, P.retained_eq]
  change P.restrict m - P.restrict (P.extend _) = _
  rw [P.restrict_extend]
  rfl

theorem reserve_data (hm : ∀ i, 0 ≤ m i) (hv : 0 ≤ V) (hc : V ≤ P.capacity m) :
    (∑ i, P.initial V i) = V ∧
    (∀ i, 0 ≤ P.loss m V i ∧ P.loss m V i ≤ P.initial V i) ∧
    (∀ i, 0 ≤ P.headroom m V i) ∧
    (∑ i, P.loss m V i) ≤ P.capacity (P.headroom m V) := by
  have hd := Reserve.data P.positive (show ∀ i, 0 ≤ P.restrict m i from fun i => hm i.val) hv hc
  rw [P.initial_eq, P.loss_eq, P.sum_extend, P.sum_extend, capacity, P.headroom_eq]
  refine ⟨Reserve.initial_sum P.positive hv hc,fun i => ?_,fun i => ?_,hd.2.2⟩
  · by_cases hi : P.active i
    · simpa only [extend, dif_pos hi] using hd.1 ⟨i,hi⟩
    · simp [extend, hi]
  · by_cases hi : P.active i
    · change 0 ≤ P.restrict (P.headroom m V) ⟨i,hi⟩
      rw [P.headroom_eq]
      exact hd.2.1 ⟨i,hi⟩
    · simp [headroom, retained, extend, hi, hm i]

/-- Both sides use the same participants, weights and permanent ceilings.
The change of caps is exactly subtraction of the retained initial amounts. -/
theorem reserve_equivalence (hm : ∀ i, 0 ≤ m i) (hv : 0 ≤ V) (hc : V ≤ P.capacity m) :
    P.Execute m V y ↔ ∃ z, P.Execute (P.headroom m V) (∑ i, P.loss m V i) z ∧
      y = P.initial V - P.loss m V + z := by
  have hh := (P.reserve_data hm hv hc).2.2.1
  simp only [P.execute_iff hm, P.execute_iff hh, Pays, P.headroom_eq, P.loss_eq,
    P.sum_extend, P.initial_eq]
  have e (x : P.E → ℝ) :
      P.extend (Reserve.initial (P.restrict P.r) V -
        Reserve.loss (P.restrict P.r) (P.restrict m) V + x) =
      P.extend (Reserve.initial (P.restrict P.r) V) -
        P.extend (Reserve.loss (P.restrict P.r) (P.restrict m) V) + P.extend x := by
    funext i
    by_cases hi : P.active i <;> simp [extend, hi]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (Reserve.equivalence P.positive hv hc).mp ha
    exact ⟨_,⟨_,hx,rfl⟩,e x⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,(Reserve.equivalence P.positive hv hc).mpr ⟨x,hx,rfl⟩,(e x).symm⟩

/-- In (9), when all positive weights are eligible, the unfiltered
min formula already vanishes at the remaining coordinates. -/
theorem common_pool (he : ∀ i, 0 < P.r i → P.eligible i) (hm : ∀ i, 0 ≤ m i) :
    P.Execute m V y ↔ Water.Solution P.r m V y := by
  rw [P.execute_iff hm, P.formula]
  have e (t : ℝ) (i : I) :
      (if P.active i then min (m i) (t * P.r i) else 0) = Water.fill P.r m t i := by
    by_cases hi : P.active i
    · rw [if_pos hi]
      rfl
    · have hz := le_antisymm (le_of_not_gt (fun hp => hi ⟨he i hp,hp⟩)) (P.nonneg i)
      rw [if_neg hi, Water.fill, hz, mul_zero, min_eq_right (hm i)]
  simp only [e, Water.Solution, funext_iff]

theorem empty_active (h : ∀ i, ¬ P.active i) (hm : ∀ i, 0 ≤ m i) :
    P.Execute m V y ↔ V = 0 ∧ y = 0 := by
  rw [P.execute_iff hm]
  exact P.no_weight (sum_eq_zero fun i _ => (h i.val i.property).elim)

theorem all_zero (h : ∀ i, P.r i = 0) (hm : ∀ i, 0 ≤ m i) :
    P.Execute m V y ↔ V = 0 ∧ y = 0 := by
  rw [P.execute_iff hm]
  exact P.no_weight (sum_eq_zero fun i _ => h i.val)

end Pool

def mixed : Pool (Fin 2) :=
  ⟨fun _ => True, ![1,0], by intro i; fin_cases i <;> norm_num⟩

theorem mixed_exec : mixed.Execute ![1,5] 1 ![1,0] := by
  rw [mixed.execute_iff (by intro i; fin_cases i <;> norm_num), mixed.formula]
  refine ⟨1,by norm_num,fun i => ?_,by norm_num [Fin.sum_univ_two]⟩
  fin_cases i <;> norm_num [Pool.active, mixed]

theorem mixed_locks :
    Water.locked (mixed.restrict mixed.r) (mixed.restrict ![1,5]) univ 1 = univ := by
  have hw : ∑ i, mixed.restrict mixed.r i = 1 := by
    rw [← mixed.sum_extend]
    norm_num [Fin.sum_univ_two, Pool.extend, Pool.active, Pool.restrict, mixed]
  ext i
  rw [Water.locked, mem_filter, Water.level, hw]
  refine ⟨fun h => h.1,fun _ => ⟨mem_univ _,?_⟩⟩
  obtain ⟨j,hj⟩ := i
  have hp := hj.2
  fin_cases j <;> norm_num [Pool.restrict, mixed] at hp ⊢

theorem excluded_failure :
    ¬ mixed.active 1 ∧
    mixed.Execute ![1,5] (∑ i, (![0,1] : Fin 2 → ℝ) i) ![1,0] := by
  refine ⟨by norm_num [Pool.active, mixed],?_⟩
  simpa [Fin.sum_univ_two] using mixed_exec

def weightless : Pool Unit := ⟨fun _ => True, fun _ => 0, fun _ => le_rfl⟩

theorem weightless_zero : weightless.Execute (fun _ => 5) 0 0 :=
  (weightless.all_zero (fun _ => rfl) (fun _ => by norm_num)).mpr ⟨rfl,rfl⟩

theorem bare_stop_rejected :
    Water.Runs weightless.r (fun _ => 5) univ 1 0 ∧
    (¬ Water.Solution weightless.r (fun _ => 5) 1 0) ∧
    ¬ ∃ y, weightless.Execute (fun _ => 5) 1 y := by
  have h : Water.locked weightless.r (fun _ => 5) univ 1 = ∅ := by
    ext i
    norm_num [Water.locked, Water.level, weightless]
  refine ⟨?_,by simp [Water.Solution],?_⟩
  · simpa [Water.level, weightless] using
      (Water.Runs.stop univ 1 (by simp) (by norm_num) h)
  · rintro ⟨y,hy⟩
    exact one_ne_zero ((weightless.all_zero (fun _ => rfl) (fun _ => by norm_num)).mp hy).1

end EligibleWater
