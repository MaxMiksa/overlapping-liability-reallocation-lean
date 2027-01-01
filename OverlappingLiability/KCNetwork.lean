import OverlappingLiability.ApplicationBooks
import OverlappingLiability.NetworkRegularity
import OverlappingLiability.PullbackAndConfluence

noncomputable section
open Finset Filter Topology ClearingAndReallocation NetworkRegularity Absorption
  ApplicationBooks PullbackAndConfluence

namespace KCNetwork

abbrev Row := Fin 4
abbrev Col := Fin 2
abbrev Ledger := Book Row Col

def clip (s : ℝ) := max 2 (min 3 s)

theorem inside {s : ℝ} (h : s ∈ Set.Ioo (2:ℝ) 3) : clip s = s :=
  (congrArg (max (2:ℝ)) (min_eq_right h.2.le)).trans (max_eq_right h.1.le)

/-- Total extension for ordinary two-sided derivatives; rows are frozen, A, B, C. -/
def first (s : ℝ) : Ledger :=
  have lo : 2 ≤ clip s := le_max_left _ _
  have hi : clip s ≤ 3 := max_le (by norm_num) (min_le_left _ _)
  book 6 5 (clip s) (by linarith) (by linarith) (by linarith) (by linarith)

def last (s : ℝ) : Ledger :=
  { first s with b := (first s).x, hb := (first s).hx, col := fun _ => rfl }

def unitA : Row → ℝ := ![0,1,0,0]
def edges (t : ℝ) (i : Row) : Row → ℝ :=
  if i = 1 then ![0,0,3-t,t-2] else 0
def e (i k : Row) : ℝ := if i = k then 1 else 0
def hFirst (t : ℝ) (i k : Row) :=
  if i = 1 then (3-t)*e 2 k + (t-2)*e 3 k else e i k
def alpha (A : Ledger) (i : Row) := U A.network i / A.network.l i
def hit (A : Ledger) := H A.network.P (U A.network)
def g (A : Ledger) (k : Row) (r : Col) :=
  weight (fun i => A.x i r) (fun i => A.b i r) (alpha A) (fun i => hit A i k)

variable {t : ℝ} (ht : t ∈ Set.Ioo (2:ℝ) 3)
include ht

theorem books :
    (first t).x = crossed 6 5 t ∧ (last t).x = (first t).x ∧
    (first t).b = crossed 6 6 3 ∧ (last t).b = (last t).x := by
  exact ⟨congrArg (crossed 6 5) (inside ht), rfl, by norm_num [first,book], rfl⟩

def gap (s : ℝ) : Col → ℝ := ![3-s,s-2]
def creditor : Col → Row := ![2,3]

theorem margins (r : Col) :
    0 < gap t r ∧ (first t).d r = (fun i => gap t r * e 1 i) ∧
      (first t).a r = (fun i => gap t r * e (creditor r) i) := by
  have lo := ht.1
  have hi := ht.2
  constructor
  · fin_cases r <;> norm_num [gap] <;> linarith
  constructor <;> funext i <;> simp only [Book.d,Book.a] <;>
    rw [(books ht).1,(books ht).2.2.1] <;>
    fin_cases r <;> fin_cases i <;> norm_num [crossed,gap,e,creditor] <;>
    try simp +decide only [ite_true,ite_false]
  all_goals first | rfl | (rw [max_def]; split <;> linarith) | linarith

theorem first_L : (first t).L = edges t := by
  have item (r : Col) (i j : Row) :
      (first t).item r i j = gap t r * e 1 i * e (creditor r) j := by
    obtain ⟨hp,hd,ha⟩ := margins ht r
    have hT : (first t).T r = gap t r := by
      simp [Book.T,hd,e]
    rw [Book.item,hd,ha,hT,share,if_neg hp.ne']
    field_simp
    ring
  funext i j
  simp only [Book.L,Fin.sum_univ_two,item]
  fin_cases i <;> fin_cases j <;> norm_num [gap,e,creditor,edges] <;> simp +decide

theorem first_route :
    (first t).network.l = unitA ∧ (first t).network.P = edges t := by
  change nominal (first t).L = _ ∧ routing (first t).L = _
  rw [first_L ht]
  have hn : nominal (edges t) = unitA := by
    funext i
    fin_cases i <;> norm_num [nominal,Fin.sum_univ_succ,edges,unitA]
  refine ⟨hn,?_⟩
  funext i j
  rw [routing,hn]
  fin_cases i <;> norm_num [unitA,edges]

theorem first_U : U (first t).network = unitA := by
  have hu := unpaid (first t).network
  obtain ⟨hl,hp⟩ := first_route ht
  have hw : (first t).network.q 1 = 1 := by
    change (∑ r, (first t).b 1 r) - 5 = 1
    rw [(books ht).2.2.1]
    norm_num [crossed,Fin.sum_univ_two]
  funext i
  by_cases hi : i = 1
  · subst i
    have h := congrFun hu.2 1
    norm_num [Net.loss,hw,ClearingAndReallocation.incoming,hp,Fin.sum_univ_succ,edges] at h
    simpa +decide [unitA] using h.symm
  have hz := hu.1 i
  rw [hl] at hz
  have he : unitA i = 0 := by fin_cases i <;> norm_num [unitA] at *
  exact le_antisymm hz.2 (he.symm ▸ hz.1)

theorem first_support :
    {i | 0 < U (first t).network i} = {1} ∧ alpha (first t) = unitA := by
  rw [first_U ht]
  constructor
  · ext i; fin_cases i <;> norm_num [unitA]
  funext i
  rw [alpha,first_U ht,(first_route ht).1]
  fin_cases i <;> norm_num [unitA]

omit ht in
theorem harmonic_hit (A : Ledger) :
    Harmonic A.network.P (U A.network) (hit A) := by
  have h := Segments.select_correct (networkData A.network)
  exact harmonic (nonsingular (networkData A.network) h.1 h.2)

theorem first_H : hit (first t) = hFirst t := by
  have h := harmonic_hit (first t)
  rw [first_U ht,(first_route ht).2] at h
  funext i k
  have hb : hit (first t) 2 k = e 2 k := by simpa [unitA,e] using h 2 k
  have hc : hit (first t) 3 k = e 3 k := by simpa [unitA,e] using h 3 k
  rw [h i k]
  fin_cases i <;> simp [unitA,edges,Fin.sum_univ_succ,hFirst,e,hb,hc]


theorem first_g (k : Row) (r : Col) (i : Row) :
    g (first t) k r i = unitA i * (hFirst t 1 k - e (creditor r) k) := by
  obtain ⟨hp,hd,ha⟩ := margins ht r
  have hc : creditor r ≠ 1 := by fin_cases r <;> decide
  have hm : mean ((first t).a r) (fun j => hFirst t j k) = e (creditor r) k := by
    rw [mean,sum_eq_single (creditor r)]
    · have hs : ∑ j, (first t).a r j = gap t r := by simp [ha,e]
      rw [hs,ha]
      dsimp only
      rw [show e (creditor r) (creditor r) = 1 by simp [e],mul_one,
        mul_div_cancel_left₀ _ hp.ne',hFirst,if_neg hc]
    · intro j _ hj
      simp [ha,e,Ne.symm hj]
    simp
  have hs : ∑ j, (first t).a r j = gap t r := by simp [ha,e]
  unfold g weight
  rw [(first_support ht).2, first_H ht]
  change (if (∑ j, (first t).a r j) = 0 then 0 else
    if (first t).x i r < (first t).b i r then
      unitA i * (hFirst t i k - mean ((first t).a r) (fun j => hFirst t j k))
    else if (first t).b i r < (first t).x i r then
      ((∑ j, unitA j * (first t).d r j) / ∑ j, (first t).a r j) *
        (hFirst t i k - mean ((first t).a r) (fun j => hFirst t j k)) else 0) = _
  rw [hs, if_neg hp.ne',hm]
  by_cases hi : i = 1
  · subst i
    have h : 0 < (first t).d r 1 := by simp [hd,e,hp]
    rw [Book.d,lt_max_iff] at h
    rw [if_pos (sub_pos.mp (h.resolve_left (lt_irrefl _)))]
  have hz : unitA i = 0 := by fin_cases i <;> norm_num [unitA] at *
  rw [hz,zero_mul,zero_mul]
  by_cases h : (first t).b i r < (first t).x i r
  · have hpos : 0 < (first t).a r i := lt_max_of_lt_right (sub_pos.mpr h)
    have he : creditor r = i := by
      by_cases hn : creditor r = i
      · exact hn
      simp [ha,e,hn] at hpos
    rw [← he]
    simp [hFirst,hc]
  simp [h]

omit ht in
theorem last_L (s : ℝ) : (last s).L = 0 := by
  funext i j
  simp [Book.L,Book.item,Book.d,share,last]

omit ht in
theorem last_route (s : ℝ) : (last s).network.l = 0 ∧ (last s).network.P = 0 := by
  change nominal (last s).L = 0 ∧ routing (last s).L = 0
  rw [last_L]
  constructor
  · funext i; simp [nominal]
  funext i j; simp [routing,nominal]

omit ht in
theorem last_U (s : ℝ) : U (last s).network = 0 := by
  funext i
  have h := (unpaid (last s).network).1 i
  rw [(last_route s).1] at h
  exact le_antisymm h.2 h.1

omit ht in
theorem last_support (s : ℝ) :
    {i | 0 < U (last s).network i} = ∅ ∧ alpha (last s) = 0 := by
  simp [alpha,last_U,funext_iff]

omit ht in
theorem last_H (s : ℝ) : hit (last s) = e := by
  funext i k
  simpa [last_U,e] using harmonic_hit (last s) i k

omit ht in
theorem last_g (s : ℝ) (k : Row) (r : Col) (i : Row) : g (last s) k r i = 0 := by
  simp [g,weight,last]


def velocity : Row → ℝ := ![0,0,-1,1]
def dx : Row → Col → ℝ := ![![0,0],![1,-1],![-1,0],![0,1]]

theorem outer_deriv (i : Row) (r : Col) :
    HasDerivAt (fun s => (first s).x i r) (dx i r) t := by
  have h : HasDerivAt (fun s => crossed 6 5 s i r) (dx i r) t := by
    fin_cases i <;> fin_cases r <;> norm_num [crossed,dx]
    all_goals first
      | exact hasDerivAt_const _ _
      | exact hasDerivAt_id' t
      | exact (hasDerivAt_id' t).const_sub _
      | simpa using ((hasDerivAt_id' t).const_sub 5).const_sub 6
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  rw [(books hs).1]

theorem debt_deriv (i j : Row) :
    HasDerivAt (fun s => (first s).L i j) (unitA i * velocity j) t := by
  have h : HasDerivAt (fun s => edges s i j) (unitA i * velocity j) t := by
    fin_cases i <;> fin_cases j <;> norm_num [edges,unitA,velocity]
    all_goals first
      | exact hasDerivAt_const _ _
      | exact (hasDerivAt_id' t).const_sub _
      | exact hasDerivAt_id' t
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  rw [first_L hs]

theorem readouts :
    B (first t).network = ![0,5,6-t,1+t] ∧ B (last t).network = B (first t).network := by
  have h : (first t).network.Root 0 ∧ ∀ p, (first t).network.Root p →
      (first t).network.burden p = ![0,5,6-clip t,6-(5-clip t)] :=
    crossed_net 6 5 (clip t) (by rw [inside ht]; linarith [ht.1])
      (by rw [inside ht]; linarith [ht.2]) (by rw [inside ht]; linarith [ht.2])
      (by rw [inside ht]; linarith [ht.1])
  constructor
  · rw [← readout _ _ h.1,h.2 _ h.1,inside ht,show 6-(5-t) = 1+t by ring]
  have hz := spent (last t) (fun _ => Or.inr fun _ => le_rfl)
  rw [← readout _ _ hz.1,← readout _ _ h.1,hz.2 _ hz.1]
  funext i
  simp [Net.burden,ClearingAndReallocation.incoming]
  rfl

theorem first_slope (k : Row) :
    HasDerivAt (fun s => B (first s).network k) (velocity k) t := by
  have h : HasDerivAt (fun s : ℝ => ![0,5,6-s,1+s] k) (velocity k) t := by
    fin_cases k <;> norm_num [velocity]
    all_goals first
      | exact hasDerivAt_const _ _
      | exact (hasDerivAt_id' t).const_sub _
      | exact (hasDerivAt_id' t).const_add _
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  rw [(readouts hs).1]

theorem last_slope (k : Row) :
    HasDerivAt (fun s => B (last s).network k) (velocity k) t := by
  apply (first_slope ht k).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  rw [(readouts hs).2]


/-- The two summands of (13), evaluated on the actual book path. -/
def baseTerm (A : ℝ → Ledger) (s : ℝ) (k : Row) :=
  ∑ i, hit (A s) i k * deriv (fun z => (A z).network.b i) s

def debtTerm (A : ℝ → Ledger) (s : ℝ) (k : Row) :=
  ∑ i, ∑ j, alpha (A s) i * deriv (fun z => (A z).L i j) s *
    (hit (A s) j k - hit (A s) i k)

/-- The two summands of (15), retaining the endogenous target derivative. -/
def cashTerm (A : ℝ → Ledger) (s : ℝ) (k : Row) :=
  ∑ r, ∑ i, g (A s) k r i * deriv (fun z => (A z).x i r) s

def shareTerm (A : ℝ → Ledger) (s : ℝ) (k : Row) :=
  ∑ r, ∑ i, (hit (A s) i k - g (A s) k r i) * deriv (fun z => (A z).b i r) s

omit ht in
theorem sumRows (f : Row → ℝ) : ∑ i, f i = f 0 + (f 1 + (f 2 + f 3)) := by
  simp [Fin.sum_univ_succ]

omit ht in
theorem velocity_eq (k : Row) : -e 2 k + e 3 k = velocity k := by
  fin_cases k <;> simp +decide [e,velocity]

theorem first_terms (k : Row) :
    baseTerm first t k = 0 ∧ debtTerm first t k = velocity k ∧
    cashTerm first t k = velocity k ∧ shareTerm first t k = 0 := by
  have hb (i : Row) : deriv (fun s => (first s).network.b i) t = 0 :=
    (hasDerivAt_const t ((first t).network.b i)).deriv
  have hβ (i : Row) (r : Col) : deriv (fun s => (first s).b i r) t = 0 :=
    (hasDerivAt_const t ((first t).b i r)).deriv
  have hl (i j : Row) := (debt_deriv ht i j).deriv
  have hx (i : Row) (r : Col) := (outer_deriv ht i r).deriv
  refine ⟨by simp [baseTerm,hb],?_,?_,by simp [shareTerm,hβ]⟩
  · simp only [debtTerm,hl,(first_support ht).2,first_H ht,sumRows]
    simp +decide [unitA,velocity,hFirst]
    exact (by ring : _ = -e 2 k + e 3 k).trans (velocity_eq k)
  · simp only [cashTerm,hx,first_g ht,Fin.sum_univ_two,sumRows]
    simp [dx,unitA,creditor]
    exact (by ring : _ = -e 2 k + e 3 k).trans (velocity_eq k)

theorem last_terms (k : Row) :
    baseTerm last t k = velocity k ∧ debtTerm last t k = 0 ∧
    cashTerm last t k = 0 ∧ shareTerm last t k = velocity k := by
  have hβ (i : Row) (r : Col) : deriv (fun s => (last s).b i r) t = dx i r :=
    (outer_deriv ht i r).deriv
  have hb (i : Row) : deriv (fun s => (last s).network.b i) t = velocity i := by
    have he : ∑ r, dx i r = velocity i := by
      fin_cases i <;> norm_num [dx,velocity,Fin.sum_univ_two]
    rw [← he]
    exact (HasDerivAt.sum (u := Finset.univ) (fun r _ => outer_deriv ht i r)).deriv
  refine ⟨by simp [baseTerm,hb,last_H,e],by simp [debtTerm,(last_support t).2],
    by simp [cashTerm,last_g],?_⟩
  simp [shareTerm,last_g,last_H,hβ,e,Fin.sum_univ_two]
  fin_cases k <;> norm_num [dx,velocity]

/-- Joint coordinate certificate: same readout slope, different sources. -/
theorem KC_derivatives (k : Row) :
    HasDerivAt (fun s => B (first s).network k) (velocity k) t ∧
    HasDerivAt (fun s => B (last s).network k) (velocity k) t ∧
    (baseTerm first t k, debtTerm first t k, cashTerm first t k, shareTerm first t k) =
      (0, velocity k, velocity k, 0) ∧
    (baseTerm last t k, debtTerm last t k, cashTerm last t k, shareTerm last t k) =
      (velocity k, 0, 0, velocity k) := by
  obtain ⟨a,b,c,d⟩ := first_terms ht k
  obtain ⟨w,x,y,z⟩ := last_terms ht k
  exact ⟨first_slope ht k,last_slope ht k,by rw [a,b,c,d],by rw [w,x,y,z]⟩

end KCNetwork
