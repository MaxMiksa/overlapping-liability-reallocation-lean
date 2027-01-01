import OverlappingLiability.StatutoryDichotomy
import OverlappingLiability.ClearingAndReallocation
import OverlappingLiability.RationalSegments

noncomputable section
namespace DirectExamples
open ClearingAndReallocation Segments StatutoryDichotomy

def L {I : Type} [Fintype I] (N : Net I) (i j : I) := N.l i * N.P i j

def mutualNet (_ : ℝ) : Net (Fin 2) :=
  fromMatrix (fun i j => if i = j then 0 else 1) 0 0 0
    (by intro i j; dsimp; split <;> norm_num) (fun _ => le_rfl) (fun _ => le_rfl) le_rfl
    (by intro i; fin_cases i <;> norm_num [nominal, Fin.sum_univ_two])

theorem mutual_L (t : ℝ) (i j : Fin 2) : L (mutualNet t) i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [L, mutualNet, fromMatrix, routing, nominal, Fin.sum_univ_two]

theorem mutual_piece_L (i j : Fin 2) : Piece (fun t => L (mutualNet t) i j) :=
  Piece.const (L (mutualNet 0) i j)
theorem mutual_piece_b (i : Fin 2) : Piece (fun t => (mutualNet t).b i) := Piece.const 0
theorem mutual_continuous_L (i j : Fin 2) : Continuous (fun t => L (mutualNet t) i j) :=
  continuous_const (y := L (mutualNet 0) i j)
theorem mutual_continuous_b (i : Fin 2) : Continuous (fun t => (mutualNet t).b i) :=
  continuous_const
theorem mutual_W (t : ℝ) : (mutualNet t).W = 0 := rfl

theorem mutual_not_book (t : ℝ) {K : Type} [Fintype K] (A : Book (Fin 2) K) :
    A.network ≠ mutualNet t := by
  intro h
  have hb : ∑ i, A.network.l i ≤ ∑ i, A.network.X i := by
    change ∑ i, nominal A.L i ≤ ∑ i, ∑ k, A.x i k
    rw [Finset.sum_comm (f := fun i k => A.x i k)]
    exact A.uniform_bound.1.trans_le A.uniform_bound.2
  rw [h] at hb
  norm_num [mutualNet, fromMatrix, nominal, Fin.sum_univ_two] at hb

/-- Issuer (already settled), hub, first and second dedicated payers.
The two opposing face amounts are independent, not positive parts of a net claim. -/
structure Star where
  issuerPaid : ℝ
  w : ℝ
  reserve : ℝ
  advance : ℝ
  target : ℝ
  x : Bool → ℝ
  b : Bool → ℝ
  d : Bool → ℝ
  e : Bool → ℝ
  hi : 0 ≤ issuerPaid
  ha : 0 ≤ advance
  hw : advance ≤ w
  ht : 0 ≤ target
  hx : ∀ k, 0 ≤ x k
  hb : ∀ k, 0 ≤ b k
  hd : ∀ k, 0 ≤ d k
  he : ∀ k, 0 ≤ e k
  solvent : ∀ k, x k + e k ≤ reserve
  hub : d true + d false - (e true + e false) = target - advance
  leaf : ∀ k, e k - d k = b k - x k

namespace Star
variable (S : Star)

def face : Fin 4 → Fin 4 → ℝ :=
  ![![0,0,0,0], ![0,0,S.d true,S.d false], ![0,S.e true,0,0], ![0,S.e false,0,0]]

theorem nonneg (i j : Fin 4) : 0 ≤ S.face i j := by
  fin_cases i <;> fin_cases j <;> simp [face, S.hd, S.he]

def net : Net (Fin 4) :=
  fromMatrix S.face ![S.issuerPaid,S.target,S.b true,S.b false]
    ![S.issuerPaid,S.advance,S.x true,S.x false] ![S.issuerPaid,S.w,S.reserve,S.reserve]
    S.nonneg (by intro i; fin_cases i <;> simp [S.hi,S.ht,S.hb])
    (by intro i; fin_cases i <;> simp [S.hi,S.ha,S.hx])
    (by intro i; fin_cases i <;> simp [S.hw] <;>
        linarith [S.solvent true, S.solvent false, S.he true, S.he false])
    (by intro i; fin_cases i <;> simp [nominal, face, Fin.sum_univ_four, S.hub, S.leaf])

theorem raw (i j : Fin 4) : L S.net i j = S.face i j := by
  rw [L, mul_comm]
  exact route_mul S.nonneg i j

def D := S.d true + S.d false
def paid := min S.D (S.w - S.advance + (S.e true + S.e false))
def payment : Fin 4 → ℝ := ![0,S.paid,S.e true,S.e false]
def outlay (k : Bool) := S.x k + S.e k - S.paid * (S.d k / S.D)

theorem caps : S.net.l = ![0,S.D,S.e true,S.e false] := by
  funext i
  change nominal S.face i = _
  fin_cases i <;> simp [nominal, face, Fin.sum_univ_four, D]

theorem box : S.net.within S.payment := by
  have hp : 0 ≤ S.paid := le_min (add_nonneg (S.hd _) (S.hd _))
    (add_nonneg (sub_nonneg.mpr S.hw) (add_nonneg (S.he _) (S.he _)))
  intro i
  rw [S.caps]
  fin_cases i <;> simp [payment, hp, S.he, show S.paid ≤ S.D from min_le_left _ _]

theorem leaves {p : Fin 4 → ℝ} (h : S.net.within p) :
    S.net.pay p 2 = S.e true ∧ S.net.pay p 3 = S.e false := by
  have a := S.net.inc_pos h 2
  have b := S.net.inc_pos h 3
  simp only [Net.pay, S.caps]
  constructor
  · apply min_eq_left
    change S.e true ≤ S.reserve - S.x true + _
    linarith [S.solvent true]
  · apply min_eq_left
    change S.e false ≤ S.reserve - S.x false + _
    linarith [S.solvent false]

theorem hub_in {p : Fin 4 → ℝ} (a : p 2 = S.e true) (b : p 3 = S.e false) :
    ClearingAndReallocation.incoming S.net.P p 1 = S.e true + S.e false := by
  have full (i : Fin 4) : S.net.P i 1 * S.net.l i = S.face i 1 := by
    rw [mul_comm]; exact S.raw i 1
  have z : S.net.P 0 1 = 0 := S.net.zero 0 (by rw [S.caps]; rfl) 1
  have diag : S.net.P 1 1 = 0 := by simp [net, fromMatrix, routing, face]
  rw [S.caps] at full
  simp [ClearingAndReallocation.incoming, Fin.sum_univ_four, z, diag, a, b,
    show S.net.P 2 1 * S.e true = S.e true from full 2,
    show S.net.P 3 1 * S.e false = S.e false from full 3]

theorem root_iff (p : Fin 4 → ℝ) : S.net.Root p ↔ p = S.payment := by
  have step (h : S.net.within p) (a : p 2 = S.e true) (b : p 3 = S.e false) :
      S.net.pay p = S.payment := by
    have z : S.net.pay p 0 = 0 := by
      have f := S.net.pay_self h 0
      rw [S.caps] at f
      exact le_antisymm f.2 f.1
    have u : S.net.pay p 1 = S.paid := by
      rw [Net.pay, S.hub_in a b, S.caps]; rfl
    funext i
    fin_cases i
    · exact z
    · exact u
    · exact (S.leaves h).1
    · exact (S.leaves h).2
  constructor
  · rintro ⟨h,f⟩
    have q := S.leaves h
    rw [f] at q
    exact f.symm.trans (step h q.1 q.2)
  · intro e
    have h : S.net.within p := e.symm ▸ S.box
    exact ⟨h,(step h (by rw [e]; rfl) (by rw [e]; rfl)).trans e.symm⟩

theorem burden {p : Fin 4 → ℝ} (h : S.net.Root p) :
    S.net.burden p = ![S.issuerPaid,S.advance + S.paid - (S.e true + S.e false),
      S.outlay true,S.outlay false] := by
  rw [(S.root_iff p).mp h]
  have flow (j : Fin 4) :
      ClearingAndReallocation.incoming S.net.P S.payment j =
        S.paid * (S.face 1 j / S.D) + S.face 2 j + S.face 3 j := by
    have full (i : Fin 4) : S.net.P i j * S.net.l i = S.face i j := by
      rw [mul_comm]; exact S.raw i j
    rw [S.caps] at full
    have hubP : S.net.P 1 j = S.face 1 j / S.D := by
      change routing S.face 1 j = _
      have eq : nominal S.face 1 = S.D := congrFun S.caps 1
      rw [routing,eq]
      split
      · rw [‹S.D = 0›, div_zero]
      · rfl
    simp [ClearingAndReallocation.incoming, Fin.sum_univ_four, payment,
      show S.net.P 2 j * S.e true = S.face 2 j from full 2,
      show S.net.P 3 j * S.e false = S.face 3 j from full 3, hubP, mul_comm S.paid]
  have x : S.net.X = ![S.issuerPaid,S.advance,S.x true,S.x false] := rfl
  funext i
  simp only [Net.burden, x, flow]
  fin_cases i <;> simp [face, payment, outlay]

end Star

def clip (t : ℝ) := max 2 (3 - max 0 (3-t))

theorem clip_bounds (t : ℝ) : 2 ≤ clip t ∧ clip t ≤ 3 :=
  ⟨le_max_left _ _, max_le (by norm_num) (sub_le_self _ (le_max_left _ _))⟩

theorem clip_eq (t : ℝ) (lo : 2 ≤ t) (hi : t ≤ 3) : clip t = t := by
  rw [clip, max_eq_right (sub_nonneg.mpr hi), sub_sub_cancel, max_eq_right lo]

theorem clip_piece : Piece clip :=
  (Piece.const 2).max ((Piece.const 3).sub ((Piece.const 0).max ((Piece.const 3).sub Piece.param)))

theorem clip_continuous : Continuous clip :=
  continuous_const.max (continuous_const.sub (continuous_const.max (continuous_const.sub continuous_id)))

def kcStar (t : ℝ) : Star where
  issuerPaid := 0
  w := 5
  reserve := 6
  advance := 5
  target := 6
  x := pair (6-clip t) (6-(5-clip t))
  b := both 3
  d := pair (dueA (clip t)) (dueA (5-clip t))
  e := pair (dueE (clip t)) (dueE (5-clip t))
  hi := le_rfl
  ha := by norm_num
  hw := le_rfl
  ht := by norm_num
  hx := by intro k; cases k <;> simp [pair] <;> linarith [(clip_bounds t).1,(clip_bounds t).2]
  hb := by intro k; norm_num [both]
  hd := by intro k; cases k <;> simp [pair,dueA] <;> linarith [(clip_bounds t).1,(clip_bounds t).2]
  he := by intro k; cases k <;> simp [pair,dueE] <;> linarith [(clip_bounds t).1,(clip_bounds t).2]
  solvent := by
    intro k; cases k <;> simp [pair,dueE] <;> linarith [(clip_bounds t).1,(clip_bounds t).2]
  hub := by simp [pair,dueA,dueE]; ring
  leaf := by intro k; cases k <;> simp [pair,both,dueA,dueE] <;> ring

def kc (t : ℝ) := (kcStar t).net

theorem kc_W (t : ℝ) : (kc t).W = ![0,5,6,6] := rfl
theorem kc_b (t : ℝ) : (kc t).b = ![0,6,3,3] := rfl
theorem kc_X (t : ℝ) (lo : 2 ≤ t) (hi : t ≤ 3) : (kc t).X = ![0,5,6-t,1+t] := by
  change ![(0:ℝ),5,6-clip t,6-(5-clip t)] = _
  rw [clip_eq t lo hi,show 6-(5-t) = 1+t by ring]

theorem kc_piece_b (i : Fin 4) : Piece (fun t => (kc t).b i) := Piece.const ((kc 0).b i)
theorem kc_continuous_b (i : Fin 4) : Continuous (fun t => (kc t).b i) := continuous_const (y := (kc 0).b i)

theorem kc_piece_L (i j : Fin 4) : Piece (fun t => L (kc t) i j) := by
  have a {f : ℝ → ℝ} (h : Piece f) : Piece (fun t => dueA (f t)) :=
    ((Piece.const 4).sub h).div (Piece.const 2)
  have e {f : ℝ → ℝ} (h : Piece f) : Piece (fun t => dueE (f t)) :=
    (h.sub (Piece.const 2)).div (Piece.const 2)
  have c := (Piece.const 5).sub clip_piece
  simp only [kc, Star.raw]
  fin_cases i <;> fin_cases j <;> first
    | exact Piece.const 0
    | exact a clip_piece
    | exact a c
    | exact e clip_piece
    | exact e c

theorem kc_continuous_L (i j : Fin 4) : Continuous (fun t => L (kc t) i j) := by
  simp only [kc, Star.raw]
  fin_cases i <;> fin_cases j <;> simp [Star.face,kcStar,pair,dueA,dueE,clip] <;> fun_prop

theorem kc_root_iff (t : ℝ) (lo : 2 ≤ t) (hi : t ≤ 3) (p : Fin 4 → ℝ) :
    (kc t).Root p ↔ p = ![0,1/2,dueE t,dueE (5-t)] := by
  rw [kc, Star.root_iff, Star.payment]
  have hp : (kcStar t).paid = 1/2 := by
    simp [Star.paid, Star.D, kcStar, pair, dueA, dueE, min_def]
    split <;> linarith
  rw [hp]
  simp [kcStar, pair, clip_eq t lo hi]

theorem kc_burden (t : ℝ) (lo : 2 ≤ t) (hi : t ≤ 3) {p : Fin 4 → ℝ} (h : (kc t).Root p) :
    (kc t).burden p = ![0,5,separate t,separate (5-t)] := by
  rw [kc, Star.burden _ h]
  have hp : (kcStar t).paid = 1/2 := congrFun
    ((kc_root_iff t lo hi _).mp (((kcStar t).root_iff _).mpr rfl)) 1
  have hd : (kcStar t).D = 3/2 := by simp [Star.D,kcStar,pair,dueA]; ring
  have r (s : ℝ) : rate s = 1/3 := by
    unfold rate dueA dueE
    rw [min_eq_right (by linarith)]
    apply (div_eq_iff (by linarith)).mpr
    ring
  funext i
  fin_cases i <;> simp only [Star.outlay,hp,hd] <;> simp [separate,r,kcStar,pair,dueE,clip_eq t lo hi] <;> ring

theorem kc_L (t : ℝ) (lo : 2 ≤ t) (hi : t ≤ 3) :
    L (kc t) = ![![0,0,0,0],![0,0,dueA t,dueA (5-t)],
      ![0,dueE t,0,0],![0,dueE (5-t),0,0]] := by
  funext i j
  rw [kc, Star.raw]
  simp [Star.face,kcStar,pair,clip_eq t lo hi]

theorem kc_incidence (t : ℝ) (lo : 2 ≤ t) (hi : t ≤ 3) {p : Fin 4 → ℝ} (h : (kc t).Root p) :
    (kc t).burden p = ![0,5,(13-t)/3,(8+t)/3] := by
  obtain ⟨_,_,_,_,_,_,_,_,a⟩ := KC_separate t lo hi
  obtain ⟨_,_,_,_,_,_,_,_,b⟩ := KC_separate (5-t) (by linarith) (by linarith)
  rw [kc_burden t lo hi h,a,b,show (13-(5-t))/3 = (8+t)/3 by ring]

/-- Cash already returned by the issuer reduces both advances before clearing. -/
theorem yi_adjustment (s : ℝ) (lo : 0 ≤ s) (hi : s ≤ 2) :
    0 ≤ adjusted s ∧ adjusted s ≤ s ∧ 3 - adjusted s = 4-s-(issuer-refund s) := by
  obtain ⟨_,_,a,b⟩ := Yi_issuer_split s lo hi
  have c : excessA s ≤ s := max_le (by linarith) lo
  unfold adjusted
  rw [issuer_cash.1]
  exact ⟨sub_nonneg.mpr (b.trans c),sub_le_self _ a,by ring⟩

theorem yi_basis (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2) :
    (∀ k, 0 ≤ basis t k ∧ basis t k ≤ 2) ∧ ∑ k, basis t k ≤ 2 := by
  obtain ⟨a,b,_⟩ := yi_adjustment t lo hi
  obtain ⟨c,d,_⟩ := yi_adjustment (2-t) (by linarith) (by linarith)
  constructor
  · intro k; cases k <;> simp [basis,pair] <;> constructor <;> linarith
  · simp [Fintype.sum_bool,basis,pair]; linarith

def yiStar (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2) (a : Bool → ℝ)
    (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 3) : Star where
  issuerPaid := 2
  w := 2
  reserve := 4
  advance := ∑ k, basis t k
  target := ∑ k, a k
  x k := 3 - basis t k
  b k := 3 - a k
  d := debt a (basis t)
  e := debt (basis t) a
  hi := by norm_num
  ha := Finset.sum_nonneg fun k _ => ((yi_basis t lo hi).1 k).1
  hw := (yi_basis t lo hi).2
  ht := Finset.sum_nonneg fun k _ => (ha k).1
  hx := by intro k; linarith [((yi_basis t lo hi).1 k).2]
  hb := fun k => sub_nonneg.mpr (ha k).2
  hd := fun k => (debt_le _ _ k).1
  he := fun k => (debt_le _ _ k).1
  solvent := by
    intro k
    have d : debt (basis t) a k ≤ basis t k :=
      max_le (sub_le_self _ (ha k).1) ((yi_basis t lo hi).1 k).1
    linarith
  hub := by simpa only [total,Fintype.sum_bool] using totals a (basis t)
  leaf := by intro k; rw [balance]; ring

theorem yi_root_iff (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2) (a : Bool → ℝ)
    (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 3) (p : ℝ) (q : Bool → ℝ) :
    (yiStar t lo hi a ha).net.Root ![0,p,q true,q false] ↔
      starRoot (both 3) a (basis t) (both 4) 2 p q := by
  rw [Star.root_iff, K2_clearing _ _ _ _ _ (yi_basis t lo hi).2
    (by intro k; unfold both; linarith [((yi_basis t lo hi).1 k).1])
    (by intro k; unfold both; linarith [(ha k).1])]
  have hp : (yiStar t lo hi a ha).paid = pay a (basis t) 2 := by
    simp [Star.paid,Star.D,yiStar,pay,total,Fintype.sum_bool]
  rw [Star.payment,hp]
  constructor
  · intro h
    refine ⟨congrFun h 1, ?_⟩
    funext k
    cases k
    · exact congrFun h 3
    · exact congrFun h 2
  · rintro ⟨rfl,rfl⟩; rfl

theorem yi_outlay (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2) (a : Bool → ℝ)
    (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 3) (k : Bool) :
    (yiStar t lo hi a ha).outlay k = cost (both 3) a (basis t) 2 k := by
  have sh : StatutoryDichotomy.share a (basis t) k = debt a (basis t) k / total a (basis t) := by
    unfold StatutoryDichotomy.share
    split
    · rw [‹total a (basis t) = 0›, div_zero]
    · rfl
  rw [cost,sh]
  simp [Star.outlay,Star.paid,Star.D,yiStar,both,pay,total,Fintype.sum_bool]

theorem yi_burden (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2) (a : Bool → ℝ)
    (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 3) (hs : 2 ≤ ∑ k, a k)
    {p : Fin 4 → ℝ} (h : (yiStar t lo hi a ha).net.Root p) :
    (yiStar t lo hi a ha).net.burden p =
      ![2,2,cost (both 3) a (basis t) 2 true,cost (both 3) a (basis t) 2 false] := by
  rw [Star.burden _ h,yi_outlay,yi_outlay]
  have e := totals a (basis t)
  simp only [total,Fintype.sum_bool] at e hs
  have hub : (yiStar t lo hi a ha).advance + (yiStar t lo hi a ha).paid -
      ((yiStar t lo hi a ha).e true + (yiStar t lo hi a ha).e false) = 2 := by
    simp only [Star.paid,Star.D,yiStar,Fintype.sum_bool]
    rw [min_eq_right (by linarith)]
    ring
  rw [hub]; rfl

def yiRevised (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2) :=
  (yiStar t lo hi (both (3/2)) (by intro k; norm_num [both])).net

def yiFixed (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2) :=
  (yiStar t lo hi (both 1) (by intro k; norm_num [both])).net

theorem yi_revised (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2) {p : Fin 4 → ℝ}
    (h : (yiRevised t lo hi).Root p) :
    (yiRevised t lo hi).burden p = ![2,2,revisedCost t true,revisedCost t false] := by
  have c : revisedCost t = cost (both 3) (both (3/2)) (basis t) 2 := by
    rw [revisedCost,issuer_cash.2.2,issuer_cash.1]; norm_num
  rw [c]
  exact yi_burden t lo hi (both (3/2)) (by intro k; norm_num [both])
    (by norm_num [Fintype.sum_bool,both]) h

theorem yi_fixed (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2) {p : Fin 4 → ℝ}
    (h : (yiFixed t lo hi).Root p) :
    (yiFixed t lo hi).burden p = ![2,2,2,2] := by
  have eq := yi_burden t lo hi (both 1) (by intro k; norm_num [both])
    (by norm_num [Fintype.sum_bool,both]) h
  rw [Yi_fixed t lo hi] at eq
  exact eq

/-- Retain the original claim against A. The effective target records only
the adjusted advance plus this claim; no new reassessment is imposed. -/
def retainedTarget (t : ℝ) (k : Bool) :=
  basis t k + rawDue (pair t (2-t) k)

theorem retained_bounds (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2) (k : Bool) :
    1 ≤ retainedTarget t k ∧ retainedTarget t k ≤ 3 := by
  have aux (s : ℝ) (l : 0 ≤ s) (u : s ≤ 2) :
      1 ≤ adjusted s + rawDue s ∧ adjusted s + rawDue s ≤ 3 := by
    obtain ⟨_,_,a,b⟩ := Yi_issuer_split s l u
    unfold adjusted rawDue
    unfold excessA at b
    rcases le_total s 1 with e | e
    · rw [max_eq_right (sub_nonpos.mpr e)] at b
      rw [max_eq_left (sub_nonneg.mpr e)]
      constructor <;> linarith
    · rw [max_eq_left (sub_nonneg.mpr e)] at b
      rw [max_eq_right (sub_nonpos.mpr e)]
      constructor <;> linarith
  cases k
  · exact aux (2-t) (by linarith) (by linarith)
  · exact aux t lo hi

theorem retained_valid (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2) (k : Bool) :
    0 ≤ retainedTarget t k ∧ retainedTarget t k ≤ 3 :=
  ⟨le_trans zero_le_one (retained_bounds t lo hi k).1,(retained_bounds t lo hi k).2⟩

def yiRetained (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2) :=
  (yiStar t lo hi (retainedTarget t) (retained_valid t lo hi)).net

theorem retained_cost (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2) (k : Bool) :
    cost (both 3) (retainedTarget t) (basis t) 2 k = oldCost (pair t (2-t) k) := by
  have d (j : Bool) : debt (retainedTarget t) (basis t) j = rawDue (pair t (2-t) j) := by
    rw [debt,retainedTarget,add_sub_cancel_left]
    exact max_eq_left (le_max_right _ _)
  have e (j : Bool) : debt (basis t) (retainedTarget t) j = 0 := by
    rw [debt, max_eq_right]
    exact sub_nonpos.mpr (le_add_of_nonneg_right (le_max_right _ _))
  have splitPay (s : ℝ) :
      min (rawDue s + rawDue (2-s)) (refund s + refund (2-s)) *
        (if rawDue s + rawDue (2-s) = 0 then 0 else rawDue s / (rawDue s + rawDue (2-s))) =
        rawPaid s := by
    by_cases z : rawDue s = 0
    · have pos (u : ℝ) : 0 ≤ refund u := by
        unfold refund
        split
        · exact le_rfl
        · rw [issuer_cash.1]
          exact div_nonneg (mul_nonneg zero_le_one (le_max_right _ _))
            (add_nonneg (le_max_right _ _) (le_max_right _ _))
      simp [rawPaid,z,min_eq_left (add_nonneg (pos s) (pos (2-s)))]
    · have l : s ≤ 1 := le_of_not_gt fun h =>
        z (max_eq_right (sub_nonpos.mpr h.le))
      have u : rawDue (2-s) = 0 := max_eq_right (by linarith)
      simp [rawPaid,u,z]
  have cash : 2 - (∑ j, basis t j) = refund t + refund (2-t) := by
    simp [Fintype.sum_bool,basis,pair,adjusted]; ring
  rw [cost,e,add_zero,pay,cash,StatutoryDichotomy.share]
  simp only [total,Fintype.sum_bool,d,e,add_zero]
  cases k
  · have q := splitPay (2-t)
    rw [show 2-(2-t) = t by ring,add_comm (rawDue (2-t)),add_comm (refund (2-t))] at q
    simp only [basis,pair,if_true,Bool.false_eq_true,if_false,both,q,oldCost,
      (yi_adjustment (2-t) (by linarith) (by linarith)).2.2]
  · simp only [basis,pair,if_true,Bool.false_eq_true,if_false,both,splitPay t,oldCost,
      (yi_adjustment t lo hi).2.2]

theorem yi_retained (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2) {p : Fin 4 → ℝ}
    (h : (yiRetained t lo hi).Root p) :
    (yiRetained t lo hi).burden p = ![2,2,oldCost t,oldCost (2-t)] := by
  have hs : 2 ≤ ∑ k, retainedTarget t k := by
    rw [Fintype.sum_bool]
    linarith [(retained_bounds t lo hi true).1,(retained_bounds t lo hi false).1]
  have eq := yi_burden t lo hi (retainedTarget t) (retained_valid t lo hi) hs h
  rw [retained_cost t lo hi,retained_cost t lo hi] at eq
  exact eq

theorem mutual_root_iff (t : ℝ) (p : Fin 2 → ℝ) :
    (mutualNet t).Root p ↔ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ p = fun _ => s := by
  have cap : (mutualNet t).l = fun _ => 1 := by
    funext i
    fin_cases i <;> norm_num [mutualNet,fromMatrix,nominal,Fin.sum_univ_two]
  have route (i j : Fin 2) : (mutualNet t).P i j = if i = j then 0 else 1 := by
    simpa only [L,cap,one_mul] using mutual_L t i j
  have cash (i : Fin 2) : (mutualNet t).e i = 0 := sub_self 0
  constructor
  · rintro ⟨b,f⟩
    unfold Net.within at b
    rw [cap] at b
    have eq := congrFun f 0
    norm_num [Net.pay,cap,cash,ClearingAndReallocation.incoming,Fin.sum_univ_two,route,
      min_eq_right (b 1).2] at eq
    refine ⟨p 0,(b 0).1,(b 0).2,?_⟩
    funext i
    fin_cases i
    · rfl
    · exact eq
  · rintro ⟨s,l,u,rfl⟩
    refine ⟨fun i => ⟨l,by rw [cap]; exact u⟩,?_⟩
    funext i
    fin_cases i <;> norm_num [Net.pay,cap,cash,ClearingAndReallocation.incoming,
      Fin.sum_univ_two,route,min_eq_right u]

theorem mutual_burden (t : ℝ) {p : Fin 2 → ℝ} (h : (mutualNet t).Root p) :
    (mutualNet t).burden p = 0 := by
  exact ((mutualNet t).no_shortage h).mpr le_rfl

theorem kc_payments (t : ℝ) (lo : 2 ≤ t) (hi : t ≤ 3)
    {p : Fin 4 → ℝ} (h : (kc t).Root p) :
    (kc t).l 1 = 3/2 ∧ p 1 = 1/2 ∧ p 1 / (kc t).l 1 = rate t ∧
    (∀ j, p 1 * (kc t).P 1 j = rate t * L (kc t) 1 j) ∧
    (∀ i, i = 2 ∨ i = 3 → ∀ j, p i * (kc t).P i j = L (kc t) i j) := by
  have cap : (kc t).l 1 = 3/2 := by
    rw [kc,Star.caps]
    simp [Star.D,kcStar,pair,dueA]; ring
  have f := (kc_root_iff t lo hi p).mp h
  have pa : p 1 = 1/2 := congrFun f 1
  obtain ⟨_,_,_,_,_,_,r,_,_⟩ := KC_separate t lo hi
  refine ⟨cap,pa,by rw [cap,pa,r]; norm_num,?_,?_⟩
  · intro j
    rw [L,pa,cap,r]; ring
  · intro i hidx j
    have full : p i = (kc t).l i := by
      rw [f,kc,Star.caps]
      rcases hidx with rfl | rfl <;> simp [kcStar,pair,clip_eq t lo hi]
    rw [full,L]

theorem yi_X (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2) (a : Bool → ℝ)
    (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 3) :
    (yiStar t lo hi a ha).net.X = ![2,2-(refund t + refund (2-t)),
      4-t-(issuer-refund t),4-(2-t)-(issuer-refund (2-t))] := by
  change ![(2:ℝ),∑ k, basis t k,3-adjusted t,3-adjusted (2-t)] = _
  rw [(yi_adjustment t lo hi).2.2,(yi_adjustment (2-t) (by linarith) (by linarith)).2.2]
  have e : ∑ k, basis t k = 2-(refund t + refund (2-t)) := by
    simp [Fintype.sum_bool,basis,pair,adjusted]; ring
  rw [e]

end DirectExamples
