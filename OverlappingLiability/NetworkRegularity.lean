import OverlappingLiability.ClearingAndReallocation
import OverlappingLiability.RootBranches
open Finset Absorption ClearingAndReallocation Segments Set Filter Topology
noncomputable section
namespace NetworkRegularity
variable {I K : Type} [Fintype I] [Fintype K]

theorem networkData (N : Net I) : Data N.P N.l (N.b - N.W) := by
  refine ⟨N.pos, ?_, fun i hi => N.rows i hi.ne', N.cap, ?_⟩
  · intro i
    by_cases hi : N.l i = 0
    · simp [N.zero i hi]
    · exact (N.rows i hi).le
  · intro i
    change N.b i - N.W i + ClearingAndReallocation.incoming N.P N.l i ≤ N.l i
    linarith [N.balance i,N.cash i]

variable [DecidableEq I]

def U (N : Net I) := selectRoot N.P N.l (N.b - N.W)
def B (N : Net I) := net N.P N.b (U N)

theorem unpaid (N : Net I) : N.Unpaid (U N) := by
  have r := (select_correct (networkData N)).1
  exact ⟨fun i => ⟨r.nn i,r.cap i⟩,funext fun i => (r.eqn i).symm⟩

theorem readout (N : Net I) (p : I → ℝ) (hp : N.Root p) : N.burden p = B N := by
  have h := (N.duality (N.l - U N)).mpr (by simpa using unpaid N)
  rw [N.unique hp h]
  exact funext (N.net_loss _)

theorem greatest (N : Net I) : U N = N.l - N.greatest := by
  obtain ⟨hn,he⟩ := N.least_unpaid.1
  exact le_antisymm ((select_correct (networkData N)).2 _
    ⟨fun i => (hn i).1,fun i => (hn i).2,fun i => (congrFun he i).symm⟩)
    (N.least_unpaid.2 _ (unpaid N))

def delta (A : Book I K) (k : K) (i : I) := A.x i k - A.b i k

omit [DecidableEq I] in
theorem deltaSum (A : Book I K) (k : K) : ∑ i, delta A k i = 0 := by
  simp [delta,sum_sub_distrib,A.col]

omit [DecidableEq I] in
theorem match_eq (A : Book I K) : matched (delta A) = A.L := by
  ext i j
  apply sum_congr rfl
  intro k _
  have ht : total (delta A k) = A.T k := A.totals k
  simp only [paired,fractions,ht,Book.item,share,shortfall,excess,delta,neg_sub,
    Book.d,Book.a,mul_ite,mul_zero,mul_div_assoc]

omit [DecidableEq I] in
theorem routing_eq (A : Book I K) (i j : I) :
    A.network.l i * A.network.P i j = matched (delta A) i j := by
  rw [match_eq,mul_comm]
  exact route_mul (L:=A.L) (fun l _ => sum_nonneg fun k _ =>
    (share_bounds (le_max_left _ _) (le_max_left _ _) (A.d_le k l)).1) i j

theorem global_bound (A C : Book I K) (hw : C.W = A.W) :
    dist1 (B A.network) (B C.network) ≤ dist1 A.network.b C.network.b +
      3 * ∑ k, dist1 (delta A k) (delta C k) := by
  have h : Root C.network.P C.network.l (C.network.b - A.network.W) (U C.network) := by
    rw [show A.network.W = C.network.W from hw.symm]
    exact (select_correct (networkData C.network)).1
  exact stability_R _ _ (deltaSum A) (deltaSum C) (networkData A.network)
    (select_correct (networkData A.network)).1 h
    (fun i => by rw [match_eq]; rfl) (fun i => by rw [match_eq]; rfl)
    (routing_eq A) (routing_eq C)

variable {A : ℝ → Book I K}

omit [DecidableEq I] in
theorem pieceDebt (hx : ∀ i k, Piece fun t => (A t).x i k)
    (hb : ∀ i k, Piece fun t => (A t).b i k) (i j : I) :
    Piece (fun t => (A t).L i j) := by
  unfold Book.L
  apply Piece.sum
  intro k
  have hd (l : I) : Piece (fun t => (A t).d k l) :=
    (Piece.const _).max ((hb l k).sub (hx l k))
  have ha : Piece (fun t => (A t).a k j) := (Piece.const _).max ((hx j k).sub (hb j k))
  have ht : Piece (fun t => (A t).T k) := Piece.sum Finset.univ hd
  exact (ht.eq (Piece.const 0)).branch (Piece.const _) (((hd i).mul ha).div ht)

theorem finite_breakpoints (hx : ∀ i k, Piece fun t => (A t).x i k)
    (hb : ∀ i k, Piece fun t => (A t).b i k) (hw : ∀ t, (A t).W = (A 0).W) :
    (∀ i j, Piece fun t => (A t).network.P i j) ∧
    (∀ i, Piece fun t => U (A t).network i) ∧
    (∀ i, Piece fun t => B (A t).network i) ∧
    (∀ i j, Piece fun t => H (A t).network.P (U (A t).network) i j) ∧
    (∀ i, Piece fun t => U (A t).network i / (A t).network.l i) := by
  have hl := pieceDebt hx hb
  have hc (i : I) : Piece (fun t => (A t).network.l i) :=
    Piece.sum Finset.univ (a:=fun t j => (A t).L i j) (hl i)
  have hp (i j : I) : Piece (fun t => (A t).network.P i j) :=
    ((hc i).eq (Piece.const 0)).branch (Piece.const _) ((hl i j).div (hc i))
  have hg (i : I) : Piece (fun t => (A t).network.b i) :=
    Piece.sum Finset.univ (a:=fun t k => (A t).b i k) (hb i)
  have hq (i : I) : Piece (fun t => ((A t).network.b - (A t).network.W) i) := by
    change Piece (fun t => (A t).network.b i - (A t).W i)
    simp only [hw]
    exact (hg i).sub (Piece.const _)
  have hu := pieceRoot hp hc hq
  exact ⟨hp,hu,pieceNet hp hg hu,pieceH hp hu,fun i => (hu i).div (hc i)⟩

omit [DecidableEq I] [Fintype I] in
theorem sum_cont {s : Set ℝ} (S : Finset I) {f : ℝ → I → ℝ}
    (h : ∀ i, ContinuousOn (fun t => f t i) s) :
    ContinuousOn (fun t => ∑ i ∈ S, f t i) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (continuousOn_const (c:=(0:ℝ)) (s:=s))
  | @insert i S hi ih => simpa only [sum_insert hi] using (h i).add ih

theorem continuous_net {s : Set ℝ} (hx : ∀ i k, ContinuousOn (fun t => (A t).x i k) s)
    (hb : ∀ i k, ContinuousOn (fun t => (A t).b i k) s)
    (hw : ∀ t, (A t).W = (A 0).W) (i : I) :
    ContinuousOn (fun t => B (A t).network i) s := by
  intro t ht
  let E := fun z => dist1 (A z).network.b (A t).network.b +
      3 * ∑ k, dist1 (delta (A z) k) (delta (A t) k)
  have hc : ContinuousOn E s := by
    apply ContinuousOn.add
    · apply sum_cont
      intro j
      have h : ContinuousOn (fun z => (A z).network.b j) s :=
        sum_cont Finset.univ (f:=fun z k => (A z).b j k) (hb j)
      exact (h.sub continuousOn_const).abs
    · apply ContinuousOn.mul continuousOn_const
      apply sum_cont
      intro k
      apply sum_cont
      intro j
      exact (((hx j k).sub (hb j k)).sub continuousOn_const).abs
  have he : E t = 0 := by simp [E,dist1]
  have hlim := (hc t ht).tendsto
  rw [he] at hlim
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ hlim
  intro z
  rw [Real.dist_eq]
  exact (Finset.single_le_sum (f:=fun j => |B (A z).network j - B (A t).network j|)
    (fun _ _ => abs_nonneg _) (mem_univ i)).trans
    (global_bound (A z) (A t) ((hw t).trans (hw z).symm))

theorem along_chord {a b : ℝ} (hx : ∀ i k, Piece fun t => (A t).x i k)
    (hb : ∀ i k, Piece fun t => (A t).b i k)
    (cx : ∀ i k, ContinuousOn (fun t => (A t).x i k) (Icc a b))
    (cb : ∀ i k, ContinuousOn (fun t => (A t).b i k) (Icc a b))
    (hw : ∀ t, (A t).W = (A 0).W) (i : I) :
    ContinuousOn (fun t => B (A t).network i) (Icc a b) ∧
    ∃ D : Finset ℝ, ∀ t ∈ Ioo a b, t ∉ D → DifferentiableAt ℝ (fun z => B (A z).network i) t := by
  obtain ⟨D,hD⟩ := ((finite_breakpoints hx hb hw).2.2.1 i).diff
  exact ⟨continuous_net cx cb hw i,D,fun t _ => hD t⟩

end NetworkRegularity
