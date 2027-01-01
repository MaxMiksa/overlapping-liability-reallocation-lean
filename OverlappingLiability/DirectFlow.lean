import OverlappingLiability.ConfluenceNetwork

open Finset Absorption ClearingAndReallocation Segments Set Filter Topology
open PullbackAndConfluence NetworkRegularity
noncomputable section
namespace DirectFlow
variable {I : Type} [Fintype I]

def debt (N : Net I) (i j : I) := N.l i * N.P i j

theorem recover_matrix (L : I → I → ℝ) (b X W : I → ℝ)
    (h : ∀ i j, 0 ≤ L i j) (hb : ∀ i, 0 ≤ b i) (hx : ∀ i, 0 ≤ X i) (hc : X ≤ W)
    (he : ∀ i, nominal L i - ∑ j, L j i = b i - X i) :
    debt (fromMatrix L b X W h hb hx hc he) = L := by
  funext i j
  exact (mul_comm _ _).trans (route_mul h i j)

theorem debt_row (N : Net I) (i : I) : ∑ j, debt N i j = N.l i := by
  unfold debt
  rw [← mul_sum]
  by_cases h : N.l i = 0
  · rw [h,zero_mul]
  · rw [N.rows i h,mul_one]

theorem route_direct (N : Net I) (i j : I) : N.P i j = debt N i j / (∑ k, debt N i k) := by
  rw [debt_row]
  by_cases h : N.l i = 0
  · simp [h,N.zero i h]
  · rw [debt,mul_div_cancel_left₀ _ h]

variable [DecidableEq I]

def alpha (N : Net I) (i : I) := if N.l i = 0 then 0 else U N i / N.l i

theorem alpha_guard (N : Net I) (i : I) :
    alpha N i = U N i / N.l i ∧ alpha N i ∈ Icc (0:ℝ) 1 ∧
      (N.l i = 0 → U N i = 0 ∧ alpha N i = 0) := by
  obtain ⟨a,b⟩ := (unpaid N).1 i
  by_cases e : N.l i = 0
  · have z := le_antisymm (b.trans_eq e) a
    simp [alpha,e,z]
  · have p := lt_of_le_of_ne (N.cap i) (Ne.symm e)
    exact ⟨if_neg e,by rw [alpha, if_neg e]; exact ⟨div_nonneg a p.le,(div_le_one p).mpr b⟩,
      fun eq => (e eq).elim⟩

theorem read_direct (N : Net I) :
    B N = burden (debt N) N.b (U N) := by
  ext i
  simp only [B,net,Absorption.incoming,burden,route_direct]

theorem direct_bound (N M : Net I) (hw : M.W = N.W) :
    dist1 (B N) (B M) ≤ dist1 N.b M.b + 2 * ∑ i, dist1 (debt N i) (debt M i) := by
  have h : Root M.P M.l (M.b - N.W) (U M) := by
    rw [← hw]
    exact (select_correct (networkData M)).1
  exact stability (networkData N) (select_correct (networkData N)).1 h
    (fun i => (debt_row N i).symm) (fun i => (debt_row M i).symm)
    (fun _ _ => rfl) (fun _ _ => rfl)

variable {A : ℝ → Net I}

theorem branches (hl : ∀ i j, Piece fun t => debt (A t) i j)
    (hb : ∀ i, Piece fun t => (A t).b i) (hw : ∀ t, (A t).W = (A 0).W) :
    (∀ i j, Piece fun t => (A t).P i j) ∧
    (∀ i, Piece fun t => U (A t) i) ∧
    (∀ i, Piece fun t => B (A t) i) ∧
    (∀ i j, Piece fun t => H (A t).P (U (A t)) i j) ∧
    (∀ i, Piece fun t => alpha (A t) i) := by
  have hc (i : I) : Piece (fun t => (A t).l i) := by
    simpa only [debt_row] using Piece.sum Finset.univ (a:=fun t j => debt (A t) i j) (hl i)
  have hp (i j : I) : Piece (fun t => (A t).P i j) := by
    simp only [route_direct,debt_row]
    exact (hl i j).div (hc i)
  have hq (i : I) : Piece (fun t => ((A t).b - (A t).W) i) := by
    simp only [Pi.sub_apply,hw]
    exact (hb i).sub (Piece.const _)
  have hu := pieceRoot hp hc hq
  exact ⟨hp,hu,pieceNet hp hb hu,pieceH hp hu,fun i =>
    ((hc i).eq (Piece.const 0)).branch (Piece.const _) ((hu i).div (hc i))⟩

theorem direct_continuous {s : Set ℝ} (hl : ∀ i j, ContinuousOn (fun t => debt (A t) i j) s)
    (hb : ∀ i, ContinuousOn (fun t => (A t).b i) s)
    (hw : ∀ t, (A t).W = (A 0).W) (i : I) :
    ContinuousOn (fun t => B (A t) i) s := by
  intro t ht
  let E := fun z => dist1 (A z).b (A t).b + 2 * ∑ k, dist1 (debt (A z) k) (debt (A t) k)
  have hc : ContinuousOn E s := by
    apply ContinuousOn.add
    · apply sum_cont
      exact fun j => ((hb j).sub continuousOn_const).abs
    · apply ContinuousOn.mul continuousOn_const
      apply sum_cont
      intro k
      apply sum_cont
      exact fun j => ((hl k j).sub continuousOn_const).abs
  have he : E t = 0 := by simp [E,dist1]
  have hlim := (hc t ht).tendsto
  rw [he] at hlim
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ hlim
  intro z
  rw [Real.dist_eq]
  exact (Finset.single_le_sum (f:=fun j => |B (A z) j - B (A t) j|)
    (fun _ _ => abs_nonneg _) (mem_univ i)).trans
    (direct_bound (A z) (A t) ((hw t).trans (hw z).symm))

theorem direct_at (A : ℝ → Net I) (t : ℝ) (k : I)
    (hw : ∀ s, (A s).W = (A 0).W)
    (hl : ∀ i j, DifferentiableAt ℝ (fun s => debt (A s) i j) t)
    (hb : ∀ i, DifferentiableAt ℝ (fun s => (A s).b i) t)
    (hu : ∀ i, DifferentiableAt ℝ (fun s => U (A s) i) t)
    (st : ∀ i, ∀ᶠ s in 𝓝 t, U (A s) i = 0 ↔ U (A t) i = 0) :
    let N := (A t)
    let h := fun i => H N.P (U N) i k
    HasDerivAt (fun s => B (A s) k)
      ((∑ i, h i * deriv (fun s => (A s).b i) t) +
        ∑ i, ∑ j, U N i / N.l i * deriv (fun s => debt (A s) i j) t * (h j - h i)) t := by
  intro N h
  have fixB (i : I) (hi : U N i ≠ 0) : ∀ᶠ s in 𝓝 t, B (A s) i = B N i := by
    filter_upwards [st i] with s he
    rw [capped _ _ (mt he.mp hi),capped N i hi]
    exact congrFun ((hw s).trans (hw t).symm) i
  have hu' := select_correct (networkData N)
  have inv : IsUnit (block N.P (U N)) := nonsingular (networkData N) hu'.1 hu'.2
  by_cases hk : U N k = 0
  · simp only [read_direct]
    have lr : ∀ i, N.l i = ∑ j, debt N i j := fun i => (debt_row N i).symm
    simp only [lr]
    apply T3 (fun i j s => debt (A s) i j) (fun i s => (A s).b i)
      (fun i s => U (A s) i) h k t _ _
      (fun i j => (hl i j).hasDerivAt) (fun i => (hb i).hasDerivAt) hu _ hk
    · intro i hi
      constructor
      · unfold h
        rw [harmonic inv i k,if_neg (by simp [N,hi] : ¬0 < U N i)]
        by_cases e : i=k
        · simp [e]
        · simp [e,Ne.symm e]
      · exact (st i).mono fun _ he => he.mpr hi
    · intro i hi
      have hi' : 0 < U N i := lt_of_le_of_ne (hu'.1.nn i) hi.symm
      have he := harmonic inv i k
      rw [if_pos hi'] at he
      simpa only [N,h,route_direct] using he.symm
    · intro i hi
      simpa only [read_direct,N] using fixB i hi
    · exact Eventually.of_forall fun s i he => le_antisymm
        (((unpaid (A s)).1 i).2.trans_eq ((debt_row (A s) i).symm.trans he)) (((unpaid (A s)).1 i).1)
  · have hp : 0 < U N k := lt_of_le_of_ne (hu'.1.nn k) (Ne.symm hk)
    have hz : ∀ i, h i = 0 := fun i => harmonic_null _ _ _ hp
    simp only [hz,zero_mul,sub_self,mul_zero,sum_const_zero,add_zero]
    exact (hasDerivAt_const t (B N k)).congr_of_eventuallyEq (fixB k hk)

theorem T3_L (A : ℝ → Net I)
    (hx : ∀ i j, Piece fun t => debt (A t) i j)
    (hb : ∀ i, Piece fun t => (A t).b i) (hw : ∀ s, (A s).W = (A 0).W) :
    ∃ D : Finset ℝ, ∀ t ∉ D, ∀ k,
      let N := (A t)
      let h := fun i => H N.P (U N) i k
      HasDerivAt (fun s => B (A s) k)
        ((∑ i, h i * deriv (fun s => (A s).b i) t) +
          ∑ i, ∑ j, U N i / N.l i * deriv (fun s => debt (A s) i j) t * (h j - h i)) t := by
  have hu := (branches hx hb hw).2.1
  choose d hd using fun i j => (hx i j).diff
  choose e he using fun i => (hb i).diff
  choose f hf using fun i => (hu i).diff
  choose g hG using fun i => switch_free ((hu i).eq (Piece.const 0))
  refine ⟨Finset.univ.biUnion (fun i => (Finset.univ.biUnion (d i)) ∪ e i ∪ f i ∪ g i),
    fun t ht k => ?_⟩
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_union,not_exists,not_or] at ht
  exact direct_at A t k hw (fun i j => hd i j _ ((ht i).1.1.1 j))
    (fun i => he i _ (ht i).1.1.2) (fun i => hf i _ (ht i).1.2) (fun i => hG i _ (ht i).2)


variable {R C : Type} [Fintype R] [Fintype C] {o l u : R × C → ℝ}

def AdmissibleL (F : (R × C → ℝ) → Net I) (D : Set (R × C → ℝ)) :=
  ∀ x v b, v ∈ cycles R C → Chord D x v b →
    ∃ T : ℝ → Net I, (∀ t ∈ Icc 0 b, F (ray x v t) = T t) ∧
      (∀ i j, Piece fun t => debt (T t) i j) ∧ (∀ i, Piece fun t => (T t).b i) ∧
      (∀ i j, ContinuousOn (fun t => debt (T t) i j) (Icc 0 b)) ∧
      (∀ i, ContinuousOn (fun t => (T t).b i) (Icc 0 b)) ∧ (∀ t, (T t).W = (T 0).W)

omit [Fintype R] [Fintype C] in
theorem regular_L (F : (R × C → ℝ) → Net I) (D : Set (R × C → ℝ))
    (h : AdmissibleL F D) (i : I) : Regular D (cycles R C) (fun x => B (F x) i) := by
  intro x v b hv hc
  obtain ⟨T,he,hl,hb,cl,cb,hw⟩ := h x v b hv hc
  obtain ⟨S,hd⟩ := T3_L T hl hb hw
  have cont := direct_continuous cl cb hw i
  refine ⟨cont.congr (fun t ht => by simp [he t ht]),S,fun t ht hn => ?_⟩
  apply (hd t hn i).differentiableAt.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz
  simp [he z (Ioo_subset_Icc_self hz)]

theorem T4_L (F : (R × C → ℝ) → Net I) (h : AdmissibleL F (Slice (balanced R C) o l u)) :
    (∀ x ∈ Slice (balanced R C) o l u, ∀ y ∈ Slice (balanced R C) o l u,
      B (F x) = B (F y)) ↔
    ¬ ∃ i, Visible (Slice (balanced R C) o l u) (cycles R C) (fun x => B (F x) i) :=
  vectorT4 (regular_L F _ h)

end DirectFlow
