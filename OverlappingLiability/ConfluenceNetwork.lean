import OverlappingLiability.NetworkRegularity
import OverlappingLiability.PullbackAndConfluence

open Finset Absorption ClearingAndReallocation Segments Set Filter Topology
open PullbackAndConfluence
noncomputable section
namespace NetworkRegularity

variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I]

theorem switch_free {p : ℝ → Prop} (h : Test p) :
    ∃ D : Finset ℝ, ∀ t ∉ D, ∀ᶠ s in 𝓝 t, p s ↔ p t := by
  obtain ⟨D,hD⟩ := h
  refine ⟨D,fun t ht => ?_⟩
  obtain ⟨a,b,⟨ha,hb⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (D.isClosed.isOpen_compl.mem_nhds (show t ∈ (D : Set ℝ)ᶜ from ht))
  filter_upwards [Ioo_mem_nhds ha hb] with s hs
  rcases hD _ isPreconnected_Ioo (fun _ hx => hsub hx) with e|e
  · exact iff_of_true (e _ hs) (e _ ⟨ha,hb⟩)
  · exact iff_of_false (e _ hs) (e _ ⟨ha,hb⟩)

omit [DecidableEq I] in
theorem routing_formula (A : Book I K) (i j : I) :
    A.network.P i j = A.L i j / (∑ k, A.L i k) := by
  change routing A.L i j = A.L i j / nominal A.L i
  unfold routing
  split
  · simp [‹nominal A.L i = 0›]
  · rfl

theorem as_burden (A : Book I K) :
    B A.network = burden A.L A.network.b (U A.network) := by
  ext i
  simp only [B,net,Absorption.incoming,burden,routing_formula]

theorem capped (N : Net I) (k : I) (hk : U N k ≠ 0) : B N k = N.W k := by
  have r : Root N.P N.l (N.b - N.W) (U N) := (select_correct (networkData N)).1
  have h := root_pos r (lt_of_le_of_ne (r.nn k) hk.symm)
  rw [Pi.sub_apply] at h
  unfold B net
  linarith

theorem stable_derivative (A : ℝ → Book I K) (t : ℝ) (k : I)
    (hw : ∀ s, (A s).W = (A 0).W)
    (hl : ∀ i j, DifferentiableAt ℝ (fun s => (A s).L i j) t)
    (hb : ∀ i, DifferentiableAt ℝ (fun s => (A s).network.b i) t)
    (hu : ∀ i, DifferentiableAt ℝ (fun s => U (A s).network i) t)
    (st : ∀ i, ∀ᶠ s in 𝓝 t, U (A s).network i = 0 ↔ U (A t).network i = 0) :
    let N := (A t).network
    let h := fun i => H N.P (U N) i k
    HasDerivAt (fun s => B (A s).network k)
      ((∑ i, h i * deriv (fun s => (A s).network.b i) t) +
        ∑ i, ∑ j, U N i / N.l i * deriv (fun s => (A s).L i j) t * (h j - h i)) t := by
  intro N h
  have fixB (i : I) (hi : U N i ≠ 0) : ∀ᶠ s in 𝓝 t, B (A s).network i = B N i := by
    filter_upwards [st i] with s he
    rw [capped _ _ (mt he.mp hi),capped N i hi]
    exact congrFun ((hw s).trans (hw t).symm) i
  have hu' := select_correct (networkData N)
  have inv : IsUnit (block N.P (U N)) := nonsingular (networkData N) hu'.1 hu'.2
  by_cases hk : U N k = 0
  · simp only [as_burden]
    apply T3 (fun i j s => (A s).L i j) (fun i s => (A s).network.b i)
      (fun i s => U (A s).network i) h k t _ _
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
      simpa only [N,h,routing_formula] using he.symm
    · intro i hi
      simpa only [as_burden,N] using fixB i hi
    · exact Eventually.of_forall fun s i he => le_antisymm
        (((unpaid (A s).network).1 i).2.trans_eq he) (((unpaid (A s).network).1 i).1)
  · have hp : 0 < U N k := lt_of_le_of_ne (hu'.1.nn k) (Ne.symm hk)
    have hz : ∀ i, h i = 0 := fun i => harmonic_null _ _ _ hp
    simp only [hz,zero_mul,sub_self,mul_zero,sum_const_zero,add_zero]
    exact (hasDerivAt_const t (B N k)).congr_of_eventuallyEq (fixB k hk)

theorem T3_finite (A : ℝ → Book I K)
    (hx : ∀ i k, Piece fun t => (A t).x i k)
    (hb : ∀ i k, Piece fun t => (A t).b i k) (hw : ∀ s, (A s).W = (A 0).W) :
    ∃ D : Finset ℝ, ∀ t ∉ D, ∀ k,
      let N := (A t).network
      let h := fun i => H N.P (U N) i k
      HasDerivAt (fun s => B (A s).network k)
        ((∑ i, h i * deriv (fun s => (A s).network.b i) t) +
          ∑ i, ∑ j, U N i / N.l i * deriv (fun s => (A s).L i j) t * (h j - h i)) t := by
  have hu := (finite_breakpoints hx hb hw).2.1
  have hg (i : I) : Piece (fun t => (A t).network.b i) :=
    Piece.sum Finset.univ (a:=fun t k => (A t).b i k) (hb i)
  choose d hd using fun i j => (pieceDebt hx hb i j).diff
  choose e he using fun i => (hg i).diff
  choose f hf using fun i => (hu i).diff
  choose g hG using fun i => switch_free ((hu i).eq (Piece.const 0))
  refine ⟨Finset.univ.biUnion (fun i => (Finset.univ.biUnion (d i)) ∪ e i ∪ f i ∪ g i),
    fun t ht k => ?_⟩
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_union,not_exists,not_or] at ht
  exact stable_derivative A t k hw (fun i j => hd i j _ ((ht i).1.1.1 j))
    (fun i => he i _ (ht i).1.1.2) (fun i => hf i _ (ht i).1.2) (fun i => hG i _ (ht i).2)

variable {R C : Type} [Fintype R] [Fintype C] {o l u : R × C → ℝ}

/-- Admissibility concerns only the raw input fields on the chord.
Outside it a book can be extended by its endpoint values. -/
def Admissible (A : (R × C → ℝ) → Book I K) (D : Set (R × C → ℝ)) :=
  ∀ x v b, v ∈ cycles R C → Chord D x v b →
    ∃ T : ℝ → Book I K, (∀ t ∈ Icc 0 b, A (ray x v t) = T t) ∧
      (∀ i k, Piece fun t => (T t).x i k) ∧ (∀ i k, Piece fun t => (T t).b i k) ∧
      (∀ i k, ContinuousOn (fun t => (T t).x i k) (Icc 0 b)) ∧
      (∀ i k, ContinuousOn (fun t => (T t).b i k) (Icc 0 b)) ∧
      (∀ t, (T t).W = (T 0).W)

omit [Fintype R] [Fintype C] in
theorem regular_R (A : (R × C → ℝ) → Book I K) (D : Set (R × C → ℝ))
    (h : Admissible A D) (i : I) :
    Regular D (cycles R C) (fun x => B (A x).network i) := by
  intro x v b hv hc
  obtain ⟨T,he,hx,hb,cx,cb,hw⟩ := h x v b hv hc
  obtain ⟨cont,S,hd⟩ := along_chord hx hb cx cb hw i
  refine ⟨cont.congr (fun t ht => by simp [he t ht]),S,fun t ht hn => ?_⟩
  apply (hd t ht hn).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz
  simp [he z (Ioo_subset_Icc_self hz)]

theorem T4_R (A : (R × C → ℝ) → Book I K)
    (h : Admissible A (Slice (balanced R C) o l u)) :
    (∀ x ∈ Slice (balanced R C) o l u, ∀ y ∈ Slice (balanced R C) o l u,
      B (A x).network = B (A y).network) ↔
    ¬ ∃ i, Visible (Slice (balanced R C) o l u) (cycles R C) (fun x => B (A x).network i) := by
  simp only [not_exists,← T4 (regular_R A _ h _)]
  exact ⟨fun he i x hx y hy => congrFun (he x hx y hy) i,
    fun he x hx y hy => funext fun i => he i x hx y hy⟩


def actual (A : ℝ → Book I K) (k : K) (i : I) (s : ℝ) := (A s).x i k
def target (A : ℝ → Book I K) (k : K) (i : I) (s : ℝ) := (A s).b i k

omit [DecidableEq I] in
theorem match_combine (A : ℝ → Book I K) (i j : I) :
    combine (actual A) (target A) i j = fun t => (A t).L i j := by
  ext t
  apply sum_congr rfl
  intro k _
  change (A t).d k i * (A t).a k j / (∑ l, (A t).a k l) = (A t).item k i j
  rw [(A t).totals k,Book.item,share]
  split
  · simp [‹(A t).T k = 0›]
  · rfl

def slope (x : K → I → ℝ → ℝ) (t : ℝ) (k : K) (i : I) := deriv (x k i) t

omit [DecidableEq I] in
theorem branch_finite (A : ℝ → Book I K)
    (hx : ∀ i k, Piece fun t => (A t).x i k)
    (hb : ∀ i k, Piece fun t => (A t).b i k) :
    ∃ D : Finset ℝ, ∀ t ∉ D,
      Branch (actual A) (target A) (slope (actual A) t) (slope (target A) t) t := by
  choose d hd using fun k i => (hx i k).diff
  choose e he using fun k i => (hb i k).diff
  choose f hf using fun k i => switch_free ((hx i k).eq (hb i k))
  have hT (k : K) : Piece (fun t => ∑ i, max 0 ((A t).x i k - (A t).b i k)) :=
    Piece.sum Finset.univ fun i => (Piece.const _).max ((hx i k).sub (hb i k))
  choose g hg using fun k => switch_free ((hT k).eq (Piece.const 0))
  refine ⟨Finset.univ.biUnion (fun k =>
    (Finset.univ.biUnion fun i => d k i ∪ e k i ∪ f k i) ∪ g k),fun t ht => ?_⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, not_exists, not_or] at ht
  exact ⟨fun k i => (hd k i t ((ht k).1 i).1.1).hasDerivAt,
    fun k i => (he k i t ((ht k).1 i).1.2).hasDerivAt,
    fun k i hi => (hf k i t ((ht k).1 i).2).mono fun _ h => h.mpr hi,
    fun k hi => (hg k t (ht k).2).mono fun _ h => h.mpr hi⟩

/-- Equations (14)–(15) with no root, derivative or absorption certificate supplied. -/
theorem pullback_R (A : ℝ → Book I K)
    (hx : ∀ i k, Piece fun t => (A t).x i k)
    (hb : ∀ i k, Piece fun t => (A t).b i k) (hw : ∀ s, (A s).W = (A 0).W) :
    ∃ D : Finset ℝ, ∀ t ∉ D, ∀ k,
      let N := (A t).network
      let h := fun i => H N.P (U N) i k
      let g := gradient (actual A) (target A) (fun i => U N i / N.l i) h t
      HasDerivAt (fun s => B (A s).network k)
        ((∑ r, ∑ i, g r i * slope (actual A) t r i) +
         ∑ r, ∑ i, (h i - g r i) * slope (target A) t r i) t := by
  obtain ⟨D,hD⟩ := T3_finite A hx hb hw
  obtain ⟨E,hE⟩ := branch_finite A hx hb
  refine ⟨D ∪ E,fun t ht k => ?_⟩
  have hn := not_or.mp (mt Finset.mem_union.mpr ht)
  have branch := hE t hn.2
  have he (i : I) : deriv (fun s => (A s).network.b i) t =
      ∑ r, slope (target A) t r i :=
    (HasDerivAt.sum (u:=Finset.univ) (fun r _ => branch.hb r i)).deriv
  intro N h g
  unfold g
  rw [← assemble branch]
  simp only [match_combine]
  simpa only [he] using hD t hn.1 k


/- For fixed target shares on the real cells of a lifted table, admissibility
is derived, not a differentiability or continuity assumption on clearing. -/
omit [Fintype R] [Fintype C] [DecidableEq I] in
theorem fixed_inputs {D : Set (R × C → ℝ)} (A : (R × C → ℝ) → Book I K)
    (slot : I → K → R × C) (β : I → K → ℝ) (W : I → ℝ)
    (hx : ∀ z ∈ D, ∀ i k, (A z).x i k = z (slot i k))
    (hb : ∀ z ∈ D, (A z).b = β) (hw : ∀ z ∈ D, (A z).W = W) : Admissible A D := by
  intro x v b _ hc
  let clip := fun t : ℝ => max 0 (min t b)
  have c (t : ℝ) : clip t ∈ Icc 0 b :=
    ⟨le_max_left _ _,max_le hc.1.le (min_le_right _ _)⟩
  have fixed (t : ℝ) (ht : t ∈ Icc 0 b) : clip t = t := by
    rw [show clip t = max 0 (min t b) from rfl,min_eq_left ht.2,max_eq_right ht.1]
  let T := fun t => A (ray x v (clip t))
  have hp : Piece clip := by
    have hmin : Piece (fun t => min t b) := by
      simpa only [min_def] using (Piece.param.le (Piece.const b)).branch Piece.param (Piece.const b)
    exact (Piece.const 0).max hmin
  have cp : Continuous clip := continuous_const.max (continuous_id.min continuous_const)
  have ex (i : I) (k : K) :
      (fun t => (T t).x i k) = fun t => x (slot i k) + clip t * v (slot i k) :=
    funext fun t => hx _ (hc.2 _ (c t)) i k
  have eb (i : I) (k : K) : (fun t => (T t).b i k) = fun _ => β i k :=
    funext fun t => congrFun (congrFun (hb _ (hc.2 _ (c t))) i) k
  refine ⟨T,fun t ht => by simp [T,fixed t ht],?_,?_,?_,?_,fun t =>
    (hw _ (hc.2 _ (c t))).trans (hw _ (hc.2 _ (c 0))).symm⟩
  · intro i k
    rw [ex]
    exact (Piece.const _).add (hp.mul (Piece.const _))
  · intro i k
    rw [eb]
    exact Piece.const _
  · intro i k
    rw [ex]
    exact (continuous_const.add (cp.mul continuous_const)).continuousOn
  · intro i k
    rw [eb]
    exact continuousOn_const

end NetworkRegularity
