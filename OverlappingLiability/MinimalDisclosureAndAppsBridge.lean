import OverlappingLiability.MinimalDisclosureAndApps
import OverlappingLiability.PullbackAndConfluence

namespace MinimalDisclosureAndApps
open PullbackAndConfluence Finset
open scoped Classical
noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E]
  {K : Submodule ℝ (E → ℝ)} {o l u : E → ℝ} {Y : (E → ℝ) → ℝ}

variable {A : Set (E → ℝ)}

def edge (K : Submodule ℝ (E → ℝ)) (A : Set (E → ℝ)) (o l u : E → ℝ) (Y : (E → ℝ) → ℝ)
    (U F : Finset E) : Prop :=
  ∃ v ∈ A, Visible (Slice K o l u) {v} Y ∧ supp v ∩ U = F

theorem realizes (U F : Finset E) (h : edge K A o l u Y U F) :
    conflict (fun x : Slice K o l u => x.val) (fun x => Y x.val) U F := by
  obtain ⟨v,hv,⟨x,w,b,hw,ch,t,ht,d⟩,rfl⟩ := h
  change w = v at hw
  subst w
  have ne : ∃ a ∈ Set.Icc 0 b, Y (ray x v a) ≠ Y (ray x v t) := by
    by_contra! bad
    apply d
    apply HasDerivAt.deriv
    apply (hasDerivAt_const t (Y (ray x v t))).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz
    exact bad z (Set.Ioo_subset_Icc_self hz)
  obtain ⟨a,ha,n⟩ := ne
  have atn : a ≠ t := fun e => n (by rw [e])
  refine ⟨⟨_,ch.2 a ha⟩,⟨_,ch.2 t (Set.Ioo_subset_Icc_self ht)⟩,n,?_⟩
  ext e
  simp only [diff,mem_filter,supp,mem_inter,mem_univ,true_and,ray,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,add_right_inj]
  exact ⟨fun h => ⟨fun z => h.2 (by rw [z,mul_zero,mul_zero]),h.1⟩,
    fun h => ⟨h.2,fun e => atn (mul_right_cancel₀ h.1 (add_left_cancel e))⟩⟩

theorem visibleHit (generate : Generates K A) (reg : Regular (Slice K o l u) A Y)
    {Q U : Finset E} (sub : Q ⊆ U) :
    Enough (fun x : Slice K o l u => x.val) (fun x => Y x.val) Q ↔
      Hits (edge K A o l u Y U) Q := by
  constructor
  · intro h F hf
    exact (hitDiff _ _ sub).mp h F (realizes U F hf)
  · intro hit x y eq
    let C := {v | v ∈ A ∧ ∀ e ∈ Q, v e = 0}
    have gen : Generates (silent K Q) C := by
      intro d hd n
      obtain ⟨v,hv,k,nv,a⟩ := generate d hd.1 n
      have z : ∀ e ∈ Q, v e = 0 := by
        intro e he
        by_contra neq
        have p := a e neq
        rw [hd.2 e he,zero_div] at p
        exact lt_irrefl _ p
      exact ⟨v,⟨hv,z⟩,⟨k,z⟩,nv,a⟩
    have inc : Slice (silent K Q) x.val l u ⊆ Slice K o l u := by
      intro z hz
      exact ⟨by simpa using K.add_mem hz.1.1 x.property.1,hz.2⟩
    have lift : ∀ a v b, Chord (Slice (silent K Q) x.val l u) a v b →
        Chord (Slice K o l u) a v b := fun _ _ _ h => ⟨h.1,fun t ht => inc (h.2 t ht)⟩
    have r : Regular (Slice (silent K Q) x.val l u) C Y :=
      fun a v b hv h => reg a v b hv.1 (lift a v b h)
    have nv : ¬ Visible (Slice (silent K Q) x.val l u) C Y := by
      rintro ⟨a,v,b,hv,ch,t,ht,d⟩
      obtain ⟨e,he,hm⟩ := hit (supp v ∩ U)
        ⟨v,hv.1,⟨a,v,b,rfl,lift _ _ _ ch,t,ht,d⟩,rfl⟩
      exact (mem_filter.mp (mem_inter.mp hm).1).2 (hv.2 e he)
    have sx : x.val ∈ Slice (silent K Q) x.val l u :=
      ⟨by rw [sub_self]; exact (silent K Q).zero_mem,x.property.2⟩
    have sy : y.val ∈ Slice (silent K Q) x.val l u :=
      ⟨⟨by simpa using K.sub_mem y.property.1 x.property.1,
        fun e he => sub_eq_zero.mpr (eq e he).symm⟩,y.property.2⟩
    exact (confluence gen r).mpr nv _ sx _ sy

theorem visibleCore (generate : Generates K A) (reg : Regular (Slice K o l u) A Y) (U : Finset E) :
    core (edge K A o l u Y U) =
      core (conflict (fun x : Slice K o l u => x.val) (fun x => Y x.val) U) := by
  apply sameCore (realizes U)
  intro F hf
  by_contra! miss
  have hit : Hits (edge K A o l u Y U) (U \ F) := by
    intro G hg
    obtain ⟨e,he,n⟩ := Finset.not_subset.mp (miss G hg)
    obtain ⟨_,_,_,rfl⟩ := hg
    exact ⟨e,mem_sdiff.mpr ⟨(mem_inter.mp he).2,n⟩,he⟩
  have sub : U \ F ⊆ U := sdiff_subset
  obtain ⟨e,he,ne⟩ := (hitDiff _ _ sub).mp ((visibleHit generate reg sub).mpr hit) F hf
  exact (mem_sdiff.mp he).2 ne



theorem visibleOptimum (generate : Generates K A) (reg : Regular (Slice K o l u) A Y)
    (U : Finset E) (w : E → ℝ) (ok : ¬ edge K A o l u Y U ∅) :
    ∃ Q ⊆ U, Enough (fun x : Slice K o l u => x.val) (fun x => Y x.val) Q ∧
      ∀ P ⊆ U, Hits (edge K A o l u Y U) P → ∑ e ∈ Q, w e ≤ ∑ e ∈ P, w e := by
  have hit : Hits (edge K A o l u Y U) U := by
    intro F hf
    obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr (show F ≠ ∅ from fun eq => ok (eq ▸ hf))
    obtain ⟨_,_,_,rfl⟩ := hf
    exact ⟨e,(mem_inter.mp he).2,he⟩
  obtain ⟨Q,s,h,m⟩ := minCost (fun x : Slice K o l u => x.val) (fun x => Y x.val) U w
    ((emptyEdge _ _ _).mp ⟨U,Subset.refl _,(visibleHit generate reg (Subset.refl U)).mpr hit⟩)
  exact ⟨Q,s,h,fun P p b => m P p ((t5a _ _ p).mp ((visibleHit generate reg p).mpr b))⟩

omit [DecidableEq E] in
theorem circuitSupport {v : E → ℝ} (hv : v ∈ Circuits K) : circuit K (supp v) := by
  refine ⟨⟨v,hv.1,hv.2.1,fun i hi => by simpa [supp] using hi⟩,?_⟩
  rintro G ⟨w,hw,nw,z⟩ sub
  have sw : supp w ⊆ G := by
    intro i hi
    by_contra n
    exact (mem_filter.mp hi).2 (z i n)
  by_contra miss
  exact hv.2.2 w hw nw ⟨Subset.trans sw sub,fun s => miss (Subset.trans s sw)⟩

theorem strictSaving (reg : Regular (Slice K o l u) (Circuits K) Y) :
    (∃ Q, Enough (fun x : Slice K o l u => x.val) (fun x => Y x.val) Q ∧
      Q.card < Module.finrank ℝ K) ↔
    ∃ C, circuit K C ∧ ¬ edge K (Circuits K) o l u Y univ C := by
  rw [← t5b K (edge K (Circuits K) o l u Y univ)]
  apply exists_congr
  intro Q
  apply and_congr_left'
  rw [visibleHit (circuitExtraction K) reg (subset_univ Q)]
  constructor
  · exact fun h F _ he => h F he
  · intro h F he
    apply h F _ he
    obtain ⟨v,hv,_,rfl⟩ := he
    simpa using circuitSupport hv



open Filter Topology

omit [DecidableEq E] in
theorem tableQueries (x : Slice K o l u) (inside : ∀ e, l e < x.val e ∧ x.val e < u e)
    (Q : Finset E) :
    Enough (fun y : Slice K o l u => y.val) id Q ↔ silent K Q = ⊥ := by
  constructor
  · intro h
    apply eq_bot_iff.mpr
    intro v hv
    rw [Submodule.mem_bot]
    have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e, l e < ray x.val v t e ∧ ray x.val v t e < u e := by
      rw [Filter.eventually_all]
      intro e
      have c : Continuous (fun t => ray x.val v t e) := by
        simp only [ray,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        exact continuous_const.add (continuous_id.mul continuous_const)
      have at0 : ray x.val v 0 e ∈ Set.Ioo (l e) (u e) := by simpa [ray] using inside e
      exact (c.continuousWithinAt (s := Set.Ioi 0) (x := 0)) (isOpen_Ioo.mem_nhds at0)
    obtain ⟨t,p,ht⟩ := (ev.and self_mem_nhdsWithin).exists
    have mem : ray x.val v t ∈ Slice K o l u := by
      refine ⟨?_,fun i => (p i).1.le,fun i => (p i).2.le⟩
      rw [ray,add_sub_right_comm]
      exact K.add_mem x.property.1 (K.smul_mem _ hv.1)
    have e : ray x.val v t = x.val := congrArg Subtype.val
      (h ⟨_,mem⟩ x (fun i hi => by simp [ray,hv.2 i hi]))
    have z : t • v = 0 := add_left_cancel (e.trans (add_zero _).symm)
    exact (smul_eq_zero.mp z).resolve_left (ne_of_gt ht)
  · intro h x y eq
    have mem : x.val-y.val ∈ silent K Q :=
      ⟨by simpa using K.sub_mem x.property.1 y.property.1,
        fun e he => sub_eq_zero.mpr (eq e he)⟩
    rw [h,Submodule.mem_bot] at mem
    exact Subtype.ext (sub_eq_zero.mp mem)

theorem tableMinimum (D : (Slice K o l u).Nonempty)
    (active : ∀ e, ∃ x ∈ Slice K o l u, ∃ y ∈ Slice K o l u, x e ≠ y e) :
    (∃ Q, Enough (fun x : Slice K o l u => x.val) id Q ∧ Q.card = Module.finrank ℝ K) ∧
    ∀ Q, Enough (fun x : Slice K o l u => x.val) id Q → Module.finrank ℝ K ≤ Q.card := by
  have mid : ∀ x ∈ Slice K o l u, ∀ y ∈ Slice K o l u,
      (fun e => (x e+y e)/2) ∈ Slice K o l u := by
    intro x hx y hy
    refine ⟨?_,fun i => by linarith [hx.2.1 i,hy.2.1 i],
      fun i => by linarith [hx.2.2 i,hy.2.2 i]⟩
    have m := K.smul_mem (1/2 : ℝ) (K.add_mem hx.1 hy.1)
    convert m using 1
    ext e
    simp
    ring
  obtain ⟨x,hx,h⟩ := strictInterior univ _ l u D
    (fun _ h i => ⟨h.2.1 i,h.2.2 i⟩) mid (fun e _ => active e)
  have eq := tableQueries (K := K) (o := o) (l := l) (u := u) ⟨x,hx⟩
    (fun i => h i (mem_univ _))
  simp_rw [eq]
  exact tableRank K



end
end MinimalDisclosureAndApps

namespace MinimalDisclosureAndApps
open PullbackAndConfluence Finset Module
open scoped Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

theorem another {a : I → ℝ} (h : ∑ i, a i = 0) {x : I} (hx : a x ≠ 0) :
    ∃ y, y ≠ x ∧ a y ≠ 0 := by
  by_contra! n
  exact hx ((sum_eq_single_of_mem x (mem_univ _) (fun y _ ny => n y ny)).symm.trans h)

omit [Fintype I] [Fintype J] in
theorem turnSlots {s : Finset I} {p : I → J} {f : I → I} {k : I} {j : J}
    (h : turn s p f (k,j) ≠ 0) :
    ∃ i ∈ s, j = p i ∧ (k = i ∨ k = f i) := by
  by_contra! n
  apply h
  apply sum_eq_zero
  intro i hi
  by_cases e : j = p i
  · obtain ⟨a,b⟩ := n i hi e
    simp [a,b]
  · simp [e]

theorem cycleCircuit {v : I × J → ℝ} (h : v ∈ cycles I J) :
    v ∈ Circuits (balanced I J) := by
  obtain ⟨s,p,f,orb,ip,ne,rfl⟩ := h
  have inj : Set.InjOn f ↑s := card_image_iff.mp (by rw [orb.2.1])
  have inside (i : I) (hi : i ∈ s) : f i ∈ s := by
    have e := mem_image_of_mem f hi
    rwa [orb.2.1] at e
  refine ⟨turnBalanced p orb,?_,?_⟩
  · obtain ⟨i,hi⟩ := orb.1
    intro z
    have e := congrFun z (i,p i)
    unfold turn at e
    rw [sum_eq_single_of_mem i hi] at e
    · simp [(ne i hi).symm] at e
    · intro k hk nk
      have n : p i ≠ p k := fun hh => nk (ip hk hi hh.symm)
      simp [n]
  intro w hw nw sub
  have slots {k : I} {j : J} (a : w (k,j) ≠ 0) :
      ∃ i ∈ s, j = p i ∧ (k = i ∨ k = f i) :=
    turnSlots (mem_filter.mp (sub.1 (mem_filter.mpr ⟨mem_univ _,a⟩))).2
  have col (i : I) (hi : i ∈ s) (k : I) (nz : w (k,p i) ≠ 0) : k=i ∨ k=f i := by
    obtain ⟨l,hl,e,hk⟩ := slots nz
    rwa [ip hi hl e]
  have both (i : I) (hi : i ∈ s) :
      w (i,p i) ≠ 0 ↔ w (f i,p i) ≠ 0 := by
    constructor
    · intro a
      obtain ⟨k,nk,nz⟩ := another (a := fun k => w (k,p i)) (hw.2 _) a
      rwa [← (col i hi k nz).resolve_left nk]
    · intro a
      obtain ⟨k,nk,nz⟩ := another (a := fun k => w (k,p i)) (hw.2 _) a
      have e := (col i hi k nz).resolve_right nk
      subst k
      exact nz
  let T := s.filter fun i => w (i,p i) ≠ 0
  have tn : T.Nonempty := by
    obtain ⟨⟨k,j⟩,nz⟩ := Function.ne_iff.mp nw
    obtain ⟨i,hi,rfl,rfl|rfl⟩ := slots nz
    · exact ⟨_,mem_filter.mpr ⟨hi,nz⟩⟩
    · exact ⟨_,mem_filter.mpr ⟨hi,(both _ hi).mpr nz⟩⟩
  have ts : T.image f ⊆ T := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    obtain ⟨is,nz⟩ := mem_filter.mp hi
    obtain ⟨j,nj,z⟩ := another (a := fun j => w (f i,j)) (hw.1 _) ((both i is).mp nz)
    obtain ⟨l,hl,rfl,e⟩ := slots z
    have li : f i = l := e.resolve_right (fun eq => nj (congrArg p (inj is hl eq).symm))
    subst l
    exact mem_filter.mpr ⟨inside _ is,z⟩
  have full := orb.2.2 T tn (filter_subset _ _) ts
  apply sub.2
  rintro ⟨k,j⟩ he
  obtain ⟨i,hi,rfl,e⟩ := turnSlots (mem_filter.mp he).2
  have ht : i ∈ T := full.symm ▸ hi
  have nz := (mem_filter.mp ht).2
  apply mem_filter.mpr
  exact ⟨mem_univ _,e.elim (fun eq => eq.symm ▸ nz) (fun eq => eq.symm ▸ (both i hi).mp nz)⟩

theorem circuitCycle {v : I × J → ℝ} (hv : v ∈ Circuits (balanced I J)) :
    ∃ w ∈ cycles I J, supp w = supp v ∧ ∃ a : ℝ, a ≠ 0 ∧ w = a • v := by
  obtain ⟨w,hw,k,n,a⟩ := cycleExtraction v hv.1 hv.2.1
  have sub : supp w ⊆ supp v := by
    intro e he
    have pos := a e (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _,fun z => by simp [z] at pos⟩
  obtain ⟨c,eq⟩ := circuitUnique hv k sub
  exact ⟨w,hw,Subset.antisymm sub (by
    by_contra miss
    exact hv.2.2 w k n ⟨sub,miss⟩),c,fun z => n (by simp [eq,z]),eq⟩



/-- All vertices survive restriction, including isolated rows and columns. -/
def rowEnd (A : Finset (I × J)) (e : A) : I ⊕ J := .inl e.val.1
def colEnd (A : Finset (I × J)) (e : A) : I ⊕ J := .inr e.val.2
def compCount (A : Finset (I × J)) := Nat.card (Quotient (components (rowEnd A) (colEnd A)))
def activeSpace (A : Finset (I × J)) := silent (balanced I J) (univ \ A)

theorem activeMem (A : Finset (I × J)) (v : I × J → ℝ) :
    v ∈ activeSpace A ↔ v ∈ balanced I J ∧ supp v ⊆ A := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro e he
    by_contra n
    exact (mem_filter.mp he).2 (h.2 e (mem_sdiff.mpr ⟨mem_univ _,n⟩))
  · rintro ⟨b,s⟩
    refine ⟨b,?_⟩
    intro e he
    by_contra n
    exact (mem_sdiff.mp he).2 (s (mem_filter.mpr ⟨mem_univ _,n⟩))

theorem restrictFlows (A : Finset (I × J)) (v : I × J → ℝ)
    (zero : ∀ e ∉ A, v e = 0) :
    (fun e : A => v e.val) ∈ flows (rowEnd A) (colEnd A) ↔ v ∈ balanced I J := by
  rw [flowsIff]
  have sums (f : I ⊕ J → ℝ) :
      (∑ e : A, v e.val * (f (rowEnd A e) - f (colEnd A e))) =
        (∑ i, (∑ j, v (i,j)) * f (.inl i)) - ∑ j, (∑ i, v (i,j)) * f (.inr j) := by
    let g := fun e : I × J => v e * (f (.inl e.1)-f (.inr e.2))
    have eq : (∑ e : A, g e.val) = ∑ e, g e := by
      calc
        _ = ∑ e ∈ A, g e := Finset.sum_attach A g
        _ = _ := sum_subset (subset_univ A) (fun e _ h => by simp [g,zero e h])
    change (∑ e : A, g e.val) = _
    rw [eq]
    simp only [g,mul_sub,sum_sub_distrib]
    congr 1
    · rw [Fintype.sum_prod_type]
      simp [sum_mul]
    · rw [Fintype.sum_prod_type_right]
      simp [sum_mul]
  constructor
  · intro h
    constructor
    · intro i
      let f : I ⊕ J → ℝ := Sum.elim (fun k => if k=i then 1 else 0) (fun _ => 0)
      simpa [f] using (sums f).symm.trans (h f)
    · intro j
      let f : I ⊕ J → ℝ := Sum.elim (fun _ => 0) (fun k => if k=j then 1 else 0)
      simpa [f] using (sums f).symm.trans (h f)
  · intro h f
    rw [sums]
    simp [h.1,h.2]

def fill (A : Finset (I × J)) (x : A → ℝ) (e : I × J) :=
  if h : e ∈ A then x ⟨e,h⟩ else 0

def activeEquiv (A : Finset (I × J)) :
    activeSpace A ≃ₗ[ℝ] flows (rowEnd A) (colEnd A) where
  toFun v := ⟨fun e => v.val e.val,(restrictFlows A v.val
    (fun e n => v.property.2 e (mem_sdiff.mpr ⟨mem_univ _,n⟩))).mpr v.property.1⟩
  invFun x := ⟨fill A x.val,by
    have z : ∀ e ∉ A, fill A x.val e = 0 := fun e h => by simp [fill,h]
    refine ⟨(restrictFlows A _ z).mp ?_, fun e h => z e (mem_sdiff.mp h).2⟩
    simp [fill]⟩
  left_inv := by
    intro v
    apply Subtype.ext
    funext e
    by_cases h : e ∈ A
    · simp [fill,h]
    · simp [fill,h,v.property.2 e (mem_sdiff.mpr ⟨mem_univ _,h⟩)]
  right_inv := by intro x; ext e; simp [fill]
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem activeRank (A : Finset (I × J)) :
    finrank ℝ (activeSpace A) + (Fintype.card I + Fintype.card J) = A.card + compCount A := by
  rw [(activeEquiv A).finrank_eq]
  simpa [compCount] using graphRank (rowEnd A) (colEnd A)



theorem activeCircuits (A : Finset (I × J)) (v : I × J → ℝ) :
    v ∈ Circuits (activeSpace A) ↔ v ∈ Circuits (balanced I J) ∧ supp v ⊆ A := by
  constructor
  · intro h
    obtain ⟨b,s⟩ := (activeMem _ _).mp h.1
    exact ⟨⟨b,h.2.1,fun w k nw lt => h.2.2 w
      ((activeMem _ _).mpr ⟨k,Subset.trans lt.1 s⟩) nw lt⟩,s⟩
  · rintro ⟨h,s⟩
    exact ⟨(activeMem _ _).mpr ⟨h.1,s⟩,h.2.1,fun w k => h.2.2 w k.1⟩

theorem activeCycleIff (A C : Finset (I × J)) :
    circuit (activeSpace A) C ↔ C ⊆ A ∧ ∃ v ∈ cycles I J, supp v = C := by
  constructor
  · intro h
    obtain ⟨w,hw,nw,z⟩ := h.1
    have sub : supp w ⊆ C := by
      intro i hi
      by_contra n
      exact (mem_filter.mp hi).2 (z i n)
    obtain ⟨v,hv,k,nv,a⟩ := cycleExtraction w hw.1 nw
    have s : supp v ⊆ supp w := by
      intro e he
      have p := a e (mem_filter.mp he).2
      exact mem_filter.mpr ⟨mem_univ _,fun eq => by simp [eq] at p⟩
    have sa := Subset.trans s ((activeMem _ _).mp hw).2
    have c := circuitSupport ((activeCircuits A v).mpr ⟨cycleCircuit hv,sa⟩)
    have sc := Subset.trans s sub
    have cs := h.2 _ c.1 sc
    exact ⟨Subset.trans cs sa,v,hv,Subset.antisymm sc cs⟩
  · rintro ⟨s,v,hv,rfl⟩
    exact circuitSupport ((activeCircuits A v).mpr ⟨cycleCircuit hv,s⟩)

def moving (D : Set (I × J → ℝ)) : Finset (I × J) :=
  univ.filter fun e => ∃ x ∈ D, ∃ y ∈ D, x e ≠ y e

theorem outsideFixed {D : Set (I × J → ℝ)} {e : I × J} (n : e ∉ moving D)
    (x y : D) : x.val e = y.val e := by
  by_contra bad
  exact n (mem_filter.mpr ⟨mem_univ _,x.val,x.property,y.val,y.property,bad⟩)

theorem discardFixed {D : Set (I × J → ℝ)} {Z : Type} {Y : D → Z} {Q : Finset (I × J)}
    (h : Enough (fun x : D => x.val) Y Q) :
    Enough (fun x : D => x.val) Y (Q ∩ moving D) := by
  intro x y eq
  apply h
  intro e he
  by_cases m : e ∈ moving D
  · exact eq e (mem_inter.mpr ⟨he,m⟩)
  · exact outsideFixed m x y

abbrev transport (o l u : I × J → ℝ) := Slice (balanced I J) o l u
variable {o l u : I × J → ℝ} {Y : (I × J → ℝ) → ℝ}

theorem movingVisible {C : Finset (I × J)}
    (h : edge (balanced I J) (cycles I J) o l u Y univ C) :
    circuit (activeSpace (moving (transport o l u))) C := by
  apply (activeCycleIff _ _).mpr
  constructor
  · obtain ⟨x,y,_,rfl⟩ := realizes univ C h
    intro e he
    exact mem_filter.mpr ⟨mem_univ _,x.val,x.property,y.val,y.property,(mem_filter.mp he).2⟩
  · obtain ⟨v,hv,_,rfl⟩ := h
    exact ⟨v,hv,by simp⟩

theorem transportCatch (reg : Regular (transport o l u) (cycles I J) Y) (Q : Finset (I × J)) :
    Enough (fun x : transport o l u => x.val) (fun x => Y x.val) Q ↔
    catches (activeSpace (moving (transport o l u)))
      (edge (balanced I J) (cycles I J) o l u Y univ) Q := by
  rw [visibleHit cycleExtraction reg (subset_univ Q)]
  exact ⟨fun h C _ => h C,fun h C he => h C (movingVisible he) he⟩

def graphNullity (A : Finset (I × J)) :=
  A.card + compCount A - (Fintype.card I + Fintype.card J)

theorem nullityEq (A : Finset (I × J)) : graphNullity A = finrank ℝ (activeSpace A) := by
  unfold graphNullity
  rw [← activeRank,Nat.add_sub_cancel]

theorem transportSaving (reg : Regular (transport o l u) (cycles I J) Y) :
    (∃ Q ⊆ moving (transport o l u),
      Enough (fun x : transport o l u => x.val) (fun x => Y x.val) Q ∧
        Q.card < graphNullity (moving (transport o l u))) ↔
    ∃ v ∈ cycles I J, supp v ⊆ moving (transport o l u) ∧
      ¬ edge (balanced I J) (cycles I J) o l u Y univ (supp v) := by
  rw [nullityEq]
  have k := t5b (activeSpace (moving (transport o l u)))
    (edge (balanced I J) (cycles I J) o l u Y univ)
  constructor
  · rintro ⟨Q,_,hq,lt⟩
    obtain ⟨C,hc,n⟩ := k.mp ⟨Q,(transportCatch reg Q).mp hq,lt⟩
    obtain ⟨sub,v,hv,rfl⟩ := (activeCycleIff _ _).mp hc
    exact ⟨v,hv,sub,n⟩
  · rintro ⟨v,hv,s,n⟩
    obtain ⟨Q,hq,lt⟩ := k.mpr ⟨supp v,(activeCycleIff _ _).mpr ⟨s,v,hv,rfl⟩,n⟩
    exact ⟨_,inter_subset_right,discardFixed ((transportCatch reg Q).mpr hq),
      lt_of_le_of_lt (card_le_card inter_subset_left) lt⟩


open Filter Topology

theorem movingInterior (ne : (transport o l u).Nonempty) :
    ∃ x ∈ transport o l u, ∀ e ∈ moving (transport o l u), l e < x e ∧ x e < u e := by
  apply strictInterior _ _ _ _ ne (fun _ h i => ⟨h.2.1 i,h.2.2 i⟩)
  · intro x hx y hy
    refine ⟨?_,fun i => by linarith [hx.2.1 i,hy.2.1 i],
      fun i => by linarith [hx.2.2 i,hy.2.2 i]⟩
    have m := (balanced I J).smul_mem (1/2 : ℝ) ((balanced I J).add_mem hx.1 hy.1)
    convert m using 1
    ext e
    simp
    ring
  · exact fun _ he => (mem_filter.mp he).2

theorem transportTable (ne : (transport o l u).Nonempty) (Q : Finset (I × J)) :
    Enough (fun x : transport o l u => x.val) id Q ↔
      silent (activeSpace (moving (transport o l u))) Q = ⊥ := by
  constructor
  · intro h
    obtain ⟨x,hx,inside⟩ := movingInterior ne
    apply eq_bot_iff.mpr
    intro v hv
    rw [Submodule.mem_bot]
    have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e, l e ≤ ray x v t e ∧ ray x v t e ≤ u e := by
      rw [Filter.eventually_all]
      intro e
      by_cases m : e ∈ moving (transport o l u)
      · have c : Continuous (fun t => ray x v t e) := by
          simp only [ray,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
          exact continuous_const.add (continuous_id.mul continuous_const)
        have at0 : ray x v 0 e ∈ Set.Ioo (l e) (u e) := by simpa [ray] using inside e m
        have ev := (c.continuousWithinAt (s := Set.Ioi 0) (x := 0)) (isOpen_Ioo.mem_nhds at0)
        filter_upwards [ev] with t ht using ⟨ht.1.le,ht.2.le⟩
      · have z := hv.1.2 e (mem_sdiff.mpr ⟨mem_univ _,m⟩)
        exact Eventually.of_forall fun t => by simp [ray,z,hx.2.1 e,hx.2.2 e]
    obtain ⟨t,p,ht⟩ := (ev.and self_mem_nhdsWithin).exists
    have mem : ray x v t ∈ transport o l u := by
      refine ⟨?_,fun i => (p i).1,fun i => (p i).2⟩
      rw [ray,add_sub_right_comm]
      exact (balanced I J).add_mem hx.1 ((balanced I J).smul_mem _ hv.1.1)
    have e : ray x v t = x := congrArg Subtype.val
      (h ⟨_,mem⟩ ⟨x,hx⟩ (fun i hi => by simp [ray,hv.2 i hi]))
    have z : t • v = 0 := add_left_cancel (e.trans (add_zero _).symm)
    exact (smul_eq_zero.mp z).resolve_left (ne_of_gt ht)
  · intro h x y eq
    have mem : x.val-y.val ∈ silent (activeSpace (moving (transport o l u))) Q :=
      ⟨⟨by simpa using (balanced I J).sub_mem x.property.1 y.property.1,
        fun _ he => sub_eq_zero.mpr (outsideFixed (mem_sdiff.mp he).2 x y)⟩,
        fun e he => sub_eq_zero.mpr (eq e he)⟩
    rw [h,Submodule.mem_bot] at mem
    exact Subtype.ext (sub_eq_zero.mp mem)

theorem transportTableRank (ne : (transport o l u).Nonempty) :
    (∃ Q ⊆ moving (transport o l u), Enough (fun x : transport o l u => x.val) id Q ∧
      Q.card = graphNullity (moving (transport o l u))) ∧
    ∀ Q, Enough (fun x : transport o l u => x.val) id Q →
      graphNullity (moving (transport o l u)) ≤ Q.card := by
  rw [nullityEq]
  obtain ⟨⟨Q,z,c⟩,low⟩ := tableRank (activeSpace (moving (transport o l u)))
  have h := discardFixed ((transportTable ne Q).mpr z)
  exact ⟨⟨_,inter_subset_right,h,le_antisymm
    ((card_le_card inter_subset_left).trans_eq c) (low _ ((transportTable ne _).mp h))⟩,
    fun P hp => low P ((transportTable ne _).mp hp)⟩

theorem forestIff (ne : (transport o l u).Nonempty) (Q : Finset (I × J)) :
    Enough (fun x : transport o l u => x.val) id Q ↔
      ¬ ∃ v ∈ cycles I J, supp v ⊆ moving (transport o l u) \ Q := by
  rw [transportTable ne]
  constructor
  · rintro h ⟨v,hv,s⟩
    have m : v ∈ silent (activeSpace (moving (transport o l u))) Q := by
      refine ⟨(activeMem _ _).mpr ⟨(cycleCircuit hv).1,Subset.trans s sdiff_subset⟩,?_⟩
      intro e he
      by_contra n
      exact (mem_sdiff.mp (s (mem_filter.mpr ⟨mem_univ _,n⟩))).2 he
    rw [h,Submodule.mem_bot] at m
    exact (cycleCircuit hv).2.1 m
  · intro h
    apply eq_bot_iff.mpr
    intro v hv
    rw [Submodule.mem_bot]
    by_contra n
    obtain ⟨w,hw,_,_,a⟩ := cycleExtraction v hv.1.1 n
    apply h
    refine ⟨w,hw,?_⟩
    intro e he
    have pos := a e (mem_filter.mp he).2
    have nz : v e ≠ 0 := fun z => by simp [z] at pos
    exact mem_sdiff.mpr ⟨((activeMem _ _).mp hv.1).2 (mem_filter.mpr ⟨mem_univ _,nz⟩),
      fun m => nz (hv.2 e m)⟩



theorem invisibleLine {v : I × J → ℝ} (hv : v ∈ cycles I J)
    (reg : Regular (transport o l u) (cycles I J) Y)
    (n : ¬ Visible (transport o l u) {v} Y)
    (x y : transport o l u) (sub : supp (y.val-x.val) ⊆ supp v) : Y x.val = Y y.val := by
  have line (a b : transport o l u) (c : ℝ) (hc : 0 < c)
      (eq : b.val-a.val = c • v) : Y a.val = Y b.val := by
    have endpoint : ray a.val v c = b.val := by
      rw [ray,← eq,add_sub_cancel]
    have chord : Chord (transport o l u) a.val v c := by
      refine ⟨hc,?_⟩
      intro t ht
      have bounds (i : I × J) :
          l i ≤ ray a.val v t i ∧ ray a.val v t i ≤ u i := by
        have mid : min (a.val i) (b.val i) ≤ ray a.val v t i ∧
            ray a.val v t i ≤ max (a.val i) (b.val i) := by
          have e := congrFun endpoint i
          simp only [ray,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e ⊢
          rcases le_total 0 (v i) with p|p
          · exact ⟨(min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg ht.1 p)),
              le_trans (by linarith [mul_le_mul_of_nonneg_right ht.2 p]) (le_max_right _ _)⟩
          · exact ⟨le_trans (min_le_right _ _) (by linarith [mul_le_mul_of_nonpos_right ht.2 p]),
              (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.1 p)).trans
                (le_max_left _ _)⟩
        exact ⟨(le_min (a.property.2.1 i) (b.property.2.1 i)).trans mid.1,
          mid.2.trans (max_le (a.property.2.2 i) (b.property.2.2 i))⟩
      refine ⟨?_,fun i => (bounds i).1,fun i => (bounds i).2⟩
      rw [ray,add_sub_right_comm]
      exact (balanced I J).add_mem a.property.1 ((balanced I J).smul_mem _ (cycleCircuit hv).1)
    obtain ⟨cont,F,diff⟩ := reg a.val v c hv chord
    have g := glue (Y ∘ ray a.val v) F hc cont (fun t ht hf => by
      have z : deriv (Y ∘ ray a.val v) t = 0 := by
        by_contra nz
        exact n ⟨a.val,v,c,rfl,chord,t,ht,nz⟩
      exact z ▸ (diff t ht hf).hasDerivAt)
    simp only [Function.comp_apply,endpoint] at g
    simpa [ray] using g
  have k : y.val-x.val ∈ balanced I J := by
    simpa using (balanced I J).sub_mem y.property.1 x.property.1
  obtain ⟨c,eq⟩ := circuitUnique (cycleCircuit hv) k sub
  rcases lt_trichotomy c 0 with neg|zero|pos
  · exact (line y x (-c) (neg_pos.mpr neg) (by rw [neg_smul,← eq,neg_sub])).symm
  · rw [zero,zero_smul] at eq
    rw [sub_eq_zero.mp eq]
  · exact line x y c pos eq

theorem visibleOrientation {v : I × J → ℝ} (hv : v ∈ cycles I J)
    (reg : Regular (transport o l u) (cycles I J) Y) :
    edge (balanced I J) (cycles I J) o l u Y univ (supp v) ↔
      Visible (transport o l u) {v} Y := by
  constructor
  · intro he
    obtain ⟨x,y,ne,eq⟩ := realizes univ _ he
    by_contra n
    apply ne
    apply invisibleLine hv reg n
    rw [← eq]
    intro e h
    exact mem_filter.mpr ⟨mem_univ _,fun z => (mem_filter.mp h).2 (sub_eq_zero.mpr z.symm)⟩
  · exact fun h => ⟨v,hv,h,by simp⟩

/-- Equation (21) on the original, possibly degenerate, transport box. -/
theorem transportT5b (ne : (transport o l u).Nonempty)
    (reg : Regular (transport o l u) (cycles I J) Y) :
    let A := moving (transport o l u)
    let r := A.card + compCount A - (Fintype.card I + Fintype.card J)
    (∃ Q ⊆ A, Enough (fun x : transport o l u => x.val) id Q ∧ Q.card = r) ∧
    (∀ Q, Enough (fun x : transport o l u => x.val) id Q → r ≤ Q.card) ∧
    ((∃ Q ⊆ A, Enough (fun x : transport o l u => x.val) (fun x => Y x.val) Q ∧
      Q.card < r) ↔ ∃ v ∈ cycles I J, supp v ⊆ A ∧ ¬ Visible (transport o l u) {v} Y) := by
  obtain ⟨attain,low⟩ := transportTableRank ne
  refine ⟨attain,low,(transportSaving reg).trans ?_⟩
  constructor
  · rintro ⟨v,hv,s,h⟩
    exact ⟨v,hv,s,mt (visibleOrientation hv reg).mpr h⟩
  · rintro ⟨v,hv,s,h⟩
    exact ⟨v,hv,s,mt (visibleOrientation hv reg).mp h⟩


theorem cycleEdges (reg : Regular (transport o l u) (cycles I J) Y)
    (U : Finset (I × J)) :
    edge (balanced I J) (Circuits (balanced I J)) o l u Y U =
      edge (balanced I J) (cycles I J) o l u Y U := by
  funext F
  apply propext
  constructor
  · rintro ⟨v,hv,vis,rfl⟩
    obtain ⟨w,hw,s,_⟩ := circuitCycle hv
    refine ⟨w,hw,?_,by rw [s]⟩
    have e : edge (balanced I J) (Circuits (balanced I J)) o l u Y univ (supp v) :=
      ⟨v,hv,vis,by simp⟩
    obtain ⟨x,y,ne,eq⟩ := realizes univ _ e
    by_contra n
    apply ne
    apply invisibleLine hw reg n
    rw [s,← eq]
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,fun z => (mem_filter.mp hi).2 (sub_eq_zero.mpr z.symm)⟩
  · rintro ⟨v,hv,vis,rfl⟩
    exact ⟨v,cycleCircuit hv,vis,rfl⟩

def acyclic (F : Finset (I × J)) := ¬ ∃ v ∈ cycles I J, supp v ⊆ F

theorem noFlow (F : Finset (I × J)) :
    acyclic F ↔ activeSpace F = ⊥ := by
  constructor
  · intro h
    apply eq_bot_iff.mpr
    intro v hv
    rw [Submodule.mem_bot]
    by_contra n
    obtain ⟨w,hw,_,_,a⟩ := cycleExtraction v hv.1 n
    apply h
    refine ⟨w,hw,?_⟩
    intro e he
    have p := a e (mem_filter.mp he).2
    exact ((activeMem _ _).mp hv).2 (mem_filter.mpr
      ⟨mem_univ _,fun z => by simp [z] at p⟩)
  · rintro h ⟨v,hv,s⟩
    have m := (activeMem _ _).mpr ⟨(cycleCircuit hv).1,s⟩
    rw [h,Submodule.mem_bot] at m
    exact (cycleCircuit hv).2.1 m

theorem forestCount {F : Finset (I × J)} (h : acyclic F) :
    F.card + compCount F = Fintype.card I + Fintype.card J := by
  have r := activeRank F
  rw [(noFlow F).mp h] at r
  simpa using r.symm

theorem freezeGraph (A Q : Finset (I × J)) :
    silent (activeSpace A) Q = activeSpace (A \ Q) := by
  ext v
  rw [activeMem]
  constructor
  · intro h
    refine ⟨h.1.1,?_⟩
    intro e he
    exact mem_sdiff.mpr ⟨((activeMem _ _).mp h.1).2 he,
      fun q => (mem_filter.mp he).2 (h.2 e q)⟩
  · rintro ⟨k,s⟩
    refine ⟨(activeMem _ _).mpr ⟨k,Subset.trans s sdiff_subset⟩,?_⟩
    intro e he
    by_contra n
    exact (mem_sdiff.mp (s (mem_filter.mpr ⟨mem_univ _,n⟩))).2 he

theorem forestExtension {F A : Finset (I × J)} (s : F ⊆ A) (h : acyclic F) :
    ∃ T, F ⊆ T ∧ T ⊆ A ∧ acyclic T ∧ compCount T = compCount A ∧
      T.card + compCount A = Fintype.card I + Fintype.card J := by
  obtain ⟨Q,q,e,m⟩ := thin (activeSpace A) (A \ F)
  have double : A \ (A \ F) = F := by
    ext i
    simp only [mem_sdiff]
    exact ⟨fun a => by_contra fun n => a.2 ⟨a.1,n⟩,fun f => ⟨s f,fun a => a.2 f⟩⟩
  rw [freezeGraph A (A \ F),double,(noFlow _).mp h] at e
  have l := lowerBound _ _ e
  have ht := (noFlow (A \ Q)).mpr ((freezeGraph A Q).symm.trans e)
  have c := forestCount ht
  have k := activeRank A
  have b := card_sdiff (Subset.trans q sdiff_subset)
  have qa := card_le_card (Subset.trans q sdiff_subset)
  refine ⟨A \ Q,?_,sdiff_subset,ht,by omega,by omega⟩
  intro i hi
  exact mem_sdiff.mpr ⟨s hi,fun iq => (mem_sdiff.mp (q iq)).2 hi⟩

theorem unicycle {A : Finset (I × J)} {v : I × J → ℝ}
    (hv : v ∈ cycles I J) (sub : supp v ⊆ A) :
    ∃ T ⊆ A, acyclic T ∧ T.card + compCount A = Fintype.card I + Fintype.card J ∧
      ∃ e ∈ supp v, e ∉ T ∧ supp v ⊆ insert e T ∧
        ∀ w ∈ cycles I J, supp w ⊆ insert e T → supp w = supp v := by
  have cv := cycleCircuit hv
  obtain ⟨e,he⟩ := Function.ne_iff.mp cv.2.1
  have ev : v e ≠ 0 := he
  have es : e ∈ supp v := mem_filter.mpr ⟨mem_univ _,ev⟩
  have h : acyclic ((supp v).erase e) := by
    rintro ⟨w,hw,s⟩
    exact cv.2.2 w (cycleCircuit hw).1 (cycleCircuit hw).2.1
      ⟨Subset.trans s (erase_subset _ _),fun rev => (mem_erase.mp (s (rev es))).1 rfl⟩
  obtain ⟨T,st,ta,free,_,count⟩ :=
    forestExtension (Subset.trans (erase_subset e _) sub) h
  have inc : supp v ⊆ insert e T := by
    intro i hi
    by_cases ie : i=e
    · exact mem_insert.mpr (.inl ie)
    exact mem_insert_of_mem (st (mem_erase.mpr ⟨ie,hi⟩))
  have et : e ∉ T := fun t => free ⟨v,hv,Subset.trans inc (insert_subset t (Subset.refl _))⟩
  refine ⟨T,ta,free,count,e,es,et,inc,?_⟩
  intro w hw sw
  let d := w - (w e / v e) • v
  have d0 : d e = 0 := by simp [d,div_mul_cancel₀ _ ev]
  have k : d ∈ balanced I J := (balanced I J).sub_mem (cycleCircuit hw).1
    ((balanced I J).smul_mem _ cv.1)
  have ds : supp d ⊆ T := by
    intro i hi
    have nz := (mem_filter.mp hi).2
    have ie : i ≠ e := fun eq => nz (eq.symm ▸ d0)
    apply Classical.byContradiction
    intro it
    have outside : i ∉ insert e T := fun m => it ((mem_insert.mp m).resolve_left ie)
    have wi : w i = 0 := by
      apply Classical.byContradiction
      intro n
      exact outside (sw (mem_filter.mpr ⟨mem_univ _,n⟩))
    have vi : v i = 0 := by
      apply Classical.byContradiction
      intro n
      exact outside (inc (mem_filter.mpr ⟨mem_univ _,n⟩))
    exact nz (by simp [d,wi,vi])
  have m := (activeMem _ _).mpr ⟨k,ds⟩
  rw [(noFlow T).mp free,Submodule.mem_bot] at m
  have eq : w = (w e / v e) • v := sub_eq_zero.mp m
  have ss : supp w ⊆ supp v := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,fun z => (mem_filter.mp hi).2 (by rw [eq,Pi.smul_apply,z,smul_zero])⟩
  exact Subset.antisymm ss (by
    apply Classical.byContradiction
    intro n
    exact cv.2.2 w (cycleCircuit hw).1 (cycleCircuit hw).2.1 ⟨ss,n⟩)



theorem forestBoundGraph {F A : Finset (I × J)} (s : F ⊆ A) (h : acyclic F) :
    F.card + compCount A ≤ Fintype.card I + Fintype.card J := by
  obtain ⟨T,ft,_,_,_,k⟩ := forestExtension s h
  exact (Nat.add_le_add_right (card_le_card ft) _).trans_eq k

def quiet (D : Set (I × J → ℝ)) (Y : (I × J → ℝ) → ℝ) (F : Finset (I × J)) :=
  ∀ v ∈ cycles I J, supp v ⊆ F → ¬ Visible D {v} Y

theorem quietIff (reg : Regular (transport o l u) (cycles I J) Y) (Q : Finset (I × J)) :
    Enough (fun x : transport o l u => x.val) (fun x => Y x.val) Q ↔
      quiet (transport o l u) Y (moving (transport o l u) \ Q) := by
  rw [visibleHit cycleExtraction reg (subset_univ Q)]
  constructor
  · intro h v hv s vis
    obtain ⟨e,he,m⟩ := h _ ((visibleOrientation hv reg).mpr vis)
    exact (mem_sdiff.mp (s m)).2 he
  · intro h C he
    have s := ((activeCycleIff _ _).mp (movingVisible he)).1
    obtain ⟨v,hv,vis,rfl⟩ := he
    rw [inter_univ] at s ⊢
    apply Classical.byContradiction
    intro n
    apply h v hv _ vis
    intro e m
    exact mem_sdiff.mpr ⟨s m,fun q => n ⟨e,q,m⟩⟩

theorem transportExtrema (reg : Regular (transport o l u) (cycles I J) Y) :
    let A := moving (transport o l u)
    ∃ Q ⊆ A, ∃ F ⊆ A,
      Enough (fun x : transport o l u => x.val) (fun x => Y x.val) Q ∧
      quiet (transport o l u) Y F ∧
      (∀ P, Enough (fun x : transport o l u => x.val) (fun x => Y x.val) P →
        Q.card ≤ P.card) ∧
      (∀ G ⊆ A, quiet (transport o l u) Y G → G.card ≤ F.card) ∧
      Q.card = A.card - F.card ∧
      graphNullity A - Q.card = F.card - (Fintype.card I + Fintype.card J - compCount A) := by
  let A := moving (transport o l u)
  let H := Enough (fun x : transport o l u => x.val) (fun x => Y x.val)
  have all : H univ := fun x y h => congrArg Y (funext fun i => h i (mem_univ _))
  obtain ⟨Q,hq,m⟩ := exists_min_image (univ.filter H) card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,all⟩⟩
  have short : ∀ P, H P → Q.card ≤ P.card :=
    fun P h => m P (mem_filter.mpr ⟨mem_univ _,h⟩)
  have h := discardFixed (mem_filter.mp hq).2
  have s : Q ∩ A ⊆ A := inter_subset_right
  have opt : ∀ P, H P → (Q ∩ A).card ≤ P.card := fun P k =>
    (card_le_card inter_subset_left).trans (short P k)
  have c := card_sdiff s
  have le := card_le_card s
  have forest : acyclic (∅ : Finset (I × J)) := by
    rintro ⟨v,hv,sub⟩
    obtain ⟨i,nz⟩ := Function.ne_iff.mp (cycleCircuit hv).2.1
    have bad := sub (mem_filter.mpr ⟨mem_univ i,nz⟩)
    simp at bad
  have bound := forestBoundGraph (empty_subset A) forest
  refine ⟨Q ∩ A,s,A \ (Q ∩ A),sdiff_subset,h,(quietIff reg _).mp h,opt,?_,?_,?_⟩
  · intro G g k
    change G ⊆ A at g
    have eq : A \ (A \ G) = G := by
      ext i
      simp only [mem_sdiff]
      exact ⟨fun a => by_contra fun n => a.2 ⟨a.1,n⟩,fun f => ⟨g f,fun a => a.2 f⟩⟩
    have ok : H (A \ G) := (quietIff reg _).mpr (by
      change quiet _ _ (A \ (A \ G))
      rwa [eq])
    have d := opt _ ok
    rw [card_sdiff g] at d
    have l := card_le_card g
    omega
  · change (Q ∩ A).card = A.card - (A \ (Q ∩ A)).card
    omega
  · change graphNullity A - (Q ∩ A).card =
      (A \ (Q ∩ A)).card - (Fintype.card I + Fintype.card J - compCount A)
    unfold graphNullity
    omega

end
end MinimalDisclosureAndApps
