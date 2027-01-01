import OverlappingLiability.VectorDisclosure

namespace MinimalDisclosureAndApps
open PullbackAndConfluence Finset Filter Topology
open scoped Classical
noncomputable section

/-- Deleting any prescribed finite set of switching points does not remove
all nonzero slopes on this very chord. No smoothness is needed at a cut. -/
theorem stable_chord {b : ℝ} {f : ℝ → ℝ} (c : ContinuousOn f (Set.Icc 0 b))
    (S : Finset ℝ) (d : ∀ t ∈ Set.Ioo 0 b, t ∉ S → DifferentiableAt ℝ f t) :
    (∃ t ∈ Set.Ioo 0 b, deriv f t ≠ 0) ↔
    ∃ t ∈ Set.Ioo 0 b, t ∉ S ∧ deriv f t ≠ 0 := by
  refine ⟨?_,fun ⟨t,h,_,n⟩ => ⟨t,h,n⟩⟩
  rintro ⟨t,ht,n⟩
  by_contra! h
  have fixed (z : ℝ) (hz : z ∈ Set.Ioo 0 b) : f 0 = f z := by
    apply glue f S hz.1 (c.mono (Set.Icc_subset_Icc_right hz.2.le))
    intro s hs hn
    have hsb : s ∈ Set.Ioo 0 b := ⟨hs.1,hs.2.trans hz.2⟩
    simpa only [h s hsb hn] using (d s hsb hn).hasDerivAt
  apply n
  apply HasDerivAt.deriv
  apply (hasDerivAt_const t (f 0)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz
  exact (fixed z hz).symm

variable {E : Type} {D A : Set (E → ℝ)} {Z : (E → ℝ) → ℝ}

def stableVisible (D : Set (E → ℝ)) (v : E → ℝ) (Z : (E → ℝ) → ℝ)
    (cuts : (E → ℝ) → (E → ℝ) → ℝ → Finset ℝ) :=
  ∃ x b, Chord D x v b ∧ ∃ t ∈ Set.Ioo 0 b, t ∉ cuts x v b ∧ deriv (Z ∘ ray x v) t ≠ 0

theorem stable_direction (cuts : (E → ℝ) → (E → ℝ) → ℝ → Finset ℝ)
    (h : ∀ x v b, v ∈ A → Chord D x v b →
      ContinuousOn (Z ∘ ray x v) (Set.Icc 0 b) ∧
      ∀ t ∈ Set.Ioo 0 b, t ∉ cuts x v b → DifferentiableAt ℝ (Z ∘ ray x v) t)
    {v : E → ℝ} (hv : v ∈ A) :
    Visible D {v} Z ↔ stableVisible D v Z cuts := by
  constructor
  · rintro ⟨x,w,b,hw,hc,hs⟩
    change w = v at hw
    subst w
    obtain ⟨c,d⟩ := h x v b hv hc
    exact ⟨x,b,hc,(stable_chord c _ d).mp hs⟩
  · rintro ⟨x,b,hc,t,ht,_,d⟩
    exact ⟨x,v,b,rfl,hc,t,ht,d⟩

theorem stable_edge [Fintype E] [DecidableEq E] {K : Submodule ℝ (E → ℝ)}
    {o l u : E → ℝ} (cuts : (E → ℝ) → (E → ℝ) → ℝ → Finset ℝ)
    (h : ∀ x v b, v ∈ A → Chord (Slice K o l u) x v b →
      ContinuousOn (Z ∘ ray x v) (Set.Icc 0 b) ∧
      ∀ t ∈ Set.Ioo 0 b, t ∉ cuts x v b → DifferentiableAt ℝ (Z ∘ ray x v) t)
    (U F : Finset E) :
    edge K A o l u Z U F ↔
    ∃ v ∈ A, stableVisible (Slice K o l u) v Z cuts ∧ supp v ∩ U = F := by
  exact ⟨fun ⟨v,hv,vis,s⟩ => ⟨v,hv,(stable_direction cuts h hv).mp vis,s⟩,
    fun ⟨v,hv,vis,s⟩ => ⟨v,hv,(stable_direction cuts h hv).mpr vis,s⟩⟩

variable {I J O : Type} [Fintype I] [Fintype J]
    {o l u : I × J → ℝ} {Y : (I × J → ℝ) → O → ℝ}

def jointQuiet (D : Set (I × J → ℝ)) (Y : (I × J → ℝ) → O → ℝ) (F : Finset (I × J)) :=
  ∀ i, quiet D (fun x => Y x i) F

theorem jointQuietIff (reg : ∀ i, Regular (transport o l u) (cycles I J) (fun x => Y x i))
    (Q : Finset (I × J)) :
    Enough (fun x : transport o l u => x.val) (fun x => Y x.val) Q ↔
    jointQuiet (transport o l u) Y (moving (transport o l u) \ Q) := by
  exact ⟨fun e i => (quietIff (reg i) Q).mp (fun x y h => congrFun (e x y h) i),
    fun e x y h => funext fun i => (quietIff (reg i) Q).mpr (e i) x y h⟩

theorem vectorExtrema (reg : ∀ i, Regular (transport o l u) (cycles I J) (fun x => Y x i)) :
    let A := moving (transport o l u)
    ∃ Q ⊆ A, ∃ F ⊆ A,
      Enough (fun x : transport o l u => x.val) (fun x => Y x.val) Q ∧
      jointQuiet (transport o l u) Y F ∧
      (∀ P, Enough (fun x : transport o l u => x.val) (fun x => Y x.val) P →
        Q.card ≤ P.card) ∧
      (∀ G ⊆ A, jointQuiet (transport o l u) Y G → G.card ≤ F.card) ∧
      F = A \ Q ∧ F.card ≤ A.card ∧ Q.card ≤ graphNullity A ∧
      Fintype.card I + Fintype.card J - compCount A ≤ F.card ∧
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
  obtain ⟨T,_,ta,ft,_,tc⟩ := forestExtension (empty_subset A) forest
  have forestOk : H (A \ T) := by
    apply (jointQuietIff reg _).mpr
    intro i v hv hs _
    apply ft
    refine ⟨v,hv,fun e he => ?_⟩
    obtain ⟨ha,hnot⟩ := mem_sdiff.mp (hs he)
    exact by_contra fun n => hnot (mem_sdiff.mpr ⟨ha,n⟩)
  have costBound := opt _ forestOk
  rw [card_sdiff ta] at costBound
  have tc' := card_le_card ta
  refine ⟨Q ∩ A,s,A \ (Q ∩ A),sdiff_subset,h,(jointQuietIff reg _).mp h,opt,?_,rfl,
    card_le_card sdiff_subset,?_,?_,?_,?_⟩
  · intro G g k
    change G ⊆ A at g
    have eq : A \ (A \ G) = G := by
      ext i
      simp only [mem_sdiff]
      exact ⟨fun a => by_contra fun n => a.2 ⟨a.1,n⟩,fun f => ⟨g f,fun a => a.2 f⟩⟩
    have ok : H (A \ G) := (jointQuietIff reg _).mpr (by
      change jointQuiet _ _ (A \ (A \ G))
      rwa [eq])
    have d := opt _ ok
    rw [card_sdiff g] at d
    have l := card_le_card g
    omega
  · change (Q ∩ A).card ≤ graphNullity A
    unfold graphNullity
    omega
  · change Fintype.card I + Fintype.card J - compCount A ≤ (A \ (Q ∩ A)).card
    omega
  · change (Q ∩ A).card = A.card - (A \ (Q ∩ A)).card
    omega
  · change graphNullity A - (Q ∩ A).card =
      (A \ (Q ∩ A)).card - (Fintype.card I + Fintype.card J - compCount A)
    unfold graphNullity
    omega

end
end MinimalDisclosureAndApps
