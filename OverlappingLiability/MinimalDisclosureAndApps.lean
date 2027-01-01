import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace MinimalDisclosureAndApps
open Finset
noncomputable section

def Pool (a x y u v : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ a/2 ∧ 0 ≤ u ∧ u ≤ a/2 ∧ a/2 ≤ y ∧ y ≤ 60 ∧ a/2 ≤ v ∧
  v ≤ 60 ∧ x+y = a ∧ u+v = a ∧ x+u = 60

theorem pool22 {a x y u v : ℝ} (h : 60 ≤ a) :
    Pool a x y u v ↔ ∃ p q : ℝ, 0 ≤ p ∧ p ≤ 60-a/2 ∧ 0 ≤ q ∧ q ≤ 60-a/2 ∧
      p+q = a-60 ∧ x = a/2-p ∧ y = a/2+p ∧ u = a/2-q ∧ v = a/2+q := by
  unfold Pool
  constructor
  · intro H
    refine ⟨a/2-x, a/2-u, ?_⟩
    repeat' apply And.intro
    all_goals linarith
  · rintro ⟨p,q,H⟩
    repeat' apply And.intro
    all_goals linarith

theorem pool90 (x y u v : ℝ) :
    Pool 90 x y u v ↔ x = 30 ∧ y = 60 ∧ u = 30 ∧ v = 60 := by
  unfold Pool
  constructor <;> intro H <;> repeat' apply And.intro
  all_goals linarith

theorem pool75 (x y u v : ℝ) :
    Pool 75 x y u v ↔ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 15 ∧
      x = 75/2-s ∧ y = 75/2+s ∧ u = 45/2+s ∧ v = 105/2-s := by
  unfold Pool
  constructor
  · intro H
    refine ⟨75/2-x, ?_⟩
    repeat' apply And.intro
    all_goals linarith
  · rintro ⟨s,H⟩
    repeat' apply And.intro
    all_goals linarith

theorem poolConflict :
    (¬ ∃ x y u v, Pool 75 x y u v ∧ x=y ∧ u=v) ∧
    Pool 75 (75/2) (75/2) (45/2) (105/2) ∧
    Pool 75 (45/2) (105/2) (75/2) (75/2) ∧ (75/2:ℝ) ≠ 105/2 := by
  unfold Pool
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  rintro ⟨x,y,u,v,H⟩
  linarith

theorem poolOne {x y u v x' y' u' v' : ℝ} (h : Pool 75 x y u v)
    (k : Pool 75 x' y' u' v') (e : x=x') : y=y' ∧ u=u' ∧ v=v' := by
  unfold Pool at *
  exact ⟨by linarith, by linarith, by linarith⟩

theorem poolCycle (s t : ℝ) :
    let f := fun w : ℝ => (75/2-w,75/2+w,60-(75/2+w),60-(105/2-w),105/2-w,45/2+w)
    f (s+t) - f s = (-t,t,-t,t,-t,t) := by
  dsimp
  ext <;> simp

theorem poolResponse (s : ℝ) :
    HasDerivAt (fun w : ℝ => 75/2+w) 1 s ∧ HasDerivAt (fun w : ℝ => 105/2-w) (-1) s ∧
    HasDerivAt (fun w : ℝ => (75/2-w)+(75/2+w)) 0 s ∧
    HasDerivAt (fun w : ℝ => (45/2+w)+(105/2-w)) 0 s := by
  have a := (hasDerivAt_id' s).const_add (75/2)
  have b := (hasDerivAt_id' s).const_sub (105/2)
  exact ⟨a,b,by simpa only [neg_add_cancel] using (((hasDerivAt_id' s).const_sub (75/2)).add a),
    by simpa using (((hasDerivAt_id' s).const_add (45/2)).add b)⟩

theorem creditCycle (s t : ℝ) :
    let f := fun w : ℝ => (w,4-w,4-(4-w),4-(2+w),2+w,2-w)
    f (s+t) - f s = (t,-t,t,-t,t,-t) := by
  dsimp
  ext <;> simp

theorem creditBurden {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 2) :
    t+(2-t)=2 ∧ t+(4-t)=4 ∧ (2-t)+(2+t)=4 ∧
    max (2-t) 0 = 2-t ∧ max (2-(2-t)) 0 = t ∧
    min ((2-t)+t) (2-(t+(2-t))) = 0 ∧
    2+(2-t)=4-t ∧ (4-t)+(2+t)=6 ∧
    HasDerivAt (fun w : ℝ => 4-w) (-1) t ∧ HasDerivAt (fun w : ℝ => 2+w) 1 t := by
  rw [max_eq_left (by linarith : 0 ≤ 2-t), max_eq_left (by linarith : 0 ≤ 2-(2-t)),
    min_eq_right (by linarith : 2-(t+(2-t)) ≤ (2-t)+t)]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,(hasDerivAt_id' t).const_sub 4,
    (hasDerivAt_id' t).const_add 2⟩ <;> linarith

theorem d1 {s : ℝ} (lo : 0 < s) (hi : s < 1) :
    s+2+(2-s)=4 ∧ 0 < 1-s ∧ 0 < 2-s ∧
    (2-s)*((2:ℝ)-1)/((2-1)+(2-s-1)) = 1 ∧
    (2-s)*(2-s-1)/((2-1)+(2-s-1)) = 1-s ∧
    min (2-s) (1-s) = 1-s ∧ (2-s)-(1-s) = 1 ∧
    2-(1-s)*(2-s)⁻¹ = 1+(2-s)⁻¹ ∧
    HasDerivAt (fun t : ℝ => 2-t) (-1) s ∧ HasDerivAt (fun t : ℝ => 1-t) (-1) s ∧
    HasDerivAt (fun t : ℝ => (2-t)⁻¹) (1/(2-s)^2) s ∧
    (2-s)*(1/(2-s)^2) = 1/(2-s) ∧ 1/(2-s) ≠ 0 ∧
    HasDerivAt (fun t : ℝ => 1+(2-t)⁻¹) (1/(2-s)^2) s := by
  have hn : 2-s ≠ 0 := by linarith
  have hd : HasDerivAt (fun t : ℝ => (2-t)⁻¹) (1/(2-s)^2) s := by
    simpa using (((hasDerivAt_id' s).const_sub 2).inv hn)
  rw [show (2:ℝ)-1+(2-s-1) = 2-s by ring]
  refine ⟨by ring,by linarith,by linarith,?_,?_,min_eq_right (by linarith),by ring,?_,
    (hasDerivAt_id' s).const_sub 2,(hasDerivAt_id' s).const_sub 1,hd,?_,
    one_div_ne_zero hn,hd.const_add 1⟩ <;> field_simp <;> ring

theorem d2 {M : Type*} (readout : M → ℕ) (m n : M) (same : m=n) :
    (∀ b c : ℕ, b+c ≤ 0 → b=0 ∧ c=0) ∧
    ¬ (readout m = 3 ∧ readout n = 4) := by
  subst n
  exact ⟨by intros; omega, by omega⟩


section Disclosure
variable {E X V Z : Type*} (a : X → E → V) (Y : X → Z)

def Enough (Q : Finset E) : Prop :=
  ∀ x y, (∀ e ∈ Q, a x e = a y e) → Y x = Y y

open Classical in
def diff (U : Finset E) (x y : X) := U.filter fun e => a x e ≠ a y e

def conflict (U F : Finset E) : Prop :=
  ∃ x y, Y x ≠ Y y ∧ diff a U x y = F

def Hits (H : Finset E → Prop) (Q : Finset E) : Prop :=
  ∀ F, H F → ∃ e ∈ Q, e ∈ F

def core (H : Finset E → Prop) (F : Finset E) : Prop :=
  H F ∧ ∀ G, H G → G ⊆ F → F ⊆ G

theorem hitDiff {Q U : Finset E} (h : Q ⊆ U) :
    Enough a Y Q ↔ Hits (conflict a Y U) Q := by
  classical
  constructor
  · rintro H _ ⟨x,y,n,rfl⟩
    by_contra! hn
    apply n (H x y ?_)
    intro e he
    by_contra neq
    exact hn e he (mem_filter.mpr ⟨h he,neq⟩)
  · intro H x y eq
    by_contra n
    obtain ⟨e,he,hd⟩ := H _ ⟨x,y,n,rfl⟩
    exact (mem_filter.mp hd).2 (eq e he)

theorem hitCore (H : Finset E → Prop) (Q : Finset E) :
    Hits H Q ↔ Hits (core H) Q := by
  classical
  refine ⟨fun h F hF => h F hF.1, ?_⟩
  intro h F hF
  obtain ⟨G,hG,m⟩ := exists_min_image (F.powerset.filter H) card
    ⟨F,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hF⟩⟩
  obtain ⟨sub,ok⟩ := mem_filter.mp hG
  have s := mem_powerset.mp sub
  obtain ⟨e,he,hg⟩ := h G ⟨ok,fun K hk sk =>
    by rw [ (eq_of_subset_of_card_le sk (m K (mem_filter.mpr
      ⟨mem_powerset.mpr (Subset.trans sk s),hk⟩)))]⟩
  exact ⟨e,he,s hg⟩

theorem t5a {Q U : Finset E} (h : Q ⊆ U) :
    Enough a Y Q ↔ Hits (core (conflict a Y U)) Q :=
  (hitDiff a Y h).trans (hitCore _ _)

theorem sameCore {H K : Finset E → Prop}
    (sub : ∀ F, H F → K F) (cover : ∀ F, K F → ∃ G, H G ∧ G ⊆ F) :
    core H = core K := by
  funext F
  apply propext
  constructor
  · rintro ⟨hf,m⟩
    refine ⟨sub _ hf, ?_⟩
    intro G hg s
    obtain ⟨T,ht,u⟩ := cover G hg
    exact Subset.trans (m T ht (Subset.trans u s)) u
  · rintro ⟨hf,m⟩
    obtain ⟨G,hg,s⟩ := cover F hf
    exact ⟨(Subset.antisymm s (m G (sub G hg) s)) ▸ hg, fun T ht => m T (sub T ht)⟩

theorem emptyEdge (U : Finset E) :
    (∃ Q ⊆ U, Enough a Y Q) ↔ ¬ conflict a Y U ∅ := by
  classical
  constructor
  · rintro ⟨Q,h,e⟩ bad
    obtain ⟨i,_,hi⟩ := (hitDiff a Y h).mp e _ bad
    simp at hi
  · intro n
    refine ⟨U,Subset.refl _,(hitDiff a Y (Subset.refl U)).mpr ?_⟩
    rintro _ ⟨x,y,ne,rfl⟩
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr
      (show diff a U x y ≠ ∅ from fun e => n ⟨x,y,ne,e⟩)
    exact ⟨i,(mem_filter.mp hi).1,hi⟩

theorem minCost (U : Finset E) (w : E → ℝ) (h : ¬ conflict a Y U ∅) :
    ∃ Q ⊆ U, Enough a Y Q ∧ ∀ S ⊆ U, Hits (core (conflict a Y U)) S →
      ∑ e ∈ Q, w e ≤ ∑ e ∈ S, w e := by
  classical
  obtain ⟨Q,s,hq⟩ := (emptyEdge a Y U).mpr h
  obtain ⟨T,ht,m⟩ := exists_min_image (U.powerset.filter (Enough a Y))
    (fun S => ∑ e ∈ S, w e) ⟨Q,mem_filter.mpr ⟨mem_powerset.mpr s,hq⟩⟩
  exact ⟨T,mem_powerset.mp (mem_filter.mp ht).1,(mem_filter.mp ht).2,
    fun S u k => m S (mem_filter.mpr ⟨mem_powerset.mpr u,(t5a a Y u).mpr k⟩)⟩

theorem recode {W : Type*} (f : E → V → W) (inj : ∀ e, Function.Injective (f e))
    (Q : Finset E) :
    Enough (fun x e => f e (a x e)) Y Q ↔ Enough a Y Q := by
  exact ⟨fun h x y eq => h x y (fun e he => congrArg (f e) (eq e he)),
    fun h x y eq => h x y (fun e he => inj e (eq e he))⟩

theorem t5c (p : X → V) :
    (∃ f : Set.range p → Z, ∀ x, Y x = f ⟨p x,x,rfl⟩) ↔
      ∀ x y, p x = p y → Y x = Y y := by
  constructor
  · rintro ⟨f,h⟩ x y eq
    rw [h x,h y]
    exact congrArg f (Subtype.ext eq)
  · intro h
    exact ⟨fun v => Y (Classical.choose v.property),
      fun x => h _ _ (Classical.choose_spec (show p x ∈ Set.range p from ⟨x,rfl⟩)).symm⟩

theorem noFields (x y : X) (same : a x = a y) (ne : Y x ≠ Y y) (Q : Finset E) :
    ¬ Enough a Y Q := fun h => ne (h x y (fun e _ => congrFun same e))
end Disclosure

def matchNet (t : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let p := min 2 (0:ℝ)
  let q := min 2 (2:ℝ)
  (p,q,2-p*t/2-q*(2-t)/2,2-p*(2-t)/2-q*t/2)

theorem threeWorlds :
    matchNet 2 = (0,2,2,0) ∧ matchNet 0 = (0,2,0,2) ∧ matchNet 1 = (0,2,1,1) ∧
    ¬ ∃ f : (ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ × ℝ),
      ∀ t : ℝ, 0 ≤ t → t ≤ 2 → matchNet t = f (0,0,2,2) := by
  refine ⟨by norm_num [matchNet],by norm_num [matchNet],by norm_num [matchNet],?_⟩
  rintro ⟨f,h⟩
  have e := (h 0 le_rfl (by norm_num)).trans (h 2 (by norm_num) le_rfl).symm
  norm_num [matchNet] at e

def feasible (x y z : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y ≤ 1 ∧ z ≤ 1 ∧ x+z ≤ 1 ∧ y ≤ 1

theorem t5d {x y z u v w : ℝ} (first : feasible x y z) (now : x = min 1 1)
    (second : feasible u v w) (next : v = min 1 1) (last : w = min 1 1) :
    (x+z,y) = (1,0) ∧ (u+w,v) = (1,1) ∧ (x+z,y) ≠ (u+w,v) ∧
    (∃ i j k, feasible i j k ∧ x+z ≤ i+k ∧ y < j) ∧
    (∀ i j k, feasible i j k → x ≤ i → y ≤ j → z ≤ k → i=x ∧ j=y ∧ k=z) := by
  simp only [min_self] at now next last
  unfold feasible at first second
  have a : y=0 := by linarith
  have b : z=0 := by linarith
  have c : u=0 := by linarith
  refine ⟨by simp [now,a,b],by simp [c,next,last],by simp [a,next],
    ⟨u,v,w,second,by linarith,by linarith⟩,?_⟩
  unfold feasible
  intro i j k h hi hj hk
  exact ⟨by linarith,by linarith,by linarith⟩

theorem requestCounter :
    let actual := min (2:ℝ) (min 1 2)
    actual=1 ∧ min 1 (max 0 ((2:ℝ)-2))=0 ∧ min 1 (max 0 (2-actual))=1 := by
  norm_num

theorem uniqueNotConstant :
    (∃! x : ℝ, x ∈ Set.Icc (0:ℝ) 1 ∧ ∀ y ∈ Set.Icc (0:ℝ) 1, y ≤ x) ∧
    ∃ x ∈ Set.Icc (0:ℝ) 1, ∃ y ∈ Set.Icc (0:ℝ) 1, x ≠ y := by
  exact ⟨⟨1,⟨⟨zero_le_one,le_rfl⟩,fun _ h => h.2⟩,
    fun _ h => le_antisymm h.1.2 (h.2 1 ⟨zero_le_one,le_rfl⟩)⟩,
    0,⟨le_rfl,zero_le_one⟩,1,⟨zero_le_one,le_rfl⟩,zero_ne_one⟩


section Credit
variable {E : Type*} [DecidableEq E]

theorem allocate (S : Finset E) (l u : E → ℝ) (ok : ∀ i ∈ S, l i ≤ u i)
    (R : ℝ) (lo : ∑ i ∈ S, l i ≤ R) (hi : R ≤ ∑ i ∈ S, u i) :
    ∃ r : E → ℝ, (∀ i ∈ S, l i ≤ r i ∧ r i ≤ u i) ∧ ∑ i ∈ S, r i = R := by
  induction S using Finset.induction_on generalizing R with
  | empty => exact ⟨l,by simp,le_antisymm lo (by simpa using hi)⟩
  | @insert a S ha ih =>
    rw [sum_insert ha] at lo hi
    let v := max (l a) (R - ∑ i ∈ S, u i)
    have k := ok a (mem_insert_self _ _)
    have h : ∀ i ∈ S, l i ≤ u i := fun i e => ok i (mem_insert_of_mem e)
    have m := sum_le_sum h
    have vl : l a ≤ v := le_max_left _ _
    have vu : v ≤ u a := max_le k (by linarith)
    have t : v ≤ R - ∑ i ∈ S, l i := max_le (by linarith) (by linarith)
    have b : R - ∑ i ∈ S, u i ≤ v := le_max_right _ _
    obtain ⟨r,hr,s⟩ := ih h (R-v) (by linarith) (by linarith)
    refine ⟨Function.update r a v,?_,?_⟩
    · intro i e
      rcases mem_insert.mp e with rfl | e
      · simpa using And.intro vl vu
      · rw [Function.update_of_ne (show i ≠ a from fun eq => ha (eq ▸ e))]
        exact hr i e
    · rw [sum_insert ha,Function.update_self,sum_congr (s₂ := S) (g := r) rfl
        (fun i e => Function.update_of_ne (show i ≠ a from fun eq => ha (eq ▸ e)) _ _),s]
      ring

theorem creditInterval (S : Finset E) (k : E) (hk : k ∉ S)
    (l u : E → ℝ) (ok : ∀ i ∈ S, l i ≤ u i) (R t : ℝ) :
    (∃ r : E → ℝ, r k=t ∧ (∀ i ∈ insert k S, l i ≤ r i ∧ r i ≤ u i) ∧
      ∑ i ∈ insert k S, r i = R) ↔
    max (l k) (R-∑ i ∈ S, u i) ≤ t ∧ t ≤ min (u k) (R-∑ i ∈ S, l i) := by
  rw [max_le_iff,le_min_iff]
  constructor
  · rintro ⟨r,rfl,h,s⟩
    rw [sum_insert hk] at s
    have lo : ∑ i ∈ S, l i ≤ ∑ i ∈ S, r i :=
      sum_le_sum fun i e => (h i (mem_insert_of_mem e)).1
    have hi : ∑ i ∈ S, r i ≤ ∑ i ∈ S, u i :=
      sum_le_sum fun i e => (h i (mem_insert_of_mem e)).2
    have b := h k (mem_insert_self _ _)
    exact ⟨⟨b.1,by linarith⟩,b.2,by linarith⟩
  · rintro ⟨⟨a,b⟩,c,d⟩
    obtain ⟨r,h,s⟩ := allocate S l u ok (R-t) (by linarith) (by linarith)
    refine ⟨Function.update r k t,Function.update_self ..,?_,?_⟩
    · intro i e
      rcases mem_insert.mp e with rfl | e
      · simpa using And.intro a c
      · rw [Function.update_of_ne (show i ≠ k from fun eq => hk (eq ▸ e))]
        exact h i e
    · rw [sum_insert hk,Function.update_self,sum_congr (s₂ := S) (g := r) rfl
        (fun i e => Function.update_of_ne (show i ≠ k from fun eq => hk (eq ▸ e)) _ _),s]
      ring
end Credit



section Rank
open Module
variable {E : Type*} [Fintype E] [DecidableEq E] (K : Submodule ℝ (E → ℝ))

def silent (Q : Finset E) : Submodule ℝ (E → ℝ) where
  carrier := {v | v ∈ K ∧ ∀ e ∈ Q, v e = 0}
  zero_mem' := ⟨K.zero_mem,fun _ _ => rfl⟩
  add_mem' := by
    rintro v w ⟨hv,a⟩ ⟨hw,b⟩
    exact ⟨K.add_mem hv hw,fun e h => by simp [a e h,b e h]⟩
  smul_mem' := by
    rintro c v ⟨hv,a⟩
    exact ⟨K.smul_mem c hv,fun e h => by simp [a e h]⟩

theorem thin (S : Finset E) :
    ∃ Q ⊆ S, silent K Q = silent K S ∧
      Q.card + finrank ℝ (silent K Q) ≤ finrank ℝ K := by
  suffices ∀ n : ℕ, ∀ P ⊆ S, finrank ℝ (silent K P) ≤ n →
      ∃ Q ⊆ S, silent K Q = silent K S ∧
        Q.card + finrank ℝ (silent K Q) ≤ P.card + finrank ℝ (silent K P) by
    obtain ⟨Q,s,h,m⟩ := this _ ∅ (empty_subset S) le_rfl
    have k : silent K ∅ = K := by ext; simp [silent]
    rw [k,card_empty,zero_add] at m
    exact ⟨Q,s,h,m⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P sub b
    by_cases eq : silent K P = silent K S
    · exact ⟨P,sub,eq,le_rfl⟩
    have le : silent K S ≤ silent K P := fun _ hv =>
      ⟨hv.1,fun _ he => hv.2 _ (sub he)⟩
    have bad : ¬ silent K P ≤ silent K S := fun h => eq (le_antisymm h le)
    obtain ⟨v,hv,hn⟩ := Set.not_subset.mp bad
    have fail : ¬ ∀ e ∈ S, v e = 0 := fun h => hn ⟨hv.1,h⟩
    push_neg at fail
    obtain ⟨e,he,ne⟩ := fail
    have lt : silent K (insert e P) < silent K P := by
      refine ⟨fun _ h => ⟨h.1,fun _ he' => h.2 _ (mem_insert_of_mem he')⟩,?_⟩
      intro l
      exact ne ((l hv).2 e (mem_insert_self _ _))
    have d : finrank ℝ (silent K (insert e P)) < finrank ℝ (silent K P) :=
      lt_of_le_of_ne (Submodule.finrank_mono lt.le)
        (fun h => lt.ne (Submodule.eq_of_le_of_finrank_eq lt.le h))
    obtain ⟨Q,s,h,m⟩ := ih _ (lt_of_lt_of_le d b) (insert e P)
      (insert_subset he sub) le_rfl
    have c := card_insert_le e P
    exact ⟨Q,s,h,by omega⟩

omit [DecidableEq E] in
theorem lowerBound (Q : Finset E) (h : silent K Q = ⊥) :
    finrank ℝ K ≤ Q.card := by
  let f : K →ₗ[ℝ] (Q → ℝ) :=
    { toFun := fun v e => v.val e.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective f := by
    intro x y eq
    have z : x.val-y.val ∈ silent K Q :=
      ⟨K.sub_mem x.property y.property,fun e he => sub_eq_zero.mpr (congrFun eq ⟨e,he⟩)⟩
    rw [h,Submodule.mem_bot] at z
    exact Subtype.ext (sub_eq_zero.mp z)
  simpa using LinearMap.finrank_le_finrank_of_injective inj

theorem tableRank :
    (∃ Q, silent K Q = ⊥ ∧ Q.card = finrank ℝ K) ∧
    ∀ Q, silent K Q = ⊥ → finrank ℝ K ≤ Q.card := by
  have z : silent K univ = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    rw [Submodule.mem_bot]
    exact funext fun e => hv.2 e (mem_univ _)
  obtain ⟨Q,_,h,m⟩ := thin K univ
  rw [z] at h
  exact ⟨⟨Q,h,le_antisymm (by omega) (lowerBound K Q h)⟩,lowerBound K⟩

def dependent (C : Finset E) : Prop :=
  ∃ v ∈ K, v ≠ 0 ∧ ∀ e, e ∉ C → v e = 0

def circuit (C : Finset E) := core (dependent K) C

def catches (visible : Finset E → Prop) (Q : Finset E) : Prop :=
  ∀ C, circuit K C → visible C → ∃ e ∈ Q, e ∈ C

theorem t5b (visible : Finset E → Prop) :
    (∃ Q, catches K visible Q ∧ Q.card < finrank ℝ K) ↔
    ∃ C, circuit K C ∧ ¬ visible C := by
  classical
  constructor
  · rintro ⟨Q,hq,lt⟩
    by_contra! bad
    have z : silent K Q = ⊥ := by
      apply eq_bot_iff.mpr
      intro v hv
      rw [Submodule.mem_bot]
      by_contra ne
      have hit : Hits (core (dependent K)) Q := fun C hc => hq C hc (bad C hc)
      obtain ⟨e,he,hm⟩ := (hitCore _ _).mpr hit (univ \ Q)
        ⟨v,hv.1,ne,fun e h => hv.2 e (by simpa using h)⟩
      exact (mem_sdiff.mp hm).2 he
    exact (not_lt_of_ge (lowerBound K Q z)) lt
  · rintro ⟨C,hc,n⟩
    obtain ⟨Q,sub,eq,m⟩ := thin K (univ \ C)
    obtain ⟨v,hv,ne,w⟩ := hc.1
    have pos : 0 < finrank ℝ (silent K Q) := by
      have mem : v ∈ silent K Q := ⟨hv,fun _ h => w _ (mem_sdiff.mp (sub h)).2⟩
      haveI : Nontrivial (silent K Q) :=
        ⟨⟨⟨v,mem⟩,0,fun he => ne (congrArg Subtype.val he)⟩⟩
      exact Module.finrank_pos
    refine ⟨Q,?_,by omega⟩
    intro D hd vis
    apply Classical.byContradiction
    intro miss
    obtain ⟨u,hu,nu,a⟩ := hd.1
    have um : u ∈ silent K Q := ⟨hu,fun e he => a e (fun ed => miss ⟨e,he,ed⟩)⟩
    rw [eq] at um
    have dc : D ⊆ C := by
      have di : dependent K (D ∩ C) := by
        refine ⟨u,hu,nu,?_⟩
        intro e he
        by_cases ed : e ∈ D
        · exact um.2 e (mem_sdiff.mpr ⟨mem_univ _,fun ec => he (mem_inter.mpr ⟨ed,ec⟩)⟩)
        exact a e ed
      exact Subset.trans (hd.2 _ di inter_subset_left) inter_subset_right
    exact n ((Subset.antisymm dc (hc.2 D hd.1 dc)) ▸ vis)
end Rank



theorem strictInterior {E : Type*} (S : Finset E) (D : Set (E → ℝ)) (l u : E → ℝ)
    (ne : D.Nonempty) (box : ∀ x ∈ D, ∀ e, l e ≤ x e ∧ x e ≤ u e)
    (mid : ∀ x ∈ D, ∀ y ∈ D, (fun e => (x e+y e)/2) ∈ D)
    (act : ∀ e ∈ S, ∃ x ∈ D, ∃ y ∈ D, x e ≠ y e) :
    ∃ x ∈ D, ∀ e ∈ S, l e < x e ∧ x e < u e := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨ne.choose,ne.choose_spec,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨x,hx,px⟩ := ih (fun e h => act e (mem_insert_of_mem h))
    obtain ⟨y,hy,z,hz,n⟩ := act a (mem_insert_self _ _)
    refine ⟨_,mid x hx _ (mid y hy z hz),?_⟩
    intro e he
    have p := box x hx e
    have q := box y hy e
    have r := box z hz e
    rcases mem_insert.mp he with rfl | he
    · rcases lt_or_gt_of_ne n with k | k <;> constructor <;> linarith
    · have b := px e he
      constructor <;> linarith

theorem creditEmbed {E : Type*} [Fintype E] (r x D l u : E → ℝ) (R : ℝ) :
    ((∑ e, r e) = R ∧ ∀ e, l e ≤ r e ∧ r e ≤ u e ∧ x e ≤ D e-r e) ↔
      ∃! slack : E → ℝ, (∑ e, r e) + 0 = R ∧ ∀ e,
        l e ≤ r e ∧ r e ≤ u e ∧ 0 ≤ slack e ∧ r e+x e+slack e = D e := by
  constructor
  · rintro ⟨s,h⟩
    refine ⟨fun e => D e-r e-x e,⟨by simpa,?_⟩,?_⟩
    · intro e
      have b := h e
      exact ⟨b.1,b.2.1,sub_nonneg.mpr b.2.2,by ring⟩
    · rintro y ⟨_,hy⟩
      funext e
      linarith [hy e]
  · rintro ⟨y,⟨s,h⟩,_⟩
    refine ⟨by simpa using s,?_⟩
    intro e
    have b := h e
    exact ⟨b.1,b.2.1,by linarith⟩

theorem threeCells {a b c l m u v : ℝ} (hl : l < b) (hm : m < c)
    (hu : b < u) (_hv : c < v) :
    (∀ d : ℝ, a+b+d = a+b+c → d=c) ∧
    ∃ b' c', l < b' ∧ b' < u ∧ m < c' ∧ c' < v ∧ b' ≠ b ∧ a+b'+c'=a+b+c := by
  let t := min (u-b) (c-m) / 2
  have p : 0 < min (u-b) (c-m) := lt_min (by linarith) (by linarith)
  have q := min_le_left (u-b) (c-m)
  have r := min_le_right (u-b) (c-m)
  refine ⟨fun d e => by linarith,b+t,c-t,?_⟩
  unfold t
  repeat' apply And.intro
  all_goals linarith

theorem refund (g U cap : ℝ) (h : 0 ≤ U) (k : U ≤ cap) (b : U ≤ g) :
    Function.Injective (fun v : ℝ => g-v) ∧
    (∃! v : ℝ, 0 ≤ v ∧ v ≤ cap ∧ v ≤ g ∧ v+0 = U) := by
  exact ⟨fun _ _ e => sub_right_injective e, U,⟨h,k,b,add_zero _⟩,
    fun _ t => by simpa using t.2.2.2⟩

theorem localCounter :
    (∀ s : ℝ, 0 < s → s < 1/2 → max (s-1/2) 0 = 0) ∧
    max ((1:ℝ)-1/2) 0 ≠ 0 ∧
    (∀ s : ℝ, s ≠ 1/2 → HasDerivAt (fun t : ℝ => if t < 1/2 then (0:ℝ) else 1) 0 s) ∧
    (if (0:ℝ) < 1/2 then (0:ℝ) else 1) ≠ (if (1:ℝ) < 1/2 then (0:ℝ) else 1) := by
  refine ⟨fun _ _ h => max_eq_right (by linarith),by norm_num,?_,by norm_num⟩
  intro s h
  rcases lt_or_gt_of_ne h with lt | gt
  · apply (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds lt] with t ht using if_pos ht
  · apply (hasDerivAt_const s (1:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds gt] with t ht using if_neg (not_lt.mpr ht.le)


section Lex
variable {E : Type*}

def Best (D : Set (E → ℝ)) (f : (E → ℝ) → ℝ) :=
  {x | x ∈ D ∧ ∀ y ∈ D, f y ≤ f x}

theorem peak {D : Set (E → ℝ)} (hc : IsCompact D) (ne : D.Nonempty)
    {f : (E → ℝ) → ℝ} (cf : Continuous f) :
    IsCompact (Best D f) ∧ (Best D f).Nonempty := by
  obtain ⟨x,hx,m⟩ := hc.exists_isMaxOn ne cf.continuousOn
  have eq : Best D f = D ∩ f ⁻¹' Set.Ici (f x) := by
    ext y
    exact ⟨fun h => ⟨h.1,h.2 x hx⟩,fun h => ⟨h.1,fun z hz => (m hz).trans h.2⟩⟩
  exact ⟨eq.symm ▸ hc.inter_right (isClosed_Ici.preimage cf),x,hx,fun _ h => m h⟩

def lock : List E → Set (E → ℝ) → Set (E → ℝ)
  | [], D => D
  | i :: t, D => lock t (Best D (fun x => x i))

theorem locks (s : List E) (D : Set (E → ℝ)) (hc : IsCompact D) (ne : D.Nonempty) :
    (lock s D).Nonempty ∧ lock s D ⊆ D ∧
    ∀ x ∈ lock s D, ∀ y ∈ lock s D, ∀ i ∈ s, x i = y i := by
  induction s generalizing D with
  | nil => exact ⟨ne,Set.Subset.rfl,by simp⟩
  | cons i t ih =>
    obtain ⟨c,n⟩ := peak hc ne (continuous_apply i)
    obtain ⟨a,b,h⟩ := ih _ c n
    refine ⟨a,fun _ hx => (b hx).1,?_⟩
    intro x hx y hy j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact le_antisymm ((b hy).2 _ (b hx).1) ((b hx).2 _ (b hy).1)
    exact h _ hx _ hy _ hj

theorem neutralEfficient {I : Type*} [Fintype I] (s : List E) (allE : ∀ e, e ∈ s)
    (D : Set (E → ℝ)) (hc : IsCompact D) (ne : D.Nonempty)
    (z : I → (E → ℝ) → ℝ) (cz : ∀ i, Continuous (z i)) :
    ∃! x, x ∈ lock s (Best D (fun y => ∑ i, z i y)) ∧
      x ∈ D ∧ ¬ ∃ y ∈ D, (∀ i, z i x ≤ z i y) ∧ ∃ i, z i x < z i y := by
  obtain ⟨c,n⟩ := peak hc ne (continuous_finset_sum univ fun i _ => cz i)
  obtain ⟨⟨x,hx⟩,sub,eq⟩ := locks s _ c n
  refine ⟨x,⟨hx,(sub hx).1,?_⟩,fun y hy => funext fun i => eq y hy.1 x hx i (allE i)⟩
  rintro ⟨y,hy,le,i,lt⟩
  exact (not_lt_of_ge ((sub hx).2 y hy))
    (sum_lt_sum (fun j _ => le j) ⟨i,mem_univ _,lt⟩)
end Lex

section Gap
abbrev UnitRate := Set.Icc (0:ℝ) 1
def block {n : ℕ} (x : Fin (n+1) → UnitRate) (e : Fin (n+1) × Bool) : ℝ :=
  if e.2 then (x e.1).val else 1-(x e.1).val

theorem arbitraryGap (n : ℕ) :
    (∃ Q, Enough (@block n) id Q ∧ Q.card = n+1) ∧
    (∀ Q, Enough (@block n) id Q → n+1 ≤ Q.card) ∧
    Enough (@block n) (fun x => x 0) {(0,true)} ∧
    ¬ Enough (@block n) (fun x => x 0) ∅ := by
  let f : Fin (n+1) → Fin (n+1) × Bool := fun i => (i,true)
  let a : UnitRate := ⟨0,le_rfl,zero_le_one⟩
  let b : UnitRate := ⟨1,zero_le_one,le_rfl⟩
  have ne : a ≠ b := fun h => zero_ne_one (congrArg Subtype.val h)
  refine ⟨⟨univ.image f,?_,?_⟩,?_,?_,?_⟩
  · intro x y eq
    exact funext fun i => Subtype.ext (by simpa [f,block] using eq (f i) (mem_image_of_mem _ (mem_univ _)))
  · rw [card_image_of_injective _ (show Function.Injective f from
      fun _ _ h => congrArg Prod.fst h)]
    simp
  · intro Q h
    have full : univ ⊆ Q.image Prod.fst := by
      intro i _
      by_contra miss
      have e := h (fun _ => a) (fun j => if j=i then b else a) (by
        intro j hj
        have ji : j.1 ≠ i := fun eq => miss (mem_image.mpr ⟨j,hj,eq⟩)
        simp [block,ji])
      exact ne (by simpa using congrFun e i)
    simpa using (card_le_card full).trans card_image_le
  · intro x y eq
    exact Subtype.ext (by simpa [block] using eq (0,true) (by simp))
  · exact fun h => ne (h (fun _ => a) (fun _ => b) (by simp))
end Gap




section GraphRank
open Module
variable {V E : Type} [Fintype V] [Fintype E] (a b : E → V)

def gradient : (V → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun x e := x (a e) - x (b e)
  map_add' := by intros; ext; simp; ring
  map_smul' := by intros; ext; simp; ring

def components : Setoid V := Relation.EqvGen.setoid (fun x y => ∃ e, a e = x ∧ b e = y)

def componentEquiv : (Quotient (components a b) → ℝ) ≃ₗ[ℝ] LinearMap.ker (gradient a b) where
  toFun f := ⟨fun x => f (Quotient.mk _ x), by
    rw [LinearMap.mem_ker]
    ext e
    exact sub_eq_zero.mpr (congrArg f (Quotient.sound (Relation.EqvGen.rel _ _ ⟨e,rfl,rfl⟩)))⟩
  invFun g := Quotient.lift g.val (by
    intro x y h
    change Relation.EqvGen (fun x y => ∃ e, a e = x ∧ b e = y) x y at h
    induction h with
    | rel x y h =>
      obtain ⟨e,rfl,rfl⟩ := h
      exact sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp g.property) e)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jk => exact ih.trans jk)
  left_inv := by
    intro f
    ext q
    induction q using Quotient.inductionOn
    rfl
  right_inv := by intro g; rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def pairEdges (E : Type) [Fintype E] : (E → ℝ) →ₗ[ℝ] Dual ℝ (E → ℝ) where
  toFun x :=
    { toFun := fun y => ∑ e, x e * y e
      map_add' := by intros; simp [mul_add,sum_add_distrib]
      map_smul' := by intros; simp [mul_sum,mul_left_comm] }
  map_add' := by intros; ext; simp [add_mul,sum_add_distrib]
  map_smul' := by intros; ext; simp [mul_sum,mul_assoc]

theorem pairSurj : Function.Surjective (pairEdges E) := by
  classical
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank ℝ (E → ℝ) = finrank ℝ (Dual ℝ (E → ℝ)) from
      Subspace.dual_finrank_eq.symm)).mp
  intro x y eq
  funext i
  have k := DFunLike.congr_fun eq (fun j => if j=i then (1:ℝ) else 0)
  simpa [pairEdges] using k

def flows := LinearMap.ker ((gradient a b).dualMap.comp (pairEdges E))

omit [Fintype V] in
theorem flowsIff (v : E → ℝ) : v ∈ flows a b ↔
    ∀ f : V → ℝ, ∑ e, v e * (f (a e) - f (b e)) = 0 := by
  rw [flows,LinearMap.mem_ker]
  exact ⟨fun h f => DFunLike.congr_fun h f,fun h => LinearMap.ext h⟩

theorem graphRank :
    finrank ℝ (flows a b) + Fintype.card V =
      Fintype.card E + Nat.card (Quotient (components a b)) := by
  classical
  letI : Fintype (Quotient (components a b)) := Fintype.ofFinite _
  have c := (componentEquiv a b).finrank_eq
  rw [finrank_pi] at c
  have d := (gradient a b).finrank_range_add_finrank_ker
  have e := ((gradient a b).dualMap.comp (pairEdges E)).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr pairSurj,Submodule.map_top,
    LinearMap.finrank_range_dualMap_eq_finrank_range,finrank_pi] at e
  rw [finrank_pi] at d
  rw [Nat.card_eq_fintype_card,flows]
  omega
end GraphRank


/-- After I's failure, the adjusted target for A is three in each column. -/
def kcDue (t : ℕ) := (3-t,3-(5-t))
def kcLegal (t : ℕ) (p : ℕ × ℕ) :=
  p.1 ≤ (kcDue t).1 ∧ p.2 ≤ (kcDue t).2 ∧ p.1+p.2 ≤ 5-(t+(5-t))
def kcRead (t : ℕ) (p : ℕ × ℕ) := (6-t-p.1,6-(5-t)-p.2)

theorem d2Networks :
    kcDue 3 = (0,1) ∧ kcDue 2 = (1,0) ∧
    (∀ t ∈ ({2,3} : Finset ℕ), ∃! p, kcLegal t p) ∧
    (∀ t ∈ ({2,3} : Finset ℕ), ∀ p, kcLegal t p → kcRead t p = (6-t,1+t)) ∧
    kcRead 3 (0,0) = (3,4) ∧ kcRead 2 (0,0) = (4,3) ∧
    ¬ ∃ read : ℕ × ℕ → ℕ × ℕ, ∀ t ∈ ({2,3} : Finset ℕ),
      ∀ p, kcLegal t p → read p = kcRead t p := by
  refine ⟨rfl,rfl,?_,?_,rfl,rfl,?_⟩
  · intro t _
    refine ⟨(0,0),by simp [kcLegal],?_⟩
    rintro ⟨b,c⟩ h
    simp only [kcLegal] at h
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · rintro t ht ⟨b,c⟩ h
    simp [kcLegal] at h
    simp at ht
    simp only [kcRead, Prod.mk.injEq]
    omega
  · rintro ⟨read,h⟩
    have k := (h 3 (by simp) (0,0) (by simp [kcLegal])).symm.trans
      (h 2 (by simp) (0,0) (by simp [kcLegal]))
    norm_num [kcRead] at k

theorem d1Stable {s : ℝ} (lo : 0 < s) (hi : s < 1) :
    0 < s ∧ s < 1 ∧ 0 < 2-s ∧ 2-s < 4 ∧
    max (2-s) 0 = 2-s ∧ max (1-2:ℝ) 0 = 0 ∧ max (1-(2-s)) 0 = 0 ∧
    0 < 1/(2-s) ∧ 0 < (1-s)/(2-s) ∧ 1/(2-s)+(1-s)/(2-s)=1 ∧
    1-s < 2-s ∧ 0 < 4-2+(1-s)*(1/(2-s)) ∧
    0 < 4-(2-s)+(1-s)*((1-s)/(2-s)) ∧
    ((2-s)*(1/(2-s)^2) + 0 + 0 ≠ 0) := by
  have d : 0 < 2-s := by linarith
  have p := div_pos (by norm_num : (0:ℝ) < 1) d
  have b : 0 < 1-s := by linarith
  have q := div_pos b d
  refine ⟨lo,hi,d,by linarith,max_eq_left d.le,max_eq_right (by norm_num),
    max_eq_right (by linarith),p,q,?_,by linarith,?_,?_,?_⟩
  · rw [← add_div,show (1:ℝ)+(1-s)=2-s by ring,div_self d.ne']
  · linarith [mul_pos b p]
  · linarith [mul_pos b q]
  · simpa using (mul_pos d (one_div_pos.mpr (pow_pos d 2))).ne'

theorem matchingMargins (t : ℝ) (_lo : 0 ≤ t) (hi : t ≤ 2) :
    0 ≤ 2-t ∧ t+(2-t)=2 ∧ (2-t)+t=2 ∧
    (2:ℝ)*2/(2+2)=1 ∧ matchNet t = (0,2,t,2-t) := by
  refine ⟨by linarith,by ring,by ring,by norm_num,?_⟩
  norm_num [matchNet]

theorem creditVisible :
    (∀ s t : ℝ, ((2:ℝ),4-s,2+s) = ((2:ℝ),4-t,2+t) ↔ s=t) ∧
    ((2:ℝ),4-(0:ℝ),2+(0:ℝ)) ≠ ((2:ℝ),4-(2:ℝ),2+(2:ℝ)) := by
  constructor
  · intro s t
    simp
  · norm_num

theorem crossResource {I J : Type*} [Fintype I] [Fintype J]
    (x c : I → J → ℝ) (W : I → ℝ) (D : J → ℝ) :
    ((∀ i j, 0 ≤ x i j ∧ x i j ≤ c i j) ∧
      (∀ i, ∑ j, x i j ≤ W i) ∧ (∀ j, ∑ i, x i j ≤ D j)) ↔
    ((∀ e : I × J, 0 ≤ x e.1 e.2 ∧ x e.1 e.2 ≤ c e.1 e.2) ∧
      ∀ r : I ⊕ J, Sum.elim (fun i => ∑ j, x i j) (fun j => ∑ i, x i j) r ≤
        Sum.elim W D r) := by
  constructor
  · rintro ⟨h,a,b⟩
    exact ⟨fun e => h _ _,fun r => by cases r with
      | inl i => exact a i
      | inr j => exact b j⟩
  · rintro ⟨h,r⟩
    exact ⟨fun i j => h (i,j),fun i => r (.inl i),fun j => r (.inr j)⟩

theorem unaskedMaximum {E : Type*} [Fintype E] [DecidableEq E] (H : Finset E → Prop)
    (ne : ¬ H ∅) :
    ∃ Q F : Finset E, Hits H Q ∧ (∀ C, H C → ¬ C ⊆ F) ∧
      Q.card + F.card = Fintype.card E ∧
      (∀ P, Hits H P → Q.card ≤ P.card) ∧
      ∀ G : Finset E, (∀ C, H C → ¬ C ⊆ G) → G.card ≤ F.card := by
  classical
  have test : ∀ G : Finset E, Hits H (univ \ G) ↔ ∀ C, H C → ¬ C ⊆ G := by
    intro G
    constructor
    · intro h C hc sub
      obtain ⟨e,he,k⟩ := h C hc
      exact (mem_sdiff.mp he).2 (sub k)
    · intro h C hc
      obtain ⟨e,he,k⟩ := Finset.not_subset.mp (h C hc)
      exact ⟨e,mem_sdiff.mpr ⟨mem_univ _,k⟩,he⟩
  have all : Hits H univ := by
    intro C hc
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (show C ≠ ∅ from fun e => ne (e ▸ hc))
    exact ⟨i,mem_univ _,hi⟩
  obtain ⟨Q,hq,m⟩ := exists_min_image (univ.filter (Hits H)) card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,all⟩⟩
  have h := (mem_filter.mp hq).2
  have mn : ∀ P, Hits H P → Q.card ≤ P.card := fun P p => m P (mem_filter.mpr ⟨mem_univ _,p⟩)
  refine ⟨Q,univ \ Q,h,?_,?_,mn,?_⟩
  · intro C hc sub
    obtain ⟨i,hi,k⟩ := h C hc
    exact (mem_sdiff.mp (sub k)).2 hi
  · rw [card_sdiff (subset_univ _),card_univ,Nat.add_sub_of_le (card_le_univ _)]
  · intro G hg
    have l := mn _ ((test G).mpr hg)
    have bound := card_le_univ G
    rw [card_sdiff (subset_univ _),card_univ] at l ⊢
    omega



section ConcreteGap
abbrev Cell (n : ℕ) := Fin 6 ⊕ (Fin n × Fin 4)
abbrev Params (n : ℕ) := Option (Fin n) → UnitRate

def group {n : ℕ} : Cell n → Option (Fin n)
  | .inl _ => none
  | .inr (i,_) => some i

def representative {n : ℕ} : Option (Fin n) → Cell n
  | none => .inl 0
  | some i => .inr (i,0)

/-- The six cells are A1,A2,B1,C2,B-unused,C-unused; each square is in row order. -/
def raw {n : ℕ} (x : Params n) (e : Cell n) : ℝ :=
  let s := (x (group e)).val
  match e with
  | .inl j =>
    let t := 2+s
    if j=0 then t else if j=1 then 5-t else if j=2 then 6-t else
      if j=3 then 1+t else if j=4 then t else 5-t
  | .inr (_,j) => if j=0 ∨ j=3 then s else 1-s

def finalNet {n : ℕ} (x : Params n) : (ℝ × ℝ × ℝ × ℝ) × (Fin n → ℝ × ℝ) :=
  let t := 2+(x none).val
  ((0,5,6-t,1+t),fun _ => (1,1))

theorem rawGap (n : ℕ) :
    (∃ Q, Enough (@raw n) id Q ∧ Q.card = n+1) ∧
    (∀ Q, Enough (@raw n) id Q → n+1 ≤ Q.card) ∧
    Enough (@raw n) finalNet {.inl 0} ∧ ¬ Enough (@raw n) finalNet ∅ := by
  have ret : ∀ i : Option (Fin n), group (representative i) = i := by
    rintro (_|i) <;> rfl
  have inj : Function.Injective (@representative n) := Function.LeftInverse.injective ret
  let a : UnitRate := ⟨0,le_rfl,zero_le_one⟩
  let b : UnitRate := ⟨1,zero_le_one,le_rfl⟩
  have ne : a ≠ b := fun h => zero_ne_one (congrArg Subtype.val h)
  refine ⟨⟨univ.image representative,?_,?_⟩,?_,?_,?_⟩
  · intro x y eq
    apply funext
    intro i
    have h := eq _ (mem_image_of_mem representative (mem_univ i))
    apply Subtype.ext
    cases i <;> simpa [representative,raw,group] using h
  · rw [card_image_of_injective _ inj]
    simp
  · intro Q h
    have full : univ ⊆ Q.image group := by
      intro i _
      by_contra miss
      have e := h (fun _ => a) (fun j => if j=i then b else a) (by
        intro j hj
        have ji : group j ≠ i := fun eq => miss (mem_image.mpr ⟨j,hj,eq⟩)
        simp only [raw,if_neg ji])
      exact ne (by simpa using congrFun e i)
    simpa using (card_le_card full).trans card_image_le
  · intro x y eq
    have h : (x none).val = (y none).val := by
      simpa [raw,group] using eq (.inl 0) (by simp)
    simp [finalNet,h]
  · intro h
    have e := h (fun _ => a) (fun _ => b) (by simp)
    norm_num [finalNet,a,b] at e

theorem squareBlock (s : UnitRate) :
    0 ≤ s.val ∧ s.val ≤ 1 ∧ 0 ≤ 1-s.val ∧ 1-s.val ≤ 1 ∧
    s.val+(1-s.val)=1 ∧ (1-s.val)+s.val=1 ∧
    max (s.val-1/2) 0 = max (1/2-(1-s.val)) 0 ∧
    max (1/2-s.val) 0 = max ((1-s.val)-1/2) 0 ∧
    (let debt := max (s.val-1/2) 0 + max (1/2-s.val) 0
     ∀ p q : ℝ, p = min debt q → q = min debt p → 1+p-q=1 ∧ 1+q-p=1) := by
  have h := s.property
  have k := h.1
  have m := h.2
  rw [show (1:ℝ)/2-(1-s.val) = s.val-1/2 by ring,
    show 1-s.val-1/2 = 1/2-s.val by ring]
  refine ⟨k,m,by linarith,by linarith,by ring,by ring,rfl,rfl,?_⟩
  intro debt p q hp hq
  have eq : p=q := le_antisymm (hp.le.trans (min_le_right _ _))
    (hq.le.trans (min_le_right _ _))
  simp [eq]
end ConcreteGap


end
end MinimalDisclosureAndApps
