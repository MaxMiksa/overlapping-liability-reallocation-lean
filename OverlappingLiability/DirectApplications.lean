import OverlappingLiability.DirectFlow
import OverlappingLiability.DirectExamples

open DirectFlow NetworkRegularity ClearingAndReallocation Segments Finset
open PullbackAndConfluence Absorption
noncomputable section
namespace DirectExamples

variable {I : Type} [Fintype I] [DecidableEq I]

def Response (A : ℝ → Net I) : Prop :=
  (∀ k, Continuous fun s => B (A s) k) ∧
  ∃ D : Finset ℝ, ∀ t ∉ D, ∀ k,
    let N := A t
    let h := fun i => H N.P (U N) i k
    HasDerivAt (fun s => B (A s) k)
      ((∑ i, h i * deriv (fun s => (A s).b i) t) +
        ∑ i, ∑ j, U N i / N.l i * deriv (fun s => debt (A s) i j) t * (h j - h i)) t

theorem response_of_data (A : ℝ → Net I)
    (hl : ∀ i j, Piece fun t => L (A t) i j) (hb : ∀ i, Piece fun t => (A t).b i)
    (cl : ∀ i j, Continuous fun t => L (A t) i j) (cb : ∀ i, Continuous fun t => (A t).b i)
    (hw : ∀ t, (A t).W = (A 0).W) : Response A := by
  constructor
  · intro k
    exact continuous_iff_continuousOn_univ.mpr (direct_continuous (A:=A) (fun i j => (cl i j).continuousOn)
      (fun i => (cb i).continuousOn) hw k)
  · exact T3_L A hl hb hw

theorem mutual_response : Response mutualNet :=
  response_of_data mutualNet mutual_piece_L mutual_piece_b mutual_continuous_L mutual_continuous_b
    (fun _ => rfl)

theorem kc_response : Response kc :=
  response_of_data kc kc_piece_L kc_piece_b kc_continuous_L kc_continuous_b
    (fun t => (kc_W t).trans (kc_W 0).symm)

open StatutoryDichotomy in
theorem kc_composed (i j : Fin 4) {f : ℝ → ℝ} (hf : Piece f) : Piece (fun t => L (kc (f t)) i j) := by
  have pc : Piece (fun t => clip (f t)) :=
    (Piece.const 2).max ((Piece.const 3).sub ((Piece.const 0).max ((Piece.const 3).sub hf)))
  have a {f : ℝ → ℝ} (h : Piece f) : Piece (fun t => dueA (f t)) :=
    ((Piece.const 4).sub h).div (Piece.const 2)
  have e {f : ℝ → ℝ} (h : Piece f) : Piece (fun t => dueE (f t)) :=
    (h.sub (Piece.const 2)).div (Piece.const 2)
  have c := (Piece.const 5).sub pc
  simp only [kc, Star.raw]
  fin_cases i <;> fin_cases j <;> first
    | exact Piece.const 0
    | exact a pc
    | exact a c
    | exact e pc
    | exact e c


variable {R C : Type} [Fintype R] [Fintype C] {o l u : R × C → ℝ}

omit [Fintype R] [Fintype C] in
theorem kc_inputs (e : R × C) (D : Set (R × C → ℝ)) :
    AdmissibleL (fun x => kc (x e)) D := by
  intro x v b _ _
  have hp : Piece (fun t => ray x v t e) :=
    (Piece.const (x e)).add (Piece.param.mul (Piece.const (v e)))
  have cp : Continuous (fun t => ray x v t e) :=
    continuous_const.add (continuous_id.mul continuous_const)
  exact ⟨fun t => kc (ray x v t e),fun _ _ => rfl,
    fun i j => kc_composed i j hp,
    fun i => by simp only [kc_b]; exact Piece.const _,
    fun i j => ((kc_continuous_L i j).comp cp).continuousOn,
    fun i => ((kc_continuous_b i).comp cp).continuousOn,fun t => (kc_W _).trans (kc_W _).symm⟩

theorem kc_T4 (e : R × C) :
    (∀ x ∈ Slice (balanced R C) o l u, ∀ y ∈ Slice (balanced R C) o l u,
      B (kc (x e)) = B (kc (y e))) ↔
    ¬ ∃ i, Visible (Slice (balanced R C) o l u) (cycles R C) (fun x => B (kc (x e)) i) :=
  T4_L (o:=o) (l:=l) (u:=u) (fun x => kc (x e)) (kc_inputs e _)

theorem mutual_T4 :
    (∀ _x ∈ Slice (balanced R C) o l u, ∀ _y ∈ Slice (balanced R C) o l u,
      B (mutualNet 0) = B (mutualNet 0)) ↔
    ¬ ∃ i, Visible (Slice (balanced R C) o l u) (cycles R C) (fun _ => B (mutualNet 0) i) := by
  apply T4_L (o:=o) (l:=l) (u:=u) (fun _ => mutualNet 0)
  exact fun _ _ _ _ _ => ⟨mutualNet,fun _ _ => rfl,mutual_piece_L,mutual_piece_b,
    fun i j => (mutual_continuous_L i j).continuousOn,
    fun i => (mutual_continuous_b i).continuousOn,fun _ => rfl⟩

end DirectExamples
