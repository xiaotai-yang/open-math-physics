import Gibbs.Cross.Nested

/-! # The translated local jump has an exponentially small commutator error -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Cross
open Insertion CKG CkgGap Double Rows Parent Alignment Register Purity
variable {d R n m s k : ℕ} {Λ X Y S T B : Region d} {M : Sample d}
  {a b c u v x y t r J K L δ ε : ℝ} {V : Interaction d}
  {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A P : Op μ} {H : Energy κ} {Q : Op κ} {F : Op μ →⋆ₐ[ℂ] Op κ}
variable {W : Interaction d} {Z : Region d}
variable {z : Site d} {σ : Axis}
variable {I : Region d} {φ : Op (Bits M.sites) →L[ℂ] ℂ}

def defect (d R : ℕ) (J K ε : ℝ) (s : ℕ) (Z : Region d) (t : ℝ) :=
  2 * Z.card * (ε*base + J*(leak d R J K s * exp |t|))

lemma defect_bound (m : Movement d R J K) (p : 0 < K) (h : RangeOn M.sites M.D R)
    (g : Incident M.sites M.D J) (j : 0 ≤ J)
    (y : RangeOn M.sites W R) (w : Incident M.sites W ε) (e : 0 ≤ ε)
    (l : T ⊆ S) (i : S ⊆ M.sites) (z : Z ⊆ M.sites)
    (f : hood M.sites T R ⊆ S) (k : hood M.sites S R ⊆ Z)
    (x : T) (σ : Axis) (c : hood M.sites {x.val} (s+R+R) ⊆ T)
    (t u : ℝ) (v : b ∈ Insertion.band) :
    let D := M.piece i
    let Y := evolved D (onsite S (⟨x.val,l x.property⟩,σ)) t u
    let E := brack (total M.sites M.D + total M.sites W - localOp i D.mat)
      (run (localOp i D.mat) (b:ℂ) (localOp i Y))
    Supported Z E ∧ ‖E‖ ≤ defect d R J K ε s Z t := by
  dsimp only
  rw [run_embed]
  have o := nested m h g l i x σ c
  have q := moved_close o (by positivity) v t u
  have a := moved_norm (M.piece i)
    (onsite_norm S (⟨x.val,l x.property⟩,σ)).le v t u
  have r := boundary_bracket h g j y w e l i z f k a q
  rw [M.piece_mat i]
  rw [M.piece_mat i] at r
  exact r

end Gibbs.Cross
