import Gibbs.Cross.Window

/-! # Testing the exact noncommuting jump residual against an unnormalized Gibbs factor -/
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
variable {ω : Op (Bits S × Bits S) →L[ℂ] ℂ}

lemma Window.row (q : Window M W T S Z R n s J K ε)
    (o : Tests q.localSet W n ω a)
    (x : S) (σ : Axis) (c : hood M.sites {x.val} (s+R+R) ⊆ T)
    (t u : ℝ) (A : Op (Bits S × Bits S)) :
    let D := M.piece q.localSet
    ‖ω (A * vector D.freq (channel D (onsite S (x,σ))) t u)‖ ≤
      2*(a*‖A‖) * exp (2 * size M.sites Z (n^4)) * defect d R J K ε s Z t := by
  obtain ⟨φ,h,b⟩ := o.2 A
  let D := M.piece q.localSet
  let Y := evolved D (onsite S (x,σ)) t u
  have v : x.val ∈ T :=
    c (mem_hood.mpr ⟨q.localSet x.property,x.val,mem_singleton_self _,near_self _ _⟩)
  have w (r : ℝ) (j : r ∈ Insertion.band) :=
    defect_bound q.movement q.pos q.range q.incident q.nonneg q.rangeW q.incidentW q.eps
      q.inner q.localSet q.outer q.realBuffer q.fullBuffer ⟨x.val,v⟩ σ c t u (flip_time j)
  simp only [flip_cast] at w
  have g := q.inserted.cross (A := localOp q.localSet Y) (B := localOp q.localSet D.mat)
    (M := defect d R J K ε s Z t) h q.outer (fun r j => (w r j).1) (fun r j => (w r j).2)
  dsimp only [Y] at g
  rw [run_embed,run_partner] at g
  dsimp only
  rw [assembled,b]
  exact g

end Gibbs.Cross
