import Gibbs.Idle.Reset
import Gibbs.Register.Bell

/-! # The doubled active and idle registers have their respective pure marginals -/
noncomputable section
open Finset Real MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Idle
open Alignment Purity CompactChange Double CkgGap Layer
variable {d n : ℕ} {H : Sample d} {K : Sample n} {φ : Site d ↪ Site n}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {D : Energy μ} {C P A : Op μ} {W : Op (μ × μ)} {S : State μ}
  {z y : K.sites} {j : Axis} {t : ℝ} {ρ : State (H.Space × κ)} {σ : State κ}
  {R : State (Block K × κ)} {Ξ : ℝ → State (Block K × κ)}
  {Λ : Region n} {x : Λ}
open Rotation
open Register Remote Recovery
variable {I : Region n} {e : I ⊆ K.sites} {V : Op (Block K)} {v : V ∈ unitary _}

lemma product_right [Nonempty κ] (S : State μ) (T : State κ) :
    Within (doubled (S.prod T) (rightOp _ _)) (purification T) 0 := by
  apply tensor_states
  intro A B
  rw [purification,doubled_test,doubled_test,prod_sqrt,right_test,right_test,
    ←mul_kronecker_mul,←mul_kronecker_mul,←mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
    S.sqrt_square,trace_kronecker,S.trace_mat,one_mul]
  rfl

lemma energy (w : Copy H K φ) :
    K.energy.mat = ((H.energy.pair (CKG.flat (Bits (rest H K φ)))).relabel (order w.incl)).mat := by
  rw [w.energy,Layer.left,Energy.relabel_mat,Energy.pair_mat,CKG.flat_mat]
  simp

lemma active (w : Copy H K φ) (A : Op (Block H)) :
    (reference K).mean (Alignment.both (put w.incl) A) = (reference H).mean A := by
  have b := relabel_energy _ (energy w) (e:=put w.incl) (f:=leftOp _ _) (fun _ => rfl)
  rw [Energy.pair_gibbs] at b
  have k : RealForm (put w.incl) :=
    (RealForm.localOp w.incl).comp (RealForm.rename _)
  rw [reference,k.both_mean,Sample.target,same_tests b,same_tests (product_left _ _)]
  rfl

lemma idle (w : Copy H K φ) (A : Op (Patch.Rep (rest H K φ))) :
    (reference K).mean (sites sdiff_subset A) = (bell (rest H K φ)).mean A := by
  have b := relabel_energy _ (energy w)
    (e:=localOp (sdiff_subset : rest H K φ ⊆ K.sites)) (f:=rightOp _ _) (fun X => by
      rw [right_test];exact Layer.right w.incl X)
  rw [Energy.pair_gibbs] at b
  rw [reference,sites,(RealForm.localOp _).both_mean,Sample.target,same_tests b,same_tests (product_right _ _)]
  rfl


end Gibbs.Idle
