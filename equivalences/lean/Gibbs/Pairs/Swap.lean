import Gibbs.Stack.Destination
import Gibbs.Purity.Flip

/-! # Swapping two copies of the same pure state fixes the vector exactly -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Pairs
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement Stack
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {P : Op μ → Prop} {A : Op μ} {F : Family d}
variable {ρ : State μ} {τ : State ι} {σ : State κ}
  {f g : Op ι →⋆ₐ[ℂ] Op μ} {u v : K.sites} {w : Site (d+1)}

def exchange (ι : Type) [DecidableEq ι] := Patch.perm (Equiv.prodComm ι ι)

lemma unit : exchange ι ∈ unitary _ := Patch.perm_unitary _

omit [Fintype ι] in
lemma hermitian : (exchange ι)ᴴ = exchange ι := by
  rw [exchange,Patch.perm_adjoint,Patch.perm]
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  simp [one_apply,and_comm]

lemma fixes (p : Alignment.Pure τ) :
    exchange ι * (τ.prod τ).mat = (τ.prod τ).mat := by
  obtain ⟨x,h⟩ := p
  rw [State.prod_mat,←show x * xᴴ = τ.mat from h,exchange,Patch.perm,one_submatrix_mul]
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp [kroneckerMap_apply,Matrix.mul_apply]
  ring

lemma moves (A : Op ι) :
    back (exchange ι) (leftOp ι ι A) = (1 : Op ι) ⊗ₖ A := by
  rw [back,hermitian]
  have h := Patch.permute (Equiv.prodComm ι ι) (leftOp ι ι A)
  change exchange ι * _ * (exchange ι)ᴴ = _ at h
  rw [hermitian,left_test,swap_tensor] at h
  rw [left_test,h]

end Gibbs.Pairs
