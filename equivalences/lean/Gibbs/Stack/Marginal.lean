import Gibbs.Stack.Data
import Gibbs.Idle.Support
import Gibbs.Register.Factor

/-! # A pure marginal factors from any disjoint register -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Stack
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {P : Op μ → Prop} {A : Op μ} {F : Family d}
variable {N : Op (Patch.Rep Λ)} {W : Op (D.V Λ)}
variable {ρ : State μ} {τ : State ι} {σ : State κ}
  {f : Op ι →⋆ₐ[ℂ] Op μ} {g : Op κ →⋆ₐ[ℂ] Op μ}
def Sees (ρ : State μ) (f : Op ι →⋆ₐ[ℂ] Op μ) (τ : State ι) :=
  ∀ A, ρ.mean (f A) = τ.mean A

lemma Sees.pair (l : Sees ρ f τ) (r : Sees ρ g σ) (p : Alignment.Pure σ)
    (h : Together f g) : Sees ρ h.joint (τ.prod σ) := by
  intro A
  induction A using tensor_induction with
  | zero => rw [map_zero,State.mean_zero,State.mean_zero]
  | add A B u v => rw [map_add,State.mean_add,State.mean_add,u,v]
  | tensor A B =>
    have s : Within (ρ.onAlgebra g) σ 0 :=
      within_of fun X => by rw [State.onAlgebra_mean,r X]
    rw [Together.test,State.prod_mean,pure_factor p s (h A),l A]

lemma Sees.commutes (l : Sees ρ f τ) (p : Alignment.Pure τ) {X : Op ι}
    (e : Commute X τ.mat) : Commute (f X) ρ.mat := by
  have a := Idle.captured (f:=f) (S:=ρ) p l
  have b : ρ.mat * f τ.mat = ρ.mat := by
    have u := congrArg Matrix.conjTranspose a
    rwa [conjTranspose_mul,ρ.psd.isHermitian.eq,(embed_hermitian _ τ.psd.isHermitian).eq] at u
  have g : X * τ.mat = τ.mean X • τ.mat := by
    rw [←p.collapse,←e.eq,Matrix.mul_assoc,p.idempotent]
  change f X * ρ.mat = ρ.mat * f X
  calc
    _ = f (X * τ.mat) * ρ.mat := by rw [map_mul,Matrix.mul_assoc,a]
    _ = ρ.mat * f (X * τ.mat) := by rw [g,map_smul,smul_mul_assoc,mul_smul_comm,a,b]
    _ = _ := by rw [e.eq,map_mul,←Matrix.mul_assoc,b]

end Gibbs.Stack
