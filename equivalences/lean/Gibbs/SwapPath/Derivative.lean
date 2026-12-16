import Gibbs.SwapPath.Unitary

/-! # A reference-fixing solution of the one-edge evolution equation -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.SwapPath
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement Stack Pairs
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {P : Op μ → Prop} {A : Op μ} {F : Family d}
variable {R : Op μ} {t : ℝ} {B : Network H m} {u v : H.sites} {E : Finset H.sites}
  {L : Op (Block H)} {O : Op (D.V Λ)} {g : ℝ → Op (Block H)}

lemma vanishes (e : A * R = R) : neg A * R = 0 := by
  rw [neg,smul_mul_assoc,Matrix.sub_mul,Matrix.one_mul,e,sub_self,smul_zero]

lemma still (e : A * R = R) (t : ℝ) : path A t * R = R := by
  rw [path,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,vanishes e,sub_zero,
    smul_mul_assoc,vanishes e,smul_zero,add_zero]

lemma kills (e : A * R = R) : kick A * R = 0 := by
  rw [kick,smul_mul_assoc,vanishes e,smul_zero]

lemma derivative (p : Projection (neg A)) (t : ℝ) :
    HasDerivAt (path A) (kick A * path A t) t := by
  have c := @HasDerivAt.smul_const ℝ _ (Op μ) _ _ t ℂ _ _ _ _
    (IsScalarTower.restrictScalars ℝ ℂ _) _ _ (Ordered.phase_deriv 2 t) (neg A)
  have k := c.const_add (1-neg A)
  rw [kick,path,smul_mul_assoc,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,p.sq,sub_self,
    zero_add,mul_smul_comm,p.sq,smul_smul,mul_comm _ (phase 2 t)]
  push_cast at k
  exact k

end Gibbs.SwapPath
