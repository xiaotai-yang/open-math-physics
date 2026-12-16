import Gibbs.SwapPath.Projection

/-! # Exact unitarity and speed -/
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

lemma proj_product (p : Projection R) (z w : ℂ) :
    ((1-R)+z • R) * ((1-R)+w • R) = (1-R)+(z*w) • R := by
  have l : (1-R)*R=0 := by rw [Matrix.sub_mul,one_mul,p.sq,sub_self]
  have h : R*(1-R)=0 := by rw [Matrix.mul_sub,mul_one,p.sq,sub_self]
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,p.other.sq,mul_smul_comm,l,
    smul_zero,add_zero,smul_mul_assoc,h,smul_zero,zero_add,smul_mul_assoc,
    mul_smul_comm,p.sq,smul_smul]

lemma unitary_path (p : Projection (neg A)) (t : ℝ) : path A t ∈ unitary _ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [path,star_eq_conjTranspose,conjTranspose_add,conjTranspose_smul,p.herm.eq,
    p.other.herm.eq,proj_product p,←phase_sub,sub_self]
  simp [phase]

lemma skew (p : Projection (neg A)) : (kick A)ᴴ = -kick A := by
  rw [kick,conjTranspose_smul,p.herm.eq]
  simp [Complex.conj_I]

lemma speed (p : Projection (neg A)) : ‖kick A‖ ≤ 2 := by
  rw [kick,norm_smul,norm_mul,Complex.norm_I,mul_one]
  norm_num
  exact p.bound

end Gibbs.SwapPath
