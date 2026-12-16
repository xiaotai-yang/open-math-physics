import Gibbs.DecaySpace.Sum

/-! # Preservation of both sides of the stationary kernel -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.DecaySpace
open Alignment Double CKG Register Direct Sandwich Weight Reach
variable {d R p q n : ℕ} {x y : Site d} {Λ : Region d} {H : Sample d} {F : Family d}
  {J K b c a r u v : ℝ} {G : Layout d}
  {A B : Op (G.V Λ)}
  {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {E : Energy κ} {Q : Op κ} {f : Op μ →⋆ₐ[ℂ] Op κ}

open Synthesis Purity CompactChange

lemma stable [Nonempty μ] (D : Energy μ) (g : P.IsHermitian) {X : Op (μ × μ)}
    (h : X.IsHermitian) (l : X * (purification D.gibbs).mat = 0) :
    (lifted D P X).IsHermitian ∧ lifted D P X * (purification D.gibbs).mat = 0 := by
  rw [lifted,Lift.formula]
  constructor
  · rw [IsHermitian,conjTranspose_sub,conjTranspose_sub,conjTranspose_mul,
      conjTranspose_mul,h.eq,conjTranspose_conjTranspose,conjTranspose_sum]
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,h.eq,Matrix.mul_assoc]
    abel
  rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_assoc,l,Matrix.mul_zero,
    Matrix.mul_assoc,(Synthesis.kills D g).2,Matrix.mul_zero,sub_zero,sub_zero,Finset.sum_mul]
  exact sum_eq_zero fun i _ => by rw [Matrix.mul_assoc,Binning.kills,Matrix.mul_zero]

theorem kernel {M : Op (Block H)} (h : M.IsHermitian) (l : M * (reference H).mat = 0) :
    (Synthesis.sampler H M).IsHermitian ∧ Synthesis.sampler H M * (reference H).mat = 0 := by
  rw [Synthesis.sampler,ContinuousLinearMap.sum_apply]
  constructor
  · rw [IsHermitian,conjTranspose_sum]
    exact sum_congr rfl fun i _ => (stable H.energy (onsite_hermitian _ i) h l).1.eq
  rw [Finset.sum_mul]
  exact sum_eq_zero fun i _ => (stable H.energy (onsite_hermitian _ i) h l).2


end Gibbs.DecaySpace
