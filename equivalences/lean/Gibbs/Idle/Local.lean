import Gibbs.Idle.Bell
import Gibbs.Layer.Covariance

/-! # An uncoupled one-site drift kills the Bell subspace exactly -/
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

lemma central (x : Λ) (j : Axis) (A : Op (Bits Λ)) :
    Commute (twirl x A) (onsite Λ (x,j)) := by
  have b : Central {x.val} (twirl x A) := by
    intro y v
    rw [show y = x from Subtype.ext (mem_singleton.mp v)]
    exact twirl_central _ _
  exact b.commutes (singleton_subset_iff.mpr x.property) _

lemma clean (h : Free K z) (j : Axis) (X : Op K.Space) :
    CKG.single K.energy (onsite K.sites (z,j)) (twirl z X) = 0 := by
  rw [Layer.idle (h j) (onsite_norm _ _).le,
    CKG.flat_action (onsite_hermitian _ _) (onsite_square _ _),←(central z j X).eq,
    Matrix.mul_assoc,onsite_square,Matrix.mul_one,sub_self,smul_zero]

theorem kills (h : Free K z) (j : Axis) :
    Synthesis.driftOp K.energy (onsite K.sites (z,j)) * test z = 0 := by
  apply Lift.linear (D:=K.energy)
  intro X
  rw [Matrix.mul_assoc,project h,Synthesis.implements _ _,clean h,Lift.zero,neg_zero,
    Matrix.zero_mul]

lemma positive (h : Free K z) (j : Axis) :
    0 ≤ Synthesis.lifted K.energy (onsite K.sites (z,j)) (test z) := by
  have b := congrArg Matrix.conjTranspose (kills h j)
  rw [conjTranspose_mul,(projection h).herm.eq,conjTranspose_zero] at b
  rw [Synthesis.lifted,Lift.formula,kills h,b,sub_zero,sub_zero]
  exact sum_nonneg fun _ _ => ((projection h).pos.conjTranspose_mul_mul_same _).nonneg


end Gibbs.Idle
