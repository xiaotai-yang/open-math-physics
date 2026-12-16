import Gibbs.Idle.Bell

/-! # The continuous-frequency residual also commutes with a disjoint Bell test -/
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

omit [DecidableEq μ] in
lemma bracket (h : Commute C P) (X : Op μ) :
    Lift.bracket P (C*X*C) = C*Lift.bracket P X*C := by
  rw [Lift.bracket,Lift.bracket,Matrix.mul_sub,Matrix.sub_mul,
    ←Matrix.mul_assoc P,←Matrix.mul_assoc P,h.symm.eq,h.right_comm,Matrix.mul_assoc C P,Matrix.mul_assoc C X]

lemma filtered (h : Commute D.mat C) (l : Commute C P) (u : ℝ) :
    Commute C (Rows.jump D P u) := by
  rw [Rows.jump]
  exact (D.respects h.symm l (fun t => (CKG.bare u t:ℂ))).smul_right _

lemma jump [Nonempty μ] (h : Commute D.mat C) (w : C ∈ unitary _) (b : Commute C P) (u : ℝ) :
    Commute (Binning.row D P u) (pin C) := by
  have a : Commute (Binning.row D P u) (both C) := by
    apply Lift.linear (D:=D)
    intro X
    rw [Binning.row_map,Matrix.mul_assoc,both_ket h w,Lift.jump,Matrix.mul_assoc (both C),
      Lift.jump,both_ket h w,bracket (filtered h b u)]
  exact ((Commute.one_right _).add_right a).smul_right _

lemma jump_off (h : Free K z) (l : y.val ≠ z.val) (j : Axis) (u : ℝ) :
    Commute (Binning.row K.energy (onsite K.sites (y,j)) u) (test z) :=
  (jump (h 2) (onsite_unitary _ _) (onsite_commute l.symm 2 j) u).mul_right
    (jump (h 0) (onsite_unitary _ _) (onsite_commute l.symm 0 j) u)


end Gibbs.Idle
