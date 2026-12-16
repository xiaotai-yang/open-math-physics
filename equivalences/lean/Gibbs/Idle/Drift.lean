import Gibbs.Idle.Bell

/-! # The drift commutes with a disjoint Bell test -/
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

lemma module_pinch {L : Generator μ}
    (l : ∀ X, L (C*X) = C*L X) (r : ∀ X, L (X*C) = L X * C) (A : Op μ) :
    L (pinch C A) = pinch C (L A) := by
  rw [pinch_apply,map_smul,map_add,r,l,pinch_apply]

lemma drift [Nonempty μ] (p : P.IsHermitian) (g : Commute D.mat C) (w : C ∈ unitary _)
    (b : Commute C P) : Commute (Synthesis.driftOp D P) (pin C) := by
  have e := D.respects g.symm b
  have u := D.respects_star g.symm b p
  have i (A : Op μ) : CKG.single D P (C*A) = C*CKG.single D P A := by
    rw [CKG.single_modes,CKG.single_modes,CKG.Modes.action_left e u]
  have j (A : Op μ) : CKG.single D P (A*C) = CKG.single D P A * C := by
    rw [CKG.single_modes,CKG.single_modes,CKG.Modes.action_right e u]
  apply Lift.linear (D:=D)
  intro X
  rw [Matrix.mul_assoc,pin_ket g w,Synthesis.implements D P,Matrix.mul_assoc,
    Synthesis.implements D P,Matrix.mul_neg,pin_ket g w,module_pinch i j]

lemma drift_off (h : Free K z) (l : y.val ≠ z.val) (j : Axis) :
    Commute (Synthesis.driftOp K.energy (onsite K.sites (y,j))) (test z) :=
  (drift (onsite_hermitian _ _) (h 2) (onsite_unitary _ _) (onsite_commute l.symm 2 j)).mul_right
    (drift (onsite_hermitian _ _) (h 0) (onsite_unitary _ _) (onsite_commute l.symm 0 j))


end Gibbs.Idle
