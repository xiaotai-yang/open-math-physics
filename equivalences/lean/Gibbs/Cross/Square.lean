import Gibbs.Cross.Charge

/-! # One adjoint supplies integrable frequency decay for the squared row -/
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

lemma Window.square (q : Window M W T S Z R n s J K ε)
    (o : Tests q.localSet W n ω a)
    (x : S) (σ : Axis) (c : hood M.sites {x.val} (s+R+R) ⊆ T) (t u : ℝ) :
    let D := M.piece q.localSet
    ‖ω (block D.freq (channel D (onsite S (x,σ))) t u)‖ ≤
      a * charge M.sites Z R n s J K ε * exp |t| * envelopeR (width d R J) u := by
  let D := M.piece q.localSet
  let P := onsite S (x,σ)
  have y : Decay D P (width d R J) := seed_decay (M.piece_mat q.localSet)
    (q.range.restrict q.localSet) (q.incident.restrict q.localSet) q.nonneg _
  have w := y.row_bound (width_pos _ _ q.nonneg) (onsite_hermitian _ _) t u
  refine (q.row o x σ c t u (vector D.freq (channel D P) t u)ᴴ).trans ?_
  rw [l2_opNorm_conjTranspose]
  have l := defect_nonneg d R q.nonneg q.pos q.eps s Z t
  have b := o.1
  apply (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left w b) zero_le_two) (exp_pos _).le)
    (defect_le d R J K q.eps s Z t) l (by
      have := envelopeR_nonneg (width d R J) u
      positivity)).trans_eq
  unfold charge
  ring

end Gibbs.Cross
