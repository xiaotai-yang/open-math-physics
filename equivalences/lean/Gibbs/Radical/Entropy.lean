import Gibbs.Radical.Reflect

/-! # The local KMS deficit is controlled by loss of the entropy gain -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Radical
open Feedback CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ : State μ} {τ ν : State κ} {X Y Z : Op μ}
  {p q x y s t a b c u v r ε δ : ℝ} {f : Op κ →⋆ₐ[ℂ] Op μ}
open Pieces

lemma charge (f : Op κ →⋆ₐ[ℂ] Op μ) {U : Op κ} (h : Push (pinch (f U)) ρ σ)
    (x : U.IsHermitian) (q : U*U=1) :
    dropCost ρ σ f =
    (σ.vonNeumann - ρ.vonNeumann) -
      ((σ.onAlgebra f).vonNeumann - (ρ.onAlgebra f).vonNeumann) := by
  have k : f U * f U = 1 := by rw [←map_mul,q,map_one]
  rw [dropCost,(pinch_reset (embed_hermitian _ x) k).loss h,
    (pinch_reset x q).loss (restrict f h)]
  unfold State.vonNeumann
  ring

theorem reflected (f : Op κ →⋆ₐ[ℂ] Op μ) {U : Op κ} (h : Push (pinch (f U)) ρ σ)
    (p : ρ.Faithful) (x : U.IsHermitian) (q : U*U=1) (v : ‖U‖ ≤ 1)
    (e : 0 < ε) (l : ε ≤ 1/2) :
    shortfall ρ f U ≤ 34*ε+4/ε^2 *
      ((σ.vonNeumann - ρ.vonNeumann) -
        ((σ.onAlgebra f).vonNeumann - (ρ.onAlgebra f).vonNeumann)) := by
  have k : f U * f U = 1 := by rw [←map_mul,q,map_one]
  have a := half (embed_hermitian f x) h
  have b := a.faithful p
  have j := commutes (embed_hermitian f x) k h
  have y := commutes x q (restrict f h)
  have r := perturb (root_norm ρ) (lifted_norm p b f) ((embed_norm f _).trans v)
  rw [transport p b f j y] at r
  have z := recover p b a f e l
  rw [←charge f h x q,shortfall,m_pair ρ.mat]
  change _ - form (root ρ.mat) (f U) ≤ _
  exact r.trans ((mul_le_mul_of_nonneg_left z (show (0:ℝ) ≤ 2 by norm_num)).trans_eq (by ring))

end Gibbs.Radical
