import Gibbs.Radical.Lift

/-! # Testing a lifted square root on an observable commuting with the reference -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Radical
open Feedback CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ : State μ} {τ ν : State κ} {X Y Z : Op μ}
  {p q x y s t a b c u v r ε δ : ℝ} {f : Op κ →⋆ₐ[ℂ] Op μ}
def form (R X : Op μ) := Skew.pair (R*X) (X*R)

lemma perturb {A B : Op μ} (p : matHsNorm A = 1) (q : matHsNorm B = 1)
    (x : ‖X‖ ≤ 1) : form B X - form A X ≤ 2*matHsNorm (A-B) := by
  have r := (abs_le.mp (norm_pair x x (A-B) B)).1
  have s := (abs_le.mp (norm_pair x x A (A-B))).1
  rw [Matrix.sub_mul,Skew.symm (_-_),Skew.sub,Skew.symm (X*B) (A*X),
    Skew.symm (X*B) (B*X),q] at r
  rw [Matrix.mul_sub,Skew.sub,p] at s
  unfold form
  linarith

lemma product (σ : State μ) (A B : Op μ) :
    Skew.pair (root σ.mat * A) (root σ.mat * B) = (σ.mean (B*Aᴴ)).re := by
  rw [Skew.pair,conjTranspose_mul,root_star,←Matrix.mul_assoc,Matrix.mul_assoc Aᴴ,
    square σ.psd,Matrix.mul_assoc,trace_mul_comm Aᴴ,Matrix.mul_assoc]
  rfl

lemma unchanged (σ : State μ) (u : Commute X (root σ.mat)) (V : Op μ) :
    form (root σ.mat * V) X = (σ.mean (X * V * (V*X)ᴴ)).re := by
  rw [form,Matrix.mul_assoc,←Matrix.mul_assoc X,u.eq,Matrix.mul_assoc,product]

theorem transport (u : ρ.Faithful) (v : σ.Faithful) (f : Op κ →⋆ₐ[ℂ] Op μ)
    {B : Op κ} (j : Commute (f B) (root σ.mat))
    (l : Commute B (root (σ.onAlgebra f).mat)) :
    form (liftedRoot ρ σ f) (f B) = m (ρ.onAlgebra f).mat B B := by
  rw [liftedRoot,unchanged σ j,m_pair]
  change _ = form (root (ρ.onAlgebra f).mat) B
  rw [←finish (State.onAlgebra_faithful u f) (State.onAlgebra_faithful v f),
    unchanged _ l,State.onAlgebra_mean,map_mul,embed_star,map_mul,map_mul]

end Gibbs.Radical
