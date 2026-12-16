import Gibbs.Feedback.Spectator

/-! # Spectator estimate for every extension using only the order interval -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.Feedback
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B C X Y Z V W : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ}
open Recovery

lemma normalize_order (p : A.PosDef) (l : (A+B).PosSemidef) (r : (A-B).PosSemidef) :
    ∃ Z, ‖Z‖ ≤ 1 ∧ Z.IsHermitian ∧ ∀ X, m A Z X = (trace (B*X)).re := by
  obtain ⟨R,u⟩ := (invertible p).exists_left_inv
  have v := congrArg Matrix.conjTranspose u
  rw [conjTranspose_mul,root_star,conjTranspose_one] at v
  have j := (invertible p).mul_right_cancel (show (root A * R) * root A = 1 * root A by
    rw [Matrix.mul_assoc,u,mul_one,one_mul])
  have d := congrArg Matrix.conjTranspose j
  rw [conjTranspose_mul,root_star,conjTranspose_one] at d
  have a : Rᴴ*A*R = 1 := by
    rw [←square p.posSemidef,←mul_assoc,d,one_mul,j]
  have b := l.conjTranspose_mul_mul_same R
  have c := r.conjTranspose_mul_mul_same R
  rw [Matrix.mul_add,Matrix.add_mul,a] at b
  rw [Matrix.mul_sub,Matrix.sub_mul,a] at c
  have k := b.isHermitian.eq
  rw [conjTranspose_add,conjTranspose_one,add_right_inj] at k
  refine ⟨_, unit_ball b c,k,fun X => ?_⟩
  rw [m,Skew.pair,k,←mul_assoc,trace_mul_cycle,←mul_assoc,←mul_assoc,←mul_assoc,v,one_mul,
    mul_assoc B R,u,mul_one]

lemma m_test (ρ : State μ) (z : ‖Z‖ ≤ 1) (X : Op μ) :
    (m ρ.mat Z X)^2 ≤ m ρ.mat X X := by
  have p := young ρ.mat X Z |m ρ.mat Z X|
  rw [sym _ X Z] at p
  have h := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (m_unit ρ z z))
    (sq_nonneg |m ρ.mat Z X|)
  nlinarith [sq_abs (m ρ.mat Z X)]

theorem spectator (f : Op κ →⋆ₐ[ℂ] Op μ) (p : (ρ.onAlgebra f).mat.PosDef)
    (x : X.IsHermitian) (k : ‖X‖ ≤ 1) (c : ∀ Z, Commute X (f Z)) (G : Op κ) :
    (ρ.mean (X * f G)).re ^ 2 ≤ m (ρ.onAlgebra f).mat G G := by
  obtain ⟨l,r⟩ := dominated f ρ.psd x k c
  rw [Alignment.algebra_mat] at l r
  obtain ⟨Z,z,_,h⟩ := normalize_order p l r
  have e := m_test (ρ.onAlgebra f) z G
  rw [h,compress_trace,Matrix.mul_assoc] at e
  exact e

end Gibbs.Feedback

