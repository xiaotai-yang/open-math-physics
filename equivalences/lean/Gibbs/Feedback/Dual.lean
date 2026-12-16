import Gibbs.Feedback.Double
import Gibbs.TraceDual.Action

/-! # The conjugate channel from trace duality -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.Feedback
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B C X Y Z V W : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ}
open TraceDual

lemma CP.dual (p : CP T) : CP (TraceDual.dual T) := by
  cases p with
  | @mk α _ V v =>
  refine .mk (fun i => (V i)ᴴ) fun X => ?_
  apply Recovery.trace_identifies
  intro Y
  rw [TraceDual.read,v,Kraus.apply,Kraus.apply,Matrix.sum_mul,Matrix.mul_sum,trace_sum,trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [conjTranspose_conjTranspose,trace_mul_cycle' X]
  simp only [Matrix.mul_assoc]

lemma pair_dual (p : UCP T) (X Y : Op μ) :
    Skew.pair X (dual T Y) = Skew.pair (T X) Y := by
  rw [Skew.pair,Skew.pair,trace_mul_comm,TraceDual.read,trace_mul_comm,←p.schwarz.1]

theorem petz (q : B.PosDef) (u : UCP T) (e : dual T A = B) (p : A.PosSemidef) :
    ∃ S, Link A B T S := by
  obtain ⟨R,r⟩ := (invertible q).exists_left_inv
  let S := sandwich R * (dual T * sandwich (root A))
  have s : CP S := (single R).mul (u.cp.dual.mul (single _))
  have k := congrArg Matrix.conjTranspose r
  rw [conjTranspose_mul,root_star,conjTranspose_one] at k
  have one : S 1 = 1 := by
    simp only [S,ContinuousLinearMap.mul_apply,sandwich_apply,root_star,mul_one,square p,e]
    rw [←square q.posSemidef,←mul_assoc]
    have j := (invertible q).mul_right_cancel (show (root B * R) * root B = 1 * root B by
      rw [Matrix.mul_assoc,r,mul_one,one_mul])
    have n := congrArg Matrix.conjTranspose j
    rw [conjTranspose_mul,root_star,conjTranspose_one] at n
    rw [n,one_mul,j]
  refine ⟨S,u,⟨s,one⟩,fun X Y => ?_⟩
  rw [sym,sym B,m,m]
  change Skew.pair (T Y) _ = Skew.pair Y (root B * (Rᴴ * dual T ((root A)ᴴ * X * root A) * R) * root B)
  rw [← mul_assoc,← mul_assoc,k,one_mul,mul_assoc _ R,r,mul_one,root_star,pair_dual u]

end Gibbs.Feedback

