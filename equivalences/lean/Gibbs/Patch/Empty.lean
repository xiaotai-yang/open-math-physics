import Gibbs.Patch.Pair

/-! # Degenerate buffers that fill the sample -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
namespace Patch
variable {d R r s a k : ℕ} {Λ I S Q T U A B C W X Y : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}

lemma same_empty {t : T ⊆ H.sites} (h : T = ∅) (p : 0 ≤ δ) : product H t s δ := by
  subst T
  refine Within.relax (tensor_states ?_) p
  intro A B
  have c : ∃ z : ℂ, A = z • (1 : Op (Rep (∅ : Region d))) := by
    induction A using tensor_induction with
    | zero => exact ⟨0,by simp⟩
    | add X Y u v =>
      obtain ⟨x,rfl⟩ := u
      obtain ⟨y,rfl⟩ := v
      exact ⟨x+y,(add_smul ..).symm⟩
    | tensor X Y =>
      obtain ⟨x,rfl⟩ := (Supported.full X).scalar
      obtain ⟨y,rfl⟩ := (Supported.full Y).scalar
      exact ⟨x*y,by rw [smul_kronecker,kronecker_smul,one_kronecker_one,smul_smul]⟩
  obtain ⟨z,rfl⟩ := c
  rw [State.prod_mean,smul_kronecker,State.mean_smul,paired_right,State.mean_smul,
    State.mean_one,mul_one]

lemma whole_double (E : Exterior H.sites S) (e : S = H.sites) (t : T ⊆ H.sites) :
    Within (doubled (E.energy H.energy).gibbs (Contraction.view E.m t))
      (doubled H.target (localOp t)) 0 := by
  subst S
  obtain ⟨M,p,q⟩ := Contraction.whole_bath E
  let K := Energy.ofHermitian M p
  have g : (E.energy H.energy).mat = (H.energy.pair K).mat := by
    rw [Exterior.energy_mat,q,Energy.pair_mat,Energy.ofHermitian_mat]
  have k := Energy.gibbs_congr g
  rw [Energy.pair_gibbs] at k
  apply tensor_states
  intro A B
  rw [doubled_test,doubled_test,State.eval_congr _ _ k,prod_sqrt,Contraction.view,
    StarAlgHom.comp_apply,StarAlgHom.comp_apply,left_test,left_test,
    ← mul_kronecker_mul,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one,
    K.gibbs.sqrt_square,trace_kronecker,K.gibbs.trace_mat,mul_one]
  rfl

lemma empty_case (h : I = ∅) (p : 0 ≤ δ) :
    change H I s δ ∧ product H (hood_sub : hood H.sites I (3*s) ⊆ H.sites) (6*s) δ := by
  subst I
  constructor
  · exact fun E => (whole_double E sdiff_empty _).relax p
  · exact same_empty (by ext; simp [mem_hood]) p

end Patch
end Gibbs
