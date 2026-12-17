import Magnets.Swap.Tilt
import Gibbs.Reference.Entropy
import Gibbs.Quantum.Additivity

/-! # The entropy cost of an observable

The tilted Gibbs state is faithful at finite volume. The comparison
allows an arbitrary, possibly singular, test state.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open scoped Kronecker
open Filter Topology
variable {a b c d u v w x y z t m h r f g δ ε : ℝ}
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {A B X Y : Op μ} {P Q V : Op μ → Prop}

open CkgGap
variable [Nonempty μ] {D H : Energy μ}

lemma golden (D H : Energy μ) (p : A.IsHermitian) (e : H.mat = D.mat - A) :
    H.Z ≤ D.Z * (D.gibbs.mean (NormedSpace.exp A)).re := by
  have k := golden_thompson D.hermitian.neg p
  rw [← hermFn_exp_eq_normedExp,← hermFn_exp_eq_normedExp,← hermFn_exp_eq_normedExp,
    show -D.mat + A = -H.mat by rw [e,neg_sub,sub_eq_add_neg,add_comm],
    ← H.boltzmann,← D.boltzmann,trace_smul,H.gibbs.trace_mat,smul_eq_mul,mul_one,
    Complex.ofReal_re,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul] at k
  exact k

theorem pressure (D : Energy μ) (p : A.IsHermitian) (σ : State μ)
    (h : (D.gibbs.mean (NormedSpace.exp A)).re ≤ exp r) :
    (σ.mean A).re ≤ σ.entropy D.gibbs + r := by
  let H := Energy.ofHermitian (D.mat - A) (D.hermitian.sub p)
  have e : H.mat = D.mat - A := Energy.ofHermitian_mat _ _
  have i := D.entropy_difference H σ
  rw [show H.mat-D.mat = -A by rw [e,sub_right_comm,sub_self,zero_sub],
    State.mean_neg,Complex.neg_re] at i
  have k := log_le_log H.Z_pos ((golden D H p e).trans
    (mul_le_mul_of_nonneg_left h D.Z_pos.le))
  rw [log_mul D.Z_pos.ne' (exp_pos _).ne',log_exp] at k
  linarith only [k,i,σ.entropy_nonneg _ H.faithful]

end Magnets.Lee.Flow
