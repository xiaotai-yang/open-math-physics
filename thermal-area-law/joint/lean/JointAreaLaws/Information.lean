import Gibbs.Quantum.Additivity
import Gibbs.Reference.Entropy

/-! Information quantities for bipartite states, including singular inputs. -/
noncomputable section
namespace JointAreaLaws

open Gibbs CkgGap Matrix Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def S (ρ : State ι) := -ρ.negEntropy

theorem spectral_eval (ρ : State ι) (f : ℝ → ℝ) :
    ρ.eval f = hermFn ρ.psd.1 f :=
  ρ.eval_congr (State.ofMatrix _ ρ.psd ρ.trace_mat) (by simp) f

theorem S_congr {ρ σ : State ι} (h : ρ.mat = σ.mat) : S ρ = S σ := by
  rw [S, S, ← ρ.log_self, ← σ.log_self, State.mean, State.mean, ρ.eval_congr σ h, h]

@[simp] theorem S_relabel (ρ : State ι) (e : κ ≃ ι) : S (ρ.relabel e) = S ρ :=
  congrArg Neg.neg (Equiv.sum_comp e (fun x => ρ.p x * log (ρ.p x)))

@[simp] theorem S_prod (ρ : State ι) (σ : State κ) : S (ρ.prod σ) = S ρ + S σ := by
  rw [S, S, S, State.negEntropy_prod, neg_add]

variable (ρ : State (ι × κ))

def left : State ι := State.ofMatrix (matPtrace2 ρ.mat) (posSemidef_matPtrace2 ρ.psd)
  ((trace_matPtrace2 _).trans ρ.trace_mat)

def right : State κ := State.ofMatrix (matPtrace1 ρ.mat) (posSemidef_matPtrace1 ρ.psd)
  ((trace_matPtrace1 _).trans ρ.trace_mat)

@[simp] theorem left_mat : (left ρ).mat = matPtrace2 ρ.mat := State.ofMatrix_mat _ _ _
@[simp] theorem right_mat : (right ρ).mat = matPtrace1 ρ.mat := State.ofMatrix_mat _ _ _

@[simp] theorem left_mean (A : Op ι) :
    (left ρ).mean A = ρ.mean (A ⊗ₖ (1 : Op κ)) := by
  rw [State.mean, left_mat, State.mean, ← trace_mul_matKron_left]
  rfl

@[simp] theorem right_mean (A : Op κ) :
    (right ρ).mean A = ρ.mean ((1 : Op ι) ⊗ₖ A) := by
  rw [State.mean, right_mat, State.mean, ← trace_mul_matKron_right]
  rfl

def mutualInfo := S (left ρ) + S (right ρ) - S ρ

def independent := (left ρ).prod (right ρ)

/-- The variational inequality before bounding the energy difference.
This is uniform over the input state and contains the exact excess term. -/
theorem variational [Nonempty ι] [Nonempty κ] (E : Energy (ι × κ)) :
    mutualInfo ρ ≤ ρ.entropy E.gibbs +
      ((independent ρ).mean E.mat - ρ.mean E.mat).re := by
  have h := (independent ρ).entropy_nonneg E.gibbs E.faithful
  rw [E.entropy_formula, independent, State.negEntropy_prod] at h
  rw [mutualInfo, S, S, S, E.entropy_formula, Complex.sub_re, independent]
  linarith

/-- The product of the marginals has the same energy on either side.
The perturbation may be any crossing operator. -/
theorem mutual_le_crossing [Nonempty ι] [Nonempty κ] (E : Energy (ι × κ))
    (L : Op ι) (R : Op κ) (V : Op (ι × κ))
    (h : E.mat = L ⊗ₖ (1 : Op κ) + (1 : Op ι) ⊗ₖ R + V) :
    mutualInfo ρ ≤ ρ.entropy E.gibbs + 2 * ‖V‖ := by
  apply (variational ρ E).trans
  apply add_le_add_right
  rw [h]
  simp only [independent, State.mean_add, State.prod_mean, State.mean_one,
    one_mul, mul_one, left_mean, right_mean, add_sub_add_left_eq_sub]
  exact (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans
    (by rw [two_mul]; exact add_le_add ((independent ρ).mean_bound V) (ρ.mean_bound V)))

end JointAreaLaws
