import Gibbs.Signals.Readout
import Gibbs.Bicolor.Family

/-! # An exact trace formula including an arbitrary binary shift -/
noncomputable section
open Finset
open Gibbs.Parity hiding add_zero zero_add add_self
open Gibbs.Decode hiding total
open scoped Classical symmDiff
namespace Gibbs.Signals
local infixl:64 " ⊻ " => combine
variable {d n R r : ℕ} {Λ A B C S X Y : Region d} {Z : Code Λ}
  {p K : ℝ} {s t u : Bits Λ} {f g : Bits Λ → ℝ}
open Matrix
open scoped Matrix.Norms.L2Operator Kronecker
variable {D E : Energy (Bits Λ)}

def op (f : Bits Λ → ℝ) := diagonal fun s => (f s:ℂ)
def cost (Z : Code Λ) (K : ℝ) (u : Bits Λ) := op fun s => K*(Z.read (s ⊻ u)).card
def changed (Z : Code Λ) (K : ℝ) (u : Bits Λ) : Energy (Bits Λ) :=
  Energy.ofHermitian (cost Z K u) (real_diagonal _)
lemma changed_mat (Z : Code Λ) (K : ℝ) (u : Bits Λ) :
    (changed Z K u).mat = cost Z K u := Energy.ofHermitian_mat _ _

lemma test.op_bound (u : test f) : ‖op f‖ ≤ 1 :=
  norm_diagonal_bound zero_le_one fun s => by rw [Complex.norm_real,Real.norm_eq_abs];exact u _

lemma observe_op (i : X ⊆ Λ) (f : Bits X → ℝ) : localOp i (op f) = op (observe i f) :=
  localOp_diagonal _ _

lemma shifted (h : D.mat = cost Z K u) :
    NormedSpace.exp (-D.mat) = op fun s => price Z (Real.exp (-K)) (s ⊻ u) := by
  rw [h,cost,op,op,exp_diagonal_eq]
  congr 1
  funext s
  rw [price,← Real.exp_nat_mul,Complex.ofReal_exp,← Complex.ofReal_neg]
  congr 2
  ring

lemma partition (h : D.mat = cost Z K u) :
    (D.Z:ℂ) = (Decode.total Z (Real.exp (-K)) : ℂ) := by
  have g := Equiv.sum_comp (shift u) (price Z (Real.exp (-K)))
  rw [← D.partition_mat,Gibbs.partition,shifted h,op,trace_diagonal,
    Decode.total,← g,Complex.ofReal_sum]
  rfl

lemma mean_shift (h : D.mat = cost Z K u) (f : Bits Λ → ℝ) :
    D.gibbs.mean (op f) = (avg Z (Real.exp (-K)) (fun s => f (s ⊻ u)) : ℂ) := by
  rw [avg,Complex.ofReal_div,← partition h,eq_div_iff (Complex.ofReal_ne_zero.mpr D.Z_pos.ne'),
    mul_comm,State.mean,← smul_eq_mul,← trace_smul,← Matrix.smul_mul,D.boltzmann,
    shifted h,op,op,diagonal_mul_diagonal,trace_diagonal,
    ← Equiv.sum_comp (shift u) (fun s => price Z (Real.exp (-K)) s * f (s ⊻ u)),Complex.ofReal_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [Complex.ofReal_mul,show shift u s = s ⊻ u from rfl,invol]

lemma mean (h : D.mat = cost Z K (zeros Λ)) (f : Bits Λ → ℝ) :
    D.gibbs.mean (op f) = (avg Z (Real.exp (-K)) f : ℂ) := by
  simpa only [Parity.add_zero] using mean_shift h f


end Gibbs.Signals
