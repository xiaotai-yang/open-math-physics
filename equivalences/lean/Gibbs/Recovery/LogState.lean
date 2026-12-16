import Gibbs.Recovery.ComplexTime

/-!
# Normalized logarithms

Spectral shifts by the partition function cancel in real-time conjugation.
The two real-time identities use only trace cyclicity.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs

variable {μ α κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype α]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

namespace State

def spectrumLog (ρ : State μ) : Energy μ :=
  ⟨ρ.U,ρ.unit,fun i => Real.log (ρ.p i)⟩

variable {ρ : State μ} (h : ρ.Faithful)
include h

lemma log_one : ρ.spectrumLog.power 1 = ρ.mat := by
  simp only [spectrumLog,Energy.power,Energy.fromBasis,State.mat,State.eval,one_mul,
    fun i => Real.exp_log (h i), id_eq]

lemma log_half : ρ.spectrumLog.power (1/2) = ρ.eval Real.sqrt := by
  have k (i : μ) : Real.exp ((1/2)*Real.log (ρ.p i)) = Real.sqrt (ρ.p i) := by
    rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_nat_mul]
    push_cast
    rw [show (2:ℝ)* (1/2 * Real.log (ρ.p i)) = Real.log (ρ.p i) by ring,
      Real.exp_log (h i)]
  simp only [spectrumLog,Energy.power,Energy.fromBasis, State.eval,k]

lemma log_star : (ρ.eval Real.sqrt).IsHermitian := by
  rw [← log_half h]
  exact ρ.spectrumLog.power_star _

lemma log_square : ρ.eval Real.sqrt * ρ.eval Real.sqrt = ρ.mat := by
  rw [← log_half h, Energy.power_mul, show (1/2:ℝ)+1/2=1 by norm_num, log_one h]

lemma log_shift (A B : Op μ) :
    ρ.mean (A*ρ.spectrumLog.slide 1 B) = ρ.mean (B*A) := by
  rw [mean,mean,← log_one h,Energy.slide]
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [← Matrix.mul_assoc,Energy.power_mul,neg_add_cancel,Energy.power_zero,one_mul]
  rw [← trace_mul_cycle]

lemma log_expect (A B : Op μ) :
    ρ.mean (A * ρ.spectrumLog.slide (1/2) B) =
      trace (ρ.eval Real.sqrt * A * ρ.eval Real.sqrt * B) := by
  rw [mean, ← log_one h, Energy.slide,← log_half h]
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [← Matrix.mul_assoc,Energy.power_mul,show -(1/2:ℝ)+1 = 1/2 by norm_num]

end State

namespace Energy
variable [Nonempty μ] (D : Energy μ)

lemma log_rotation (t : ℝ) (A : Op μ) :
    D.gibbs.spectrumLog.rotate t A = D.rotate (-t) A := by
  apply D.toBasis_injective
  ext i j : 1
  have p := D.gibbs.spectrumLog.rotate_coord t A i j
  have e : D.gibbs.spectrumLog.toBasis = D.toBasis := rfl
  rw [e] at p
  rw [p,rotate_coord]
  change phase (Real.log (D.gibbs.p i) - Real.log (D.gibbs.p j)) _ * _ = _
  rw [log_gibbs,log_gibbs,phase,phase]
  push_cast
  congr 2
  ring

end Energy
end Gibbs
