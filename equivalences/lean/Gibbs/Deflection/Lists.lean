import Gibbs.Deflection.Integrated
import Gibbs.Direct.Reference

/-! # Products and differences commute with both transforms -/
noncomputable section
open Matrix Finset Real Filter MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Deflection
open CkgGap CKG Rows
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] 
  {D K : Energy μ} {X Y P A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u : ℝ}

variable (U V : Modes μ)

def post (L : Op μ →ₗ[ℂ] Op μ) : Modes μ :=
  ⟨U.label,U.finite,U.ν,fun i => L (U.part i)⟩

def frequency (t u : ℝ) := vector U.ν U.part t u

omit [DecidableEq μ] [Fintype μ] in
lemma post_signal (L : Op μ →ₗ[ℂ] Op μ) (v : ℝ) :
    (post U L).signal v = L (U.signal v) := by
  simp only [Modes.signal,post,map_sum,map_smul]
  rfl

omit [DecidableEq μ] [Fintype μ] in
lemma post_frequency (L : Op μ →ₗ[ℂ] Op μ) (t u : ℝ) :
    frequency (post U L) t u = L (frequency U t u) := by
  simp only [frequency,vector,post,map_sum,map_smul]
  rfl

omit [DecidableEq μ] [Fintype μ] in
lemma difference (t u : ℝ) :
    frequency (U.minus V) t u = frequency U t u - frequency V t u := by
  unfold frequency vector
  rw [Modes.sum_minus]
  simp only [Modes.minus,Sum.elim_inl,Sum.elim_inr,smul_neg,sum_neg_distrib,sub_eq_add_neg]

def move (D K : Energy μ) (P Y : Op μ) :=
  post ((D.modes P).minus (K.modes P)) (LinearMap.mulRight ℂ Y)

lemma real_move (D K : Energy μ) (P Y : Op μ) (v : ℝ) :
    (move D K P Y).signal v = (D.rotate v P - K.rotate v P)*Y := by
  rw [move,post_signal,Modes.signal_minus,Energy.modes_signal,Energy.modes_signal]
  rfl

lemma move_frequency (D K : Energy μ) (P Y : Op μ) (t u : ℝ) :
    frequency (move D K P Y) t u =
      (Parent.evolved D P t u - Parent.evolved K P t u)*Y := by
  rw [move,post_frequency,difference,Parent.evolved_eq,Parent.evolved_eq]
  rfl

def residuals (D : Energy μ) (P Y : Op μ) : Modes μ :=
  ⟨μ × μ,inferInstance,D.freq,Rows.modes D P Y⟩

lemma applied (D : Energy μ) (P Y : Op μ) (t u : ℝ) :
    frequency (residuals D P Y) t u =
      Parent.evolved D P t u * Y - Y * Parent.partner D P t u := by
  rw [Parent.evolved_eq,Parent.partner_modes]
  simp only [frequency,residuals,vector,Rows.modes,Rows.residual,smul_sub,sum_sub_distrib,
    Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rfl

lemma vanishes [Nonempty μ] (D : Energy μ) (P : Op μ) (t u : ℝ) :
    frequency (residuals D P (D.gibbs.eval sqrt)) t u = 0 := by
  simp only [frequency,residuals,vector,Direct.mode_vanish,smul_zero,sum_const_zero]

end Gibbs.Deflection
