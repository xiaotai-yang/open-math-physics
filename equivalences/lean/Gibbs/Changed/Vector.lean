import Gibbs.Detector.Amplitude

/-! # A single vector suffices for an exterior change -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Changed
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Detector Parent
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {f : Op μ →⋆ₐ[ℂ] Op κ}
  {ρ σ : State μ} {A B P : Op μ} {Q : Op κ} {D : Energy μ} {H : Energy κ}
  {a b c C L u v r T : ℝ}
  {d R s n m : ℕ} {Λ I W S : Region d} {Z : Sample d} {J : ℝ} {F : Family d}

lemma on_pure (p : Pure ρ) (A : Op μ) : amp ρ A ≤ ‖A*ρ.mat‖ := by
  apply le_trans _ (Detector.bound ρ (A*ρ.mat))
  apply le_of_sq_le_sq _ (nn _ _)
  rw [amp_sq,amp_sq,conjTranspose_mul,ρ.psd.isHermitian.eq,←Matrix.mul_assoc,
      Matrix.mul_assoc ρ.mat Aᴴ,p.collapse,wt,wt,State.mean_smul,hit p,mul_one]

lemma restricted [Nonempty μ] [Nonempty κ] (e : RealForm f)
    (ρ : State κ) (X : Op (μ × μ)) :
    amp (doubled ρ f) X ≤ ‖both f X * (purification ρ).mat‖ := by
  apply le_trans _ (on_pure (pure_purification ρ) (both f X))
  apply le_of_sq_le_sq _ (nn _ _)
  rw [amp_sq,amp_sq,←embed_star,←map_mul,wt,wt,e.both_mean]

lemma channel_zero [Nonempty μ] (D : Energy μ) (P : Op μ) (i : μ × μ) :
    channel D P i * (purification D.gibbs).mat = 0 := by
  have y := vector_doubled D.gibbs (idOp μ)
  have e := y.product (channel D P i) (channel D P i)
  rw [action,mode_vanish,mul_zero,trace_zero] at e
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [conjTranspose_mul,(purification D.gibbs).psd.isHermitian.eq,←Matrix.mul_assoc,
    Matrix.mul_assoc (purification _).mat _ _,(pure_purification D.gibbs).collapse,
    show (purification D.gibbs).mean _ = 0 from e.symm,zero_smul,trace_zero]

lemma row_zero [Nonempty μ] (D : Energy μ) (P : Op μ) (t u : ℝ) :
    Rows.vector D.freq (channel D P) t u * (purification D.gibbs).mat = 0 := by
  simp only [Rows.vector,Finset.sum_mul,Matrix.smul_mul,channel_zero,smul_zero,sum_const_zero]

end Gibbs.Changed
