import Gibbs.Interior.Theorem

/-! # Damped observations of a Hamiltonian orbit -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Averaging
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {L : Generator μ}
  {a b c x y δ ε T r : ℝ} {A B H P Q U X Y : Op μ} {ρ σ τ : State μ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma damped (F : Op μ →L[ℝ] E) (h : B - L B = A) (s : ℝ) :
    HasDerivAt (fun t => exp (-t) • F (flow L t B)) ((-exp (-s)) • F (flow L s A)) s := by
  have v := ((((hasDerivAt_id' s).neg).exp).smul (Ordered.path_deriv L F B s))
  rw [←h,map_sub,map_sub,smul_sub]
  simpa only [id_eq,mul_neg_one,neg_smul,smul_neg,sub_eq_add_neg,neg_neg,add_comm] using v

lemma decay (C a : ℝ) (s : ℝ) :
    HasDerivAt (fun t => -C * exp (-a*t)) (C*a * exp (-a*s)) s := by
  have h := exp_barrier (-C) (-a) s
  convert h using 1
  ring

end Gibbs.Averaging
