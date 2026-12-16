import Gibbs.Cross.Translated

/-! # Comparison of two translated jumps, uniformly over the half interval -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Cross
open Insertion CKG CkgGap Double Rows Parent Alignment Register Purity
variable {d R n m s k : ℕ} {Λ X Y S T B : Region d} {M : Sample d}
  {a b c u v x y t r J K L δ ε : ℝ} {V : Interaction d}
  {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A P : Op μ} {H : Energy κ} {Q : Op κ} {F : Op μ →⋆ₐ[ℂ] Op κ}

lemma moved_norm (D : Energy μ) (i : ‖P‖ ≤ 1) (h : b ∈ Insertion.band) (t u : ℝ) :
    ‖run D.mat (b:ℂ) (evolved D P t u)‖ ≤ base := by
  rw [translated,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (accept_pos _).le (exp_pos _).le)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (shifted_cost h u)).trans ?_
  exact (D.rotate_norm _ _).trans ((band_norm _ _ _).trans
    (mul_le_of_le_one_right base_pos.le i))

lemma band_path (D : Energy μ) (P : Op μ) (t u : ℝ) :
    D.rotate t (Rows.band D P u) = (base:ℂ) • ∫ s, Parent.path D P t u s := by
  rw [band_formula,Energy.rotate_scalar]
  have g := (flow (ham 1 D.mat) t).integral_comp_comm (band_int D P u)
  exact congrArg (fun A => (base:ℂ) • A) g.symm

lemma moved_close (a : Parent.Orbit F D P H Q r) (p : 0 ≤ r)
    (h : b ∈ Insertion.band) (t u : ℝ) :
    ‖F (run D.mat (b:ℂ) (evolved D P t u)) - run H.mat (b:ℂ) (evolved H Q t u)‖ ≤
      Parent.multiplier * r * exp |t| := by
  rw [translated,translated,map_smul,←smul_sub,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (accept_pos _).le (exp_pos _).le)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (shifted_cost h _)).trans
  rw [band_path,band_path,map_smul,←smul_sub,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg base_pos.le]
  refine (mul_le_mul_of_nonneg_left
    (compare_integrals F (path_int D P t _) (path_int H Q t _) gauss_int
      (a.path_close p t _)) base_pos.le).trans_eq ?_
  unfold Parent.multiplier
  ring

end Gibbs.Cross
