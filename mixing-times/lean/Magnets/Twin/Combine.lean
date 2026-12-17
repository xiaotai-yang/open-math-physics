import Magnets.Twin.Root

/-! # Combining three approximations to obtain a contraction -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Twin
open Magnets.Wave Gibbs.Double
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}

variable [DecidableEq ι] {K : Energy ι} {P Q : Op ι}

def gate (F : Axis → Op μ) := (1/2:ℂ) • (1 + ∑ i, F i)

lemma gate_diff (F G : Axis → Op μ) (e : ∀ i, ‖F i - G i‖ ≤ a) :
    ‖gate F - gate G‖ ≤ 3*a/2 := by
  rw [gate,gate,←smul_sub,add_sub_add_left_eq_sub,←sum_sub_distrib,norm_smul]
  have k := (norm_sum_le univ _).trans (sum_le_sum fun i _ => e i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at k
  rw [norm_div,norm_one,Complex.norm_ofNat]
  linarith

lemma gate_defect (F : Axis → Op μ) (h : ∀ i, defect D s Y (F i) ≤ b) :
    defect D s Y (gate F) ≤ 3*b/2 := by
  have a := (size_add D s (Rows.rowMap D Y) (F 0) (F 1)).trans (add_le_add (h 0) (h 1))
  have k := (size_add D s (Rows.rowMap D Y) (F 0 + F 1) (F 2)).trans (add_le_add a (h 2))
  have u := (size_add D s (Rows.rowMap D Y) 1 _).trans (add_le_add (defect_one D s Y) k)
  rw [Wave.defect,gate,Fin.sum_univ_three,size_smul,norm_div,norm_one,Complex.norm_ofNat]
  linarith

lemma gate_letter (F G : Axis → Op μ) (g : ‖gate G‖ ≤ 1)
    (e : ∀ i, ‖F i - G i‖ ≤ a) (h : ∀ i, defect D s Y (F i) ≤ b)
    (m : 3*a ≤ x) (n : 3*b ≤ y) (p : 0 ≤ b) : Letter D s Y (gate G) x y := by
  obtain ⟨g,V,u,v,w⟩ := Letter.build g (gate_diff F G e) (gate_defect _ h)
  exact ⟨g,V,u,v.trans (by linarith),w.trans (by linarith)⟩

end Magnets.Twin
