import Gibbs.Rows.Harnack

/-! # A row of the exact Gaussian-filtered seed -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}

def band (D : Energy μ) (P : Op μ) (u : ℝ) :=
  ∑ i, (bare u (D.freq i):ℂ) • D.piece i P

def jump (D : Energy μ) (P : Op μ) (u : ℝ) := (accept u:ℂ) • band D P u

def rowMap (D : Energy μ) (Y : Op μ) : Op μ →ₗ[ℂ] Op μ :=
  LinearMap.mulRight ℂ Y - (LinearMap.mulLeft ℂ Y).comp (Ordered.shift D)

lemma row_apply (D : Energy μ) (A Y : Op μ) : rowMap D Y A = row D A Y := rfl

lemma single_mode (D : Energy μ) (P Y : Op μ) (i : μ × μ) :
    rowMap D Y (D.piece i P) = modes D P Y i := by
  rw [row_apply,Regularization.row,Energy.slide,Energy.power_piece,Matrix.mul_smul,
    show 1/2*D.freq i = D.freq i/2 by ring]
  rfl

lemma resolve (D : Energy μ) (P Y : Op μ) (t u : ℝ) :
    row D (D.rotate t (band D P u)) Y = packet D.freq (modes D P Y) t u := by
  rw [←row_apply,band,Energy.rotate_sum,map_sum,packet]
  exact sum_congr rfl fun i _ => by
    rw [Energy.rotate_scalar,Energy.rotate_piece,map_smul,map_smul,single_mode,smul_smul]

lemma jump_cost (D : Energy μ) (P Y : Op μ) (u : ℝ) :
    matHsNorm (row D (jump D P u) Y)^2 = sqCost D.freq (modes D P Y) 0 u := by
  rw [sqCost,vector_eq,←resolve,Energy.rotate,flow_zero,ContinuousLinearMap.one_apply,
    ←row_apply,←row_apply,jump,map_smul]

theorem integrated (D : Energy μ) (P Y : Op μ) :
    (∫ u, matHsNorm (row D (jump D P u) Y)^2) ≤ (loss*mass)*energy D P Y := by
  simp_rw [jump_cost]
  exact harnack _ _

end Rows
end Gibbs
