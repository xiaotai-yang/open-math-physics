import Gibbs.Envelope.Order

/-! # A weighted finite family contracts positive trace -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Envelope
open CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {X Z S T G U V A B K : Op μ} {Y : Matrix μ κ ℂ} {a b c r s t α ε : ℝ}
  {Φ : Op μ →L[ℂ] Op μ}
  [Fintype ι] {C : ι → Op μ} {D : ι → Op κ} {w : ι → ℝ} {i : ι}

def load (C : ι → Op μ) (w : ι → ℝ) := ∑ i, w i * ‖C i‖ ^ 2

def map (C : ι → Op μ) (w : ι → ℝ) : Generator μ :=
  ∑ i, (w i:ℂ) • Gibbs.sandwich (C i)ᴴ

lemma apply_map (C : ι → Op μ) (w : ι → ℝ) (X : Op μ) :
    map C w X = ∑ i, (w i:ℂ) • (C i * X * (C i)ᴴ) := by
  simp only [map,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    Gibbs.sandwich_apply,conjTranspose_conjTranspose]

omit [DecidableEq μ] in
lemma map_mass (M : ι → Op μ) (w : ι → ℝ) :
    mass (∑ i, (w i:ℂ) • M i) = ∑ i, w i * mass (M i) := by
  rw [mass,trace_sum,Complex.re_sum]
  exact sum_congr rfl (fun i _ => mass_scale (w i) (M i))

lemma half (k : ∀ i, 0 ≤ w i) (v : load C w ≤ 1/2) : Small (map C w) := by
  constructor
  · intro X p
    rw [apply_map]
    exact sum_nonneg fun i _ => scale (k i)
      ((Matrix.nonneg_iff_posSemidef.mp p).mul_mul_conjTranspose_same (C i)).nonneg
  intro X p
  rw [apply_map,map_mass (fun i => C i * X * (C i)ᴴ) w]
  calc
    _ ≤ ∑ i, w i * ‖C i‖ ^ 2 * mass X := by
      refine sum_le_sum fun i _ => ?_
      rw [mul_assoc (w i)]
      exact mul_le_mul_of_nonneg_left (kraus p (C i)) (k i)
    _ ≤ _ := by
      rw [←sum_mul]
      change load C w * mass X ≤ _
      exact (mul_le_mul_of_nonneg_right v (nonneg p)).trans_eq (by ring)

end Gibbs.Envelope
