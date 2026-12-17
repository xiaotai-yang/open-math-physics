import Magnets.Relative.Form

/-! # Controlling a similarity transformation that fixes the penalty -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets


open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {ρ σ τ ω : State μ} {D : Energy μ} {A B F G U H : Op μ} {z b a p q : ℝ}

variable {L N R T X Y : Op μ} {ε δ c u : ℝ}
open Gibbs.Detector


lemma contraction (h : H.PosSemidef) (m : X.IsHermitian) (k : Commute H X)
    (b : ‖X‖ ≤ 1) : (H-Xᴴ*H*X).PosSemidef := by
  letI : CStarAlgebra (Op μ) := {}
  have w := Purity.gram_small b
  rw [m.eq] at w
  have r : Commute H (1-X*X) := (Commute.one_right _).sub_right (k.mul_right k)
  have g := r.mul_nonneg h.nonneg w.nonneg
  rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,k.eq] at g
  rw [m.eq]
  exact nonneg_iff_posSemidef.mp g

lemma charge_bound (ρ : State μ) (h : H.PosSemidef) (m : X.IsHermitian)
    (k : Commute H X) (o : 0 < b) (r : ‖X‖ ≤ b) :
    charge ρ H X ≤ b^2*(1+avg ρ H) := by
  let c : ℂ := (↑(b⁻¹):ℂ)
  have u : ‖c • X‖ ≤ 1 := by
    rw [norm_smul,show ‖c‖ = b⁻¹ by simp [c,abs_of_pos o],←div_eq_inv_mul]
    exact (div_le_one o).mpr r
  have y : (c • X).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_smul,m.eq,Complex.star_def]
    simp [c]
  have v := avg_mono ρ (contraction (PosSemidef.one.add h) y
    (((Commute.one_left X).add_left k).smul_right c) u)
  rw [conjTranspose_smul,Complex.star_def,show conj c = c by simp [c],
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,
    show c*c = (↑((b^2)⁻¹):ℂ) by simp [c,sq],avg_scale,avg_add,avg_one,←div_eq_inv_mul,
    div_le_iff₀' (by positivity)] at v
  exact v

theorem Relative.moved (r : Relative H R ε) (o : 0 ≤ ε) (h : H.PosSemidef)
    (x : X.IsHermitian) (y : Y.IsHermitian) (s : Commute H X) (t : Commute H Y)
    (p : 0 < b) (u : ‖X‖ ≤ b) (v : ‖Y‖ ≤ b) (ρ : State μ) :
    |avg ρ (X*R*Y)| ≤ 2*ε*b^2*(1+avg ρ H) := by
  have j := r ρ X Y
  rw [x.eq] at j
  refine (Complex.abs_re_le_norm _).trans (j.trans ?_)
  exact (mul_le_mul_of_nonneg_left (add_le_add (charge_bound ρ h x s p u)
    (charge_bound ρ h y t p v)) o).trans_eq (by ring)

end Chiral
end Magnets
