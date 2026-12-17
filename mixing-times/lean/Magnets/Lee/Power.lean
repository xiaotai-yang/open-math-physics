import Magnets.Lee.Generator
import Gibbs.Conditioning.Components

/-! # Exponential formula for the thermal segments -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {ι : Type} [DecidableEq ι] {Λ S T : Finset ι}
  {x y : Λ} {A B C D : Op (Bits Λ)} {s : ι → ℝ} {z w : ℂ} {u v r t : ℝ}
open Filter Topology
variable {F G : Λ → Op Bool}
variable {p q : Direction}

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] (H : Energy κ)

lemma power_exp (t : ℝ) : H.power t = NormedSpace.exp (t • H.mat) := by
  let u : (Op κ)ˣ := ⟨H.U, H.Uᴴ, H.U_mul_star, H.star_mul_U⟩
  have eq : t • H.mat = (t:ℂ) • H.mat := (Complex.coe_smul t H.mat).symm
  rw [eq,Energy.mat,← Matrix.smul_mul,← Matrix.mul_smul,← diagonal_smul]
  change H.power t = NormedSpace.exp ((↑u : Op κ) *
    diagonal ((t:ℂ) • (fun i => (H.E i:ℂ))) * ↑u⁻¹)
  rw [Matrix.exp_units_conj, Matrix.exp_diagonal,Energy.power,Energy.fromBasis]
  congr 3
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Pi.coe_exp, Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]

lemma power_neg (t : ℝ) : H.power (-t) = NormedSpace.exp (t • (-H.mat)) := by
  rw [power_exp];congr 1
  exact (neg_smul t H.mat).trans (smul_neg t H.mat).symm

lemma power_cont : Continuous H.power :=
  continuous_iff_continuousAt.mpr fun t => by
    simp_rw [show H.power = fun s => NormedSpace.exp (s • H.mat) from funext (power_exp H)]
    exact (hasDerivAt_exp_smul_const H.mat t).continuousAt
end

lemma Generator.thermal {H : Energy (Bits Λ)} (a : Generator s (-H.mat)) (h : 0 ≤ t) :
    Network s (H.power (-t)) := by rw [power_neg];exact (a.scale h).exponential

end Magnets.Lee
