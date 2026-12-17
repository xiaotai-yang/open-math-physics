import Magnets.Branch.Direction

/-! # Projecting a real single-spin direction preserves stability -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Gibbs.Purity
open scoped MatrixOrder ComplexOrder
variable {ι : Type} [DecidableEq ι] {Λ S T U V W : Finset ι}
  {i j k x y : Λ} {A B C D P Q R G F : Op (Bits Λ)}
  {ρ σ τ ν : State (Bits Λ)} {s : ι → ℝ}
  {a b c d r t u v ε δ : ℝ} {z w : ℂ}

namespace Compass
open Filter Topology
variable (p : Compass)

def approx (t : ℝ) : Op Bool :=
  1 + (t:ℂ) • ((p.u:ℂ) • pauli 0 + (p.v:ℂ) • pauli 2)

lemma motion (t : ℝ) (w : Lee.V) :
    p.approx t *ᵥ w =
      pair (w false + (t:ℂ)*(p.u*w true + p.v*w false))
        (w true + (t:ℂ)*(p.u*w false - p.v*w true)) := by
  rw [approx,add_mulVec,one_mulVec,smul_mulVec,add_mulVec,smul_mulVec,smul_mulVec]
  funext i
  cases i <;>
    simp only [Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,mulVec,dotProduct,Fintype.sum_bool,pauli,of_apply,first,last] <;>
    norm_num [show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide]
  ring_nf
  simp

lemma area_approx (t : ℝ) (w : Lee.V) :
    area (p.approx t *ᵥ w) = (1-t^2)*area w := by
  rw [p.motion]
  calc
    _ = (1-t^2*(p.u^2+p.v^2))*area w := by
      simp [area_eq,Complex.mul_re,Complex.mul_im];ring
    _ = _ := by rw [p.unit,mul_one]

lemma limit (s : ι → ℝ) (i : Λ) : Closed s (atSite i (p.approx 1)) := by
  have h : Continuous (fun t => atSite i (p.approx t)) := by
    simp only [approx,map_add,map_one,map_smul]
    fun_prop
  have q : Tendsto (fun t => atSite i (p.approx t)) (𝓝[<] (1:ℝ))
      (𝓝 (atSite i (p.approx 1))) := h.continuousWithinAt
  apply mem_closure_of_tendsto q
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with t k
  apply Stable.site
  intro w e
  rw [pos,p.area_approx,mul_left_comm]
  exact mul_pos (by nlinarith [k.1,k.2]) e

lemma network (g : Signs s) (i : Λ) : Network s (p.test i) := by
  have a := p.limit s i
  simp only [approx,Complex.ofReal_one,one_smul,map_add,map_one,map_smul] at a
  have b : Network s (1+p.axis i) :=
    ⟨g,a,Plain.one.add (((plain_x i).scale _).add ((plain_z i).scale _))⟩
  simpa only [test,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
    b.scale (by norm_num : (1/2:ℝ) ≠ 0)

end Compass
end Magnets.Lee
