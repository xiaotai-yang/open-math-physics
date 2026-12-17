import Magnets.Branch.One

/-! # Real projective measurements on one qubit -/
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

structure Compass where
  u : ℝ
  v : ℝ
  unit : u^2 + v^2 = 1

namespace Compass
def flip (p : Compass) : Compass := ⟨-p.u,-p.v,by simp [p.unit]⟩
def vertical : Compass := ⟨0,1,by norm_num⟩

variable (p : Compass) (i : Λ)

def axis := (p.u:ℂ) • σX i + (p.v:ℂ) • σZ i
def test := (1/2:ℂ) • (1 + p.axis i)

lemma herm : (p.axis i)ᴴ = p.axis i := by
  simp only [axis,conjTranspose_add,conjTranspose_smul,herm_x,herm_z,Complex.star_def,
    Complex.conj_ofReal]

lemma normal : (p.u:ℂ)*p.u + (p.v:ℂ)*p.v = 1 := by
  exact_mod_cast (by simpa only [sq] using p.unit : p.u*p.u+p.v*p.v=1)

lemma sq : p.axis i * p.axis i = 1 := by
  simp only [axis,Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,
    xx,zz_id,xz,zx]
  have e := congrArg (fun z : ℂ => z • (1:Op (Bits Λ))) p.normal
  simp only [one_smul,add_smul] at e
  refine Eq.trans ?_ e
  module

lemma anticommute : J i * p.axis i = -(p.axis i * J i) := by
  simp only [axis,Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,jx,jz,xj,zj]
  module

lemma proj : Projection (p.test i) := by
  refine ⟨?_,?_⟩
  · simp only [test,IsHermitian,conjTranspose_smul,conjTranspose_add,conjTranspose_one,
      herm,Complex.star_def,map_div₀,map_one,map_ofNat]
  simp only [test,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_add,Matrix.add_mul,
    one_mul,mul_one,p.sq]
  module

lemma opposite : p.flip.test i = 1 - p.test i := by
  simp only [test,axis,flip,Complex.ofReal_neg]
  module

lemma slide : p.test i * J i = J i * p.flip.test i := by
  rw [opposite,test,Matrix.smul_mul,Matrix.add_mul,one_mul,Matrix.mul_sub,mul_one,
    Matrix.mul_smul,Matrix.mul_add,mul_one,p.anticommute]
  module

lemma support (h : i.val ∈ S) : Supported S (p.test i) := by
  intro j k
  have d := (supp_x h) j k
  have e := (supp_z h) j k
  exact ⟨((Commute.one_left _).add_left
    ((d.1.smul_left _).add_left (e.1.smul_left _))).smul_left _,
    ((Commute.one_left _).add_left
    ((d.2.smul_left _).add_left (e.2.smul_left _))).smul_left _⟩

end Compass
end Magnets.Lee
