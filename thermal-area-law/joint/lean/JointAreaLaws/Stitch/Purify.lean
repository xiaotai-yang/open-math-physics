import JointAreaLaws.Device.Visible
import JointAreaLaws.Replica.Gap
import JointAreaLaws.PowerCalculus

/-! A common purification of the overlap and an explicit isometry for each of its extensions. -/
noncomputable section
namespace JointAreaLaws.Stitch
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {A T X Y Z : Type} [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

def square (ρ : State X) := ρ.eval sqrt

theorem square_h (ρ : State X) : (square ρ)ᴴ = square ρ := by
  rw [square,spectral_eval];exact (hermFn_isHermitian _ _).eq

theorem inv_square (ρ : State X) (hρ : ρ.Faithful) : square ρ * invRoot ρ = 1 := by
  have he : square ρ = cp ρ (1/2) := by
    simpa [square,show Real.sqrt = (fun p : ℝ => p ^ (1/2:ℝ)) from funext Real.sqrt_eq_rpow] using (cp_real ρ (1/2) (by norm_num)).symm
  rw [he,invRoot,cp_mul,add_neg_cancel,cp_full _ hρ]

def vector (ρ : State X) (p : X × X) := square ρ p.2 p.1

theorem full_mass (ρ : State X) : mass (vector ρ) = 1 := by
  have he := root_hs ρ
  have hh := matHsNorm_sq (square ρ)
  rw [matHsNormSq_eq_sum] at hh
  rw [mass,Fintype.sum_prod_type,sum_comm]
  change (∑ x,∑ y,‖square ρ x y‖^2) = _
  rw [← hh,square,he,one_pow]

theorem root_mean (ρ : State X) (M : Op X) :
    ∑ i,form M (fun x => square ρ x i) = (ρ.mean M).re := by
  have he : ρ.mat = square ρ * (square ρ)ᴴ := by rw [square_h];exact (root_sq ρ).symm
  rw [State.mean,he,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]
  simp only [trace,Matrix.diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.re_sum,form,
    dotProduct,Pi.star_apply,mulVec]

def columns (ρ : State (A × T)) : Matrix (A × (A × T)) T ℂ :=
  Matrix.of fun x t => square ρ (x.1,t) x.2

theorem columns_gram (ρ : State (A × T)) :
    (columns ρ)ᴴ * columns ρ = (right ρ).matᵀ := by
  have he : ρ.mat = square ρ * (square ρ)ᴴ := by rw [square_h];exact (root_sq _).symm
  rw [right_mat,he]
  ext x y
  simp only [transpose_apply,matPtrace1,Matrix.mul_apply,conjTranspose_apply,
    Fintype.sum_prod_type,columns,of_apply,mul_comm]

structure Lift (V A X : Type) [Fintype V] [DecidableEq V] [Fintype A] [Fintype X] where
  J : Matrix (A × X) V ℂ
  iso : Jᴴ*J = 1

def recover (ρ : State (A × T)) (τ : State T) (ht : τ.Faithful)
    (he : (right ρ).mat = τ.mat) : Lift T A (A × T) where
  J := columns ρ * (invRoot τ)ᵀ
  iso := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (columns ρ)ᴴ,
      columns_gram,he,show ((invRoot τ)ᵀ)ᴴ = ((invRoot τ)ᴴ)ᵀ from rfl,invRoot_star,← transpose_mul,← transpose_mul,
      ← Matrix.mul_assoc,invRoot_cancel ht,transpose_one]

theorem recover_square (ρ : State (A × T)) (τ : State T) (ht : τ.Faithful)
    (he : (right ρ).mat = τ.mat) :
    (recover ρ τ ht he).J * (square τ)ᵀ = columns ρ := by
  rw [recover,Matrix.mul_assoc,← transpose_mul,inv_square _ ht,transpose_one,Matrix.mul_one]

omit [Fintype Y] [DecidableEq Y] in
theorem spread (J : Matrix Y T ℂ) (τ : State T) (p : Y × T) :
    ((J ⊗ₖ (1 : Op T)) *ᵥ vector τ) p = (J * (square τ)ᵀ) p.1 p.2 := by
  simp [mulVec,dotProduct,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,one_apply,
    vector,ite_mul,mul_ite]

namespace Lift
variable (U : Lift T A X)

def pull (P : Op A) := U.Jᴴ*(P ⊗ₖ (1:Op X))*U.J

theorem pull_one : U.pull 1 = 1 := by rw [pull,one_kronecker_one,Matrix.mul_one,U.iso]
omit [DecidableEq A] in
theorem adj {P : Op A} (h : P.IsHermitian) : (U.pull P).IsHermitian := by
  rw [IsHermitian,pull,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    conjTranspose_kronecker,h.eq,conjTranspose_one,Matrix.mul_assoc]
end Lift

def Recovered (ρ : State (A × T)) (τ : State T) (U : Lift T A X) :=
  ∀ (P : Op A) (Q : Op T),form (U.pull P ⊗ₖ Q) (vector τ) = (ρ.mean (P ⊗ₖ Q)).re

theorem recovered (ρ : State (A × T)) (τ : State T) (ht : τ.Faithful)
    (he : (right ρ).mat = τ.mat) : Recovered ρ τ (recover ρ τ ht he) := by
  intro P Q
  let U := recover ρ τ ht he
  let J := U.J ⊗ₖ (1:Op T)
  let S := P ⊗ₖ (1:Op (A × T))
  let e : ((A × (A × T)) × T) ≃ ((A × T) × (A × T)) :=
    (prodAssoc _ _ _).trans ((prodCongr (Equiv.refl _) (prodComm _ _)).trans (prodAssoc _ _ _).symm)
  have hi : Jᴴ*(S ⊗ₖ Q)*J = U.pull P ⊗ₖ Q := by
    unfold J S;rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      ← mul_kronecker_mul,one_mul,mul_one];rfl
  have hJ : J *ᵥ vector τ = fun p => columns ρ p.1 p.2 := by
    funext p;rw [show J = _ from rfl,spread,recover_square]
  have hh : S ⊗ₖ Q = onFactor e (P ⊗ₖ Q) := by
    ext ⟨⟨a,b⟩,c⟩ ⟨⟨d,f⟩,g⟩
    exact mul_right_comm (P a d) ((1:Op (A × T)) b f) (Q c g)
  change form (U.pull P ⊗ₖ Q) (vector τ) = _
  rw [← hi,Core.form_pull,hJ,hh,Decode.factor_form,← root_mean]
  rfl


end JointAreaLaws.Stitch
