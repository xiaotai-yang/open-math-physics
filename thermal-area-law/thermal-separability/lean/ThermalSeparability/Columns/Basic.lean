import ThermalSeparability.Locality.Columns
import ThermalSeparability.Rotation.Error

/-! Finite families of operators as rectangular amplitudes. -/
noncomputable section
namespace ThermalSeparability.Columns
open Matrix hiding col
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]
  {ρ : State X} {F G : I → Op X} {U : Op X}

abbrev Iso (F : I → Op X) := (col F)ᴴ * col F = 1
def reverse (F : I → Op X) := fun i => (F i)ᴴ
def Stationary (ρ : State X) (F : I → Op X) :=
  ∑ i, F i * ρ.mat * (F i)ᴴ = ρ.mat
def amp (ρ : State X) (F : I → Op X) := col F * ρ.eval sqrt
def size (ρ : State X) (F : I → Op X) := matHsNorm (amp ρ F)
def weigh (ρ : State X) (F : I → Op X) (z : ℂ) :=
  col (fun i => cp ρ z * F i * cp ρ (1/2-z))
def scalar (ρ : State X) (F G : I → Op X) := matInner (amp ρ F) (amp ρ G)

omit [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X] in
theorem col_sub (F G : I → Op X) : col (F-G) = col F - col G := rfl

omit [Fintype I] [DecidableEq I] [DecidableEq X] in
theorem col_mul (F : I → Op X) (M : Op X) :
    col (fun i => F i * M) = col F * M := rfl

theorem col_left (F : I → Op X) (M : Op X) :
    col (fun i => M * F i) = sndOp I X M * col F := by
  rw [snd_eq]
  ext ⟨i,a⟩ b : 1
  simp [col,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,one_apply,ite_mul]

omit [DecidableEq I] [DecidableEq X] in
theorem col_cross (F G : I → Op X) :
    (col F)ᴴ * col G = ∑ i, (F i)ᴴ * G i := by
  ext a b : 1
  simp only [col,Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,of_apply,Matrix.sum_apply]

omit [DecidableEq I] [DecidableEq X] in
theorem norm_sq (F : I → Op X) :
    matHsNorm (col F)^2 = ∑ i, matHsNorm (F i)^2 := by
  simp only [matHsNorm_sq,matHsNormSq,matInner,col_cross,trace_sum,Complex.re_sum]

omit [Fintype I] [DecidableEq I] in
theorem amp_sub (ρ : State X) (F G : I → Op X) : amp ρ (F-G) = amp ρ F - amp ρ G :=
  Matrix.sub_mul _ _ _

omit [DecidableEq I] in
theorem scalar_eq (ρ : State X) (F G : I → Op X) :
    scalar ρ F G = ρ.mean ((col F)ᴴ * col G) := by
  rw [scalar,amp,amp,matInner,conjTranspose_mul,root_star,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (col F)ᴴ,trace_mul_cycle,root_sq]
  rfl

omit [DecidableEq I] in
theorem size_sq (ρ : State X) (F : I → Op X) :
    size ρ F ^ 2 = (ρ.mean ((col F)ᴴ * col F)).re := by
  rw [size,matHsNorm_sq,←scalar_eq];rfl

omit [DecidableEq I] in
theorem size_sum (ρ : State X) (F : I → Op X) :
    size ρ F ^ 2 = ∑ i, matHsNorm (F i * ρ.eval sqrt)^2 :=
  norm_sq (fun i => F i * ρ.eval sqrt)

omit [DecidableEq I] in
theorem Iso.size_eq (h : Iso F) (ρ : State X) : size ρ F = 1 := by
  have he := size_sq ρ F
  unfold Iso at h
  rw [h,State.mean_one,Complex.one_re] at he
  unfold size at *
  nlinarith [matHsNorm_nonneg (amp ρ F)]

omit [DecidableEq I] in
theorem Iso.contract (h : Iso F) : ‖col F‖ ≤ 1 := by
  have e := Matrix.l2_opNorm_conjTranspose_mul_self (col F)
  unfold Iso at h
  rw [h] at e
  have b : ‖(1:Op X)‖ ≤ 1 := by
    cases isEmpty_or_nonempty X
    · rw [Subsingleton.elim (1:Op X) 0,norm_zero];norm_num
    · rw [norm_one]
  nlinarith

theorem size_op (ρ : State X) (F : I → Op X) : size ρ F ≤ ‖col F‖ :=
  (matHsNorm_mul_le_opNorm_mul_hsNorm (col F) _).trans_eq (by rw [root_hs,mul_one];rfl)

omit [DecidableEq I] in
theorem Iso.deficit (h : Iso F) (k : Iso G) (ρ : State X) :
    size ρ (F-G)^2 = 2*(1-(scalar ρ F G).re) := by
  rw [size,amp_sub]
  exact hs_diff_unit _ _ (h.size_eq _) (k.size_eq _)

omit [DecidableEq I] in
theorem Iso.apply (h : Iso F) (M : Op X) : matHsNorm (col F * M) = matHsNorm M := by
  unfold Iso at h
  apply (sq_eq_sq₀ (matHsNorm_nonneg _) (matHsNorm_nonneg _)).mp
  rw [matHsNorm_sq,matHsNorm_sq,matHsNormSq,matInner,conjTranspose_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (col F)ᴴ,h,Matrix.mul_one]
  rfl

omit [DecidableEq I] in
theorem Iso.sum (h : Iso F) : ∑ i, (F i)ᴴ*F i = 1 := by rw [←col_cross];exact h

omit [DecidableEq I] in
theorem Iso.of_sum (h : ∑ i, (F i)ᴴ*F i = 1) : Iso F := by rwa [Iso,col_cross]

theorem Iso.rotate (h : Iso F) (hu : U ∈ unitaryGroup X ℂ) : Iso (Locality.rotate U F) := by
  unfold Iso at h ⊢
  have hv := embed_unitary (sndOp I X) hu
  rw [col_rotate,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (sndOp I X U)ᴴ,unitaryGroup_conjTranspose_mul hv,Matrix.one_mul,
    ←Matrix.mul_assoc (col F)ᴴ,h,one_mul,unitaryGroup_mul_conjTranspose hu]

end ThermalSeparability.Columns
