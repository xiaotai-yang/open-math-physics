import ThermalSeparability.Locality.LightCone
import ThermalSeparability.Quantum.Legs

/-!
# Real-time locality with labels

A Kraus column is a single rectangular operator. No factor involving
the number of labels appears in its locality estimate.
-/
noncomputable section
namespace ThermalSeparability.Locality
open Matrix Gibbs JointAreaLaws CkgGap Finset Real
open JointAreaLaws.Box JointAreaLaws.Box.Window
open scoped Matrix.Norms.L2Operator Kronecker

variable {I X : Type}

def col (F : I → Op X) : Matrix (I × X) X ℂ :=
  Matrix.of fun i j => F i.1 i.2 j

def rotate [Fintype X] (U : Op X) (F : I → Op X) (i : I) := U * F i * Uᴴ

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

theorem col_rotate (U : Op X) (F : I → Op X) :
    col (rotate U F) = sndOp I X U * col F * Uᴴ := by
  rw [snd_eq]
  ext ⟨i,a⟩ b : 1
  simp [col,rotate,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,
    Matrix.one_apply,ite_mul]

theorem col_error [Nonempty X] {U V : Op X} (hu : U ∈ unitaryGroup _ ℂ)
    (hv : V ∈ unitaryGroup _ ℂ) (F : I → Op X) :
    ‖col (rotate U F) - col (rotate V F)‖ ≤ 2*‖U-V‖*‖col F‖ := by
  have e : col (rotate U F) - col (rotate V F) =
      sndOp I X (U-V) * col F * Uᴴ + sndOp I X V * col F * (U-V)ᴴ := by
    rw [col_rotate,col_rotate, map_sub,conjTranspose_sub, Matrix.sub_mul,Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [e]
  apply (norm_add_le _ _).trans
  have h₁ := (Matrix.l2_opNorm_mul (sndOp I X (U-V)*col F) Uᴴ).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
  have h₂ := (Matrix.l2_opNorm_mul (sndOp I X V*col F) (U-V)ᴴ).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
  apply (add_le_add h₁ h₂).trans
  have h₃ : ‖U‖ = 1 := opNorm_unitary hu
  have h₄ : ‖sndOp I X V‖ ≤ 1 := (embed_norm _ _).trans_eq (opNorm_unitary hv)
  rw [Matrix.l2_opNorm_conjTranspose,Matrix.l2_opNorm_conjTranspose,h₃,mul_one]
  have h₅ := mul_le_mul_of_nonneg_right (embed_norm (sndOp I X) (U-V)) (norm_nonneg (col F))
  have h₆ := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg (col F)) h₄) (norm_nonneg (U-V))
  linarith only [h₅,h₆]

variable {D d R r : ℕ} {Λ : Box D d} {b t : ℝ} {A C : Λ.Region}

omit [Fintype I] [DecidableEq I] in
theorem phase_heat (H : Λ.Local R b) (t : ℝ) (F : I → Op Λ.Config) :
    rotate (cp H.σ (t*Complex.I)) F = rotate (heat H.E (t*Complex.I)) F := by
  funext i
  let u := Complex.exp (-((log H.E.Z:ℂ) * (t*Complex.I)))
  have hn : ‖u‖ = 1 := by simp [u,Complex.norm_exp,Complex.mul_re]
  have hu : u * star u = 1 := by
    rw [Complex.star_def,Complex.mul_conj,← Complex.sq_norm,hn]
    simp
  rw [rotate,rotate,Local.σ,cp_from_heat,conjTranspose_smul, Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,hu,one_smul]

theorem columns (H : Λ.Local R b) (hr : 0 < R) (hb : 0 < b)
    (gap : Λ.Gap A C r) (hd : R < r)
    (hc : speed D d R * b * |t| ≤ (r:ℝ)/R)
    (F : I → Op Λ.Config) (hf : ∀ i, Λ.Supported A (F i)) :
    ‖col (rotate (cp H.σ (t*Complex.I)) F) - col (rotate (inside H Cᶜ t) F)‖ ≤
      2 * (volumeCost D R * Λ.boundary A * (speed D d R*b*|t| * exp (-(r:ℝ)/R))) * ‖col F‖ := by
  obtain ⟨U,hs,hu,he⟩ := physical_product H hr hb gap hd hc
  have h0 : heat H.E (t*Complex.I) ∈ unitaryGroup _ ℂ := by
    let W := window H A C gap hd t
    have hl : JointAreaLaws.flow W.K |t| = heat H.E (t*Complex.I) := by
      change NormedSpace.exp ((↑|t|:ℂ) • signedPhase t • H.E.mat) = _
      rw [smul_smul,phase_time,heat]
    rw [← hl]; exact flow_unit W.K_star _
  have h1 : rotate (inside H Cᶜ t * U) F = rotate (inside H Cᶜ t) F := by
    funext i
    rw [rotate,rotate,conjTranspose_mul,Matrix.mul_assoc _ U,← (hf i).comm hs disjoint_compl_right]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ,unitaryGroup_mul_conjTranspose hu,one_mul]
  rw [phase_heat,←h1]
  apply (col_error h0 ((unitaryGroup _ ℂ).mul_mem (inside_unit H _ _) hu) F).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (norm_nonneg _)

end ThermalSeparability.Locality
