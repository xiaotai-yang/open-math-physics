import ThermalSeparability.Quantum.Partial
import ThermalSeparability.Quantum.ScalarTest

/-!
# An analytic map on the two memories

Use X for the output pair, M for the memories. All calculations take
place on one copy. On the open strip the map need not be positive.
-/
noncomputable section
namespace ThermalSeparability.Transfer
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

variable {X M : Type} [Fintype X] [Fintype M] [DecidableEq X] [DecidableEq M]

def step (ξ : State (X × M)) (σ : State X) (V : ℂ → Op (X × M)) (z : ℂ) (B : Op M) :=
  cp (right ξ) (z-1) * matPtrace1 (cp ξ (1-z) * (cp σ z ⊗ₖ B) * V z)

def score (σ : State X) (U : Op (X × M)) (B : Op M) :=
  matPtrace1 (Uᴴ * (σ.mat ⊗ₖ B) * U)

def jointColumn (ξ : State (X × M)) (z : ℂ) :=
  cp ξ z * sndOp X M (cp (right ξ) (-z))

theorem joint_isometry {ξ : State (X × M)} (h : ξ.Faithful)
    {z : ℂ} (hz : z.re = 1/2) :
    matPtrace1 ((jointColumn ξ z)ᴴ * jointColumn ξ z) = 1 := by
  have he : star z + z = 1 := by apply Complex.ext <;> norm_num [hz]
  have h₁ : (cp ξ z)ᴴ * cp ξ z = ξ.mat := by rw [cp_star,cp_mul,he,cp_one]
  have h₂ : star (-z) + 1 + -z = 0 := by rw [star_neg, ← he]; ring
  rw [jointColumn,conjTranspose_mul, ← Matrix.mul_assoc,Matrix.mul_assoc _ (cp ξ z)ᴴ,
    h₁,← embed_star,cp_star,ptr_right,ptr_left,← right_mat,← cp_one (right ξ),
    cp_mul,cp_mul,h₂,cp_full _ (faithful_right h)]

variable {ξ : State (X × M)} {V : ℂ → Op (X × M)} {σ : State X} {s : ℝ}

omit [DecidableEq M] in
theorem score_mono (σ : State X) (U : Op (X × M)) :
    Monotone (score σ U) := fun _ _ h => column_mono U σ.psd h

theorem right_edge (h : ξ.Faithful) (σ : State X) (V : ℂ → Op (X × M))
    {z : ℂ} (hz : z.re = 1/2) (B : Op M) :
    (step ξ σ V z B)ᴴ * (step ξ σ V z B) ≤ score σ (V z) (Bᴴ*B) := by
  let Y := (cp σ z ⊗ₖ B) * V z
  have e : star z + z = 1 := by apply Complex.ext <;> norm_num [hz]
  have he : matPtrace1 ((jointColumn ξ z)ᴴ * Y) = step ξ σ V z B := by
    rw [jointColumn,conjTranspose_mul,←embed_star,Matrix.mul_assoc,ptr_left,cp_star,
      show star (-z) = z-1 by rw [star_neg,← e]; ring,step,cp_complement _ hz,Matrix.mul_assoc _ _ (V z)]
  have hs := column_schwarz _ Y (joint_isometry h hz)
  simp only [he] at hs
  apply hs.trans_eq
  unfold score Y
  rw [conjTranspose_mul,conjTranspose_kronecker,←Matrix.mul_assoc,
    Matrix.mul_assoc _ (_ ⊗ₖ _) (_ ⊗ₖ _),← mul_kronecker_mul,cp_star,cp_mul,e,cp_one]

theorem right_iter (h : ξ.Faithful) (σ : State X) (V : ℂ → Op (X × M))
    {z : ℂ} (hz : z.re = 1/2) (n : ℕ) :
    let A := (step ξ σ V z)^[n] 1
    Aᴴ * A ≤ (score σ (V z))^[n] 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact (right_edge h _ _ hz _).trans (score_mono _ _ ih)

theorem hs_column (J K : Op (X × M)) (h : matPtrace1 (Jᴴ*J) = 1) :
    matHsNorm (matPtrace1 (Jᴴ*K)) ≤ matHsNorm K := by
  apply le_of_sq_le_sq _ (matHsNorm_nonneg _)
  rw [matHsNorm_sq,matHsNorm_sq]
  have e := trace_mono_re (column_schwarz J K h)
  rw [trace_matPtrace1] at e
  exact e

theorem hs_right (ξ : State (X × M)) (B : Op M) :
    matHsNorm (ξ.eval sqrt * sndOp X M B) = matHsNorm ((right ξ).eval sqrt * B) := by
  apply (sq_eq_sq₀ (matHsNorm_nonneg _) (matHsNorm_nonneg _)).mp
  simp only [matHsNorm_sq,matHsNormSq,matInner,conjTranspose_mul,root_star,
    ← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (ξ.eval sqrt) (ξ.eval sqrt),root_sq,
    Matrix.mul_assoc _ ((right ξ).eval sqrt) ((right ξ).eval sqrt),
    root_sq,← trace_matPtrace1 (_ * ξ.mat * _),←embed_star,ptr_right,ptr_left,right_mat]

theorem left_edge (h : ξ.Faithful) (hs : σ.Faithful) (hv : PowerPath ξ V s)
    (t : ℝ) (B : Op M) :
    matHsNorm ((right ξ).eval sqrt * step ξ σ V (axis t) B) ≤
      matHsNorm ((right ξ).eval sqrt * B) := by
  let J := jointColumn ξ (1/2)
  let U := cp ξ (-axis t) * fstOp X M (cp σ (axis t))
  let K := ξ.eval sqrt * U * sndOp X M B * V (axis t)
  have hc : ξ.eval sqrt * cp ξ (-axis t) = cp ξ (-axis t) * ξ.eval sqrt := by
    rw [← cp_half,cp_mul,cp_mul,add_comm]
  have he : (right ξ).eval sqrt * step ξ σ V (axis t) B =
      cp (right ξ) (axis t) * matPtrace1 (Jᴴ * K) := by
    unfold J K U
    rw [jointColumn,conjTranspose_mul,←embed_star,cp_star,show star (-(1/2:ℂ)) = -(1/2) by norm_num,
      Matrix.mul_assoc,ptr_left,cp_star,show star (1/2:ℂ) = 1/2 by norm_num,
      step,← cp_half,← Matrix.mul_assoc,cp_mul,← Matrix.mul_assoc,cp_mul,
      show (1/2:ℂ) + (axis t - 1) = axis t + -(1/2) by ring]
    congr 2
    rw [← cp_half]
    simp only [←Matrix.mul_assoc]
    rw [cp_mul,show (1/2:ℂ)+1/2 = 1 by norm_num,cp_mul,← sub_eq_add_neg,
      Matrix.mul_assoc _ (fstOp _ _ _),fst_snd]
  rw [he,matHsNorm_mul_unitary_left (show cp (right ξ) (axis t) ∈ unitaryGroup _ ℂ from
    cp_unitary _ (faithful_right h) t)]
  refine (hs_column J K (joint_isometry h (by norm_num))).trans_eq ?_
  unfold K
  rw [matHsNorm_mul_unitary_right (hv.unit t), Matrix.mul_assoc _ U]
  rw [show U = _ from rfl]
  rw [Matrix.mul_assoc (cp ξ _),fst_snd]
  have e : matHsNorm (ξ.eval sqrt * (cp ξ (-axis t) * (cp σ (axis t) ⊗ₖ B))) =
      matHsNorm (ξ.eval sqrt * (cp σ (axis t) ⊗ₖ B)) := by
    rw [← Matrix.mul_assoc,hc,Matrix.mul_assoc,matHsNorm_mul_unitary_left
      (show cp ξ (-axis t) ∈ unitaryGroup _ ℂ by
        rw [←cp_axis_star]; exact unitaryGroup_conjTranspose (cp_unitary ξ h t))]
  rw [e,←snd_fst,←Matrix.mul_assoc,matHsNorm_mul_unitary_right
    (embed_unitary (fstOp X M) (show cp σ (axis t) ∈ unitaryGroup _ ℂ from cp_unitary σ hs t)),hs_right]

end ThermalSeparability.Transfer
