import Gibbs.LevelExclusion.Affinity

/-! # Separation holds with trace distance only on the support -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LevelExclusion
open CkgGap Double Rotation Detector Threshold Response Separation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B Y Z P : Op μ} {ρ σ τ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u a M L η : ℝ} {x y z : Site d} {U V : Op H.Space}

lemma amp_pos_sq (b : A.PosSemidef) (e : ‖A‖ ≤ 1) (ρ : State μ) : amp ρ A ^2 ≤ wt ρ A := by
  let D := Energy.ofHermitian A b.isHermitian
  have t : D.mat = A := Energy.ofHermitian_mat _ _
  rw [←t] at b e ⊢
  rw [squared ρ D.toBasis_mat,expect ρ D.toBasis_mat]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (prob_nonneg _ _ _)
  obtain ⟨m,n⟩ := spectrum b e i
  rw [sq]
  exact mul_le_of_le_one_right m n

lemma low (b : A.PosSemidef) (e : ‖A‖ ≤ 1) (u : 0 < a)
    (v : wt ρ A ≤ (a/8)^2) : amp ρ A ≤ a/8 :=
  le_of_sq_le_sq ((amp_pos_sq b e ρ).trans v) (by positivity)

lemma amp_local (i : I ⊆ Λ) (ρ : State (Bits Λ)) (A : Op (Bits I)) :
    amp (reduce i ρ) A = amp ρ (localOp i A) := by
  apply (sq_eq_sq₀ (nn _ _) (nn _ _)).mp
  rw [amp_sq,amp_sq,wt,wt,reduce_mean,map_mul,embed_star]

lemma separate {ρ σ : State (Bits Λ)} {A : Op (Bits Λ)}
    (i : I ⊆ Λ) (h : Within (reduce i ρ) (reduce i σ) (1/4))
    (s : Supported I A) (j : A.PosSemidef) (e : ‖A‖ ≤ 1)
    (u : 0 < a) (v : wt ρ A ≤ (a/8)^2) : a/4 ≤ amp σ (center a A) := by
  obtain ⟨B,rfl⟩ := Central.support s i
  have l := level h (Remote.hermitian_of _ j.isHermitian) u
  rw [amp_local,amp_local,center,map_sub,map_smul,map_one] at l
  unfold center
  linarith [low j e u v]

def physical (Z : Op μ) (h : trace (Zᴴ*Z) = 1) : State μ :=
  State.ofMatrix (Z*Zᴴ) (posSemidef_self_mul_conjTranspose _) (by rwa [trace_mul_comm])

lemma read (h : trace (Zᴴ*Z) = 1) (A : Op μ) :
    (physical Z h).mean A = trace (Zᴴ*(A*Z)) := by
  rw [physical,State.mean,State.ofMatrix_mat,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]

lemma norm (h : trace (Zᴴ*Z) = 1) (A : Op μ) :
    amp (physical Z h) A = matHsNorm (A*Z) := by
  apply (sq_eq_sq₀ (nn _ _) (matHsNorm_nonneg _)).mp
  rw [amp_sq,wt,read,matHsNorm_sq,matHsNormSq,matInner,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Gibbs.LevelExclusion
