import JointAreaLaws.Decode.Robust
import JointAreaLaws.Reflected

/-! Embedding and discarding factors, without a full-rank hypothesis. -/
noncomputable section
namespace JointAreaLaws.Decode
open Matrix Gibbs CkgGap Real Finset Equiv Plane
open scoped ComplexOrder MatrixOrder Kronecker
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

def push (J : Matrix Y X ℂ) (h : Jᴴ*J = 1) (ρ : State X) : State Y :=
  State.ofMatrix _ (ρ.psd.mul_mul_conjTranspose_same J)
    (by rw [trace_mul_cycle,h,one_mul,ρ.trace_mat])

theorem push_mat (J : Matrix Y X ℂ) (h : Jᴴ*J = 1) (ρ : State X) :
    (push J h ρ).mat = J*ρ.mat*Jᴴ := State.ofMatrix_mat _ _ _

theorem push_mean (J : Matrix Y X ℂ) (h : Jᴴ*J = 1) (ρ : State X) (M : Op Y) :
    (push J h ρ).mean M = ρ.mean (Jᴴ*M*J) := by
  rw [State.mean,State.mean,push_mat,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm J]
  simp only [Matrix.mul_assoc]

theorem push_entropy (J : Matrix Y X ℂ) (h : Jᴴ*J = 1) (ρ : State X) :
    S (push J h ρ) = S ρ := by
  let A := J*ρ.eval sqrt
  have hs : (ρ.eval sqrt)ᴴ = ρ.eval sqrt := by rw [spectral_eval];exact (hermFn_isHermitian _ _).eq
  have hf : (push J h ρ).mat = A * Aᴴ := by
    unfold A
    rw [push_mat,conjTranspose_mul,hs,← Matrix.mul_assoc,Matrix.mul_assoc J (ρ.eval sqrt),root_sq]
  have hg : ρ.mat = Aᴴ * A := by
    unfold A
    rw [conjTranspose_mul,hs,← Matrix.mul_assoc,Matrix.mul_assoc _ Jᴴ J,h,mul_one,root_sq]
  rw [S_vn_of_mat _ (posSemidef_mul_conjTranspose_self A) hf,
    S_vn_of_mat ρ (posSemidef_conjTranspose_mul_self A) hg]
  exact vnEntropy_mul_conjTranspose_eq_conjTranspose_mul _

theorem ssa [Nonempty X] [Nonempty Y] [Nonempty Z] (ρ : State ((X × Y) × Z)) :
    S ρ + S (right (left ρ)) ≤ S (left ρ) + S (right (orient ρ)) := by
  have h₁ := posSemidef_matPtrace2 ρ.psd
  have h₂ := posSemidef_matPtrace1 (matReindex_posSemidef (Equiv.prodAssoc X Y Z).symm ρ.psd)
  rw [S_eq_vn ρ,S_vn_of_mat _ (posSemidef_matPtrace1 h₁) (by rw [right_mat,left_mat]),
    S_vn_of_mat _ h₁ (left_mat _),
    S_vn_of_mat (right (orient ρ)) h₂ (by rw [right_mat,orient,State.relabel_mat];rfl)]
  exact strong_subadditivity ρ.psd

theorem entropy_loss [Nonempty X] [Nonempty Y] (ρ : State (X × Y)) : S (left ρ) ≤ S ρ + S (right ρ) := by
  let e := Equiv.prodUnique (X × Y) Unit
  let τ := ρ.relabel e
  have h₁ := posSemidef_matPtrace2 τ.psd
  have h₂ := posSemidef_matPtrace1 (matReindex_posSemidef (Equiv.prodAssoc X Y Unit).symm τ.psd)
  have et : matPtrace2 τ.mat = ρ.mat := by
    ext i j
    simp [τ,e,State.relabel_mat,matPtrace2]
  have eq := weak_monotonicity τ.psd
  let υ := (right ρ).relabel (Equiv.prodUnique Y Unit)
  have hu : υ.mat = _ := show υ.mat =
      matPtrace1 (matReindex (Equiv.prodAssoc X Y Unit).symm τ.mat) by
    simp only [υ,τ,e,State.relabel_mat,right_mat];rfl
  have h : S (left ρ) + S (right υ) ≤ S ρ + S υ := by
    rw [S_vn_of_mat _ (posSemidef_matPtrace2 h₁) ((left_mat ρ).trans (congrArg matPtrace2 et.symm)),
      S_vn_of_mat _ (posSemidef_matPtrace1 h₂) ((right_mat υ).trans (congrArg matPtrace1 hu)),
      S_vn_of_mat ρ h₁ et.symm,S_vn_of_mat υ h₂ hu]
    exact eq
  simpa only [S_unit,add_zero,υ,S_relabel] using h

end JointAreaLaws.Decode
