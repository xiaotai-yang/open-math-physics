import ThermalSeparability.Typical.Domination
import ThermalSeparability.Recovery.Isometry
import ThermalSeparability.Powers.Conditional

/-! Move the column A-index to a spectator row. Physical left and
complementary right multiplication pass through this rearrangement. -/
noncomputable section
namespace ThermalSeparability.Typical
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter Powers
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

def fold (X : Op (A × B)) : Matrix (A × (A × B)) B ℂ :=
  Matrix.of fun i j => X i.2 (i.1,j)

variable (X Y : Op (A × B))

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem fold_sub : fold (X-Y) = fold X - fold Y := rfl

omit [DecidableEq A] [DecidableEq B] in
theorem fold_col : (fold X)ᴴ * fold X = matPtrace1 (Xᴴ*X) := by
  ext i j : 1
  simp only [Matrix.mul_apply,conjTranspose_apply,fold,of_apply,matPtrace1,Fintype.sum_prod_type]

omit [DecidableEq A] [DecidableEq B] in
theorem fold_row : matPtrace1 (gram (fold X)) = X*Xᴴ := by
  ext i j : 1
  simp only [gram,Matrix.mul_apply,conjTranspose_apply,fold,of_apply,matPtrace1,Fintype.sum_prod_type]

omit [DecidableEq A] [DecidableEq B] in
theorem fold_norm : matHsNorm (fold X) = matHsNorm X := by
  have e := congrArg trace (fold_col X)
  rw [trace_matPtrace1] at e
  unfold matHsNorm matHsNormSq matInner
  rw [e]

theorem fold_left : fold (X*Y) = sndOp A (A × B) X * fold Y := by
  ext ⟨a,i⟩ j : 1
  simp [fold,snd_eq,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,one_apply,ite_mul]

theorem fold_right (T : Op B) : fold (X*sndOp A B T) = fold X * T := by
  ext ⟨a,i⟩ j : 1
  simp [fold,snd_eq,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,one_apply,ite_mul,mul_ite]

variable (ρ : State (A × B))

def output : State (A × (A × B)) :=
  State.ofMatrix (gram (fold (ρ.eval sqrt))) (posSemidef_mul_conjTranspose_self _)
    (gram_trace_one (by rw [fold_norm,root_hs]))

theorem output_mat : (output ρ).mat = gram (fold (ρ.eval sqrt)) := State.ofMatrix_mat _ _ _

theorem output_right : (right (output ρ)).mat = ρ.mat := by
  rw [right_mat,output_mat,fold_row,root_star,root_sq]

theorem output_entropy : S (output ρ) = S (right ρ) := by
  let V := fold (ρ.eval sqrt)
  have h : (right ρ).mat = Vᴴ*V := by
    unfold V
    rw [fold_col,root_star,root_sq,right_mat]
  rw [S_vn_of_mat _ (posSemidef_mul_conjTranspose_self V) (output_mat ρ),
    vnEntropy_mul_conjTranspose_eq_conjTranspose_mul,
    S_vn_of_mat _ (posSemidef_conjTranspose_mul_self V) h]

variable [Nonempty A] (P : Powers.Site (A × B))

theorem output_small : ((P.skip A).red (output ρ)).mat = (P.red ρ).mat := by
  rw [P.skip_red,P.red_mat,output_right,P.red_mat]

theorem output_big :
    S (right ρ) + S (P.red ρ) - S ρ ≤ S ((P.add A).red (output ρ)) := by
  have h := P.expand_ssa (output ρ)
  have e := S_congr (output_right ρ)
  have e' : (P.red (right (output ρ))).mat = (P.red ρ).mat := by
    rw [P.red_mat,output_right,P.red_mat]
  rw [e,S_congr e',output_entropy] at h
  linarith

end ThermalSeparability.Typical
