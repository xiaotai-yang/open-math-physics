import ThermalSeparability.Information.Local
import ThermalSeparability.Quantum.ScalarTest

/-!
# The crossed test

For an observable on R,Y the associated linear map on matrices acts
on the row R and the column Y, so its Hilbert-Schmidt norm bound uses
the partial transpose. This is where both test norms enter.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

def outerEquiv (R B Y : Type) : (R × B) × Y ≃ (R × Y) × B where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def crossEquiv (R B Y : Type) : (R × Y) × ((B × Y) × (R × B)) ≃
    ((R × B) × Y) × ((R × B) × Y) where
  toFun p := (((p.1.1,p.2.1.1),p.2.1.2),(p.2.2,p.1.2))
  invFun p := ((p.1.1.1,p.2.2),((p.1.1.2,p.1.2),p.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

variable {R B Y : Type}

def ptRight (M : Op (R × Y)) : Op (R × Y) :=
  Matrix.of fun i j => M (i.1,j.2) (j.1,i.2)

def cross (X : Op ((R × B) × Y)) : Matrix (R × Y) ((B × Y) × R × B) ℂ :=
  Matrix.of fun i j => X ((i.1,j.1.1),j.1.2) (j.2,i.2)

variable [Fintype R] [Fintype B] [Fintype Y]

theorem cross_hs (X : Op ((R × B) × Y)) : matHsNorm (cross X) = matHsNorm X := by
  unfold matHsNorm
  rw [matHsNormSq_eq_sum,matHsNormSq_eq_sum]
  exact congrArg Real.sqrt (by
    simpa only [Fintype.sum_prod_type] using
      (crossEquiv R B Y).sum_comp (fun ij => ‖X ij.1 ij.2‖ ^ 2))

variable [DecidableEq R] [DecidableEq B] [DecidableEq Y]

abbrev rims (R B Y : Type) [Fintype R] [Fintype B] [Fintype Y]
    [DecidableEq R] [DecidableEq B] [DecidableEq Y] :=
  onFactor (outerEquiv R B Y)

def rimState (ρ : State ((R × B) × Y)) :=
  left (ρ.relabel (outerEquiv R B Y).symm)

theorem rim_mean (ρ : State ((R × B) × Y)) (M : Op (R × Y)) :
    ρ.mean (rims R B Y M) = (rimState ρ).mean M := by
  rw [rimState,left_mean,← ρ.relabel_mean (outerEquiv R B Y).symm (rims R B Y M)]
  simp [rims,onFactor_apply,submatrix_submatrix]

omit [Fintype R] [Fintype Y] [DecidableEq R] [DecidableEq Y] in
theorem pt_eq (M : Op (R × Y)) : ptRight M = (pt M)ᵀ := rfl

omit [Fintype R] [Fintype Y] [DecidableEq R] [DecidableEq Y] in
theorem ptRight_twice (M : Op (R × Y)) : ptRight (ptRight M) = M := rfl

theorem pt_preserves {M : Op (R × Y)} (hm : Admissible M) : Admissible (ptRight M) := by
  refine ⟨?_,?_,?_⟩
  · ext ⟨i,j⟩ ⟨k,l⟩ : 1
    exact congrArg (fun A => A (i,l) (k,j)) hm.1.eq
  · rw [pt_eq,op_transpose]
    exact hm.2.2
  · change ‖Mᵀ‖ ≤ 1
    rw [op_transpose]
    exact hm.2.1

theorem rim_middle (M : Op (R × Y)) (A : Op B) :
    rims R B Y M * fstOp (R × B) Y (sndOp R B A) =
      fstOp (R × B) Y (sndOp R B A) * rims R B Y M := by
  have he : fstOp (R × B) Y (sndOp R B A) =
      renameOp (outerEquiv R B Y) (sndOp (R × Y) B A) := by
    ext ⟨⟨i,b⟩,j⟩ ⟨⟨k,c⟩,l⟩ : 1
    change (fstOp (R × B) Y (sndOp R B A)) _ _ =
      sndOp (R × Y) B A ((i,j),b) ((k,l),c)
    simp [fst_eq,snd_eq,one_apply,kroneckerMap_apply,mul_ite,ite_mul]
    split_ifs <;> simp_all
  rw [he]
  change renameOp (outerEquiv R B Y) (fstOp (R × Y) B M) * _ =
    _ * renameOp (outerEquiv R B Y) (fstOp (R × Y) B M)
  rw [← map_mul,← map_mul,fst_snd,snd_fst]

theorem cross_base (K : Op (B × Y)) (A : Op (R × B))
    (i : R) (b : B) (y : Y) (j : R) (c : B) (v : Y) :
    (tailOp R B Y K * fstOp (R × B) Y A) ((i,b),y) ((j,c),v) =
      ∑ u, K (b,y) (u,v) * A (i,u) (j,c) := by
  rw [tail_eq,fst_eq]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,Matrix.one_apply,ite_mul,mul_ite]

theorem cross_action (K : Op (B × Y)) (A : Op (R × B)) (M : Op (R × Y)) :
    cross (tailOp R B Y K * rims R B Y M * fstOp (R × B) Y A) =
      ptRight M * cross (tailOp R B Y K * fstOp (R × B) Y A) := by
  ext ⟨i,j⟩ ⟨⟨b,y⟩,⟨r,c⟩⟩ : 1
  rw [Matrix.mul_apply]
  simp only [cross,of_apply,Fintype.sum_prod_type,cross_base,ptRight,Finset.mul_sum]
  rw [tail_eq,rims,onFactor_apply,fst_eq]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,Matrix.one_apply,
    outerEquiv,ite_mul,mul_ite, Finset.sum_mul]
  simp_rw [sum_comm (s := (univ : Finset B)) (t := (univ : Finset Y))]
  simp [mul_left_comm,mul_comm]

theorem crossed_bound (K : Op (B × Y)) (A : Op (R × B)) {M : Op (R × Y)}
    (hm : Admissible M) :
    matHsNorm (tailOp R B Y K * rims R B Y M * fstOp (R × B) Y A) ≤
      matHsNorm (tailOp R B Y K * fstOp (R × B) Y A) := by
  rw [←cross_hs,cross_action]
  refine (matHsNorm_mul_le_opNorm_mul_hsNorm _ _).trans ?_
  rw [cross_hs]
  exact mul_le_of_le_one_left (matHsNorm_nonneg _) (pt_preserves hm).2.1

end ThermalSeparability
