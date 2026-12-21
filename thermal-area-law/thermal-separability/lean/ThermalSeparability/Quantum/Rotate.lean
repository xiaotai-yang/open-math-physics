import ThermalSeparability.Quantum.Profiles

/-! Cancelling common rotations after tracing out the environment. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

variable {A B G : Type} [Fintype A] [Fintype B] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq G]

theorem small_left (U : Op A) (V : Op B) (X : Op (A × B)) :
    retainSmall ((U ⊗ₖ V)*X) = fstOp A (A × B) U * retainSmall X * Vᵀ := by
  ext ⟨i,⟨j,k⟩⟩ b : 1
  simp only [fst_eq,retainSmall,of_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, transpose_apply,ite_mul,mul_ite,
    mul_one,zero_mul,mul_zero,Prod.mk.injEq,ite_and]
  rw [sum_comm]
  simp [Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]

theorem small_right (U : Op (A × B)) (X : Op (A × B)) :
    retainSmall (X*U) = sndOp A (A × B) Uᵀ * retainSmall X := by
  ext ⟨i,n⟩ b : 1
  simp [snd_eq, retainSmall, Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,
    Matrix.one_apply,ite_mul,mul_comm]

def fromRight (X : Op (A × (B × G))) :=
  X.submatrix (Equiv.prodAssoc A B G) (Equiv.prodAssoc A B G)

theorem full_left (U : Op A) (V : Op (B × G)) (X : Op ((A × B) × G)) :
    retain (fromRight (U ⊗ₖ V)*X) = fstOp A (A × B) U * retain X * fstOp (B × G) G Vᵀ := by
  ext ⟨i,⟨j,k⟩⟩ ⟨⟨b,g⟩,h⟩ : 1
  simp only [fromRight,fst_eq,retain,of_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, transpose_apply, submatrix_apply,
    Equiv.prodAssoc_apply,ite_mul,mul_ite,mul_one,zero_mul,mul_zero,
    Prod.mk.injEq,ite_and]
  simp [Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  simp [mul_assoc,mul_left_comm,mul_comm]

theorem full_right (U : Op (A × B)) (V : Op G) (X : Op ((A × B) × G)) :
    retain (X * (U ⊗ₖ V)) =
      sndOp A (A × B) Uᵀ * retain X * sndOp (B × G) G V := by
  ext ⟨i,n⟩ ⟨⟨b,g⟩,h⟩ : 1
  simp only [snd_eq,retain,of_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, transpose_apply,ite_mul,mul_ite,one_mul,
    zero_mul,mul_zero,Prod.mk.injEq,ite_and]
  simp [Finset.sum_mul]
  simp_rw [sum_comm (s := (univ : Finset B)) (t := (univ : Finset G))]
  rw [sum_comm]
  simp [mul_assoc,mul_comm]

theorem cp_relabel (ρ : State A) (e : B ≃ A) (z : ℂ) :
    cp (ρ.relabel e) z = (cp ρ z).submatrix e e := by
  rw [cp,cp,curve,curve,← submatrix_mul_equiv _ _ _ e,← submatrix_mul_equiv _ _ _ e,
    submatrix_diagonal_equiv, ← conjTranspose_submatrix]
  rfl

theorem fromRight_cp (ρ : State ((A × B) × G)) (z : ℂ) :
    fromRight (cp (ungroup ρ) z) = cp ρ z := by
  simp [fromRight,ungroup,cp_relabel,submatrix_submatrix]

theorem fromRight_root (ρ : State ((A × B) × G)) :
    fromRight ((ungroup ρ).eval sqrt) = ρ.eval sqrt := by
  rw [← cp_half, ← cp_half,fromRight_cp]

omit [DecidableEq A] [DecidableEq B] [DecidableEq G] in
theorem fromRight_mul (X Y : Op (A × (B × G))) :
    fromRight (X*Y) = fromRight X * fromRight Y :=
  (submatrix_mul_equiv X Y _ (Equiv.prodAssoc A B G) _).symm

def turn (ρ : State (A × B)) (u : ℝ) :=
  matHsNorm (cp ρ (edge u) - separate ρ (axis u) * ρ.eval sqrt)

theorem edge_split (ρ : State A) (u : ℝ) :
    cp ρ (edge u) = cp ρ (axis u) * ρ.eval sqrt := by
  rw [← cp_half,cp_mul]
  congr 1
  simp [edge,line,axis,add_comm]

theorem edge_split' (ρ : State A) (u : ℝ) :
    cp ρ (edge u) = ρ.eval sqrt * cp ρ (axis u) := by
  rw [← cp_half,cp_mul]
  congr 1
  simp [edge,line,axis]

theorem turn_other {ρ : State (A × B)} (hp : ρ.Faithful) (u : ℝ) :
    matHsNorm (cp ρ (edge u) - ρ.eval sqrt * separate ρ (axis u)) = turn ρ u := by
  let V := separate ρ (axis u)
  have he : ((cp ρ (edge u))ᴴ) * ρ.eval sqrt = ρ.eval sqrt * (cp ρ (edge u))ᴴ := by
    rw [← cp_half,cp_star,cp_mul,cp_mul,add_comm]
  have h1 := cp_half_hs ρ (edge_re u)
  have h2 : matHsNorm (ρ.eval sqrt * V) = 1 :=
    (matHsNorm_mul_unitary_right (separate_unit hp u) _).trans (root_hs _)
  have h3 : matHsNorm (V * ρ.eval sqrt) = 1 :=
    (matHsNorm_mul_unitary_left (separate_unit hp u) _).trans (root_hs _)
  apply (sq_eq_sq₀ (matHsNorm_nonneg _) (matHsNorm_nonneg _)).mp
  rw [hs_diff_unit _ _ h1 h2,hs_diff_unit _ _ h1 h3,
    ← Matrix.mul_assoc,he,trace_mul_cycle',Matrix.mul_assoc]

end ThermalSeparability
