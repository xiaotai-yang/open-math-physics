import ThermalSeparability.Information.Slope

/-! Reordering the two output-memory pairs. Groupings and swaps are
ordinary relabelings in product bases. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

def weave (A B C D : Type) : (A × C) × (B × D) ≃ (A × B) × (C × D) where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

variable {U E V F : Type} [Fintype U] [Fintype E] [Fintype V] [Fintype F]
  [DecidableEq U] [DecidableEq E] [DecidableEq V] [DecidableEq F]

def flipState (ρ : State (U × V)) : State (V × U) := ρ.relabel (Equiv.prodComm V U)
def regroup (ρ : State ((U × E) × (V × F))) := ρ.relabel (weave U E V F)

theorem flip_left (ρ : State (U × V)) : (left (flipState ρ)).mat = (right ρ).mat := by
  rw [left_mat,flipState,State.relabel_mat,right_mat]
  rfl

theorem flip_right (ρ : State (U × V)) : (right (flipState ρ)).mat = (left ρ).mat := by
  rw [right_mat,flipState,State.relabel_mat,left_mat]
  rfl

theorem flip_info (ρ : State (U × V)) :
    mutualInfo (flipState ρ) = mutualInfo ρ := by
  rw [mutualInfo,mutualInfo,S_congr (flip_left ρ),S_congr (flip_right ρ),
    flipState,S_relabel,add_comm]

theorem mean_product_equality {ρ σ : State (U × V)}
    (h : ∀ (X : Op U) (Y : Op V), ρ.mean (X ⊗ₖ Y) = σ.mean (X ⊗ₖ Y)) :
    ρ.mat = σ.mat := by
  ext ⟨u,v⟩ ⟨x,y⟩ : 1
  have he := h (Matrix.single x u 1) (Matrix.single y v 1)
  have e : Matrix.single x u (1:ℂ) ⊗ₖ Matrix.single y v 1 =
      Matrix.single (x,y) (u,v) 1 := by
    ext ⟨a,b⟩ ⟨c,d⟩ : 1
    simp only [kroneckerMap_apply, single_apply,Prod.mk.injEq]
    split_ifs <;> simp
    all_goals grind
  rw [e, State.mean,State.mean,trace_mul_comm,trace_mul_comm σ.mat,trace_single_mul,
    trace_single_mul,one_smul,one_smul] at he
  exact he

omit [Fintype U] [Fintype E] [Fintype V] [Fintype F]
  [DecidableEq U] [DecidableEq E] [DecidableEq V] [DecidableEq F] in
def together (X : Op (U × E)) (Y : Op (V × F)) : Op ((U × V) × (E × F)) :=
  (X ⊗ₖ Y).submatrix (weave U E V F) (weave U E V F)

theorem together_mean (ρ : State ((U × E) × (V × F))) (X : Op (U × E)) (Y : Op (V × F)) :
    (regroup ρ).mean (together X Y) = ρ.mean (X ⊗ₖ Y) :=
  ρ.relabel_mean _ _

theorem independent_regroup (ρ : State (U × E)) (σ : State (V × F)) :
    (left (regroup (ρ.prod σ))).mat = ((left ρ).prod (left σ)).mat := by
  rw [left_mat,regroup,State.relabel_mat,State.prod_mat, State.prod_mat,left_mat,left_mat]
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  simp only [matPtrace2, Fintype.sum_prod_type, submatrix_apply, weave,Equiv.coe_fn_mk,
    kroneckerMap_apply,Finset.sum_mul,Finset.mul_sum]
  exact sum_comm

theorem right_regroup_left (ρ : State ((U × E) × (V × F))) :
    (left (right (regroup ρ))).mat = (right (left ρ)).mat := by
  rw [left_mat,right_mat,regroup,State.relabel_mat,right_mat,left_mat]
  ext i j : 1
  simp only [matPtrace2,matPtrace1,submatrix_apply,Fintype.sum_prod_type,
    weave,Equiv.coe_fn_mk]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem right_regroup_right (ρ : State ((U × E) × (V × F))) :
    (right (right (regroup ρ))).mat = (right (right ρ)).mat := by
  rw [right_mat,right_mat,regroup,State.relabel_mat,right_mat,right_mat]
  ext i j : 1
  simp only [matPtrace1,submatrix_apply,Fintype.sum_prod_type,weave,Equiv.coe_fn_mk]
  rw [sum_comm,sum_comm (s := (univ : Finset V)) (t := (univ : Finset U))]
  exact sum_congr rfl fun _ _ => sum_comm

omit [Fintype U] [Fintype E] [Fintype V] [Fintype F]
  [DecidableEq U] [DecidableEq E] [DecidableEq V] [DecidableEq F] in
theorem together_star (X : Op (U × E)) (Y : Op (V × F)) :
    (together X Y)ᴴ = together Xᴴ Yᴴ := by
  rw [together,conjTranspose_submatrix,conjTranspose_kronecker]
  rfl

omit [DecidableEq U] [DecidableEq E] [DecidableEq V] [DecidableEq F] in
theorem together_mul (L X : Op (U × E)) (R Y : Op (V × F)) :
    together L R * together X Y = together (L*X) (R*Y) := by
  rw [together,together,submatrix_mul_equiv,← mul_kronecker_mul]
  rfl

omit [Fintype E] [Fintype F] [DecidableEq U] [DecidableEq E] [DecidableEq V] [DecidableEq F] in
theorem together_ptr (X : Op (U × E)) (Y : Op (V × F)) :
    matPtrace1 (together X Y) = matPtrace1 X ⊗ₖ matPtrace1 Y := by
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  simp only [together,matPtrace1, Fintype.sum_prod_type,submatrix_apply,
    weave,Equiv.coe_fn_mk,kroneckerMap_apply,Finset.sum_mul,Finset.mul_sum]
  exact sum_comm

theorem together_id (X : Op U) (Y : Op V) :
    together (fstOp U E X) (fstOp V F Y) = fstOp (U × V) (E × F) (X ⊗ₖ Y) := by
  ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨i,j⟩,⟨k,l⟩⟩ : 1
  simp only [together,fst_eq,submatrix_apply,weave,Equiv.coe_fn_mk,kroneckerMap_apply,
    one_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

end ThermalSeparability
