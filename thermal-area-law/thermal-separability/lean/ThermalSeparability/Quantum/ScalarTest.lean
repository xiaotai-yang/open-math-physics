import ThermalSeparability.Quantum.TimeTriangle

/-! The joint test for the scalar KMS comparison. We keep the matrix
transpose on the mirror and never transpose a trace-norm error. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

variable {A B G : Type} [Fintype A] [Fintype B] [Fintype G]

theorem hs_inner_sum {α β : Type} [Fintype α] [Fintype β] (X Y : Matrix α β ℂ) :
    trace (Xᴴ * Y) = ∑ i, ∑ j, star (X i j) * Y i j := by
  simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply]
  exact sum_comm

theorem retain_inner (X Y : Op ((A × B) × G)) :
    trace ((retain X)ᴴ * retain Y) = trace (Xᴴ * Y) := by
  rw [hs_inner_sum,hs_inner_sum]
  simpa only [Fintype.sum_prod_type] using
    (foldEquiv A B G).sum_comp (fun ij => star (X ij.1 ij.2) * Y ij.1 ij.2)

theorem retainSmall_inner (X Y : Op (A × B)) :
    trace ((retainSmall X)ᴴ * retainSmall Y) = trace (Xᴴ * Y) := by
  rw [hs_inner_sum,hs_inner_sum]
  simpa only [Fintype.sum_prod_type] using
    (foldSmallEquiv A B).sum_comp (fun ij => star (X ij.1 ij.2) * Y ij.1 ij.2)

variable [DecidableEq A] [DecidableEq B] [DecidableEq G]

theorem op_transpose (M : Op A) : ‖Mᵀ‖ = ‖M‖ := by
  obtain ⟨U,V,hu,hv,he⟩ := exists_svd M
  change opNorm Mᵀ = opNorm M
  rw [he,transpose_mul,transpose_mul,diagonal_transpose,
    opNorm_mul_unitary_left (unitary_transpose (unitaryGroup_conjTranspose hv)),
    opNorm_mul_unitary_right (unitary_transpose hu),
    opNorm_mul_unitary_right (unitaryGroup_conjTranspose hv),opNorm_mul_unitary_left hu]

theorem regroup_first (M : Op A) :
    fromRight (M ⊗ₖ (1 : Op (B × G))) =
      fstOp (A × B) G (fstOp A B M) := by
  ext ⟨⟨a,b⟩,g⟩ ⟨⟨c,d⟩,h⟩ : 1
  simp [fromRight,fst_eq,kroneckerMap_apply,one_apply,ite_and,mul_ite]
  split_ifs <;> rfl

theorem retained_mul (M : Op A) (N : Op (A × B)) (X : Op ((A × B) × G)) :
    retain (fstOp (A × B) G (fstOp A B M) * X * fstOp (A × B) G N) =
      (M ⊗ₖ Nᵀ) * retain X := by
  rw [← regroup_first, fst_eq N, full_right,full_left,
    map_one,transpose_one,map_one,Matrix.mul_one,Matrix.mul_one,← Matrix.mul_assoc,snd_fst]

theorem retainedSmall_mul (M : Op A) (N : Op (A × B)) (X : Op (A × B)) :
    retainSmall (fstOp A B M * X * N) = (M ⊗ₖ Nᵀ) * retainSmall X := by
  rw [small_right,fst_eq M,small_left,transpose_one,Matrix.mul_one,← Matrix.mul_assoc,snd_fst]

def kmsTest (B : Type) [Fintype B] [DecidableEq B] (M : Op A) : Op (A × A × B) :=
  Mᴴ ⊗ₖ (fstOp A B M)ᵀ

theorem kms_test_norm (M : Op A) (hm : ‖M‖ ≤ 1) : ‖kmsTest B M‖ ≤ 1 := by
  apply (op_kron_le _ _).trans
  change ‖Mᴴ‖ * ‖(fstOp A B M)ᵀ‖ ≤ _
  rw [op_transpose,l2_opNorm_conjTranspose]
  exact mul_le_one₀ hm (norm_nonneg _) ((embed_norm _ _).trans hm)

theorem root_star (ρ : State A) : (ρ.eval sqrt)ᴴ = ρ.eval sqrt := by
  rw [← cp_half,cp_star,show star (1/2:ℂ) = 1/2 by norm_num]

theorem kms_test_full (ρ : State ((A × B) × G)) (M : Op A) :
    (trace (kmsTest B M * gram (retain (ρ.eval sqrt)))).re =
      kmsValue ρ (fstOp (A × B) G (fstOp A B M)) := by
  rw [kmsTest,gram,← Matrix.mul_assoc,trace_mul_comm,← retained_mul,retain_inner,
    root_star,kmsValue,← embed_star,← embed_star]
  simp only [Matrix.mul_assoc]

theorem kms_test_small (ρ : State (A × B)) (M : Op A) :
    (trace (kmsTest B M * gram (retainSmall (ρ.eval sqrt)))).re =
      kmsValue ρ (fstOp A B M) := by
  rw [kmsTest,gram,← Matrix.mul_assoc,trace_mul_comm,← retainedSmall_mul,retainSmall_inner,
    root_star,kmsValue,← embed_star]
  simp only [Matrix.mul_assoc]

theorem kms_loss_bound (ρ : State ((A × B) × G)) (M : Op A) (hm : ‖M‖ ≤ 1) :
    |kmsLoss ρ M| ≤ kms ρ := by
  letI : Nonempty (A × B) := (nonempty_state ρ).map Prod.fst
  letI : Nonempty A := (nonempty_state ρ).map (fun i => i.1.1)
  have he : (trace (kmsTest B M * canonicalDifference ρ)).re = -kmsLoss ρ M := by
    change (trace (kmsTest B M *
      (gram (retain (ρ.eval sqrt)) - gram (retainSmall ((left ρ).eval sqrt))))).re = _
    rw [Matrix.mul_sub,trace_sub,Complex.sub_re,kms_test_full,kms_test_small,kmsLoss,
      neg_sub,fst_eq,fst_eq]
  rw [← abs_neg,← he]
  apply (Complex.abs_re_le_norm _).trans
  exact (norm_trace_mul_le_opNorm_mul_trNorm _ _).trans
    (mul_le_of_le_one_left (trNorm_nonneg _) (kms_test_norm M hm))

end ThermalSeparability
