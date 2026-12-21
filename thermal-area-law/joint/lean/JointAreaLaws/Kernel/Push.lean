import JointAreaLaws.Kernel.Size

/-! Nested history coordinates and their exact compatibility with doubling. -/
noncomputable section
namespace JointAreaLaws.Kernel
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {A B C D G H X : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype G] [Fintype H] [Fintype X]

omit [Fintype A] [Fintype B] [Fintype X] in
theorem sheet_ext {M N : Table A B X} (h : ∀ i j,sheet M i j = sheet N i j) : M = N := by
  funext a b;ext i j
  exact congrFun (congrFun (h i j) a) b

omit [Fintype A] [Fintype B] [Fintype X] in
theorem sheet_add (M N : Table A B X) (i j : X) :
    sheet (M+N) i j = sheet M i j + sheet N i j := rfl

omit [Fintype A] [Fintype B] [Fintype X] in
theorem sheet_sub (M N : Table A B X) (i j : X) :
    sheet (M-N) i j = sheet M i j - sheet N i j := rfl

def push (U : Matrix C A ℂ) (V : Matrix D B ℂ) (M : Table A B X) : Table C D X :=
  fun c d => Matrix.of fun i j => (U * sheet M i j * Vᴴ) c d

omit [Fintype C] [Fintype D] [Fintype X] in
theorem sheet_push (U : Matrix C A ℂ) (V : Matrix D B ℂ) (M : Table A B X) (i j : X) :
    sheet (push U V M) i j = U * sheet M i j * Vᴴ := rfl

omit [Fintype C] [Fintype D] [Fintype X] in
theorem push_sub (U : Matrix C A ℂ) (V : Matrix D B ℂ) (M N : Table A B X) :
    push U V (M-N) = push U V M - push U V N := by
  apply sheet_ext;intro i j
  rw [sheet_push,sheet_sub,sheet_sub,Matrix.mul_sub,Matrix.sub_mul,sheet_push,sheet_push]

omit [Fintype G] [Fintype H] [Fintype X] in
theorem push_push (L : Matrix G C ℂ) (R : Matrix H D ℂ)
    (U : Matrix C A ℂ) (V : Matrix D B ℂ) (M : Table A B X) :
    push L R (push U V M) = push (L*U) (R*V) M := by
  apply sheet_ext;intro i j
  simp only [sheet_push,conjTranspose_mul,Matrix.mul_assoc]

omit [Fintype X] in
theorem push_one [DecidableEq A] [DecidableEq B] (M : Table A B X) : push 1 1 M = M := by
  apply sheet_ext;intro i j
  rw [sheet_push,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
theorem sheet_join (M : Table A B X) (N : Table C D X) (i j : X) :
    sheet (join M N) i j = ∑ k,sheet M i k ⊗ₖ sheet N k j := by
  ext p q;simp only [sheet,join,of_apply,Matrix.sum_apply,kroneckerMap_apply,Matrix.mul_apply]

omit [Fintype C] [Fintype D] in
theorem double (U : Matrix C A ℂ) (V : Matrix D B ℂ) (M : Table A B X) :
    push (U ⊗ₖ U) (V ⊗ₖ V) (join M M) = join (push U V M) (push U V M) := by
  apply sheet_ext;intro i j
  simp only [sheet_push,sheet_join,conjTranspose_kronecker,Matrix.mul_sum,Matrix.sum_mul,
    mul_kronecker_mul]

variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [DecidableEq X] {U : Matrix C A ℂ} {V : Matrix D B ℂ}

theorem kron_bound (U : Matrix C A ℂ) (V : Matrix D B ℂ) :
    opNorm (U ⊗ₖ V) ≤ opNorm U * opNorm V := by
  apply le_of_sq_le_sq _ (mul_nonneg (opNorm_nonneg _) (opNorm_nonneg _))
  rw [sq,← opNorm_conjTranspose_mul_self,conjTranspose_kronecker,← mul_kronecker_mul,mul_pow,
    sq,sq,← opNorm_conjTranspose_mul_self,← opNorm_conjTranspose_mul_self]
  exact op_kron_le _ _

theorem twice (hu : opNorm U ≤ 1) : opNorm (U ⊗ₖ U) ≤ 1 :=
  (kron_bound _ _).trans (mul_le_one₀ hu (opNorm_nonneg _) hu)

omit [DecidableEq X] [Fintype X] in
theorem push_sheet (hu : opNorm U ≤ 1) (hv : opNorm V ≤ 1) (M : Table A B X) (i j : X) :
    matHsNorm (sheet (push U V M) i j) ≤ matHsNorm (sheet M i j) := by
  rw [sheet_push]
  apply (matHsNorm_mul_le_hsNorm_mul_opNorm _ _).trans
  rw [opNorm_conjTranspose]
  exact (mul_le_of_le_one_right (matHsNorm_nonneg _) hv).trans
    ((matHsNorm_mul_le_opNorm_mul_hsNorm _ _).trans
      (mul_le_of_le_one_left (matHsNorm_nonneg _) hu))

theorem size_push (hu : opNorm U ≤ 1) (hv : opNorm V ≤ 1) (M : Table A B X) :
    size (push U V M) ≤ Fintype.card X * size M :=
  size_bound (size_nn _) fun i j => (push_sheet hu hv M i j).trans (sheet_le M i j)


end JointAreaLaws.Kernel
