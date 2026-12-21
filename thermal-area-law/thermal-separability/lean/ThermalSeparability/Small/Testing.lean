import ThermalSeparability.Small.Blocks

/-! A test is a sum of scalar products of rectangular amplitudes.
Only the two indices of the small reference are counted. -/
noncomputable section
namespace ThermalSeparability.Small
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {A B C X Y E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]
  [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq X]
  [DecidableEq Y] [DecidableEq E] {ε δ : ℝ}

def rowAt (D : Matrix (A × E) X ℂ) (i : A) : Matrix E X ℂ :=
  D.submatrix (fun x => (i,x)) id

omit [Fintype A] [Fintype E] [Fintype Y] [DecidableEq A] [DecidableEq E] [DecidableEq X] [DecidableEq Y] in
theorem row_mul (D : Matrix (A × E) X ℂ) (V : Matrix X Y ℂ) (i : A) :
    rowAt (D*V) i = rowAt D i * V := rfl

theorem row_bound {D : Matrix (A × E) X ℂ} (h : ‖D‖ ≤ 1) (i : A) :
    ‖rowAt D i‖ ≤ 1 := by
  let f := fun x : E => (i,x)
  have he : rowAt D i = padColumn f * D := by
    ext a b : 1
    simp [rowAt,padColumn,Matrix.mul_apply,one_apply,ite_mul,f]
  rw [he]
  exact (l2_opNorm_mul _ _).trans
    (mul_le_one₀ (rect_norm (padColumn_iso f (fun _ _ g => congrArg Prod.snd g)).le)
      (norm_nonneg _) h)

omit [Fintype X] [Fintype A] [DecidableEq A] [DecidableEq E] [DecidableEq X] in
theorem from_rows (T : Matrix (A × E) X ℂ) (i j : A) :
    (rowAt T i)ᴴ * rowAt T j = (cell (gram (unfurl T)) j i)ᵀ := by
  ext y z : 1
  rw [transpose_apply,cell,submatrix_apply,gram,Matrix.mul_apply,Matrix.mul_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq A] [DecidableEq Y] in
theorem cell_trace (N M : Op (A × Y)) :
    trace (N*M) = ∑ i, ∑ j, trace (cell N i j * cell M j i) := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,cell,submatrix_apply]
  exact sum_congr rfl fun _ _ => sum_comm

def test (D : Matrix (A × E) X ℂ) (V : Matrix X Y ℂ) (W : A → A → Matrix X Y ℂ) : ℂ :=
  ∑ i, ∑ j, matInner (rowAt D i * V) (rowAt D j * W i j)

def output (D : Matrix (A × E) X ℂ) (V : Matrix X Y ℂ) := gram (unfurl (D*V))

omit [DecidableEq A] [DecidableEq E] [DecidableEq X] [DecidableEq Y] in
theorem test_eq (D : Matrix (A × E) X ℂ) (V : Matrix X Y ℂ) (N : Op (A × Y)) :
    test D V (fun i j => V * (cell N i j)ᵀ) = trace (N * output D V) := by
  rw [cell_trace,test]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [matInner,←Matrix.mul_assoc (rowAt D j),←row_mul,←row_mul,
    ←Matrix.mul_assoc,from_rows,←transpose_mul,trace_transpose]
  rfl

theorem row_short {D : Matrix (A × E) X ℂ} (h : ‖D‖ ≤ 1) (i : A) (V : Matrix X Y ℂ) :
    matHsNorm (rowAt D i * V) ≤ matHsNorm V :=
  (matHsNorm_mul_le_opNorm_mul_hsNorm _ _).trans
    (mul_le_of_le_one_left (matHsNorm_nonneg _) (row_bound h i))

theorem test_bound {D : Matrix (A × E) X ℂ} {V : Matrix X Y ℂ} (h : ‖D‖ ≤ 1)
    (v : matHsNorm V = 1) {W : A → A → Matrix X Y ℂ}
    (k : ∀ i j, matHsNorm (W i j) ≤ ε) :
    ‖test D V W‖ ≤ (Fintype.card A:ℝ)^2*ε := by
  unfold test
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=(∑ _i : A, ∑ _j : A, ε))
  · refine sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    exact (Analysis.inner_bound _ _).trans
      ((mul_le_of_le_one_left (matHsNorm_nonneg _) ((row_short h i V).trans_eq v)).trans
        ((row_short h j _).trans (k i j)))
  simp only [sum_const,card_univ,nsmul_eq_mul,sq,mul_assoc,le_refl]

theorem test_change {D : Matrix (A × E) X ℂ} {V : Matrix X Y ℂ} (h : ‖D‖ ≤ 1)
    (v : matHsNorm V = 1) {W : A → A → Matrix X Y ℂ} (N : Op (A × Y))
    (k : ∀ i j, matHsNorm (W i j - V*(cell N i j)ᵀ) ≤ ε) :
    ‖test D V W - trace (N * output D V)‖ ≤ (Fintype.card A:ℝ)^2*ε := by
  rw [←test_eq,show test D V W - test D V (fun i j => V * (cell N i j)ᵀ) =
      test D V (fun i j => W i j-V*(cell N i j)ᵀ) by
    simp only [test,matInner,Matrix.mul_sub,trace_sub,sum_sub_distrib]]
  exact test_bound h v k

end ThermalSeparability.Small
