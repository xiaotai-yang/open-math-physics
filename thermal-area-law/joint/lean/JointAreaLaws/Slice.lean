import JointAreaLaws.Schatten

/-!
Fixing a row and column on a factor never increases a Schatten norm.
Local labels can be changed by independent permutations on the two sides.
-/
noncomputable section
namespace JointAreaLaws
open Gibbs CkgGap Matrix Finset
open scoped Kronecker

variable {ι κ α γ : Type}
def slice (A : Op (ι × κ)) (i j : κ) : Op ι :=
  Matrix.of fun a b => A (a,i) (b,j)

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]

theorem slice_isolate (A : Op (ι × κ)) (i j : κ) :
    matKron (slice A i j) (Matrix.single i j 1) =
      matKron (1 : Op ι) (Matrix.single i i 1) * A * matKron (1 : Op ι) (Matrix.single j j 1) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, matKron, single_apply, one_apply,
    ite_and, mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero, slice,of_apply]
  by_cases h : i = b <;> by_cases k : j = d <;> simp [h,k,eq_comm]

variable {x : ℝ}

theorem sx_tensor_unit (hx : 0 < x) (A : Op ι) (i j : κ) :
    sx x (matKron A (Matrix.single i j 1)) = sx x A := by
  rw [sx_kron_pos hx,sx_single x hx.le,mul_one]

theorem sx_slice [Nonempty ι] (hx : 0 < x) (hx' : x ≤ 1)
    (A : Op (ι × κ)) (i j : κ) : sx x (slice A i j) ≤ sx x A := by
  let p (a : κ) := matKron (1 : Op ι) (Matrix.single a a 1)
  have hp (a : κ) : sx 0 (p a) ≤ 1 := by
    rw [sx_zero]
    apply (op_kron_le _ _).trans
    rw [opNorm_one,one_mul,← sx_zero,sx_single _ le_rfl]
  rw [← sx_tensor_unit hx _ i j,slice_isolate]
  have h := sx_mul (x := 0) (y := x) le_rfl hx.le (by simpa using hx') (p i) A
  have g := sx_mul (x := x) (y := 0) hx.le le_rfl (by simpa using hx') (p i*A) (p j)
  rw [zero_add] at h
  rw [add_zero] at g
  exact g.trans ((mul_le_of_le_one_right (sx_nonneg _ _) (hp j)).trans
    (h.trans (mul_le_of_le_one_left (sx_nonneg _ _) (hp i))))

namespace Cheap

variable {p b : ℝ} {X : Op (ι × κ)}

theorem zero (p : ℝ) : Cheap p (0 : Op (ι × κ)) 0 := by
  exact ⟨_,⟨Empty,inferInstance,fun _ => 0,fun _ => 0,by simp,rfl⟩,by simp⟩

theorem sum {β : Type} (s : Finset β) (f : β → Op (ι × κ)) (c : β → ℝ)
    (h : ∀ i ∈ s, Cheap p (f i) (c i)) : Cheap p (∑ i ∈ s, f i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact zero _
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem relabel (hx : 0 < x) (h : Cheap (1/x) X b) (e : α ≃ ι) (f : γ ≃ κ) :
    Cheap (1/x) (X.submatrix (Equiv.prodCongr e f) (Equiv.prodCongr e f)) b := by
  obtain ⟨_,⟨ν,inst,L,R,rfl,rfl⟩,hc⟩ := h
  refine ⟨_,⟨ν,inst,fun i => (L i).submatrix e e,fun i => (R i).submatrix f f,?_,rfl⟩,?_⟩
  · ext a c
    simp [submatrix_apply, Matrix.sum_apply, kroneckerMap_apply]
  · simp only [← sx_pos hx,sx_relabel] at hc ⊢
    exact hc

theorem smul (hp : 0 < p) (h : Cheap p X b) (z : ℂ) : Cheap p (z • X) (‖z‖*b) := by
  obtain ⟨_,⟨ν,inst,L,R,rfl,rfl⟩,hc⟩ := h
  refine ⟨_,⟨ν,inst,fun i => z • L i,R,?_,rfl⟩,?_⟩
  · simp only [Finset.smul_sum, smul_kronecker]
  · simp only [schattenNorm_smul hp, mul_assoc,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)

theorem mul {y c : ℝ} {Y : Op (ι × κ)} (hx : 0 < x) (hy : 0 < y) (h : x+y ≤ 1)
    (hX : Cheap (1/x) X b) (hY : Cheap (1/y) Y c) : Cheap (1/(x+y)) (X*Y) (b*c) := by
  obtain ⟨_,⟨ν,iν,L,R,rfl,rfl⟩,hc⟩ := hX
  obtain ⟨_,⟨μ,iμ,M,N,rfl,rfl⟩,hd⟩ := hY
  refine ⟨_,⟨ν × μ,inferInstance,fun t => L t.1 * M t.2,fun t => R t.1 * N t.2,?_,rfl⟩,?_⟩
  · rw [Matrix.sum_mul]
    simp only [Matrix.mul_sum,Fintype.sum_prod_type,mul_kronecker_mul]
  · simp only [← sx_pos hx, ← sx_pos hy, ← sx_pos (add_pos hx hy)] at hc hd ⊢
    have hb : 0 ≤ b := le_trans (sum_nonneg fun i _ => mul_nonneg (sx_nonneg _ _)
      (sx_nonneg _ _)) hc
    refine le_trans ?_ (mul_le_mul hc hd
      (sum_nonneg fun i _ => mul_nonneg (sx_nonneg _ _) (sx_nonneg _ _)) hb)
    rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [mul_mul_mul_comm]
    exact mul_le_mul (sx_mul hx.le hy.le h _ _) (sx_mul hx.le hy.le h _ _)
      (sx_nonneg _ _) (mul_nonneg (sx_nonneg _ _) (sx_nonneg _ _))

end Cheap
end JointAreaLaws
