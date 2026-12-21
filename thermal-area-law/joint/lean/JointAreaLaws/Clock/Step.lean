import JointAreaLaws.Clock.Gauge
import JointAreaLaws.Lower.Rule

/-! A directed edge in the configuration graph. Squaring its weighted
difference gives a positive local term of norm at most four. -/
noncomputable section
namespace JointAreaLaws.Clock
open Matrix Gibbs Finset Equiv Lower CkgGap
open scoped Matrix.Norms.L2Operator

structure Step (X : Type) where
  p : Perm X
  test : X → Prop
  a : ℝ
  b : ℝ
  small : |a| ≤ 1 ∧ |b| ≤ 1

variable {X : Type} [Fintype X] [DecidableEq X]
open Classical in
def indicator (f : X → Prop) (x : X) : ℂ := if f x then 1 else 0

def filterOp (f : X → Prop) : Op X := diagonal (indicator f)
def shift (p : Perm X) : Op X := Matrix.of fun x y => if p x = y then 1 else 0

theorem shift_unit (p : Perm X) : shift p ∈ unitary (Op X) := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [star_eq_conjTranspose]
  ext x y
  simp [Matrix.mul_apply,shift,conjTranspose_apply,apply_ite (star : ℂ → ℂ),
    Matrix.one_apply,eq_comm]

omit [Fintype X] in
theorem filter_adjoint (f : X → Prop) : (filterOp f)ᴴ = filterOp f := by
  ext i j
  by_cases h : i = j
  · subst j;simp [filterOp,indicator,apply_ite (star : ℂ → ℂ)]
  simp [filterOp,h,Ne.symm h]

theorem filter_small (f : X → Prop) : ‖filterOp f‖ ≤ 1 := by
  apply Rule.diag_norm
  intro x;unfold indicator;split <;> simp

theorem filter_form (f : X → Prop) (v : X → ℂ) [DecidablePred f] :
    form (filterOp f) v = ∑ x, if f x then ‖v x‖^2 else 0 := by
  rw [form_pair]
  refine sum_congr rfl fun x _ => ?_
  rw [filterOp,mulVec_diagonal]
  by_cases h : f x
  · rw [indicator,if_pos h,if_pos h,one_mul,pairing_self]
  simp [indicator,h,pairing]

namespace Step
variable (S : Step X)

def matrix := filterOp S.test * ((S.a:ℂ) • (1:Op X) - (S.b:ℂ) • shift S.p)
def term := S.matrixᴴ*S.matrix

theorem shift_apply (p : Perm X) (v : X → ℂ) (x) : (shift p *ᵥ v) x = v (p x) := by
  simp [mulVec,dotProduct,shift,ite_mul]

open Classical in
theorem matrix_apply (v : X → ℂ) (x : X) :
    (S.matrix *ᵥ v) x =
      if S.test x then (S.a:ℂ)*v x - (S.b:ℂ)*v (S.p x) else 0 := by
  rw [matrix,filterOp,← mulVec_mulVec,mulVec_diagonal,sub_mulVec,smul_mulVec,smul_mulVec,
    one_mulVec,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    shift_apply,indicator]
  split <;> simp

theorem small_op [Nonempty X] : ‖S.matrix‖ ≤ 2 := by
  have hu : ‖shift S.p‖ = 1 := opNorm_unitary (shift_unit _)
  rw [matrix]
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) (filter_small _)).trans
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,hu,norm_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,mul_one,mul_one]
  linarith [S.small.1,S.small.2]

theorem norm_term [Nonempty X] : ‖S.term‖ ≤ 4 := by
  rw [term]
  apply (norm_mul_le _ _).trans
  rw [l2_opNorm_conjTranspose]
  nlinarith [S.small_op, norm_nonneg S.matrix]

theorem adjoint : S.termᴴ = S.term := by simp [term]

theorem form_term (v : X → ℂ) : form S.term v = ∑ x, ‖(S.matrix *ᵥ v) x‖^2 := form_gram _ _

theorem pay {I : Type} (s : Finset I) (f : I → X)
    (h : ∀ i ∈ s,S.test (f i)) (hi : Set.InjOn f s) (v : X → ℂ) :
    ∑ i ∈ s, ‖(S.a:ℂ)*v (f i) - (S.b:ℂ)*v (S.p (f i))‖^2 ≤ form S.term v := by
  rw [form_term]
  exact Lower.Tape.sum_embed f (fun _ => sq_nonneg _) (fun _ _ => mem_univ _) hi
    (fun i ht => by rw [S.matrix_apply,if_pos (h i ht)])

theorem zero_of (v : X → ℂ)
    (h : ∀ x,S.test x → (S.a:ℂ)*v x = (S.b:ℂ)*v (S.p x)) : form S.term v = 0 := by
  rw [form_term]
  apply sum_eq_zero;intro x _
  rw [matrix_apply]
  split
  · rename_i he;rw [h x he];simp
  simp

end Step
end JointAreaLaws.Clock
