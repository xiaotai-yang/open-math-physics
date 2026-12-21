import JointAreaLaws.Decode.ReadTest
import JointAreaLaws.Algebra

/-! A conditional partition estimate via a block-diagonal logarithm
and Golden–Thompson. The cost can depend on the entire input word. -/
noncomputable section
namespace JointAreaLaws.Decode
open Matrix Gibbs Real Finset CkgGap Lower
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

variable {X Y Q : Type} [Fintype X] [Fintype Y] [Fintype Q]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Q]

def conditionalHeat (f : X → Q) (K : Op X) (p : X → ℝ) (α : ℝ) :=
  K.IsHermitian ∧ ∀ q, ∑ x with f x = q,kernel K p x ≤ exp α

theorem left_heat (Y : Type) [Fintype Y] [DecidableEq Y] {K : Op X} (hk : K.IsHermitian) :
    hermFn (embed_hermitian (leftOp X Y) hk.neg) exp =
    NormedSpace.exp (-K) ⊗ₖ (1:Op Y) := by
  rw [← hermFn_exp_eq_normedExp (embed_hermitian (leftOp X Y) hk.neg)]
  letI := NormedAlgebra.restrictScalars ℚ ℂ (Op X)
  letI := NormedAlgebra.restrictScalars ℚ ℂ (Op (X × Y))
  exact (NormedSpace.map_exp (leftOp X Y) (leftOp X Y).toLinearMap.continuous_of_finiteDimensional (-K)).symm

theorem test_partition [Nonempty X] [Nonempty Y] {A : Op (X × Y)} (ha : A.IsHermitian)
    (h : A.PosDef) {K : Op X} (hk : K.IsHermitian)
    (ρ : State (X × Y)) (hp : ρ.Faithful) {α : ℝ}
    (hz : (A*(NormedSpace.exp (-K) ⊗ₖ (1:Op Y))).trace.re ≤ exp α) :
    S ρ + (ρ.mean (hermFn ha log)).re ≤ α + ((left ρ).mean K).re := by
  let U := hermFn ha log
  let V := leftOp X Y (-K)
  have hu : U.IsHermitian := hermFn_isHermitian ha log
  have hv : V.IsHermitian := embed_hermitian _ hk.neg
  have h₁ := golden_thompson hu hv
  rw [show hermFn hu exp = A from hermFn_exp_log h,left_heat Y hk] at h₁
  have h₂ := gibbs_variational (hu.add hv) (pd_state hp) (by rw [State.trace_mat,Complex.one_re])
  have ht : 0 < (hermFn (hu.add hv) exp).trace.re :=
    (Complex.pos_iff.mp (hermFn_posDef_exp _).trace_pos).1
  have h₃ := h₂.trans ((log_le_iff_le_exp ht).mpr (h₁.trans hz))
  rw [← S_eq_vn ρ,Matrix.mul_add,trace_add,Complex.add_re] at h₃
  change (ρ.mean U).re + (ρ.mean ((-K) ⊗ₖ (1:Op Y))).re + S ρ ≤ α at h₃
  rw [← left_mean] at h₃
  rw [State.mean_neg,Complex.neg_re] at h₃
  unfold U at h₃
  linarith

theorem block_pd {M : X → Op Y} (h : ∀ i, (M i).PosDef) : (block M).PosDef := by
  let H i := hermFn (h i).1 log
  have hh (i) : (H i).IsHermitian := hermFn_isHermitian _ _
  have he : hermFn (block_hermitian hh) exp = block M := by
    rw [block_function hh]
    exact congrArg block (funext fun i => hermFn_exp_log (h i))
  exact he ▸ hermFn_posDef_exp _

theorem read_entropy [Nonempty X] [Nonempty Y] {f : X → Q}
    (hf : Function.Surjective f) {K : Op X} {p : X → ℝ} {α : ℝ}
    (h : conditionalHeat f K p α) (ρ : State (X × Y)) (hp : ρ.Faithful) :
    S ρ ≤ S (read f ρ) + α + ((left ρ).mean (K+diagonal (fun x => (p x:ℂ)))).re := by
  have ht := pd_state (read_herald f hf hp)
  let M := sectionAt (read f ρ).mat
  have hm (q) : (M q).PosDef := section_pd ht q
  have ha (i) := posDef_smul_real (hm (f i)) (exp_pos (-p i))
  have hb := block_pd ha
  have hz := (trace_block f M hm p K).trans_le (log_test_bound f ρ p K h.2)
  have hi := test_partition hb.1 hb h.1 ρ hp hz
  rw [block_log hm f p,State.mean_diff,← read_block,← log_read (h := ht),Complex.sub_re,State.log_self,
    ← left_mean] at hi
  rw [State.mean_add,Complex.add_re]
  unfold S at hi ⊢
  linarith

end JointAreaLaws.Decode
