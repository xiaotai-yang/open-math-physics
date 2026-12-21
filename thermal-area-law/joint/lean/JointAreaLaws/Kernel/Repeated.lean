import JointAreaLaws.Kernel.Paths

/-! Cost and norm of a repeated elementary time step, with independent weights at the exterior bonds. -/
noncomputable section
namespace JointAreaLaws.Kernel
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {A B X Y T : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype T] [DecidableEq T] {t u v : ℝ}
    {k : ℕ} {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    {M : Table A B (Space X Y W)} {l : A → ℝ} {r : B → ℝ}

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B] in
theorem Cost.repeat (h : Cost M t) (n : ℕ) : Cost (multiply M n) (ticks n*t) := by
  induction n with
  | zero => rw [ticks,Nat.cast_one,one_mul];exact h
  | succ n ih =>
    rw [ticks,Nat.cast_add,add_mul]
    exact ih.join ih

def Bounded (l : A → ℝ) (u : ℝ) := ∑ i,l i ^ 2 ≤ (exp u)^2

omit [DecidableEq A] [Nonempty A] in
theorem Bounded.repeat (h : Bounded l u) (n : ℕ) : Bounded (weights l n) (ticks n*u) := by
  unfold Bounded
  rw [weights_sum,exp_nat_mul,← pow_mul,mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by positivity) h _

omit [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B] in
theorem scaled_size {P : Table A B T} (h : ∀ a b,‖P a b‖ ≤ exp t)
    (hl : Bounded l u) (hr : Bounded r v) :
    size (scale P l r) ≤ exp (u+v+t) := by
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [size_sq,exp_add,exp_add,mul_pow,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul hl hr (by positivity) (by positivity)) (sq_nonneg _))
  rw [Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  rw [scale,norm_smul,norm_mul,mul_pow,mul_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h _ _) _) (by positivity)

omit [DecidableEq A] [DecidableEq B] in
theorem Cost.all_levels (h : Cost M t) (hl : Bounded l u) (hr : Bounded r v)
    {m : ℕ} (hm : 0 < m) (n : ℕ) (ht : 0 ≤ u+v+t)
    {δ : ℝ} (he : exp (ticks n*(u+v+t)) / √(m:ℝ)^k ≤ δ) :
    ∀ i ≤ n,∀ a b,Thin (sheet (multiply (scale M l r) i) a b) m δ := by
  intro i hi a b
  rw [multiply_scale]
  apply ((h.repeat i).thin (exp_pos _).le (exp_pos _).le (hl.repeat i) (hr.repeat i) a b hm).mono
    (by positivity)
  rw [← exp_add,← exp_add,← mul_add,← mul_add]
  apply le_trans _ he
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ ht
  rw [ticks_eq,ticks_eq]
  exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hi


end JointAreaLaws.Kernel
