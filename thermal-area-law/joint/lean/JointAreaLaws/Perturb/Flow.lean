import JointAreaLaws.Output.Expansion

/-! A dimension-independent Duhamel estimate for two evolutions with different generators. The Schatten exponents partition the interval exactly. -/
noncomputable section
namespace JointAreaLaws.Perturb
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {A B : Op X} {u v t : ℝ}

def path (A : Op X) (t : ℝ) := NormedSpace.exp (t • A)

omit [Nonempty X] in
theorem sandwich {a b : ℝ} {L R : Op X} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : a+b = u) (ht : u ≤ 1) (hl : sx a L ≤ 1) (hr : sx b R ≤ 1) (P : Op X) :
    sx u (L*P*R) ≤ ‖P‖ := by
  have he := sx_mul ha (by norm_num : (0:ℝ) ≤ 0) (by linarith) L P
  rw [add_zero,sx_zero] at he
  rw [← hu]
  exact (sx_mul ha hb (by linarith) (L*P) R).trans
    ((mul_le_of_le_one_right (sx_nonneg _ _) hr).trans
      (he.trans (mul_le_of_le_one_left (opNorm_nonneg _) hl)))

omit [Nonempty X] in
theorem derivative (A B : Op X) (s : ℝ) :
    HasDerivAt (fun t => path A (1-t) * path B t)
      (path A (1-s)*(B-A)*path B s) s := by
  have hl := (hasDerivAt_exp_smul_const A (1-s)).scomp s ((hasDerivAt_id' s).const_sub 1)
  have hr := hasDerivAt_exp_smul_const' B s
  have he := hl.mul hr
  simp only [Function.comp_apply,neg_smul,one_smul] at he
  unfold path;convert he using 1
  rw [Matrix.mul_sub,Matrix.sub_mul,neg_mul,sub_eq_add_neg,add_comm]
  simp only [Matrix.mul_assoc]
  rfl

theorem lipschitz (hu : 0 < u) (ht : u < 1)
    (ha : ∀ t,0 ≤ t → sx (t*u) (path A t) ≤ 1)
    (hb : ∀ t,0 ≤ t → sx (t*u) (path B t) ≤ 1) :
    sx u (NormedSpace.exp B-NormedSpace.exp A) ≤ ‖B-A‖ := by
  apply sx_test_bound hu ht (norm_nonneg _)
  intro L hL
  let f (t : ℝ) := trace (L*(path A (1-t)*path B t))
  let g (t : ℝ) := trace (L*(path A (1-t)*(B-A)*path B t))
  have hf (t : ℝ) (_ : t ∈ Set.Icc (0:ℝ) 1) : HasDerivWithinAt f (g t) (Set.Icc 0 1) t := by
    let tr := (Matrix.traceLinearMap X ℝ ℂ).toContinuousLinearMap
    have he := tr.hasFDerivAt.comp_hasDerivAt t ((derivative A B t).const_mul L)
    exact he.hasDerivWithinAt
  have hg (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) : ‖g t‖ ≤ ‖B-A‖ := by
    have h₁ := sub_nonneg.mpr h.2
    have h₂ := h.1
    apply (trace_pair_le hu.le ht.le _ _).trans
    exact (mul_le_of_le_one_left (sx_nonneg _ _) hL).trans (sandwich (by positivity)
      (by positivity) (by ring) ht.le (ha _ h₁) (hb _ h₂) _)
  have he := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hf hg
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have h₀ (A : Op X) : path A 0 = 1 := by
    unfold path
    erw [zero_smul ℝ A,NormedSpace.exp_zero]
  have h₁ (A : Op X) : path A 1 = NormedSpace.exp A := by
    unfold path
    erw [one_smul ℝ A]
  simpa only [f,sub_self,sub_zero,h₀,h₁,
    one_mul,mul_one,norm_one,Matrix.mul_sub,trace_sub] using he


end JointAreaLaws.Perturb
