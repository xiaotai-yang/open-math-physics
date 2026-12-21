import ThermalSeparability.Quantum.Legs
import ThermalSeparability.Analysis.Balance

/-!
Products of powers of arbitrary embedded states, in the specified order.
The signed entropy contributions add at the origin. No commutation
between different supports is used.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Analysis
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem cp_half (ρ : State A) : cp ρ (1/2) = ρ.eval sqrt := by
  rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num, cp_real ρ _ (by norm_num)]
  exact congrArg ρ.eval (funext fun p => (Real.sqrt_eq_rpow p).symm)

theorem cp_complement (ρ : State A) {z : ℂ} (hz : z.re = 1/2) :
    cp ρ (1-z) = (cp ρ z)ᴴ := by
  rw [cp_star]
  congr 1
  apply Complex.ext <;> norm_num [hz]

theorem cp_axis_star (ρ : State A) (t : ℝ) :
    (cp ρ (axis t))ᴴ = cp ρ (-axis t) := by
  rw [cp_star]
  simp [axis]

theorem cp_origin {ρ : State A} (h : ρ.Faithful) :
    HasDerivAt (cp ρ) (ρ.eval log) 0 := by
  simpa only [cp_full ρ h,one_mul] using cp_deriv h 0

theorem cp_neg_bound (ρ : State A) {z : ℂ} (hr : z.re ≤ 1/2) :
    ‖cp ρ (-z)‖ ≤ ‖cp ρ (-1)‖ := by
  have hp : 0 ≤ (1-z).re := by simp; linarith
  have h := (cp_ball ρ hp).op hp
  rw [show -z = (1-z) + -1 by ring, ← cp_mul]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h)

structure PowerPath (ρ : State A) (F : ℂ → Op A) (s : ℝ) : Prop where
  diff : Differentiable ℂ F
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1/2 → ‖F z‖ ≤ C
  start : F 0 = 1
  slope : ∃ X : Op A, HasDerivAt F X 0 ∧ ρ.mean X = -(s:ℂ)
  unit : ∀ t : ℝ, F (axis t) ∈ unitaryGroup A ℂ

namespace PowerPath

variable {ρ : State A} {σ : State B} {F G : ℂ → Op A} {s t : ℝ}

theorem pos (e : Op B →⋆ₐ[ℂ] Op A) (hp : σ.Faithful)
    (h : ∀ X, ρ.mean (e X) = σ.mean X) :
    PowerPath ρ (fun z => e (cp σ z)) (S σ) where
  diff z := (alg_deriv e (cp_deriv hp z)).differentiableAt
  bound := ⟨1,zero_le_one,fun z hl _ =>
    (embed_norm e _).trans ((cp_ball σ hl).op hl)⟩
  start := by rw [cp_full _ hp,map_one]
  slope := ⟨_,alg_deriv e (cp_origin hp),by rw [h,mean_log]⟩
  unit u := embed_unitary e (cp_unitary σ hp u)

theorem neg (e : Op B →⋆ₐ[ℂ] Op A) (hp : σ.Faithful)
    (h : ∀ X, ρ.mean (e X) = σ.mean X) :
    PowerPath ρ (fun z => e (cp σ (-z))) (-S σ) where
  diff z := (alg_deriv e ((cp_deriv hp (-z)).scomp z (hasDerivAt_id' z).neg)).differentiableAt
  bound := ⟨_,norm_nonneg (cp σ (-1)),fun z _ hr =>
    (embed_norm e _).trans (cp_neg_bound σ hr)⟩
  start := by rw [neg_zero,cp_full _ hp,map_one]
  slope := by
    have h' : HasDerivAt (fun z => cp σ (-z)) (-(σ.eval log)) 0 := by
      have he := (cp_deriv hp (-(0:ℂ))).scomp 0 (hasDerivAt_id' (0:ℂ)).neg
      simpa only [neg_zero,cp_full σ hp,one_mul,neg_smul,one_smul] using he
    exact ⟨_,alg_deriv e h',by rw [h,State.mean_neg,mean_log,Complex.ofReal_neg]⟩
  unit u := by
    have eq : -axis u = axis (-u) := by simp [axis]
    rw [eq]
    exact embed_unitary e (cp_unitary _ hp _)

theorem mul (hf : PowerPath ρ F s) (hg : PowerPath ρ G t) :
    PowerPath ρ (fun z => F z * G z) (s+t) where
  diff := hf.diff.mul hg.diff
  bound := by
    obtain ⟨x,hx,h₁⟩ := hf.bound
    obtain ⟨y,hy,h₂⟩ := hg.bound
    exact ⟨x*y,mul_nonneg hx hy,fun z hl hr =>
      (norm_mul_le _ _).trans (mul_le_mul (h₁ z hl hr) (h₂ z hl hr) (norm_nonneg _) hx)⟩
  start := by rw [hf.start,hg.start,mul_one]
  slope := by
    obtain ⟨X,hX,hx⟩ := hf.slope
    obtain ⟨Y,hY,hy⟩ := hg.slope
    refine ⟨_,hX.fun_mul hY,?_⟩
    rw [hf.start,hg.start,mul_one,one_mul,State.mean_add,hx,hy,Complex.ofReal_add]
    ring
  unit u := (unitaryGroup A ℂ).mul_mem (hf.unit u) (hg.unit u)

end PowerPath

def test (ρ : State A) (F : ℂ → Op A) (z : ℂ) := trace (cp ρ (1-z) * F z)

namespace PowerPath
variable {ρ : State A} {F : ℂ → Op A} {s : ℝ}

theorem test_at (hf : PowerPath ρ F s) : test ρ F 0 = 1 := by
  rw [test,hf.start,mul_one,sub_zero,cp_one,State.trace_mat]

theorem test_diff (hf : PowerPath ρ F s) (hp : ρ.Faithful) : Differentiable ℂ (test ρ F) :=
  fun z => (trace_deriv (((cp_deriv hp (1-z)).scomp z ((hasDerivAt_id' z).const_sub 1)).mul
    (hf.diff z).hasDerivAt)).differentiableAt

theorem test_bound (hf : PowerPath ρ F s) : Uniform (test ρ F) := by
  obtain ⟨C,hC,he⟩ := hf.bound
  refine ⟨Fintype.card A*C,by positivity,fun z hl hr => ?_⟩
  have h1 : 0 ≤ (1-z).re := by simp; linarith
  apply (trace_op _).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) ((cp_ball ρ h1).op h1)).trans (he z hl hr))

theorem test_slope (hf : PowerPath ρ F s) (hp : ρ.Faithful) :
    HasDerivAt (test ρ F) (-((s - S ρ : ℝ) : ℂ)) 0 := by
  obtain ⟨X,hX,hx⟩ := hf.slope
  have h₁ : HasDerivAt (fun z => cp ρ (1-z)) (-(ρ.mat * ρ.eval log)) 0 := by
    simpa only [sub_zero,cp_one,neg_smul,one_smul] using
      (cp_deriv hp (1-0)).scomp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).const_sub 1)
  have he := trace_deriv (h₁.fun_mul hX)
  rw [hf.start, mul_one,sub_zero,cp_one,trace_add,trace_neg] at he
  have eq : -trace (ρ.mat * ρ.eval log) + trace (ρ.mat*X) = -((s-S ρ : ℝ) : ℂ) := by
    change -(ρ.mean (ρ.eval log)) + ρ.mean X = _
    rw [mean_log,hx,Complex.ofReal_sub]
    ring
  rw [eq] at he
  exact he

theorem axis_pair (ρ : State A) (F : ℂ → Op A) (u : ℝ) :
    test ρ F (axis u) = trace
      ((cp ρ (axis u) * ρ.eval sqrt)ᴴ * (F (axis u) * ρ.eval sqrt)) := by
  rw [test,conjTranspose_mul,cp_axis_star,← cp_half,cp_star,
    show star (1/2:ℂ) = 1/2 by norm_num,← Matrix.mul_assoc _ (F _) _,
    trace_mul_cycle,← Matrix.mul_assoc,cp_mul,cp_mul]
  congr 3
  ring

theorem test_left (hf : PowerPath ρ F s) (hp : ρ.Faithful) (u : ℝ) :
    (test ρ F (axis u)).re ≤ 1 := by
  letI := nonempty_state ρ
  rw [test,sub_eq_add_neg,← cp_mul,cp_one,Matrix.mul_assoc]
  apply (Complex.re_le_norm _).trans
  apply (ρ.mean_bound _).trans
  have h1 : ‖cp ρ (-axis u)‖ = 1 := by
    rw [← cp_axis_star,l2_opNorm_conjTranspose]
    exact opNorm_unitary (cp_unitary ρ hp u)
  exact (norm_mul_le _ _).trans_eq (by rw [h1,one_mul]; exact opNorm_unitary (hf.unit u))

theorem profile (hf : PowerPath ρ F s) (hp : ρ.Faithful)
    (he : ∀ u, matHsNorm (F (edge u)) = 1) :
    Profile (test ρ F) (s-S ρ) where
  diff := hf.test_diff hp
  bounded := hf.test_bound
  origin := hf.test_at
  slope := hf.test_slope hp
  left := hf.test_left hp
  right u := by
    rw [test]
    exact (Complex.re_le_norm _).trans ((norm_trace_mul_le_hsNorm _ _).trans_eq
      (by rw [he,cp_half_hs _ (by simp;norm_num),one_mul]))

theorem axis_deficit (hf : PowerPath ρ F s) (hp : ρ.Faithful) (u : ℝ) :
    matHsNorm (cp ρ (axis u) * ρ.eval sqrt - F (axis u) * ρ.eval sqrt)^2 =
      2 * (1 - (test ρ F (axis u)).re) := by
  rw [axis_pair]
  exact hs_diff_unit _ _ (by rw [axis,matHsNorm_mul_unitary_left (cp_unitary _ hp u),root_hs])
    (by rw [matHsNorm_mul_unitary_left (hf.unit u),root_hs])

end PowerPath
end ThermalSeparability
