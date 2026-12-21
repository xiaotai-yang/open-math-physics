import JointAreaLaws.Probe

/-! The full Schmidt-sum and truncation bounds for a regularized probe,
at all real times. The intermediate estimate holds in every dimension. -/
noncomputable section
namespace JointAreaLaws
open Matrix Gibbs CkgGap Real Filter
open scoped Matrix.Norms.L2Operator Topology

namespace Box.Local
variable {D d R k : ℕ} {Λ : Box D d} {b : ℝ} (H : Λ.Local R b)

/-- Combining the unitary and thermal factors introduces opposite
partition-function phases, which cancel exactly. -/
theorem split_probe (P : Op Λ.Config) (s : ℝ) :
    H.probeWord s P =
      cp H.σ (1/4 - s*Complex.I) * P * cp H.σ (s*Complex.I+1/4) := by
  have h (w : ℂ) : heat H.E w = Complex.exp (log H.E.Z*w) • cp H.σ w := heat_normalize _ _
  have hq : H.power (1/4) = cp H.σ (1/4) := by
    simpa using (cp_real H.σ (1/4) (by norm_num)).symm
  have e : H.evolve s P = heat H.E (-(s*Complex.I)) * P * heat H.E (s*Complex.I) := by
    rw [evolve,heat,heat,neg_neg,neg_mul]
  rw [probeWord,hq,e,h,h,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul (cp _ _ * P),smul_smul,
    ← Complex.exp_add,mul_neg,neg_add_cancel,Complex.exp_zero,one_smul,
    sub_eq_add_neg,← cp_mul,← cp_mul]
  simp only [Matrix.mul_assoc]

set_option maxHeartbeats 500000 in
theorem probe_sum (A : Λ.Region) (hr : 1 ≤ R) (hb : 0 < b) (s : ℝ)
    (P : Op Λ.Config) (hp : Λ.Probe k P) :
    schmidtSum (Λ.across A (H.probeWord s P)) ≤
      exp ((2*quarterRate D d R + (d:ℝ)^(2*k)) * Λ.boundary A * timeScale b s) := by
  let C := quarterRate D d R * Λ.boundary A * timeScale b s
  let B := (d:ℝ)^(2*k)*Λ.boundary A
  let z := (1/4:ℂ)-s*Complex.I
  let w := (s:ℂ)*Complex.I+1/4
  let F := fun δ : ℝ => (exp B*(exp C+δ))*(exp C+δ)
  have h (δ : ℝ) (hδ : 0 < δ) : schmidtSum (Λ.across A (H.probeWord s P)) ≤ F δ := by
    have hl := H.complex_quarter A hr hb s (z := z) (by simp [z]) (by simp [z]) δ hδ
    have hr' := H.complex_quarter A hr hb s (z := w) (by simp [w]) (by simp [w]) δ hδ
    have hv := Λ.insert_probe A (by norm_num) (by positivity) hl hp
    rw [show (4:ℝ) = 1/(1/4:ℝ) by norm_num] at hv hr'
    have hm := Cheap.mul (x := 1/4) (y := 1/4) (by norm_num) (by norm_num) (by norm_num) hv hr'
    have he := hm.bound
    rw [show (1:ℝ)/(1/4+1/4) = 2 by norm_num,projective_two] at he
    rw [split_probe]
    unfold across at he ⊢
    rw [submatrix_mul_equiv,submatrix_mul_equiv] at he
    exact he
  have ht : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
    (show Continuous F by unfold F; fun_prop).continuousWithinAt.tendsto
  apply (ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun δ h' => h δ h')).trans
  unfold F C B
  rw [add_zero,← exp_add,← exp_add,exp_le_exp]
  have ht' := timeScale_one hb.le s
  linarith [le_mul_of_one_le_right (show 0 ≤ (d:ℝ)^(2*k)*Λ.boundary A by positivity) ht']

end Box.Local

/-- Equation (107), in exponential form. -/
theorem dynamical_sum : DynamicalSumLaw := by
  intro d R k hr
  have hp := Box.quarterRate_pos 1 d R
  refine ⟨2*Box.quarterRate 1 d R + (d:ℝ)^(2*k),by positivity,?_⟩
  intro b hb Λ H A P hP s
  exact H.probe_sum A hr hb s P hP

/-- Corollary 4, equations (107) and (108). -/
theorem dynamical_schmidt : DynamicalSchmidtLaw := dynamical_sum.rank

end JointAreaLaws
