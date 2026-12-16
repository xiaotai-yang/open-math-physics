import Gibbs.Recovery.Normalize

/-! # The trace adjoint of a subsystem inclusion -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Recovery
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]

variable (f : Op κ →⋆ₐ[ℂ] Op μ)

def compress (W : Op μ) :=
  represent ((traceLinearMap μ ℂ ℂ).toContinuousLinearMap.comp
    ((ContinuousLinearMap.mul ℂ (Op μ) W).comp (embedding f)))

lemma compress_trace (W : Op μ) (A : Op κ) :
    trace (compress f W * A) = trace (W * f A) := trace_represent _ A

omit [DecidableEq κ] in
lemma trace_identifies {A B : Op κ} (h : ∀ X, trace (A * X) = trace (B * X)) : A = B := by
  classical
  ext i j : 1
  simpa only [trace_mul_comm _ (Matrix.single _ _ _), trace_single_mul,one_smul]
    using h (Matrix.single j i 1)

lemma compress_commutes {W : Op μ} {B : Op κ} (h : Commute W (f B)) :
    Commute (compress f W) B := by
  apply trace_identifies
  intro A
  rw [Matrix.mul_assoc,compress_trace,Matrix.mul_assoc B,trace_mul_comm B,
    Matrix.mul_assoc,compress_trace,map_mul,map_mul,← Matrix.mul_assoc,h.eq]
  rw [Matrix.mul_assoc,trace_mul_comm (f B),Matrix.mul_assoc]

lemma trace_ratio [Nonempty κ] [Nonempty μ] :
    ∃ t : ℝ, 0 < t ∧ ∀ A, trace (f A) = (t:ℂ) * trace A := by
  obtain ⟨z,hz⟩ := Matrix.mem_range_scalar_of_commute_single (M := compress f 1)
    (fun i j _ => (compress_commutes f (Commute.one_left _)).symm)
  have r (A : Op κ) : trace (f A) = z * trace A := by
    have t := compress_trace f 1 A
    have k : scalar κ z = z • (1 : Op κ) := by
      ext i j : 1
      by_cases h : i = j <;> simp [scalar_apply,h]
    rw [← hz,k,Matrix.smul_mul,one_mul,one_mul,trace_smul,smul_eq_mul] at t
    exact t.symm
  let t : ℝ := (Fintype.card μ:ℝ) / Fintype.card κ
  have h : 0 < t := by unfold t; positivity
  have e : z = (t:ℂ) := by
    have u := r 1
    rw [map_one,trace_one,trace_one] at u
    simp only [t,Complex.ofReal_div, Complex.ofReal_natCast]
    exact (eq_div_iff (by positivity)).mpr u.symm
  exact ⟨t,h,fun A => by rw [r,e]⟩

end Gibbs.Recovery
