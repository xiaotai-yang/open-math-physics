import Gibbs.Quantum.Embedding
import Mathlib.Tactic.Module

/-!
# Averaging into the commutant without a dimension factor

An orbit contained in a ball of radius δ admits a fixed point in the same
ball. Minimize the Hilbert–Schmidt norm over all common centers of radius δ.
The proof only needs the parallelogram identity and compactness.
-/
noncomputable section
open Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Gibbs.Average
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def sqHS (A : Op κ) := (Aᴴ * A).trace.re
def mid (A B : Op κ) := (2:ℂ)⁻¹ • (A+B)

omit [DecidableEq κ] in
lemma sqHS_cont : Continuous (sqHS (κ := κ)) := by
  let f := (Matrix.traceLinearMap κ ℂ ℂ).toContinuousLinearMap
  exact Complex.continuous_re.comp (f.continuous.comp
    (continuous_star.mul continuous_id))

omit [DecidableEq κ] in
lemma sqHS_definite {A : Op κ} (h : sqHS A ≤ 0) : A = 0 := by
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self A).trace_nonneg
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  exact Complex.ext (le_antisymm h hr) hi.symm

lemma sqHS_conj {U : Op κ} (u : U ∈ unitary (Op κ)) (A : Op κ) :
    sqHS (U*A*Uᴴ) = sqHS A := by
  have h : Uᴴ * U = 1 := u.1
  rw [sqHS,sqHS,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,trace_mul_cycle]
  simp only [← Matrix.mul_assoc,h,one_mul]
  rw [Matrix.mul_assoc Aᴴ,h,mul_one]

omit [DecidableEq κ] in
lemma parallelogram (A B : Op κ) :
    4 * sqHS (mid A B) + sqHS (A-B) = 2*sqHS A + 2*sqHS B := by
  simp only [sqHS,mid,conjTranspose_smul,conjTranspose_add,conjTranspose_sub,
    Matrix.smul_mul,Matrix.mul_smul, Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,
    Matrix.sub_mul,trace_smul,trace_add,trace_sub,smul_eq_mul]
  simp [Complex.mul_re,Complex.mul_im]
  ring

variable (f : Op ι →⋆ₐ[ℂ] Op κ) (A : Op κ) (δ : ℝ)

lemma mapped {U : Op ι} (h : U ∈ unitary (Op ι)) : f U ∈ unitary (Op κ) := by
  constructor
  · rw [← map_star,← map_mul,h.1,map_one]
  · rw [← map_star,← map_mul,h.2,map_one]

def center := {B : Op κ | B.IsHermitian ∧ ∀ U : Op ι, U ∈ unitary (Op ι) →
    ‖f U * B - A * f U‖ ≤ δ}

lemma center_bound {B : Op κ} (h : B ∈ center f A δ) : ‖B-A‖ ≤ δ := by
  simpa using h.2 1 (one_mem _)

lemma compact : IsCompact (center f A δ) := by
  apply (isCompact_closedBall A δ).of_isClosed_subset _
    (fun B h => Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact center_bound f A δ h))
  have k : IsClosed {B : Op κ | B.IsHermitian} := isClosed_eq continuous_star continuous_id
  have e : center f A δ = {B : Op κ | B.IsHermitian} ∩
      ⋂ U : unitary (Op ι), {B | ‖f U * B - A * f U‖ ≤ δ} := by
    ext B
    simp [center]
  rw [e]
  exact k.inter (isClosed_iInter fun U =>
    isClosed_le (by fun_prop) continuous_const)

lemma center_mid {B C : Op κ} (b : B ∈ center f A δ) (c : C ∈ center f A δ) :
    mid B C ∈ center f A δ := by
  refine ⟨(b.1.add c.1).smul (by show star ((2:ℂ)⁻¹) = _; simp),?_⟩
  intro U u
  have e : f U * mid B C - A*f U = mid (f U * B - A*f U) (f U * C - A*f U) := by
    rw [mid,mid,Matrix.mul_smul,Matrix.mul_add]
    module
  rw [e,mid,norm_smul,norm_inv,Complex.norm_ofNat]
  linarith [norm_add_le (f U * B - A*f U) (f U * C - A*f U),b.2 U u,c.2 U u]

lemma center_conj {B : Op κ} (b : B ∈ center f A δ) {V : Op ι} (v : V ∈ unitary (Op ι)) :
    f V * B * (f V)ᴴ ∈ center f A δ := by
  have w := mapped f v
  refine ⟨?_,?_⟩
  · change (f V * B * (f V)ᴴ)ᴴ = _
    rw [conjTranspose_mul,conjTranspose_mul,b.1.eq,conjTranspose_conjTranspose,Matrix.mul_assoc]
  intro U u
  have e : f U * (f V * B * (f V)ᴴ) - A * f U =
      (f (U*V) * B - A*f (U*V)) * (f V)ᴴ := by
    rw [map_mul,Matrix.sub_mul]
    simp only [Matrix.mul_assoc,show f V * (f V)ᴴ = 1 from w.2,mul_one]
  rw [e,CStarRing.norm_mul_mem_unitary _ (show (f V)ᴴ ∈ unitary (Op κ) from Unitary.star_mem w)]
  exact b.2 _ (mul_mem u v)

theorem unitary_center (a : A.IsHermitian) (p : ∀ U ∈ unitary (Op ι),
    ‖f U * A - A * f U‖ ≤ δ) :
    ∃ B, B.IsHermitian ∧ ‖B-A‖ ≤ δ ∧ ∀ U ∈ unitary (Op ι), Commute B (f U) := by
  obtain ⟨B,b,h⟩ := (compact f A δ).exists_isMinOn ⟨A,a,p⟩ sqHS_cont.continuousOn
  refine ⟨B,b.1,center_bound f A δ b,?_⟩
  intro V v
  let C := f V * B * (f V)ᴴ
  have k : sqHS C = sqHS B := sqHS_conj (mapped f v) B
  have m : sqHS B ≤ sqHS (mid B C) := h (center_mid f A δ b (center_conj f A δ b v))
  have e := sqHS_definite (A := B-C) (by linarith [parallelogram B C])
  have u := congrArg (fun M => M * f V) (sub_eq_zero.mp e)
  change B * f V = f V * B * (f V)ᴴ * f V at u
  rw [Matrix.mul_assoc _ (f V)ᴴ _,show (f V)ᴴ * f V = 1 from (mapped f v).1,mul_one] at u
  exact u

end Gibbs.Average
