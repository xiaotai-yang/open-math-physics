import JointAreaLaws.Kernel.Stage

/-! An incremental orthogonal complement. A pivot may be accepted in an interval of positive residual lengths. -/
noncomputable section
namespace JointAreaLaws.Scan
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Wire Kernel
variable {A : Type} [Fintype A] [DecidableEq A] {u v : A → ℂ} {Q : Op A}

def proj (u : A → ℂ) := vecMulVec u (star u)
def unitVec (u : A → ℂ) := (len u : ℂ)⁻¹ • u

omit [Fintype A] [DecidableEq A] in
theorem proj_h (u : A → ℂ) : (proj u)ᴴ = proj u := by simp [proj]

omit [DecidableEq A] in
theorem proj_idem (hu : len u = 1) : proj u * proj u = proj u := by
  rw [proj,vecMulVec_mul_vecMulVec,show (star u ⬝ᵥ u) = _ from pair_self u,← len_sq,hu]
  simp

omit [DecidableEq A] in
theorem proj_apply (u v : A → ℂ) : proj u *ᵥ v = pair u v • u := by
  rw [proj,vecMulVec_mulVec]
  funext a;exact mul_comm _ _

omit [DecidableEq A] in
theorem unit_len (hu : 0 < len u) : len (unitVec u) = 1 := by
  rw [unitVec,len_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hu.le,
    inv_mul_cancel₀ hu.ne']

omit [DecidableEq A] in
theorem unit_pair (hu : 0 < len u) : pair (unitVec u) u = (len u : ℂ) := by
  rw [unitVec,pair_smul,pair_self,← len_sq,star_inv₀,Complex.star_def,
    Complex.conj_ofReal,Complex.ofReal_pow,sq,← mul_assoc,inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr hu.ne'),one_mul]

omit [DecidableEq A] in
theorem unit_proj (hu : 0 < len u) : proj (unitVec u) *ᵥ u = u := by
  rw [proj_apply,unit_pair hu,unitVec,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hu.ne')]

structure Orthogonal (Q : Op A) : Prop where
  herm : Qᴴ = Q
  idem : Q*Q = Q

theorem Orthogonal.compl (h : Orthogonal Q) : Orthogonal (1-Q) := by
  constructor
  · rw [conjTranspose_sub,conjTranspose_one,h.herm]
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,h.idem,one_mul,one_mul,mul_one,sub_self,sub_zero]

theorem Orthogonal.small (h : Orthogonal Q) : opNorm Q ≤ 1 := projection_norm h.herm h.idem

omit [DecidableEq A] in
theorem Orthogonal.in_range (h : Orthogonal Q) (v : A → ℂ) :
    Q *ᵥ unitVec (Q *ᵥ v) = unitVec (Q *ᵥ v) := by
  rw [unitVec,mulVec_smul,mulVec_mulVec,h.idem]

omit [DecidableEq A] in
theorem Orthogonal.pair_eq (h : Orthogonal Q) (v w : A → ℂ) :
    pair (unitVec (Q *ᵥ v)) w = pair (unitVec (Q *ᵥ v)) (Q *ᵥ w) := by
  have hq := pair_adj Q (unitVec (Q *ᵥ v)) w
  rwa [h.in_range,h.herm] at hq

theorem Orthogonal.cut (h : Orthogonal Q) (v : A → ℂ) :
    Q - proj (unitVec (Q *ᵥ v)) = (1 - proj (unitVec (Q *ᵥ v))) * Q := by
  rw [Matrix.sub_mul,one_mul]
  have ht : Q * proj (unitVec (Q *ᵥ v)) = proj (unitVec (Q *ᵥ v)) := by
    rw [proj,mul_vecMulVec,h.in_range]
  have hu := congrArg conjTranspose ht
  rw [conjTranspose_mul,h.herm,proj_h] at hu
  rw [hu]

theorem Orthogonal.step (h : Orthogonal Q) (hv : 0 < len (Q *ᵥ v)) :
    Orthogonal (Q - proj (unitVec (Q *ᵥ v))) ∧
    (Q - proj (unitVec (Q *ᵥ v))) *ᵥ v = 0 ∧
    ∀ w,len ((Q - proj (unitVec (Q *ᵥ v))) *ᵥ w) ≤ len (Q *ᵥ w) := by
  let u := unitVec (Q *ᵥ v)
  have hl : len u = 1 := unit_len hv
  have hp : Orthogonal (proj u) := ⟨proj_h _,proj_idem hl⟩
  have ha : Q * proj u = proj u := by rw [proj,mul_vecMulVec,show Q *ᵥ u = u from h.in_range v]
  have hb := congrArg conjTranspose ha
  rw [conjTranspose_mul,h.herm,proj_h] at hb
  refine ⟨⟨by rw [conjTranspose_sub,h.herm,proj_h],?_⟩,?_,?_⟩
  · change (Q-proj u)*(Q-proj u) = _
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,h.idem,ha,hb,hp.idem,sub_self,sub_zero]
  · rw [h.cut,← mulVec_mulVec,sub_mulVec,one_mulVec,unit_proj hv,sub_self]
  intro w
  rw [h.cut,← mulVec_mulVec]
  exact (len_op _ _).trans (mul_le_of_le_one_left (len_nn _) hp.compl.small)


end JointAreaLaws.Scan
