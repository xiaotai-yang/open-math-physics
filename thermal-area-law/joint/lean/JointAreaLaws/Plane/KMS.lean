import JointAreaLaws.Plane.Pole
import JointAreaLaws.Plane.Parity

/-! A transition of energy λ has a fixed ratio of thermal weights in
the two orders. Apply this fact only to the linear span of Majoranas. -/
noncomputable section
namespace JointAreaLaws.Plane
open Matrix Gibbs Real Finset

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]

def conjugate (E : Energy X) (A : Op X) := E.Uᴴ * (A * E.U)

theorem conjugate_eval (E : Energy X) (r : X → ℝ) (A : Op X) :
    let P := E.U * diagonal (fun i => (r i:ℂ)) * E.Uᴴ
    let D := diagonal (fun i => (r i:ℂ))
    conjugate E (P*A) = D * conjugate E A ∧ conjugate E (A*P) = conjugate E A * D := by
  constructor
  · simp only [conjugate,← Matrix.mul_assoc,E.star_mul_U,one_mul]
  · simp only [conjugate,Matrix.mul_assoc,E.star_mul_U,mul_one]

theorem transition (E : Energy X) {A : Op X} {ω : ℝ}
    (h : E.mat*A-A*E.mat = (ω:ℂ) • A) (i j : X) (he : conjugate E A i j ≠ 0) :
    E.E i - E.E j = ω := by
  have hu : conjugate E (E.mat*A) - conjugate E (A*E.mat) = (ω:ℂ) • conjugate E A := by
    unfold conjugate
    rw [← Matrix.mul_sub,← Matrix.sub_mul,h,Matrix.smul_mul,Matrix.mul_smul]
  rw [Energy.mat,(conjugate_eval E E.E A).1,(conjugate_eval E E.E A).2] at hu
  have hv := congrArg (fun M : Op X => M i j) hu
  simp only [Matrix.sub_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul] at hv
  rw [mul_comm _ (E.E j:ℂ),← sub_mul,← Complex.ofReal_sub] at hv
  exact Complex.ofReal_injective (mul_right_cancel₀ he hv)

variable [Nonempty X]

theorem kms (E : Energy X) {A : Op X} {ω : ℝ}
    (h : E.mat*A-A*E.mat = (ω:ℂ) • A) :
    A * E.gibbs.mat = (exp ω : ℂ) • (E.gibbs.mat * A) := by
  apply basis_injective E.gibbs E.gibbs
  change conjugate E (A*E.gibbs.mat) = conjugate E ((exp ω : ℂ) • (E.gibbs.mat*A))
  have ht : conjugate E ((exp ω : ℂ) • (E.gibbs.mat*A)) =
      (exp ω : ℂ) • conjugate E (E.gibbs.mat*A) := by
    rw [conjugate,Matrix.smul_mul,Matrix.mul_smul];rfl
  have he : E.gibbs.mat = E.U * diagonal (fun i => (E.gibbs.p i:ℂ)) * E.Uᴴ := rfl
  rw [ht,he,(conjugate_eval _ _ _).2,(conjugate_eval _ _ _).1]
  ext i j
  rw [mul_diagonal,Matrix.smul_apply,diagonal_mul,smul_eq_mul]
  by_cases ha : conjugate E A i j = 0
  · rw [ha];ring
  have hv : E.gibbs.p j = exp ω * E.gibbs.p i := by
    change exp (-E.E j) / E.Z = exp ω * (exp (-E.E i) / E.Z)
    rw [← mul_div_assoc,← exp_add,← transition E h _ _ ha]
    congr 2;ring
  rw [hv,Complex.ofReal_mul];ring

theorem mode_ratio (E : Energy X) {A B : Op X} {ω : ℝ} {z : ℂ}
    (h : E.mat*A-A*E.mat = (ω:ℂ) • A) (ha : A*B+B*A = (2*z) • (1 : Op X)) :
    E.gibbs.mean (A*B) = (fermion ω : ℂ) * z := by
  have he : E.gibbs.mean (B*A) = (exp ω:ℂ) * E.gibbs.mean (A*B) := by
    rw [State.mean,State.mean,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,
      kms E h,Matrix.smul_mul,trace_smul,smul_eq_mul,Matrix.mul_assoc]
  have hs := congrArg E.gibbs.mean ha
  rw [State.mean_add,he,State.mean_smul,State.mean_one,mul_one,← one_add_mul] at hs
  have hp : (1+(exp ω:ℂ)) ≠ 0 := by exact_mod_cast (show 1+exp ω ≠ 0 by positivity)
  rw [fermion,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,
    Complex.ofReal_ofNat,div_mul_eq_mul_div]
  exact (eq_div_iff hp).mpr (by rw [mul_comm];exact hs)

end JointAreaLaws.Plane
