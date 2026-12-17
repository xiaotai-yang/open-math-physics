import Magnets.Dress.Vacuum

/-! # Combining the high, mixed, and vacuum estimates -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets


open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {ρ σ τ ω : State μ} {D : Energy μ} {A B F G U H : Op μ} {z b a : ℝ}

open Purity
variable {L N R T X Y P V W Z C : Op μ} {δ ε c m t k w : ℝ} {v u : Gate μ}


lemma Gap.raise (q : Gap H P 1) (x : 0 < a) :
    Gap ((↑(a^2):ℂ) • H) P a := by
  have j := q.bound
  norm_num at j
  have o : (0:ℂ) ≤ ↑(a^2) := by exact_mod_cast sq_nonneg a
  exact ⟨q.nn.smul o,q.proj,x,by rw [←smul_sub];exact j.smul o⟩

namespace Dress

lemma split (q : Gap H P 1) (x : 0 < a) (y : R.IsHermitian)
    (e : ‖R‖ ≤ b) (f : ‖R*P‖ ≤ c) (k : ‖P*R*P‖ ≤ t) :
    Relative ((↑(a^2):ℂ) • H) ((↑(a^2):ℂ) • R) (b+4*a*c+a^2*t) := by
  have q' := q.raise x
  have w := q.proj
  have z : ‖P*R‖ ≤ c := by
    have u := norm_adj f
    rw [conjTranspose_mul,w.herm.eq,y.eq] at u
    exact u
  let A := (1-P)*R*(1-P)
  let B := (1-P)*R*P+P*R*(1-P)
  have h : Relative ((↑(a^2):ℂ) • H) ((↑(a^2):ℂ) • A) b := by
    apply q'.high _ ((norm_nonneg _).trans e)
    · rw [norm_scale (sq_nonneg _),mul_comm b]
      exact mul_le_mul_of_nonneg_left ((trim w.other _).trans ((shave w.other _).trans e))
        (sq_nonneg _)
    rw [mul_smul_comm,smul_mul_assoc]
    unfold A
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,w.other.sq,Matrix.mul_assoc _ (1-P),w.other.sq]
  have l : Relative ((↑(a^2):ℂ) • H) ((↑(a^2):ℂ) • B) (4*a*c) := by
    have v := (norm_nonneg _).trans f
    apply q'.low _ (by positivity)
    · rw [norm_scale (sq_nonneg _)]
      have u : ‖B‖ ≤ c+c := by
        unfold B
        rw [Matrix.mul_assoc (1-P)]
        exact norm_plus ((shave w.other _).trans f) ((trim w.other _).trans z)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u (sq_nonneg a))
        zero_le_two).trans_eq (by ring)
    rw [mul_smul_comm,smul_mul_assoc,show P*B*P=0 by
      have f : P*(1-P) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,w.sq,sub_self]
      have g : (1-P)*P = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,w.sq,sub_self]
      unfold B
      rw [Matrix.mul_add,←Matrix.mul_assoc,←Matrix.mul_assoc,f,Matrix.zero_mul,
        Matrix.zero_mul,zero_add,Matrix.mul_assoc,Matrix.mul_assoc _ (1-P),g,Matrix.mul_zero,
        Matrix.mul_zero],smul_zero]
  have g := (h.add l).add (relative_norm q'.nn
    (show ‖(↑(a^2):ℂ) • (P*R*P)‖ ≤ a^2*t from
      (norm_scale (sq_nonneg a) _).trans_le (mul_le_mul_of_nonneg_left k (sq_nonneg a))))
  rw [←smul_add,←smul_add,show A+B+P*R*P=R by unfold A B;noncomm_ring] at g
  exact g

end Dress
end Chiral
end Magnets
