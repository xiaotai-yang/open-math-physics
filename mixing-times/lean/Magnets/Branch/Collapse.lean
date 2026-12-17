import Magnets.Branch.Stable

/-! # Positive-probability outcomes retain the pure real Lee–Yang class -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Gibbs.Purity
open scoped MatrixOrder ComplexOrder
variable {ι : Type} [DecidableEq ι] {Λ S T U V W : Finset ι}
  {i j k x y : Λ} {A B C D P Q R G F : Op (Bits Λ)}
  {ρ σ τ ν : State (Bits Λ)} {s : ι → ℝ}
  {a b c d r t u v ε δ : ℝ} {z w : ℂ}

def prob (ρ : State (Bits Λ)) (P : Op (Bits Λ)) := (ρ.mean P).re

lemma prob_cast (ρ : State (Bits Λ)) (p : P.IsHermitian) : (prob ρ P:ℂ) = ρ.mean P := by
  apply Complex.conj_eq_iff_re.mp
  rw [← Complex.star_def,← State.mean_star,p.eq]

lemma prob_pos (ρ : State (Bits Λ)) (p : Projection P) : 0 ≤ prob ρ P :=
  (Complex.nonneg_iff.mp (ρ.mean_nonneg p.pos)).1

lemma prob_other (ρ : State (Bits Λ)) (P : Op (Bits Λ)) :
    prob ρ (1-P) = 1-prob ρ P := by rw [prob,prob,State.mean_diff,State.mean_one,Complex.sub_re];rfl

lemma zero_weight (p : Projection P) (h : prob ρ P = 0) (A : Op (Bits Λ)) :
    ρ.mean (P*A) = 0 := by
  have e : Gibbs.Detector.amp ρ P ^ 2 = 0 := (Gibbs.Detector.amp_pass ρ p).trans h
  have f := Gibbs.Detector.cauchy ρ P A
  rw [p.herm.eq,sq_eq_zero_iff.mp e,zero_mul] at f
  exact norm_le_zero_iff.mp f

lemma collapse_trace (ρ : State (Bits Λ)) (p : Projection P) :
    trace (P*ρ.mat*P) = (prob ρ P:ℂ) := by
  rw [prob_cast ρ p.herm,trace_mul_cycle,p.sq,trace_mul_comm];rfl

lemma collapse_mean (ρ : State (Bits Λ)) (P A : Op (Bits Λ)) :
    trace (P*ρ.mat*P*A) = ρ.mean (P*A*P) := by
  rw [State.mean,Matrix.mul_assoc P,Matrix.mul_assoc P,trace_mul_comm P]
  simp only [Matrix.mul_assoc]

lemma collapse_pure (b : Branch s ρ) (P A : Op (Bits Λ)) :
    (P*ρ.mat*P)*A*(P*ρ.mat*P) = ρ.mean (P*A*P) • (P*ρ.mat*P) := by
  calc
    _ = P*(ρ.mat*(P*A*P)*ρ.mat)*P := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [b.pure,Matrix.mul_smul,Matrix.smul_mul]

theorem collapse (b : Branch s ρ) (p : Projection P) (k : Network s P)
    (w : 0 < prob ρ P) :
    ∃ τ : State (Bits Λ), Branch s τ ∧ τ.mat = (((prob ρ P)⁻¹:ℝ):ℂ) • (P*ρ.mat*P) := by
  let c := (prob ρ P)⁻¹
  let M := P*ρ.mat*P
  have v : M.PosSemidef := by
    have z := ρ.psd.mul_mul_conjTranspose_same P
    rwa [p.herm.eq] at z
  have n : trace ((c:ℂ) • M) = 1 := by
    rw [trace_smul,smul_eq_mul,collapse_trace ρ p]
    exact_mod_cast inv_mul_cancel₀ w.ne'
  let τ := State.ofMatrix _ (psd_real_smul (inv_pos.mpr w).le v) n
  have e : τ.mat = (c:ℂ) • M := State.ofMatrix_mat _ _ _
  refine ⟨τ,⟨?_,?_⟩,e⟩
  · rw [e];exact ((k.mul b.toNetwork).mul k).scale (inv_pos.mpr w).ne'
  · intro A
    rw [State.mean,e,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,
      smul_eq_mul,collapse_mean,collapse_pure b,smul_smul,smul_smul,smul_smul]
    congr 1
    ring

end Magnets.Lee
