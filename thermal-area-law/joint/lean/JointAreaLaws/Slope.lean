import JointAreaLaws.Functional

/-! The derivative at zero is conditional mutual information minus
relative entropy. Only AB and BC tests are required for the energy term. -/
noncomputable section
namespace JointAreaLaws
open Gibbs CkgGap Matrix Real Finset
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem alg_deriv {F : ℂ → Op ι} {X : Op ι} {z : ℂ} (e : Op ι →⋆ₐ[ℂ] Op κ)
    (h : HasDerivAt F X z) : HasDerivAt (fun w => e (F w)) (e X) z :=
  (LinearMap.toContinuousLinearMap e.toLinearMap).hasFDerivAt.comp_hasDerivAt z h

theorem trace_deriv {F : ℂ → Op ι} {X : Op ι} {z : ℂ} (h : HasDerivAt F X z) :
    HasDerivAt (fun w => trace (F w)) (trace X) z :=
  (LinearMap.toContinuousLinearMap (traceLinearMap ι ℂ ℂ)).hasFDerivAt.comp_hasDerivAt z h

theorem cp_inverse_l {ρ : State ι} (h : ρ.Faithful) : cp ρ (-1) * ρ.mat = 1 := by
  rw [← cp_one ρ,cp_mul,neg_add_cancel,cp_full _ h]

theorem cp_inverse_r {ρ : State ι} (h : ρ.Faithful) : ρ.mat * cp ρ (-1) = 1 := by
  rw [← cp_one ρ,cp_mul,add_neg_cancel,cp_full _ h]

namespace Box.Window
variable {D d R : ℕ} {b : ℝ} {Λ : Box D d} (W : Λ.Window R b) (ρ : State Λ.Config)

theorem ell0_L (hp : ρ.mat.PosDef) (L : Op (Λ.Basis W.AB)) :
    W.ell ρ 0 (Λ.alg W.AB L) = (W.l ρ).mean L := by
  have h := W.ell_lr ρ 0 L 1
  rw [map_one,mul_one,zero_sub,sub_zero,cp_one,cp_one,one_mul,marginalR,
    trace_mul_cycle,cp_inverse_r (reduce_faithful hp W.B),one_mul] at h
  have e := restrict_pair W.el ((W.l ρ).mat * L) 1
  rw [map_one,mul_one,mul_one] at e
  exact h.trans e

theorem ell0_R (hp : ρ.mat.PosDef) (M : Op (Λ.Basis W.BC)) :
    W.ell ρ 0 (Λ.alg W.BC M) = (W.r ρ).mean M := by
  have h := W.ell_lr ρ 0 1 M
  rw [map_one,one_mul,zero_sub,sub_zero,cp_one,cp_one,mul_one,marginalL,
    cp_inverse_l (reduce_faithful hp W.B),one_mul] at h
  have e := restrict_pair W.er (M * (W.r ρ).mat) 1
  rw [map_one,mul_one,mul_one,trace_mul_comm M] at e
  exact h.trans e

theorem ell0_one (hp : ρ.mat.PosDef) : W.ell ρ 0 1 = 1 := by
  simpa using W.ell0_L ρ hp 1

theorem ell0_term (hp : ρ.mat.PosDef) (Z : Λ.Region) :
    W.ell ρ 0 (W.H.term Z) = ρ.mean (W.H.term Z) := by
  by_cases h : W.H.term Z = 0
  · simp [h]
  by_cases k : Z ⊆ W.AB
  · obtain ⟨L,he⟩ := (W.H.support Z).mono k
    rw [he]
    exact (W.ell0_L ρ hp L).trans (Λ.reduce_mean ρ _ L)
  · obtain ⟨M,he⟩ := (W.H.support Z).mono (W.misses_A h k)
    rw [he]
    exact (W.ell0_R ρ hp M).trans (Λ.reduce_mean ρ _ M)

theorem ell0_log (hp : ρ.mat.PosDef) :
    W.ell ρ 0 (W.H.σ.eval log) = ρ.mean (W.H.σ.eval log) := by
  rw [Local.σ,Energy.log_matrix,map_sub,map_neg,map_smul,W.ell0_one ρ hp,
    State.mean_diff,State.mean_neg,State.mean_smul,State.mean_one,smul_eq_mul,W.H.total,map_sum]
  have he : ρ.mean (∑ Z,W.H.term Z) = ∑ Z, ρ.mean (W.H.term Z) := by
    simp only [State.mean,Matrix.mul_sum,trace_sum]
  simp only [he,W.ell0_term ρ hp]

theorem mid_term (hp : ρ.mat.PosDef) :
    trace (Λ.alg W.B (cp (W.m ρ) (-1) * (W.m ρ).eval log) *
      W.leftPow ρ 0 * W.rightPow ρ 0) = (W.m ρ).mean ((W.m ρ).eval log) := by
  rw [leftPow,rightPow,sub_zero,cp_one,cp_one,← W.incL,← map_mul,W.overlap,
    restrict_mul',marginalL,marginalR]
  have he := cp_inverse_r (reduce_faithful hp W.B)
  rw [trace_mul_cycle, ← Matrix.mul_assoc]
  change trace (((W.m ρ).mat * cp (W.m ρ) (-1)) * _ * _) = _
  rw [he,one_mul,trace_mul_comm]
  rfl

def witness (z : ℂ) := W.ell ρ z (cp W.H.σ z)

theorem witness_zero (hp : ρ.mat.PosDef) : W.witness ρ 0 = 1 := by
  rw [witness,cp_full _ W.H.E.faithful,W.ell0_one ρ hp]

theorem witness_diff (hp : ρ.mat.PosDef) : Differentiable ℂ (W.witness ρ) := by
  intro z
  have h (A : Λ.Region) (t : ℂ) := cp_deriv (reduce_faithful hp A) t
  have hm := alg_deriv (Λ.alg W.B) ((h W.B (z-1)).scomp z ((hasDerivAt_id' z).sub_const 1))
  have hl := alg_deriv (Λ.alg W.AB) ((h W.AB (1-z)).scomp z ((hasDerivAt_id' z).const_sub 1))
  have hr := alg_deriv (Λ.alg W.BC) ((h W.BC (1-z)).scomp z ((hasDerivAt_id' z).const_sub 1))
  exact (trace_deriv (((hm.mul hl).mul (cp_deriv W.H.E.faithful z)).mul hr)).differentiableAt

def slopeValue : ℂ :=
  (W.m ρ).mean ((W.m ρ).eval log) - (W.l ρ).mean ((W.l ρ).eval log) +
    ρ.mean (W.H.σ.eval log) - (W.r ρ).mean ((W.r ρ).eval log)

theorem witness_deriv (hp : ρ.mat.PosDef) : HasDerivAt (W.witness ρ) (W.slopeValue ρ) 0 := by
  have hm : HasDerivAt (W.midPow ρ)
      (Λ.alg W.B (cp (W.m ρ) (-1)*(W.m ρ).eval log)) 0 := by
    have e := (cp_deriv (reduce_faithful hp W.B) ((0:ℂ)-1)).scomp 0
      ((hasDerivAt_id' (0:ℂ)).sub_const 1)
    simpa only [Function.comp_def,zero_sub,one_smul] using alg_deriv (Λ.alg W.B) e
  have hl : HasDerivAt (W.leftPow ρ)
      (-(W.leftPow ρ 0 * Λ.alg W.AB ((W.l ρ).eval log))) 0 := by
    have e := (cp_deriv (reduce_faithful hp W.AB) (1-(0:ℂ))).scomp 0
      ((hasDerivAt_id' (0:ℂ)).const_sub 1)
    simpa only [Function.comp_def,neg_smul,one_smul,map_neg,map_mul] using alg_deriv (Λ.alg W.AB) e
  have hr : HasDerivAt (W.rightPow ρ)
      (-(Λ.alg W.BC ((W.r ρ).eval log) * W.rightPow ρ 0)) 0 := by
    have e := (cp_deriv' (reduce_faithful hp W.BC) (1-(0:ℂ))).scomp 0
      ((hasDerivAt_id' (0:ℂ)).const_sub 1)
    simpa only [Function.comp_def,neg_smul,one_smul,map_neg,map_mul] using alg_deriv (Λ.alg W.BC) e
  have hs : HasDerivAt (cp W.H.σ) (W.H.σ.eval log) 0 := by
    simpa only [cp_full _ W.H.E.faithful,one_mul] using cp_deriv W.H.E.faithful 0
  have he := trace_deriv (((hm.mul hl).mul hs).mul hr)
  simp only [Pi.mul_apply,cp_full _ W.H.E.faithful,mul_one,Matrix.add_mul,Matrix.mul_neg,
    Matrix.neg_mul,trace_add,trace_neg] at he
  unfold slopeValue
  rw [← W.mid_term ρ hp, ← W.ell0_L ρ hp,← W.ell0_R ρ hp,← W.ell0_log ρ hp,
    ell_apply,ell_apply,ell_apply]
  rw [show W.witness ρ = fun w => trace (W.midPow ρ w * W.leftPow ρ w * cp W.H.σ w * W.rightPow ρ w) from rfl]
  simp only [Matrix.mul_assoc,sub_eq_add_neg] at he ⊢
  exact he

theorem slope_value : (W.slopeValue ρ).re =
    Λ.cmi ρ W.A W.C - ρ.entropy W.H.σ := by
  have e : (W.A ∪ W.C)ᶜ = W.B := by
    ext i; simp [B,AB,BC]; tauto
  rw [slopeValue,Complex.sub_re,Complex.add_re,Complex.sub_re,
    State.log_self,State.log_self,State.log_self,
    State.entropy,State.mean_diff,Complex.sub_re,ρ.log_self,cmi,e]
  unfold regionEntropy S l m r reduce AB BC
  ring

end Box.Window
end JointAreaLaws
