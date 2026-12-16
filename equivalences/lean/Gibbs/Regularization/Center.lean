import Gibbs.Regularization.Average

/-! # Trace normalization and invariance under all patch unitaries -/
noncomputable section
open Matrix Finset Real CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Ordered Equilibrium
namespace Regularization

variable {μ α : Type} [Fintype μ] [DecidableEq μ] [Fintype α]
  {A B U Y : Op μ} {ρ τ : State μ} {δ ε C M s t l : ℝ}
variable {γ : Type} [DecidableEq γ] {Λ S : Finset γ}

variable [Nonempty μ] [Nonempty α] {W : α → Op μ}

lemma average_trace (u : ∀ j, W j ∈ unitary _) (a : trace A = 1) :
    trace (average W A) = 1 := by
  have c : (Fintype.card α:ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero (α := α))
  rw [average,trace_add,trace_smul,trace_smul,blank_trace,sum_trace u a]
  simp only [smul_eq_mul,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_ofNat,Complex.ofReal_one,Complex.ofReal_natCast]
  field_simp
  ring

lemma average_dom (p : ∃ j, W j = 1) (a : A.PosSemidef) :
    (((2*(Fintype.card α:ℝ):ℝ):ℂ) • average W A-A).PosSemidef := by
  have c : 0 < 2*(Fintype.card α:ℝ) := by positivity
  have e : ((2*(Fintype.card α:ℝ):ℝ):ℂ) * (((2*(Fintype.card α:ℝ))⁻¹:ℝ):ℂ) = 1 := by
    rw [←Complex.ofReal_mul,mul_inv_cancel₀ c.ne',Complex.ofReal_one]
  rw [average,smul_add,smul_smul,e,one_smul,add_comm,add_sub_assoc]
  exact (psd_real_smul c.le (psd_real_smul (by norm_num) blank_positive.posSemidef)).add
    (sum_dominates p a)

omit [Nonempty μ] [Nonempty α] in
lemma average_central {W : α → Op (Bits Λ)} {A : Op (Bits Λ)}
    (p : Central S (∑ j, W j*A*(W j)ᴴ)) :
    Central S (average W A) := by
  unfold average blank
  have h : Central S (1 : Op (Bits Λ)) := fun _ _ =>
    ⟨Commute.one_left _,Commute.one_left _⟩
  intro x hx
  have i := central_smul p (((2*(Fintype.card α:ℝ))⁻¹:ℝ):ℂ) x hx
  have j := central_smul (central_smul h (((Fintype.card (Bits Λ):ℝ)⁻¹:ℝ):ℂ))
    ((1/2:ℝ):ℂ) x hx
  exact ⟨i.1.add_left j.1,i.2.add_left j.2⟩

lemma reference {Y : Op (Bits Λ)} (h : trace (Yᴴ*Y) = 1) (i : S ⊆ Λ) :
    ∃ τ : State (Bits Λ), τ.mat.PosDef ∧ Central S τ.mat ∧
      (((2*(4:ℝ)^S.card:ℝ):ℂ) • τ.mat-Y*Yᴴ).PosSemidef := by
  obtain ⟨P,z,o,c⟩ := enumeration i
  letI : Nonempty (Fin (4^S.card)) := ⟨⟨0,by positivity⟩⟩
  have p := posSemidef_self_mul_conjTranspose Y
  have q := average_positive P p
  have t := average_trace (fun k => (z k).letter.word.unitary)
    (show trace (Y*Yᴴ) = 1 by rwa [trace_mul_comm])
  refine ⟨State.ofMatrix _ q.posSemidef t,?_⟩
  rw [State.ofMatrix_mat]
  refine ⟨q,average_central (c _),?_⟩
  simpa only [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using average_dom o p

end Regularization
end Gibbs
