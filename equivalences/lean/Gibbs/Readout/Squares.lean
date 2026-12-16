import Gibbs.Readout.Units

/-! # One positive contraction from a finite list of physical observables -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Readout
open CkgGap Response Separation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {D : Energy μ} {X A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t : ℝ} {x y z : Site d}

open Detector Rotation

variable {α : Type} [Fintype α]

def score (M : ℝ) (Y : α → Op μ) : Op μ := (↑((100*M)⁻¹:ℝ):ℂ) • ∑ k, (Y k)ᴴ * Y k

omit [DecidableEq μ] in
lemma score_pos (p : 0 < C) (Y : α → Op μ) : (score C Y).PosSemidef := by
  apply PosSemidef.smul _ (by exact_mod_cast (by positivity : (0:ℝ) ≤ (100*C)⁻¹))
  exact posSemidef_sum _ fun _ _ => posSemidef_conjTranspose_mul_self _

lemma score_bound (p : 0 < C) (k : (Fintype.card α : ℝ) ≤ C)
    (Y : α → Op μ) (y : ∀ i, ‖Y i‖ ≤ 10) :
    ‖score C Y‖ ≤ 1 := by
  have h : ‖∑ i, (Y i)ᴴ * Y i‖ ≤ ∑ _i : α, (100:ℝ) := by
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun i _ => (norm_mul_le _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    exact (mul_le_mul (y i) (y i) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  rw [score,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity),mul_one,mul_comm (100:ℝ)]
  exact h.trans (mul_le_mul_of_nonneg_right k (by norm_num))

lemma read_score (p : 0 < C) (Y : α → Op μ) (f : Op μ →⋆ₐ[ℂ] Op κ) (ρ : State κ) :
    100*C*wt ρ (f (score C Y)) = ∑ k, amp ρ (f (Y k)) ^ 2 := by
  rw [score,map_smul,map_sum,wt,State.mean_smul,Complex.re_ofReal_mul,
    mul_inv_cancel_left₀ (by positivity),←State.meanMap_apply,map_sum,Complex.re_sum]
  exact sum_congr rfl fun i _ => by rw [map_mul,embed_star,amp_sq];rfl

lemma reference (p : 0 < C) (h : 0 < ε) (k : (Fintype.card α:ℝ) ≤ C)
    (Y : α → Op μ) (f : Op μ →⋆ₐ[ℂ] Op κ) (ρ : State κ)
    (q : ∀ i, amp ρ (f (Y i)) ^ 2 ≤ 202*ε) : wt ρ (f (score C Y)) ≤ 3*ε := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 100*C)
  rw [read_score p]
  have e := sum_le_sum (s:=univ) (fun i _ => q i)
  rw [sum_const,card_univ,nsmul_eq_mul] at e
  exact (e.trans (mul_le_mul_of_nonneg_right k (by positivity))).trans
    (by nlinarith [mul_pos p h])

end Gibbs.Readout
