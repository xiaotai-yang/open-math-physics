import JointAreaLaws.Distill.QubitArray
import JointAreaLaws.Beta
import JointAreaLaws.Thermal

/-! Distillation examples in the manuscript's physical variables.
A section through the box has an arbitrary prescribed shape. In
dimension one it consists of one edge. -/
noncomputable section
namespace JointAreaLaws.Distill
open Finset Real Matrix Gibbs Equiv
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 65536

open Lower.Tape
open scoped ENNReal

theorem physical_supply {D : ℕ} (w : Fin D → ℕ) {β J : ℝ} (hβ : 0 < β)
    (hb : threshold ≤ β*J) :
    ∃ (Λ : Box (D+1) 2) (H : Λ.Local 20 J) (A : Λ.Region),Slab w Λ A ∧
      Supply (Λ.onCut A (H.atBeta hβ).σ).mat
        (Λ.boundary A * lineRate (β*J) (1/100000000000000000000)) := by
  obtain ⟨Λ,G,A,hg,hs⟩ := array_supply w _ hb
  obtain ⟨H,he,_⟩ := G.physical hβ
  refine ⟨Λ,H,A,hg,?_⟩
  rw [Box.onCut,State.relabel_mat,he]
  rw [Box.onCut,State.relabel_mat] at hs
  exact hs

theorem log_large {b : ℝ} (h : threshold ≤ b) : 1 ≤ log (2+b) := by
  have hb : 2 ≤ b := by
    have hp := budget_floor 40 (by decide)
    unfold threshold at h
    linarith
  have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [log_inv] at ht
  have hl := log_le_log (by norm_num : (0:ℝ)<2*2) (by linarith : (2:ℝ)*2 ≤ 2+b)
  rw [log_mul (by norm_num) (by norm_num)] at hl
  linarith

theorem logarithmic_loss {b a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : threshold ≤ b) :
    c*a*√b/(log (2+b))^4 ≤ a*lineRate b c := by
  have hl := log_large h
  have hp : 0 < log (2+b) := by linarith
  rw [lineRate,← mul_div_assoc,← mul_assoc,mul_comm a c]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  rw [← Real.rpow_natCast (log (2+b)) 4]
  exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)

/-- A finite-range qubit example with a fixed positive constant and
a fixed threshold, for every b = βJ above the threshold. The first
inequality is achieved by explicit finite-round protocols. The second
records the earlier draft's exponent. -/
theorem lower_bound :
    ∃ c b₀ : ℝ,0 < c ∧ 0 < b₀ ∧
      ∀ (D : ℕ) (w : Fin D → ℕ) (β J : ℝ) (hβ : 0 < β),0 < J → b₀ ≤ β*J →
      ∃ (Λ : Box (D+1) 2) (H : Λ.Local 20 J) (A : Λ.Region),
        Slab w Λ A ∧
        let ρ := Λ.onCut A (H.atBeta hβ).σ
        let R := c * Λ.boundary A * √(β*J) / (log (2+β*J))^(3/2:ℝ)
        Achieves ρ.mat R ∧ ENNReal.ofReal R ≤ ED ρ ∧
        ENNReal.ofReal (c * Λ.boundary A * √(β*J) / (log (2+β*J))^4) ≤ ED ρ := by
  refine ⟨1/100000000000000000000,threshold,by norm_num,threshold_pos,?_⟩
  intro D w β J hβ _ hb
  obtain ⟨Λ,H,A,ha,hs⟩ := physical_supply w hβ hb
  refine ⟨Λ,H,A,ha,?_⟩
  dsimp only
  rw [mul_comm (1/100000000000000000000:ℝ) (Λ.boundary A:ℝ),mul_assoc,
    mul_div_assoc]
  have h := hs.achieves
  refine ⟨h,le_ED h,?_⟩
  rw [← mul_assoc,mul_comm (Λ.boundary A:ℝ) (1/100000000000000000000:ℝ)]
  exact le_ED (h.weaken (logarithmic_loss (Nat.cast_nonneg _) (by norm_num) hb))

end JointAreaLaws.Distill
