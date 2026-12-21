import ThermalSeparability.Small.Scale

/-! A common linear volume factor pays for both effects of the small
reference, the mutual information and the logarithm in the cutoff. -/
noncomputable section
namespace ThermalSeparability.Small
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Locality Analysis
open Bridge
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d R r : ℕ} {Λ : Box D d} {A G C : Λ.Region} {b L T t ξ : ℝ}
  {ρ : State Λ.Config} (g : C ⊆ G)

open JointAreaLaws.Box.Window
variable {i j n N : ℕ} {c K U q : ℝ}


variable {B : ℝ}

def factor (d : ℕ) (U : ℝ) :=
  1 + U + 80*(2*log (d:ℝ)) + exp 1*(4*(2*log d)+19)

theorem factor_one (hU : 0 < U) (hd : 1 ≤ d) : 1 ≤ factor d U := by
  have a := log_nonneg (by exact_mod_cast hd : (1:ℝ) ≤ d)
  unfold factor
  linarith only [a,hU,show 0 ≤ exp 1*(4*(2*log (d:ℝ))+19) by positivity]

theorem volume_cost (hd : 1 ≤ d) (hU : 0 < U) (hn : 1 ≤ n) :
    let B := factor d U * n
    1 ≤ B ∧ U*n ≤ B ∧ 80*sizeRate d n ≤ B ∧
      exp 1*(4*(sizeRate d n+2)+11) ≤ B := by
  have v : (1:ℝ) ≤ n := by exact_mod_cast hn
  have a := log_nonneg (by exact_mod_cast hd : (1:ℝ) ≤ d)
  have h₁ : 0 ≤ log (d:ℝ)*n := by positivity
  have h₂ : 0 ≤ exp 1*log d*n := by positivity
  have h₃ : 0 ≤ U*n := by positivity
  have h₄ := mul_le_mul_of_nonneg_left v (exp_pos 1).le
  dsimp only [factor,sizeRate]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄,v,exp_pos 1]

theorem fees (hL : 0 ≤ L) (hT : 1 ≤ T) (h : exp 1*(4*(L+2)+11) ≤ B) :
    Analysis.guard T L ≤ B*exp (-T/2) ∧ surcharge T L ≤ B*exp (-T/2) := by
  have k := mul_le_mul_of_nonneg_right h (exp_pos (-T/2)).le
  have a := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith : -T ≤ -T/2)) (exp_pos 1).le
  have b := mul_le_mul_of_nonneg_right (one_le_exp_iff.mpr (zero_le_one : (0:ℝ)≤1))
    (by positivity : 0 ≤ (L+2)*exp (-T/2))
  unfold surcharge Analysis.guard
  constructor <;> linarith only [a,b,k,show 0 ≤ exp 1*exp (-T/2) by positivity]

theorem read_error (h : Disjoint A G) (gap : Λ.Gap A G i)
    (he : Decay ρ b U c) (hb : 1 ≤ b) (hU : 0 < U)
    (ht : 8*b*T ≤ c*i) (hT : 1 ≤ T) (hB : 1 ≤ B) (ha : U*A.card ≤ B) :
    √(kms (ends Λ ρ h)) ≤ B*exp (-T/2)^4 := by
  have h' := zero_lt_one.trans_le hb
  have a : (1:ℝ) ≤ area Λ A G := by exact_mod_cast area_pos h gap
  have f : (area Λ A G:ℝ) ≤ A.card :=
    Nat.cast_le.mpr ((min_le_left _ _).trans (card_le_card (filter_subset _ _)))
  have e : √(area Λ A G) ≤ A.card :=
    (sqrt_le_iff.mpr (by constructor <;> nlinarith :
      0 ≤ (area Λ A G:ℝ) ∧ (area Λ A G:ℝ) ≤ (area Λ A G:ℝ)^2)).trans f
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,(he _ _ _ h gap).trans ?_⟩
  rw [mul_pow]
  apply mul_le_mul ((mul_le_mul_of_nonneg_left e hU.le).trans
    (ha.trans (by nlinarith : B ≤ B^2))) _ (exp_pos _).le (sq_nonneg _)
  rw [←exp_nat_mul,←exp_nat_mul,exp_le_exp,div_le_iff₀ h']
  norm_num
  linarith only [ht,show 0 ≤ b*T by positivity]

theorem single_cost {F ε : ℝ} (hB : 1 ≤ B) (hq : 0 < q) (hs : q ≤ 1)
    (ha : 80*F ≤ B) (h : ε ≤ B*q^4) :
    (⌈(q^3)⁻¹⌉₊:ℝ)*(2*ε) + √(80*F/⌈(q^3)⁻¹⌉₊) ≤ 5*B*q := by
  obtain ⟨hn,hu,hv⟩ := Columns.count_scale hq hs
  have hp : 0 < (⌈(q^3)⁻¹⌉₊:ℝ) := by exact_mod_cast hn
  have hb := zero_lt_one.trans_le hB
  have a : √(80*F/⌈(q^3)⁻¹⌉₊) ≤ B*q := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,(div_le_iff₀ hp).mpr ?_⟩
    calc
      _ ≤ B^2 := ha.trans (by nlinarith)
      _ ≤ B^2 * ((⌈(q^3)⁻¹⌉₊:ℝ)*q^3) := le_mul_of_one_le_right (sq_nonneg _) hv
      _ ≤ B^2 * ((⌈(q^3)⁻¹⌉₊:ℝ)*q^2) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hq.le hs (by decide : (2:ℕ)≤3)) hp.le) (sq_nonneg _)
      _ = _ := by ring
  linarith only [a,mul_le_mul_of_nonneg_left h hp.le,
    mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ B*q)]

theorem single_ppt (h : Disjoint A G) (g : C ⊆ G)
    (hB : 1 ≤ B) (hq : 0 < q) (hs : q ≤ 1) (hc : 80*sizeRate d A.card ≤ B)
    (he : √(kms (ends Λ ρ h)) ≤ B*q^4) :
    PPTApprox (memory ρ h g) (5*B*q) := by
  have e : 80*mutualInfo (left (ends Λ ρ h)) ≤ B := by
    unfold sizeRate at hc
    linarith only [mi_dim (left (ends Λ ρ h)),log_dim_bound Λ A,hc]
  have a := (Recovery.wide_ppt (ends Λ ρ h) _ (Columns.count_scale hq hs).1).mono
    (single_cost hB hq hs e he)
  exact a.relabel (Equiv.refl _) (labels g)

end ThermalSeparability.Small
