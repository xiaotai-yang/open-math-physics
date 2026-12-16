import Gibbs.ChangeLevel.Surplus
import Gibbs.Decay.Integrating

/-! # Cancellation of the excess loss and one growth estimate -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.ChangeLevel
open Information Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

open Set
variable {F R Q E : ℝ → ℝ}

def total (F R Q E : ℝ → ℝ) (t : ℝ) :=
  F 0 - F t + 2*R t + Q t + E t

def Rates (F R Q E : ℝ → ℝ) (c t : ℝ) :=
  ∃ f r q e j : ℝ, HasDerivAt F f t ∧ HasDerivAt R r t ∧
    HasDerivAt Q q t ∧ HasDerivAt E e t ∧
    -f ≤ 2*j+c*(Q t+E t) ∧ r ≤ -j+c*E t ∧ q ≤ c*(Q t+E t) ∧ e ≤ c*E t

theorem estimate (l : 0 ≤ c) (h : ContinuousOn (total F R Q E) (Icc 0 s)) (p : 0 ≤ s)
    (w : ∀ t ∈ Ioc 0 s, F t ≤ F 0 ∧ 0 ≤ R t ∧ 0 ≤ Q t ∧ Rates F R Q E c t) :
    total F R Q E s ≤ exp (5*c*s) * (2*R 0 + Q 0 + E 0) := by
  have z : total F R Q E 0 = 2*R 0 + Q 0 + E 0 := by rw [total,sub_self,zero_add]
  rw [←z,←neg_neg (5*c)]
  apply Decay.integrating p h
  intro t g
  obtain ⟨i,m,n,f,r,q,e,j,l₁,l₂,l₃,l₄,u,v,b,a⟩ := w t g
  have d := (((l₁.const_sub (F 0)).add (l₂.const_mul 2)).add l₃).add l₄
  refine ⟨_,_,d,?_,rfl,fun _ _ => le_rfl⟩
  unfold total
  linarith only [u,v,b,a,mul_le_mul_of_nonneg_left i l,mul_nonneg l m,mul_nonneg l n]


end Gibbs.ChangeLevel
