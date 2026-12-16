import Gibbs.Radical.Comparison

/-! # The interior costs the entropy drop divided by the squared cutoff -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Radical
open Feedback CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ : State μ} {τ ν : State κ} {X Y Z : Op μ}
  {p q x y s t a b c u v r ε δ : ℝ} {f : Op κ →⋆ₐ[ℂ] Op μ}
open Set
variable {F H : ℝ → ℝ}

lemma Controlled.middle (k : Controlled F H) (e : 0 < ε) (v : ε ≤ 1/2) :
    F (1-ε) + 2/ε^2*H (1-ε) - ε*(1-ε) ≤ F ε + 2/ε^2*H ε - ε*ε := by
  have j : Icc ε (1-ε) ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc e.le (by linarith)
  apply interval (f := fun s => F s + 2/ε^2*H s - ε*s) (by linarith)
    (((k.f.mono j).add (continuousOn_const.mul (k.h.mono j))).sub
      (continuousOn_const.mul (continuousOn_id' _)))
  intro s h
  obtain ⟨p,q,r,t,_,_,w⟩ := k.deriv s (Ioo_subset_Ioo e.le (by linarith) h)
  exact ⟨_,(r.add (t.const_mul _)).sub ((hasDerivAt_id' s).const_mul ε),
    by simpa only [mul_one] using inside e h w⟩

theorem Controlled.endpoint (k : Controlled F H) (e : 0 < ε) (v : ε ≤ 1/2) :
    F 1 - F 0 ≤ 17*ε + 2/ε^2*(H 0 - H 1) := by
  have u : ε ≤ 1 := by linarith
  have w : 0 ≤ 1-ε := by linarith
  have y : 1-ε ≤ 1 := by linarith
  have d : 0 ≤ 2/ε^2 := by positivity
  have m := k.middle e v
  linarith [k.tail e.le le_rfl u,k.tail y w le_rfl,sq_nonneg ε,
    mul_le_mul_of_nonneg_left (k.loss e.le le_rfl u) d,
    mul_le_mul_of_nonneg_left (k.loss y w le_rfl) d]

end Gibbs.Radical
