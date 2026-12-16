import Gibbs.Multiplier.Slope

/-! # Separate a bounded offset and two quarter shifts -/
noncomputable section
open Real Finset MeasureTheory
namespace Gibbs.Multiplier
open Ordered CKG
variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t u v : ℝ}

def anchor (u : ℝ) : ℂ := (u:ℂ)*fermi u + log (1 + exp (-u))

lemma opposite (u : ℝ) : window (-u) = window u := by
  unfold window sechWeight
  rw [neg_neg,add_comm]

lemma even (u : ℝ) : anchor (-u) = anchor u := by
  have g : fermi (-u) = 1-fermi u := by
    rw [fermi_left,opposite,neg_neg,fermi_right u,sub_sub_cancel]
  have e : log (1+exp u) = u + log (1+exp (-u)) := by
    nth_rw 2 [←log_exp u]
    rw [←log_mul (by positivity) (by positivity),mul_add,mul_one,←exp_add,add_neg_cancel,
      exp_zero,add_comm]
  rw [anchor,g,anchor,neg_neg,e]
  push_cast
  ring

lemma difference (u v : ℝ) :
    fermi u - fermi (u+v) = window u * window (u+v) *
      ((exp (1/4*v):ℂ)-exp (-(1/4)*v)) := by
  have q (z : ℝ) : 1-fermi z = (exp (z/4):ℂ)*window z := by
    rw [fermi_right,sub_sub_cancel]
  calc
    _ = fermi u * (1-fermi (u+v)) - (1-fermi u) * fermi (u+v) := by ring
    _ = _ := by
      rw [q,q,fermi_left,fermi_left (u+v),show 1/4*v = -u/4+(u+v)/4 by ring,
        show -(1/4)*v = u/4+ -(u+v)/4 by ring,exp_add,exp_add,Complex.ofReal_mul,Complex.ofReal_mul]
      ring

def effect (u v : ℝ) (z w : ℂ) :=
  smooth (u+v)*(z+w) - fermi (u+v)*((v:ℂ)*z) - anchor u*z +
    (u:ℂ)*window u*(window (u+v)*((exp (1/4*v):ℂ)*z) -
      window (u+v)*((exp (-(1/4)*v):ℂ)*z))

lemma identity (u v : ℝ) (p q : ℂ) :
    effect u v (left (u+v) p q) (-right (u+v) p q) =
      -((u+v:ℝ):ℂ)*p - log (1+exp (-u))*left (u+v) p q := by
  have h := scalar_diff (u+v) p q
  unfold modified at h
  have j := difference u v
  unfold effect anchor
  rw [Complex.ofReal_add] at h ⊢
  linear_combination h - (u:ℂ)*left (u+v) p q * j

end Gibbs.Multiplier
