import Gibbs.SpatialGradient.Smoothed
import Gibbs.Threshold.Cost

/-! # A state-dependent bound with a smaller, uniform remainder -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.SpatialGradient
open CkgGap Response Weight
variable {μ : Type} [Fintype μ] [DecidableEq μ] {D : Energy μ} {X Y P A B : Op μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u a M L : ℝ} {x y z : Site d} {U V : Op H.Space}
open LocalAverage
variable {k : Kernel d} {f : Site d → Op H.Space} {σ : State H.Space}
variable {η : ℝ}
open Threshold Deflection Detector
open scoped Polynomial
variable {p h : ℝ[X]} {N : ℝ}

lemma expand [Nonempty μ] (w : Cost p L) (m : ‖A‖ ≤ 1) (ρ : State μ) (P : Op μ) :
    amp ρ (brack (act p A) P) ≤ ‖brack A P‖ * amp ρ (act (Polynomial.derivative p) A)
      + L*‖brack A (brack A P)‖ := by
  have e : brack (act p A) P = brack A P * act (Polynomial.derivative p) A + rem p A P := by
    rw [rem,add_comm,sub_add_cancel]
  rw [e]
  apply le_trans (b:=amp ρ (brack A P * act (Polynomial.derivative p) A) + amp ρ (rem p A P))
  · rw [amp,Matrix.add_mul]
    exact Ordered.hs_add _ _
  exact add_le_add (amp_mul _ _ _) ((Detector.bound _ _).trans (w.second _ _ m))

def slope (p : ℝ[X]) (f : Site d → Op μ) (σ : State μ) (r : ℕ) (x : Site d) :=
  amp σ (act (Polynomial.derivative p) (block r f x))

lemma Profile.cut (h : Profile F s k C M) (q : 0 < M)
    (m : H ∈ F) (v : Probe H s η f) (w : Cost p L) (σ : State H.Space)
    (i : H.sites) (j : Axis) (x : Site d) (r : ℕ) :
    Gradient H.energy (onsite H.sites (i,j)) (act p (block r f x)) (σ.eval sqrt)
      ((k.mean r).entry i.val x * (C*slope p f σ r x + L*M/vol d r)) := by
  intro t
  apply (expand w (v.norm r x) σ (spin H i j t)).trans
  refine (add_le_add (mul_le_mul_of_nonneg_right (h.single m v i j t x r) (nn _ _))
    (mul_le_mul_of_nonneg_left (h.double m v i j t x r) w.pos.le)).trans ?_
  let z := (k.mean r).entry i.val x
  have b : 0 ≤ z := (k.mean r).nonneg _ _
  have l : z^2 ≤ z*(1/vol d r) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (k.small r _ _) b
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l q.le) (exp_nonneg _))
    w.pos.le)).trans_eq
  unfold slope z
  ring

lemma Profile.filter (h : Profile F s k C M) (q : 0 < C)
    (m : H ∈ F) (v : Probe H s η f) (w : Cost p L) (σ : State H.Space)
    (i : H.sites) (j : Axis) (x : Site d) (r : ℕ) :
    Gradient H.energy (onsite H.sites (i,j)) (act p (block r f x)) (σ.eval sqrt)
      (L*C/vol d r) := by
  intro t
  apply (Detector.bound σ _).trans
  apply (w.first _ _ (v.norm r x)).trans
  apply (mul_le_mul_of_nonneg_left (h.single m v i j t x r) w.pos.le).trans
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (k.small _ _ _) q.le) (exp_nonneg _)) w.pos.le).trans_eq (by ring)

end Gibbs.SpatialGradient
