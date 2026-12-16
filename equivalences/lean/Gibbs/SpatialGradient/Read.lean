import Gibbs.SpatialGradient.Layer

/-! # Detect the total signal on an arbitrary inner set -/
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

open Rotation

def signal (f : Site d → Op μ) (G : Region d) (σ : State μ) := ∑ x ∈ G, wt σ (f x)

structure Test (ρ : State μ) (f : Site d → Op μ) (G : Region d) (a η W : ℝ)
    (U : Op μ) : Prop where
  herm : U.IsHermitian
  size : ‖U‖ ≤ W
  read : ∀ σ, signal f G σ ≤ wt σ U - wt ρ U + (2*a+(2/a)*η)*W

lemma wt_sum (ρ : State μ) (Q : Region d) (u : Site d → Op μ) :
    wt ρ (∑ x ∈ Q, u x) = ∑ x ∈ Q, wt ρ (u x) := by
  simp only [wt,State.mean,Finset.mul_sum,trace_sum,Complex.re_sum]

lemma read (v : Probe H s η f) (b : Cut a δ p) (u : 0 < a) (e : a ≤ 1/4)
    (w : 0 < η) (t : Covers Q S r) (l : (Q.card:ℝ) ≤ N) :
    Test H.target f S a η N (layer p f r Q) := by
  have h (x) := b.lift u e (v.psd r x) (v.norm _ _)
  constructor
  · rw [IsHermitian,layer,Matrix.conjTranspose_sum]
    exact sum_congr rfl fun x _ => (Threshold.herm (v.psd r x).isHermitian _).eq
  · apply (norm_sum_le _ _).trans
    apply (sum_le_sum (s:=Q) fun x _ => (h x).bounded).trans
    rwa [sum_const,nsmul_eq_mul,mul_one]
  intro σ
  rw [layer,wt_sum,wt_sum]
  apply (retain t (v.positive σ)).trans
  have j (x) : av r (fun y => wt σ (f y)) x ≤
      wt σ (act p (block r f x)) - wt H.target (act p (block r f x)) + (2*a+(2/a)*η) := by
    rw [←wt_block]
    linarith only [(h x).top σ,(h x).gain H.target,mul_le_mul_of_nonneg_left
      (v.rare r x) (show 0 ≤ 2/a by positivity)]
  apply (sum_le_sum (s:=Q) fun x _ => j x).trans
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm (Q.card:ℝ)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left l (by positivity))

end Gibbs.SpatialGradient
