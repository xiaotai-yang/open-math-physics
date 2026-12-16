import Gibbs.SpatialGradient.Read

/-! # Convex combinations preserve both response and dissipation bounds -/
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

def mix (a b : ℝ) (A B : Op μ) : Op μ := (a:ℂ) • A + (b:ℂ) • B

lemma mix_mean (ρ : State μ) (A B : Op μ) (a b : ℝ) :
    wt ρ (mix a b A B) = a * wt ρ A + b * wt ρ B := by
  simp only [mix,wt,State.mean_add,State.mean_smul,Complex.add_re,Complex.re_ofReal_mul]

lemma convex {x y z : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) (e : a+b = 1) (h : x ≤ y) (k : x ≤ z) :
    x ≤ a*y+b*z := by
  simpa only [←add_mul,e,one_mul] using add_le_add
    (mul_le_mul_of_nonneg_left h p) (mul_le_mul_of_nonneg_left k q)

lemma Test.mix (p : 0 ≤ u) (q : 0 ≤ v) (e : u+v = 1)
    (h : Test H.target f S a η M U) (l : Test H.target f S a η M V) :
    Test H.target f S a η M (mix u v U V) := by
  constructor
  · rw [IsHermitian,SpatialGradient.mix,conjTranspose_add,conjTranspose_smul,
      conjTranspose_smul,h.herm.eq,l.herm.eq]
    simp
  · apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Complex.norm_of_nonneg p,Complex.norm_of_nonneg q]
    exact (add_le_add (mul_le_mul_of_nonneg_left h.size p)
      (mul_le_mul_of_nonneg_left l.size q)).trans_eq (by rw [←add_mul,e,one_mul])
  intro σ
  rw [mix_mean,mix_mean]
  apply (convex p q e (h.read σ) (l.read σ)).trans_eq
  linear_combination (2*a+2/a*η)*M*e

lemma scale (h : Gradient D P A Y c) (p : 0 ≤ a) :
    Gradient D P ((a:ℂ) • A) Y (a*c) := by
  intro t
  rw [brack_apply,Matrix.smul_mul,Matrix.mul_smul,←smul_sub,Matrix.smul_mul,
    Ordered.hs_smul,Complex.norm_of_nonneg p,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h t) p

lemma mix_cost (p : 0 ≤ u) (q : 0 ≤ v) (e : u+v = 1)
    (h : Budget H σ U a) (l : Budget H σ V b) :
    Budget H σ (mix u v U V) (u*a+v*b) := by
  obtain ⟨w,m,t⟩ := h
  obtain ⟨z,n,r⟩ := l
  refine ⟨fun i => u*w i + v*z i,
    fun i j => (scale (m i j) p).add (scale (n i j) q),?_⟩
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left t p) (mul_le_mul_of_nonneg_left r q))
  rw [Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have j := mul_nonneg (mul_nonneg p q) (sq_nonneg (w i-z i))
  linear_combination j + (u*w i^2+v*z i^2)*e

end Gibbs.SpatialGradient
