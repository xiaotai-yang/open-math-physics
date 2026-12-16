import Gibbs.SpatialGradient.Polynomial

/-! # The cost of all translated tests at one length -/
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

lemma grad_sum {ι : Type} {u : ι → Op μ} {g : ι → ℝ} {W : Finset ι}
    (e : ∀ i ∈ W, Gradient D P (u i) Y (g i)) :
    Gradient D P (∑ i ∈ W, u i) Y (∑ i ∈ W, g i) := by
  classical
  induction W using Finset.induction_on with
  | empty =>
    intro t
    simp [brack_apply,←Ordered.flat_norm,Ordered.flat,Ordered.cart]
    rfl
  | @insert i W l o =>
    rw [sum_insert l,sum_insert l]
    exact (e i (mem_insert_self _ _)).add (o fun j m => e j (mem_insert_of_mem m))

def layer (p : ℝ[X]) (f : Site d → Op μ) (r : ℕ) (Q : Region d) :=
  ∑ x ∈ Q, act p (block r f x)

def sensitivity (p : ℝ[X]) (f : Site d → Op μ) (σ : State μ) (r : ℕ) (Q : Region d) :=
  ∑ x ∈ Q, (slope p f σ r x)^2

lemma square (g : Site d → ℝ) (Q : Region d) (C a : ℝ) :
    ∑ x ∈ Q, (C*g x+a)^2 ≤ 2*C^2 * (∑ x ∈ Q, (g x)^2) + Q.card * (2*a^2) := by
  rw [Finset.mul_sum,←nsmul_eq_mul,←sum_const,←sum_add_distrib]
  exact sum_le_sum fun i _ => by nlinarith only [sq_nonneg (C*g i-a)]

lemma Profile.cost (h : Profile F s k C M) (q : 0 < M)
    (m : H ∈ F) (v : Probe H s η f) (w : Cost p L) (σ : State H.Space)
    (r : ℕ) (Q : Region d) :
    Budget H σ (layer p f r Q) (2*C^2*sensitivity p f σ r Q +
      Q.card * (2*(L*M/vol d r)^2)) := by
  let g := fun x => C*slope p f σ r x + L*M/vol d r
  exact ⟨fun i => ∑ x ∈ Q, (k.mean r).entry i x*g x,
    fun i j => grad_sum fun x _ => h.cut q m v w σ i j x r,
    (schur (k.mean r) H.sites Q g).trans (square _ _ _ _)⟩

end Gibbs.SpatialGradient
