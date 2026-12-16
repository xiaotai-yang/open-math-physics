import Gibbs.Pairs.Matching
import Gibbs.Ordered.Derivative

/-! # Rotate only the negative eigenspace of a self-adjoint unitary -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.SwapPath
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement Stack Pairs
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {P : Op μ → Prop} {A : Op μ} {F : Family d}
variable {R : Op μ} {t : ℝ} {B : Network H m} {u v : H.sites} {E : Finset H.sites}
  {L : Op (Block H)} {O : Op (D.V Λ)} {g : ℝ → Op (Block H)}

def neg (A : Op μ) := (2:ℂ)⁻¹ • (1-A)

lemma projection (u : A ∈ unitary _) (e : Aᴴ = A) : Projection (neg A) := by
  have a : A*A = 1 := by
    have k : Aᴴ*A = 1 := u.1
    rwa [e] at k
  constructor
  · change (neg A)ᴴ = neg A
    simp [neg,conjTranspose_smul,e]
  have b : (1-A)*(1-A) = (2:ℂ) • (1-A) := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,a]
    module
  rw [neg,smul_mul_assoc,mul_smul_comm,b]
  module

def kick (A : Op μ) := ((2:ℂ) * Complex.I) • neg A
def path (A : Op μ) (t : ℝ) := (1-neg A) + phase 2 t • neg A

omit [Fintype μ] in
lemma start (A : Op μ) : path A 0 = 1 := by simp [path,phase]

omit [Fintype μ] in
lemma finish (A : Op μ) : path A (π/2) = A := by
  have e : phase 2 (π/2) = -1 := by
    unfold phase
    push_cast
    rw [show (2:ℂ) * (π/2) = π by ring,Complex.exp_pi_mul_I]
  rw [path,e,neg]
  module

end Gibbs.SwapPath
