import Magnets.Hull.Expectation

/-! # Factorization survives arbitrary positive mixtures -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open scoped Kronecker
open Filter Topology
variable {a b c d u v w z t m h r f g δ ε : ℝ}
variable {Λ S T U V : Region 2} {L : Finset Λ} {i j k x y : Λ}
    {A G H P Q K M : Op (Bits Λ)} {s : Site 2 → ℝ} {ρ σ τ : State (Bits Λ)}
    {B : Λ → Λ → ℝ} {C : ℝ} {n ℓ : ℕ}
open Ward (rad rad_symm rad_diff nearby)
variable {X Y Z : Doubled Λ}

namespace Source

lemma nonneg (b : Source δ a s ρ) (p : Cone (Two s δ S) X) :
    0 ≤ ((ρ.prod ρ).mean X).re := by
  induction p with
  | gen u => exact (b.two_pos u).le
  | add _ _ i j => rw [State.mean_add,Complex.add_re];exact add_nonneg i j
  | scale _ e i => rw [State.mean_smul,Complex.re_ofReal_mul];exact mul_nonneg e i

theorem mixture (b : Source δ a s ρ)
    (p : Cone (Two s δ S) X) (q : Cone (Two s δ T) Y) (d : Apart n S T) :
    ((ρ.prod ρ).mean (X*Y)).re ≤ ((ρ.prod ρ).mean X).re * ((ρ.prod ρ).mean Y).re *
      exp (2*T.card*exp (-a*n)) := by
  induction p with
  | gen u =>
    induction q with
    | gen v => exact b.two_pair u v d
    | add _ _ i j =>
      rw [Matrix.mul_add,State.mean_add,State.mean_add,Complex.add_re,Complex.add_re,
        mul_add,add_mul]
      exact add_le_add i j
    | scale _ e i =>
      rw [Matrix.mul_smul,State.mean_smul,State.mean_smul,Complex.re_ofReal_mul,
        Complex.re_ofReal_mul]
      exact (mul_le_mul_of_nonneg_left i e).trans_eq (by ring)
  | add _ _ i j =>
    rw [Matrix.add_mul,State.mean_add,State.mean_add,Complex.add_re,Complex.add_re,
      add_mul,add_mul]
    exact add_le_add i j
  | scale _ e i =>
    rw [Matrix.smul_mul,State.mean_smul,State.mean_smul,Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    exact (mul_le_mul_of_nonneg_left i e).trans_eq (by ring)

end Source
end Magnets.Lee.Flow
