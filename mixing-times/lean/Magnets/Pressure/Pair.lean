import Magnets.Pressure.Sparse

/-!
# Cancellation with two entropy comparisons

The positive tilt tests σ ⊗ σ and the negative tilt tests σ ⊗ ρ,
each against the same reference ρ ⊗ ρ.
-/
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
open Gibbs.Response
variable {I : Region 2} {o z₀ : Site 2} {D : Energy (Bits Λ)} {α β J : ℝ} {R : ℕ}

lemma tilt_eval (ρ σ : State (Bits Λ)) (t : ℝ) (I : Region 2) (ℓ : ℕ) :
    ((ρ.prod σ).mean (totalTilt Λ ℓ t I)).re =
      ∑ x ∈ I, t*test ρ σ (inside Λ ℓ x) := by
  unfold totalTilt
  rw [← State.meanMap_apply,map_sum,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [State.meanMap_apply,scaled,State.mean_smul,Complex.re_ofReal_mul];rfl

def gain (ρ σ τ : State (Bits Λ)) (ℓ : ℕ) (x : Site 2) :=
  test σ τ (inside Λ ℓ x) - test ρ ρ (inside Λ ℓ x)

theorem gain_le (b : Source δ a s D.gibbs) (w : Scale δ a t ℓ n) (d : Spread I ℓ n)
    (σ τ : State (Bits Λ)) :
    t * ∑ x ∈ I, gain D.gibbs σ τ ℓ x ≤
      σ.entropy D.gibbs + τ.entropy D.gibbs + I.card*(3*t^2) := by
  have k := (b.moments w d).2
  rw [← D.pair_gibbs D] at k
  have v := pressure (D.pair D) (total_herm _ _ _ _) (σ.prod τ) k
  rw [Energy.entropy_prod,tilt_eval,sum_add_distrib,sum_const,nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.mul_sum] at v
  unfold gain
  rw [sum_sub_distrib]
  linarith only [v]

theorem sparse_diff (b : Source δ a s D.gibbs) (w : Scale δ a t ℓ n) (d : Spread I ℓ n)
    (σ : State (Bits Λ)) :
    t * ∑ x ∈ I, diff σ D.gibbs (inside Λ ℓ x) ≤
      4*σ.entropy D.gibbs + I.card*(9*t^2) := by
  have p := gain_le b w d σ σ
  have q := gain_le b w.neg d σ D.gibbs
  rw [State.entropy_self] at q
  have e (x : Site 2) : diff σ D.gibbs (inside Λ ℓ x) =
      gain D.gibbs σ σ ℓ x - 2*gain D.gibbs σ D.gibbs ℓ x := by
    unfold diff gain
    ring
  simp only [e,sum_sub_distrib,← Finset.mul_sum]
  linarith only [p,q]

end Magnets.Lee.Flow
