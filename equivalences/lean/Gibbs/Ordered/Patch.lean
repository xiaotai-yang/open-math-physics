import Gibbs.Ordered.LocalPower

/-! # The local commutator estimate for Pauli products -/
noncomputable section
open Matrix Finset Real CkgGap
open scoped Matrix.Norms.L2Operator
namespace Gibbs
namespace Ordered
open Weak
variable {d R n : ℕ} {Λ S : Region d} {D : Interaction d} {J : ℝ} {A : Op (Bits Λ)}
open Equilibrium
open scoped ComplexOrder MatrixOrder
variable {H : Energy (Bits Λ)} {ρ : State (Bits Λ)} {U : Op (Bits Λ)}
  {T : Op (Bits Λ) →ₗ[ℂ] Op (Bits Λ)} {t C l δ ε : ℝ}

lemma unit_norm (u : U ∈ unitary _) : ‖U‖ = 1 := by
  simpa only [mul_one,norm_one] using (CStarRing.norm_mem_unitary_mul 1 u)

lemma physical_curvature (r : RangeOn Λ D R) (inc : Incident Λ D J) (j : 0 ≤ J)
    (h : H.mat = total Λ D) (i : S ⊆ Λ) (k : S.card ≤ n) (p : Product Λ S U) :
    ‖brack H.mat (brack H.mat U)‖ ≤ (scale d R J)^2*((n:ℝ)+1)*n := by
  have b := k.trans (Nat.le_mul_of_pos_right n (by positivity : 0 < (2*R+1)^d))
  have v := iterated r inc j 2 i p.letter.supp b
  rw [sq (brack _),ContinuousLinearMap.mul_apply,unit_norm p.letter.word.unitary,mul_one,
    show n.ascFactorial 2 = (n+1)*n by simp [Nat.ascFactorial], Nat.cast_mul,
      Nat.cast_add,Nat.cast_one,←mul_assoc] at v
  rw [h]
  exact v

def defectCost (d R n : ℕ) (J l t δ ε : ℝ) :=
  (6*price*δ + 5*ε)/t +
    (scale d R J ^ 2*((n:ℝ)+1)*n + (4*l^2+20))*t

theorem test (r : RangeOn Λ D R) (inc : Incident Λ D J) (j : 0 ≤ J)
    (h : H.mat = total Λ D) (i : S ⊆ Λ) (k : S.card ≤ n) (p : Product Λ S U)
    (q : ρ.Faithful) (c : 0 ≤ C) (v : ((C:ℂ) • ρ.mat-U*ρ.mat*Uᴴ).PosSemidef)
    (e : 1+C ≤ exp l) (z : 0 ≤ δ) (a : ‖A-U‖ ≤ ε)
    (g : ∀ B, ‖T B‖ ≤ 2*‖B‖)
    (b : controlled H (defectL ρ.spectrumLog H T) A δ)
    (f : controlled H (defectR ρ.spectrumLog H T) A δ)
    (x : 0 < t) (y : t ≤ 1) :
    matHsNorm ((residual H ρ * U - U * residual H ρ)*ρ.eval sqrt) ≤
      defectCost d R n J l t δ ε := by
  have m := comparison q z b f (t := t) (by rwa [abs_of_pos x]) a g
  exact commutator q H U x (physical_curvature r inc j h i k p)
    (modular_curvature q p.letter.word.unitary c v e)
    ((le_add_of_nonneg_left (matHsNorm_nonneg _)).trans m)

end Ordered
end Gibbs
