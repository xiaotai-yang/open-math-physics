import Gibbs.Potential.Area

/-! # One fixed block width makes the combined score small at area scale -/
noncomputable section
open Finset Real
namespace Gibbs.Potential
open Marginals Transport
variable {R r s m n w : ℕ} {Λ I S U Q T V P B W X Y Z Ω : Region 2}
  {ρ ν : State (Bits Λ)} {x y z : Site d} {J a b c u ε δ t η : ℝ}
variable {H₀ : Sample 2} {E : Exterior H₀.sites S}
open Response Recovery Separation
theorem width (R : ℕ) (h : 0 ≤ J) (_u : 0 < b) (g : 0 < δ) :
    ∃ w : ℕ, R ≤ w ∧ 0 < w ∧
    ∀ {H : Sample 2} {S W Ω : Region 2} {r : ℕ} (E : Exterior H.sites S), S ⊆ H.sites →
      RangeOn H.sites H.D R → Incident H.sites H.D J → W ⊆ H.sites →
      (∀ z ∈ Ω, patch H.sites (2*w) z ⊆ S) →
      (Ω.card : ℝ) ≤ b * (r:ℝ)^2 →
      combined H.target (changed H E) Ω w W ≤ δ * (r:ℝ)^2 := by
  obtain ⟨n,p⟩ := exists_nat_gt (32 * J * R * b / δ)
  let w := n+R+1
  have q : R ≤ w := by omega
  have t : (32*J*R)/(2*w+1:ℝ)*b ≤ δ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have k : (n:ℝ) ≤ 2*w+1 := by exact_mod_cast (show n ≤ 2*w+1 by omega)
    rw [mul_comm δ]
    exact ((div_lt_iff₀ g).mp p).le.trans (mul_le_mul_of_nonneg_right k g.le)
  refine ⟨w,q,by omega,?_⟩
  intro H S W Ω r E u' i v m f y
  exact (combined_bound H E u' q i v h m f).trans
    ((mul_le_mul_of_nonneg_left y (by positivity)).trans
      (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right t (sq_nonneg _)))

end Gibbs.Potential
