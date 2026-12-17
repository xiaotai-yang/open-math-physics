import Magnets.Pressure.Patches

/-! # Exponential moment bound with an additive error per tested patch -/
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

structure Scale (δ a t : ℝ) (ℓ n : ℕ) : Prop where
  pos : 0 < δ
  size : |t| ≤ 1
  tilt : 2*|t| ≤ width δ (area ℓ)
  far : 2*area ℓ*exp (-a*n) ≤ t^2

lemma Scale.neg (w : Scale δ a t ℓ n) : Scale δ a (-t) ℓ n := by
  exact ⟨w.pos,by rw [abs_neg];exact w.size,
      by rw [abs_neg];exact w.tilt,by rw [neg_sq];exact w.far⟩

lemma Scale.smaller (w : Scale δ a t ℓ n) (l : S.card ≤ area ℓ) :
    2*S.card*exp (-a*n) ≤ t^2 :=
  (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr l) (by norm_num : (0:ℝ) ≤ 2))
    (exp_pos _).le).trans w.far

lemma combine_exp {x y L M N : ℝ} (p : 0 ≤ y) (q : x ≤ exp L) (r : y ≤ exp (M+2*t^2))
    (w : N ≤ t^2) : x*y*exp N ≤ exp (M+3*t^2+L) := by
  apply (mul_le_mul_of_nonneg_right (mul_le_mul q r p (exp_pos _).le) (exp_pos N).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [w]

theorem Source.moments (b : Source δ a s ρ) (w : Scale δ a t ℓ n) (d : Spread I ℓ n) :
    Cone (Two s δ (cover Λ ℓ I)) (NormedSpace.exp (totalTilt Λ ℓ t I)) ∧
    ((ρ.prod ρ).mean (NormedSpace.exp (totalTilt Λ ℓ t I))).re ≤
      exp (∑ x ∈ I, (t*test ρ ρ (inside Λ ℓ x) + 3*t^2)) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [totalTilt,sum_empty,NormedSpace.exp_zero,State.mean_one,Complex.one_re,exp_zero]
    exact ⟨.gen Two.one,le_rfl⟩
  | @insert o I u ih =>
    obtain ⟨c,f⟩ := ih (d.sub (subset_insert _ _))
    have p := d.far u Λ
    have v := tilt_local b.signs w.pos (inside Λ ℓ o) (size_patch _ _ _) w.size w.tilt
    rw [total_exp t p u,sum_insert u]
    refine ⟨?_,?_⟩
    · rw [cover,biUnion_insert,union_comm]
      exact twin_mul c v (Rotation.away_disjoint p)
    · apply (b.mixture c v p).trans
      exact combine_exp (b.nonneg v) f (tilt_moment _ w.size ρ ρ)
        (w.smaller (size_patch _ _ _))

end Magnets.Lee.Flow
