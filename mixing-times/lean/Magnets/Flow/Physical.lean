import Magnets.Flow.Product

/-! # Initial Rayleigh differences in a Gibbs state -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open Filter Topology
variable {a b c d u v w z t m h r f g δ ε : ℝ}
variable {Λ S T U V : Region 2} {L : Finset Λ} {i j k x y : Λ}
    {A G H P Q K M : Op (Bits Λ)} {s : Site 2 → ℝ} {ρ σ τ : State (Bits Λ)}
    {B : Λ → Λ → ℝ} {C : ℝ} {n ℓ : ℕ}
open Ward (rad rad_symm rad_diff nearby)
variable {D : Energy (Bits Λ)} {α J β : ℝ} {R : ℕ} {E : Finset (Edge 2)}
  {f : Edge 2 → ℝ} {H₀ : Sample 2}

lemma thermal_net (r : Network s (ρ.eval sqrt)) : Network s ρ.mat := by
  simpa only [State.sqrt_square] using r.mul r

lemma normalized (ρ : State (Bits Λ)) : value ρ.mat = 1 := by
  rw [value,ρ.trace_mat,Complex.one_re]

lemma obs_mat (ρ : State (Bits Λ)) (P : Op (Bits Λ)) :
    obs ρ.mat P = (ρ.mean P).re := by rw [obs,normalized,div_one];rfl

lemma gap_cov (h : Network s ρ.mat) (p : Point s i P) (Q : Op (Bits Λ)) :
    gap ρ.mat P Q ≤ ‖covariance ρ P Q‖ := by
  obtain ⟨q,rfl⟩ := p.dir
  have e : (ρ.mean (insert s i q)).im = 0 := (h.real.mul (plain_insert s i q)).imag
  have v := Complex.abs_re_le_norm (covariance ρ (insert s i q) Q)
  rw [gap,obs_mat,obs_mat,obs_mat]
  apply le_trans _ ((neg_le_abs _).trans v)
  rw [covariance,Complex.sub_re,Complex.mul_re,e,zero_mul]
  exact le_of_eq (by ring)

lemma physical (a : Aligned D R J E f s) (i j : Λ)
    (w : Window D s i j (2*exp (-α*rad i.val j.val))) :
    bond s D.gibbs i j ≤ 4*(exp (-(α/4)*rad i.val j.val))^4 := by
  rw [a.bond_eq,← exp_nat_mul,Nat.cast_ofNat,
    show 4*(-(α/4)*rad i.val j.val) = -α*rad i.val j.val by ring]
  linarith only [(le_abs_self _).trans (w 0 (by simp))]

lemma physical_cov (a : Aligned D R J E f s)
    (w : Window D s i j (2*exp (-α*rad i.val j.val)))
    (p : Point s i P) (q : Point s j Q) (m : i ≠ j) :
    gap D.gibbs.mat P Q ≤ 4736*exp (-(α/4)*rad i.val j.val) := by
  have y := Replica.root (a.thermal (by norm_num))
  apply (gap_cov (thermal_net y) p Q).trans
  apply (Replica.transfer y (disjoint_singleton_left.mpr (off m))
    (singleton_subset_iff.mpr i.property) (singleton_subset_iff.mpr j.property)
    (singleton_nonempty _) (singleton_nonempty _) p.support q.support
    (exp_pos (-(α/4)*rad i.val j.val)) ?_).trans
  · rw [card_singleton,card_singleton,Nat.cast_one]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left p.bound (by positivity))
      q.bound (norm_nonneg _) (by positivity)).trans_eq
    ring
  · intro x y u v
    rw [show x = i from Subtype.ext (mem_singleton.mp u),
      show y = j from Subtype.ext (mem_singleton.mp v)]
    exact physical a i j w

end Magnets.Lee.Flow
