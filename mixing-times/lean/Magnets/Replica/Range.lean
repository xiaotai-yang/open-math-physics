import Magnets.Replica.Pair
import Gibbs.Rotation.Physical

/-! # Exponential clustering for the aligned thermal state -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Filter Topology
variable {Λ S T : Region 2} {x y z w : Λ} {A B C : Op (Bits Λ)} {s : Site 2 → ℝ}
  {u v r t : ℝ} {D : Energy (Bits Λ)} {R : ℕ} {J : ℝ}
  {p q : Direction} {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
open Ward

variable {α : ℝ} {n : ℕ}

lemma Aligned.bond_eq (a : Aligned D R J E j s) (x y : Λ) :
    bond s D.gibbs x y = 2*corr D s x y 0 := by
  rw [bond,← av_gibbs,corr,sub_zero,neg_zero,Energy.power_zero]
  exact ladder_pair ((fixed_mat a.toIsotropic).power _) _ _ _ _

lemma Aligned.bond_decay (a : Aligned D R J E j s) (h : 0 < α)
    (w : Window D s x y (2*exp (-α*rad x.val y.val))) (p : ¬ Near n x.val y.val) :
    bond s D.gibbs x y ≤ 4*exp (-(α/4)*n)^4 := by
  have k : (n:ℝ) ≤ rad x.val y.val :=
    Nat.cast_le.mpr (le_of_not_ge (mt nearby.mp p))
  have v := exp_le_exp.mpr (mul_le_mul_of_nonpos_left k (neg_nonpos.mpr h.le))
  rw [a.bond_eq,← exp_nat_mul,Nat.cast_ofNat,show 4*(-(α/4)*n) = -α*n by ring]
  linarith only [v,(le_abs_self _).trans (w 0 (by simp))]

theorem Aligned.clusters (a : Aligned D R J E j s) (h : 0 < α)
    (w : ∀ x y : Λ, Window D s x y (2*exp (-α*rad x.val y.val)))
    (l : S ⊆ Λ) (m : T ⊆ Λ) (i : S.Nonempty) (k : T.Nonempty) (p : Apart n S T)
    (A : Op (Bits S)) (B : Op (Bits T)) :
    ‖covariance D.gibbs (localOp l A) (localOp m B)‖ ≤
      296*S.card*T.card*exp (-(α/4)*n)*‖A‖*‖B‖ := by
  have z := Replica.transfer (Replica.root (a.thermal (by norm_num)))
    (Rotation.away_disjoint p) l m i k (Supported.of_local l A) (Supported.of_local m B)
    (exp_pos (-(α/4)*n)) (fun x y u v => a.bond_decay h (w x y) (p _ u _ v))
  exact z.trans (mul_le_mul (mul_le_mul_of_nonneg_left (embed_norm _ _) (by positivity))
    (embed_norm _ _) (norm_nonneg _) (by positivity))

end Magnets.Lee
