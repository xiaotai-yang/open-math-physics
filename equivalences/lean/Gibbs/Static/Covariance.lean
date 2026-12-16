import Gibbs.Static.CutGeometry

/-!
# From one joint marginal to two large observables

A covariance changes by at most three times the joint-marginal error. The
test supports can have arbitrarily many disconnected components.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ℕ} {S : Sample d} {X Y I : Region d} {r s R : ℕ} {δ : ℝ}

lemma covariance_bound (ρ : State ι) (A B : Op ι) :
    ‖covariance ρ A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  rw [covariance, mul_assoc, two_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact add_le_add ((ρ.mean_bound _).trans (norm_mul_le _ _))
    (mul_le_mul (ρ.mean_bound A) (ρ.mean_bound B) (norm_nonneg _) (norm_nonneg _))

lemma covariance_change (ρ τ : State ι) (A B : Op ι)
    (zero : covariance τ A B = 0)
    (p : ‖τ.mean A - ρ.mean A‖ ≤ δ*‖A‖)
    (q : ‖τ.mean B - ρ.mean B‖ ≤ δ*‖B‖)
    (k : ‖τ.mean (A*B) - ρ.mean (A*B)‖ ≤ δ*‖A‖*‖B‖) :
    ‖covariance ρ A B‖ ≤ 3*δ*‖A‖*‖B‖ := by
  have e : covariance ρ A B = (ρ.mean (A*B) - τ.mean (A*B)) +
      (τ.mean A - ρ.mean A) * τ.mean B + ρ.mean A * (τ.mean B - ρ.mean B) := by
    unfold covariance at *
    linear_combination zero
  have p₁ := mul_le_mul p (τ.mean_bound B) (norm_nonneg _) ((norm_nonneg _).trans p)
  have q₁ := mul_le_mul (ρ.mean_bound A) q (norm_nonneg _) (norm_nonneg _)
  rw [norm_sub_rev] at k
  rw [e]
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  rw [norm_mul, norm_mul]
  linarith

lemma covariance_local (ρ : State S.Space) (i : I ⊆ S.sites) (σ : State (Bits I))
    (q : ∀ A, σ.mean A = ρ.mean (localOp i A))
    (u : X ⊆ I) (v : Y ⊆ I) (A : Op (Bits X)) (B : Op (Bits Y)) :
    covariance σ (localOp u A) (localOp v B) =
      covariance ρ (localOp (u.trans i) A) (localOp (v.trans i) B) := by
  rw [covariance, covariance, q, q, q, map_mul, localOp_trans, localOp_trans]

lemma covariance_of_joint (hx : X ⊆ S.sites) (hy : Y ⊆ S.sites)
    (h : RangeOn S.sites S.D R) (a : Apart r X Y) (u : 2*(s+R) ≤ r)
    (b : InsensitiveAt S (X ∪ Y) (union_subset hx hy) s δ) (hd : 0 ≤ δ)
    (A : Op (Bits X)) (B : Op (Bits Y)) :
    ‖covariance S.target (localOp hx A) (localOp hy B)‖ ≤ 3 * δ * ‖A‖ * ‖B‖ := by
  let i := union_subset hx hy
  let x : X ⊆ X ∪ Y := subset_union_left
  let y : Y ⊆ X ∪ Y := subset_union_right
  let q : hood S.sites X (s+R) ⊆ S.sites := hood_sub
  let K := S.sever q
  obtain ⟨ρ,p⟩ := S.target.local_marginal i
  obtain ⟨τ,t⟩ := K.gibbs.local_marginal i
  have c (O : Op (Bits (X ∪ Y))) : ‖τ.mean O - ρ.mean O‖ ≤ δ * ‖O‖ := by
    rw [t,p]
    exact b.physical K (cut_away S h a u) O
  have e : covariance τ (localOp x A) (localOp y B) = 0 := by
    rw [covariance_local (S := S) K.gibbs i τ t]
    exact S.sever_covariance q (sub_hood hx) (right_outside hy a (by omega)) A B
  have j := covariance_local (S := S) S.target i ρ p x y A B
  rw [← j]
  apply (covariance_change ρ τ _ _ e (c _) (c _) ?_).trans
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (localOp_norm x A) (by positivity))
      (localOp_norm y B) (norm_nonneg _) (by positivity)
  · rw [mul_assoc]
    exact (c _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) hd)

end Gibbs
