import Gibbs.Conditioning.Exterior
import Gibbs.Static.Boundary

/-!
# Boundary insensitivity also controls correlations with a remote bath

Use the same separator for the input and for the post-measurement surrogate.
The constants depend on the background bounds and on the chosen aspect.
-/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Gibbs

lemma condition_to_covariance {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : State ι) {A E : Op ι} {b u : ℂ} {x y : ℝ} (he : ‖E‖ ≤ 1)
    (k : ‖ρ.mean (A*E) - ρ.mean E * b‖ ≤ x)
    (p : ‖b - u‖ ≤ y) (q : ‖ρ.mean A - u‖ ≤ y) :
    ‖covariance ρ A E‖ ≤ x + 2*y := by
  have z : ‖b - ρ.mean A‖ ≤ 2*y := by
    rw [two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ u _).trans (add_le_add p ((norm_sub_rev _ _).le.trans q))
  rw [covariance,mul_comm (ρ.mean A),← sub_add_sub_cancel _ (ρ.mean E * b) _, ← mul_sub]
  apply (norm_add_le _ _).trans (add_le_add k ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((ρ.mean_bound E).trans he)).trans z

variable {d R : ℕ} {J : ℝ} {F : Family d}

lemma Boundary.measure_at (b : Boundary F) (l : Bounds F R J) (a : ℕ) :
    ∃ L c K q : ℝ, 0 < L ∧ 0 < c ∧ 0 < K ∧ 0 < q ∧
      ∀ r ≥ R, ∀ S ∈ F, ∀ (I : Region d) (i : I ⊆ S.sites), I.Nonempty → Small I (a*r) →
      ∀ (B : Exterior S.sites (hood S.sites I (3*r))) (E : ExternalOp B),
      E.PosSemidef → ‖E‖ ≤ 1 → Outside (hood S.sites I (3*r)) E → ∀ A : Op (Bits I),
      ‖covariance (B.energy S.energy).gibbs (leftOp S.Space (Bath B.m) (localOp i A)) E‖ ≤
        (L * ((hood S.sites I (3*r)).card:ℝ)^3 * exp (-c*r) + 2*(K*exp (-q*r))) * ‖A‖ := by
  obtain ⟨L,c,hL,hc,k⟩ := l.conditioning
  obtain ⟨K,q,hK,hq,f⟩ := b a
  refine ⟨L,c,K,q,hL,hc,hK,hq,?_⟩
  intro r hr S hS I i n m B E e e' o A
  have z : hood S.sites I r ⊆ hood S.sites I (3*r) := hood_mono (by omega)
  have h := f r S hS I i n m
  obtain ⟨B',p⟩ := k S hS (sub_hood i) z hood_sub n
    (double_hood (by omega : r+(r+R) ≤ 3*r)) (hood_mono hr) B E e e' o
  rw [add_mul,mul_assoc 2]
  have v : ‖(B.energy S.energy).gibbs.mean (leftOp S.Space (Bath B.m) (localOp i A)) -
      S.target.mean (localOp i A)‖ ≤ K * exp (-q*r) * ‖A‖ := by
    have g := h (B.shrink z hood_sub) A
    rw [Exterior.shrink_value] at g
    exact g
  exact condition_to_covariance (B.energy S.energy).gibbs
    (A := leftOp S.Space (Bath B.m) (localOp i A)) (E := E)
    (u := S.target.mean (localOp i A)) (b := B'.value S.energy (localOp i A))
    e' (p A) (h B' A) v

lemma exp_weaken {a b : ℝ} (p : a ≤ b) {r : ℝ} (h : 0 ≤ r) :
    exp (-b*r) ≤ exp (-a*r) :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg p) h)

theorem Boundary.measure (b : Boundary F) (l : Bounds F R J) (a : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ r ≥ R, ∀ S ∈ F, ∀ (I : Region d) (i : I ⊆ S.sites), I.Nonempty → Small I (a*r) →
      ∀ (B : Exterior S.sites (hood S.sites I (3*r))) (E : ExternalOp B),
      E.PosSemidef → ‖E‖ ≤ 1 → Outside (hood S.sites I (3*r)) E → ∀ A : Op (Bits I),
      ‖covariance (B.energy S.energy).gibbs (leftOp S.Space (Bath B.m) (localOp i A)) E‖ ≤
        C * exp (-c*r) * ‖A‖ := by
  obtain ⟨L,c,K,q,hL,hc,hK,hq,k⟩ := b.measure_at l a
  obtain ⟨M,hM,m⟩ := poly_exp (d*3) (show (0:ℝ) ≤ 2*(a+6) by positivity) hc
  refine ⟨L*M + 2*K,min (c/2) q,by positivity,lt_min (by positivity) hq,?_⟩
  intro r hr S hS I i n u B E e e' o A
  refine (k r hr S hS I i n u B E e e' o A).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have z := small_card (small_hood u S.sites (3*r)) (n.mono (sub_hood i))
  have z' : ((hood S.sites I (3*r)).card : ℝ) ≤ (1 + 2*((a:ℝ)+6)*r)^d := by
    rw [add_comm,mul_assoc]
    rw [show 3*r + a*r + 3*r = (a+6)*r by ring] at z
    exact_mod_cast z
  have t := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) z' 3)
    (exp_nonneg (-c*r)))
  rw [← pow_mul] at t
  rw [add_mul, mul_assoc L, mul_assoc L, mul_assoc 2]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((t.trans (m r (by positivity))).trans (mul_le_mul_of_nonneg_left
      (exp_weaken (min_le_left _ _) (by positivity)) hM.le)) hL.le)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (exp_weaken (min_le_right _ _) (by positivity)) hK.le) zero_le_two)

end Gibbs
