import Gibbs.Propagation.Motion

/-!
# Integrating the motion and truncating the orbit

Both bounds now have the same space-time exponent. A small linear
choice of time will leave exponential decay in the buffer radius.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs

lemma observed_deriv {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Generator ι)
    (F : Op ι →L[ℂ] ℂ) (P : Op ι) (t : ℝ) :
    HasDerivAt (fun u : ℝ => F (flow L u P)) (F (L (flow L t P))) t := by
  exact (F.hasFDerivAt.comp_hasDerivAt (t:ℂ) (orbit_complex_deriv L P t)).comp_ofReal

lemma observed_change {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Generator ι)
    (F : Op ι →L[ℂ] ℂ) (P : Op ι) {v C t : ℝ} (hv : 0 ≤ v) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (b : ∀ u, 0 ≤ u → ‖F (L (flow L u P))‖ ≤ C * exp (v*u)) :
    ‖F (flow L t P) - F P‖ ≤ C * exp ((v+1)*t) := by
  have h (u : ℝ) (hu : u ∈ Set.Icc 0 t) :
      ‖F (L (flow L u P))‖ ≤ C * (exp ((v+1)*u) * (v+1)) := by
    apply (b u hu.1).trans
    apply mul_le_mul_of_nonneg_left _ hC
    apply (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      hu.1)).trans
    exact le_mul_of_one_le_right (exp_nonneg _) (le_add_of_nonneg_left hv)
  have h' := norm_change ht (observed_deriv L F P) (exp_barrier C (v+1)) h
  rw [flow_zero, ContinuousLinearMap.one_apply] at h'
  exact h'.trans (sub_le_self _ (mul_nonneg hC (exp_nonneg _)))

variable {d R r : ℕ} {I : Region d} {S T : Sample d} {J t K : ℝ}

def propagationError (k : Kinetics d R J) (C : ℝ) (I : Region d) (r : ℕ) (t : ℝ) :=
  C * I.card * exp ((4*k.M+1)*t - (k.a/4)*r)

namespace Window
variable (w : Window S T I r)
include w

theorem motion (k : Kinetics d R J) (hr : RangeOn S.sites S.D R)
    (hj : Incident S.sites S.D J) (h : I.Nonempty) (ht : 0 ≤ t) (hK : 0 ≤ K)
    (q : ∑ x ∈ T.sites, decay (k.a/2) h x ≤ K * I.card) :
    w.Motion t (propagationError k (24*(k.C+k.W)*K) I r t) := by
  intro E O
  have a := k.C_pos
  have b := k.W_pos
  have hh := k.M_pos
  let B := 24 * (k.C + k.W) * K * I.card * exp (-(k.a/4)*r) * ‖O‖
  have m := observed_change T.sampler (w.functional E) (localOp w.test_sub O)
    (v := 4*k.M) (by positivity) (C := B) (by unfold B; positivity) ht (by
      intro u hu
      have l := k.propagate T (w.range hr) (w.incident hj) h w.test_sub O hu
      apply (w.generator_change k hr hj h E (w.orbit_bound k O hu) l q).trans
      exact le_of_eq (by unfold B; ring))
  rw [w.functional_apply, w.functional_apply, localOp_trans] at m
  apply m.trans
  unfold B propagationError
  rw [sub_eq_add_neg, exp_add, neg_mul]
  exact le_of_eq (by ring)

theorem truncation (k : Kinetics d R J) (hr : RangeOn S.sites S.D R)
    (hj : Incident S.sites S.D J) (h : I.Nonempty) (ht : 0 ≤ t) (hK : 0 ≤ K)
    (q : ∀ {A : Op T.Space} {B : ℝ}, 0 ≤ B → Localized k.a h B A →
      ∃ O : Op (Bits (hood T.sites I r)),
        ‖A - localOp hood_sub O‖ ≤ K * I.card * exp (-(k.a/2)*r) * B) :
    w.Truncates t (propagationError k (8*K) I r t) := by
  intro O
  have l := k.propagate T (w.range hr) (w.incident hj) h w.test_sub O ht
  obtain ⟨P,e⟩ := q (by positivity) l
  refine ⟨localOp (show hood T.sites I r ⊆ hood S.sites I r from w.clipped.le) P,?_⟩
  rw [localOp_trans]
  apply e.trans
  have m := k.a_pos
  rw [propagationError]
  calc
    _ = 8 * K * I.card * exp (4*k.M*t - (k.a/2)*r) * ‖O‖ := by
      rw [sub_eq_add_neg, exp_add, neg_mul]
      ring
    _ ≤ _ := by
      gcongr 8 * K * I.card * exp ?_ * ‖O‖
      linarith [mul_nonneg m.le (Nat.cast_nonneg r : (0:ℝ) ≤ r)]

end Window
end Gibbs
