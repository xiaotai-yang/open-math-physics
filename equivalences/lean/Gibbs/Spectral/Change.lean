import Gibbs.Spectral.Center
import Gibbs.Spectral.Near

/-! # Integrating the short-time estimate -/
noncomputable section
open Matrix Real Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Gibbs
variable {d R r : ℕ} {J t K γ : ℝ} {X Y : Region d} {S : Sample d}

lemma Kinetics.cross_sampler (k : Kinetics d R J)
    (hr : RangeOn S.sites S.D R) (hj : Incident S.sites S.D J)
    (h : X.Nonempty) (j : Y.Nonempty) (e : Apart r X Y)
    (i : X ⊆ S.sites) (l : Y ⊆ S.sites) (A : Op (Bits X)) (O : Op (Bits Y))
    (ht : 0 ≤ t) (u : ∑ x ∈ S.sites, decay (k.a/4) h x ≤ K * X.card) :
    ‖S.energy.observe (localOp i A) (S.sampler (flow S.sampler t (localOp l O)))‖ ≤
      24*k.W*K*X.card*exp (-(k.a/4)*r)*‖A‖*‖O‖ * exp (4*k.M*t) := by
  let P := flow S.sampler t (localOp l O)
  change ‖S.energy.observe (localOp i A) (S.sampler P)‖ ≤ _
  rw [S.sampler_sum]
  simp only [ContinuousLinearMap.sum_apply,map_sum]
  let B := 8*k.W*‖A‖*‖O‖*exp (4*k.M*t) * exp (-(k.a/4)*r)
  refine (sum_by_site _ (fun x => B * decay (k.a/4) h x)
    (k.cross_seed hr hj h j e i l A O ht)).trans ?_
  rw [← mul_sum]
  have := k.W_pos
  have hb : 0 ≤ B := by unfold B; positivity
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u hb) (by norm_num : (0:ℝ) ≤ 3)).trans
    (le_of_eq (by unfold B;ring))

theorem Kinetics.short_time (k : Kinetics d R J)
    (hr : RangeOn S.sites S.D R) (hj : Incident S.sites S.D J)
    (h : X.Nonempty) (j : Y.Nonempty) (e : Apart r X Y)
    (i : X ⊆ S.sites) (l : Y ⊆ S.sites) (A : Op (Bits X)) (O : Op (Bits Y))
    (ht : 0 ≤ t) (hK : 0 ≤ K) (u : ∑ x ∈ S.sites, decay (k.a/4) h x ≤ K * X.card) :
    ‖S.energy.form (localOp i A) (flow S.sampler t (localOp l O)) -
      S.energy.form (localOp i A) (localOp l O)‖ ≤
      24*k.W*K*X.card * exp ((4*k.M+1)*t - (k.a/4)*r) * ‖A‖ * ‖O‖ := by
  have := k.W_pos
  have := k.M_pos
  have p := observed_change S.sampler (S.energy.observe (localOp i A)) (localOp l O)
    (v := 4*k.M) (C := 24*k.W*K*X.card*exp (-(k.a/4)*r)*‖A‖*‖O‖)
    (by positivity) (by positivity) ht (fun _ v => k.cross_sampler hr hj h j e i l A O v u)
  refine p.trans (le_of_eq ?_)
  rw [sub_eq_add_neg,exp_add,neg_mul]
  ring

theorem Kinetics.kms_correlation (k : Kinetics d R J)
    (hr : RangeOn S.sites S.D R) (hj : Incident S.sites S.D J)
    (h : X.Nonempty) (j : Y.Nonempty) (e : Apart r X Y)
    (i : X ⊆ S.sites) (l : Y ⊆ S.sites) (A : Op (Bits X)) (O : Op (Bits Y))
    (ht : 0 ≤ t) (hK : 0 ≤ K) (u : ∑ x ∈ S.sites, decay (k.a/4) h x ≤ K * X.card)
    (g : GapAt S.sampler S.target γ) :
    ‖S.energy.form (localOp i A) (localOp l O) -
      conj (S.target.mean (localOp i A))*S.target.mean (localOp l O)‖ ≤
      (24*k.W*K*X.card * exp ((4*k.M+1)*t - (k.a/4)*r) + 4 * exp (-γ*t)) * ‖A‖ * ‖O‖ := by
  have p := k.short_time hr hj h j e i l A O ht hK u
  have q := GapAt.long_time (S := S) g ht (localOp i A) (localOp l O)
  rw [add_mul,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (S.energy.form (localOp i A)
    (flow S.sampler t (localOp l O))) _).trans (add_le_add ((norm_sub_rev _ _).le.trans p) (q.trans ?_))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (localOp_norm i A) (by positivity))
    (localOp_norm l O) (norm_nonneg _) (by positivity)

end Gibbs
