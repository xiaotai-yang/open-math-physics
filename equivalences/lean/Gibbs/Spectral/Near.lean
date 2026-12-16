import Gibbs.Spectral.Gap
import Gibbs.Propagation.Trajectory

/-!
# Short-time influence in the KMS form

Detailed balance holds separately for each seed. Move the seed to whichever
test is farther away. One exponential pays for summation over all sites.
-/
noncomputable section
open Matrix Real Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs

variable {d R r : ℕ} {J t a B u : ℝ} {X Y : Region d} {S : Sample d}

lemma Apart.radii (e : Apart r X Y) (h : X.Nonempty) (k : Y.Nonempty) (i : Site d) :
    r ≤ radius h i + radius k i := by
  obtain ⟨x,hx,p⟩ := radius_spec h i
  obtain ⟨y,hy,q⟩ := radius_spec k i
  exact (not_le.mp (fun l => e x hx y hy ((p.trans q.symm).mono l))).le

lemma Apart.either (e : Apart r X Y) (h : X.Nonempty) (k : Y.Nonempty) (i : Site d)
    (ha : 0 ≤ a) (hb : 0 ≤ B)
    (p : u ≤ B * decay a h i) (q : u ≤ B * decay a k i) :
    u ≤ B * exp (-(a/4)*r) * decay (a/4) h i := by
  have g : (r:ℝ) ≤ (radius h i:ℝ) + radius k i := by exact_mod_cast e.radii h k i
  rw [decay,mul_assoc,← exp_add]
  rcases le_total (radius k i) (radius h i) with v|v
  · refine p.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hb)
    have z : (r:ℝ) + radius h i ≤ 4 * radius h i := by
      linarith [Nat.cast_le (α := ℝ) |>.mpr v, Nat.cast_nonneg (α := ℝ) (radius h i)]
    linarith [mul_le_mul_of_nonneg_left z ha]
  · refine q.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hb)
    have z : (r:ℝ) + radius h i ≤ 4 * radius k i := by
      linarith [Nat.cast_le (α := ℝ) |>.mpr v, Nat.cast_nonneg (α := ℝ) (radius k i)]
    linarith [mul_le_mul_of_nonneg_left z ha]

lemma Sample.seed_balance (S : Sample d) (x : S.sites) (e : Axis) (A B : Op S.Space) :
    S.energy.form A (S.atSeed x e B) = S.energy.form (S.atSeed x e A) B := by
  exact congrArg (fun z => z / (S.energy.Z:ℂ))
    (CKG.single_balance S.energy (onsite_hermitian S.sites (x,e)) A B)

lemma Kinetics.cross_seed (k : Kinetics d R J)
    (hr : RangeOn S.sites S.D R) (hj : Incident S.sites S.D J)
    (h : X.Nonempty) (j : Y.Nonempty) (e : Apart r X Y)
    (i : X ⊆ S.sites) (l : Y ⊆ S.sites) (A : Op (Bits X)) (O : Op (Bits Y))
    (ht : 0 ≤ t) (x : S.sites) (b : Axis) :
    ‖S.energy.form (localOp i A) (S.atSeed x b (flow S.sampler t (localOp l O)))‖ ≤
      (8*k.W*‖A‖*‖O‖*exp (4*k.M*t)) * exp (-(k.a/4)*r) * decay (k.a/4) h x.val := by
  have hw := k.W_pos
  apply e.either h j _ k.a_pos.le (by positivity)
  · rw [S.seed_balance]
    have p := k.action S hr hj (by positivity) (localized_initial k.a h i A) x b
    have q := (CKG.flow_bound S.energy (onsite S.sites) ht (localOp l O)).trans
      (mul_le_mul_of_nonneg_left (localOp_norm l O) zero_le_two)
    refine (S.energy.form_bound _ _).trans ((mul_le_mul p q (norm_nonneg _)
      ((norm_nonneg _).trans p)).trans ?_)
    have hm := k.M_pos
    have w : 4 ≤ 8*exp (4*k.M*t) := by linarith [one_le_exp (by positivity : 0 ≤ 4*k.M*t)]
    have := decay_pos k.a h x.val
    exact (show _ = 4*(k.W*‖A‖*‖O‖*decay k.a h x.val) by ring).le.trans
      ((mul_le_mul_of_nonneg_right w (by positivity)).trans (le_of_eq (by ring)))
  · have p := k.action S hr hj (by positivity) (k.propagate S hr hj j l O ht) x b
    refine (S.energy.form_bound _ _).trans ((mul_le_mul (localOp_norm i A) p
      (norm_nonneg _) (norm_nonneg A)).trans (le_of_eq ?_))
    ring

end Gibbs
