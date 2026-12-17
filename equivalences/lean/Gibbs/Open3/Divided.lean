import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith

/-!
# Transferring the endpoint estimate to many weak side fields

Dividing out one small value amplifies the lower bound at the endpoint
while preserving an upper bound on the outer circle. We track the other
sampled values by their minimum spacing, without taking logarithms at zeros.
-/
noncomputable section
open Real Metric Filter Finset
open scoped Topology Classical
namespace Gibbs.Open3.Interpolation
variable {f : ℂ → ℂ} {K Y B M D A L Γ δ x y : ℝ} {z : ℂ} {I : Finset ℝ} {n : ℕ}

def remove (K x : ℝ) (f : ℂ → ℂ) (z : ℂ) := ((2*K:ℝ):ℂ) * dslope f (x:ℂ) z

lemma remove_norm (k : 0 < K) (j : (x:ℂ) ≠ z) :
    ‖remove K x f z‖ * ‖z-x‖ = 2*K * ‖f z-f x‖ := by
  rw [remove,norm_mul,Complex.norm_of_nonneg (by positivity : 0 ≤ 2*K),
    dslope_of_ne _ j.symm,slope_def_module,norm_smul,norm_inv]
  have u : ‖z-x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr j.symm)
  field_simp

lemma remove_bound (k : 0 < K) (l : |x| ≤ K/4) (e : ‖z‖ = 3*K)
    (h : ‖f z‖ ≤ M) (a : ‖f x‖ ≤ M/8) : ‖remove K x f z‖ ≤ M := by
  have q : ‖(x:ℂ)‖ ≤ K/4 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using l
  have b : 11*K/4 ≤ ‖z-x‖ := by linarith [norm_sub_norm_le z (x:ℂ)]
  have p : 0 < ‖z-x‖ := by linarith
  have i : (x:ℂ) ≠ z := (sub_ne_zero.mp (norm_pos_iff.mp p)).symm
  rw [← mul_le_mul_iff_left₀ p,remove_norm k i]
  have r : ‖f z-f x‖ ≤ 9*M/8 := (norm_sub_le ..).trans (by linarith)
  have m := (norm_nonneg _).trans h
  nlinarith [mul_le_mul_of_nonneg_left r k.le,mul_le_mul_of_nonneg_left b m]

lemma remove_lower (k : 0 < K) (l : |x| ≤ K/4)
    (h : Y ≤ ‖f K‖) (a : ‖f x‖ ≤ Y/8) :
    4/3*Y ≤ ‖remove K x f K‖ := by
  have q : ‖(x:ℂ)‖ ≤ K/4 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using l
  have j : ‖(K:ℂ)‖ = K := Complex.norm_of_nonneg k.le
  have i : (x:ℂ) ≠ K := fun e => by rw [e,j] at q;linarith
  have p : 0 < ‖(K:ℂ)-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr i.symm)
  have b : ‖(K:ℂ)-x‖ ≤ 5*K/4 := (norm_sub_le ..).trans (by linarith)
  rw [← mul_le_mul_iff_left₀ p,remove_norm k i]
  have r : 7*Y/8 ≤ ‖f K-f x‖ := by linarith [norm_sub_norm_le (f K) (f x)]
  have m : 0 ≤ Y := by linarith [norm_nonneg (f x)]
  nlinarith [mul_le_mul_of_nonneg_left r k.le,mul_le_mul_of_nonneg_left b m]

lemma remove_small (k : 0 < K) (p : 0 < δ) (q : 4*K ≤ δ*D)
    (i : δ ≤ |y-x|) (a : ‖f x‖ ≤ B) (b : ‖f y‖ ≤ B) :
    ‖remove K x f y‖ ≤ B*D := by
  have l : δ ≤ ‖(y:ℂ)-x‖ := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact i
  have t := p.trans_le l
  have v := (sub_ne_zero.mp (norm_pos_iff.mp t)).symm
  rw [← mul_le_mul_iff_left₀ t,remove_norm k v]
  have h := (norm_nonneg _).trans a
  have j : 0 < D := pos_of_mul_pos_right ((by positivity : 0 < 4*K).trans_le q) p.le
  have w : ‖f y-f x‖ ≤ 2*B := (norm_sub_le ..).trans (by linarith)
  calc
    _ ≤ 2*K*(2*B) := mul_le_mul_of_nonneg_left w (by positivity)
    _ = B*(4*K) := by ring
    _ ≤ B*(δ*D) := mul_le_mul_of_nonneg_left q h
    _ = B*D*δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left l (mul_nonneg h j.le)

lemma remove_diff (k : 0 < K) (l : |x| ≤ K/4)
    (h : DifferentiableOn ℂ f (closedBall 0 (3*K))) :
    DifferentiableOn ℂ (remove K x f) (closedBall 0 (3*K)) := by
  have i : (x:ℂ) ∈ ball (0:ℂ) (3*K) := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]
    linarith
  exact ((Complex.differentiableOn_dslope (closedBall_mem_nhds_of_mem i)).mpr h).const_mul _

lemma at_endpoint (k : 0 < K) (h : DifferentiableOn ℂ f (closedBall 0 (3*K)))
    (a : ∀ z : ℂ, ‖z‖ = 3*K → ‖f z‖ ≤ M) : ‖f K‖ ≤ M := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (h.diffContOnCl_ball Set.Subset.rfl) (fun z i => a z (by
      simpa using mem_sphere_iff_norm.mp (frontier_ball_subset_sphere i))) (subset_closure ?_)
  rw [mem_ball_zero_iff,Complex.norm_of_nonneg k.le]
  linarith

end Gibbs.Open3.Interpolation
