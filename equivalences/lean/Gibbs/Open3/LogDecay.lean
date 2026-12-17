import Gibbs.Open3.Dial
import Gibbs.Dilute.Packing

/-!
# A finite connected expansion with exponential estimates

Apply Schwarz once per label. The coefficient vanishes as soon as any one
of its labels is switched off. This extracts the product of their radii
without an infinite expansion or any assertion about formal logarithms.
-/
noncomputable section
open Finset Gibbs.Dilute Metric
open scoped Classical
namespace Gibbs.Open3.Gas
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U : Finset α}
  {z p m θ : α → ℝ} {w : Finset α → ℂ}

lemma schwarz {r B : ℝ} {f : ℂ → ℂ} (p : 0 < r) (k : r < 1)
    (e : f 0 = 0) (d : ∀ u : ℂ, ‖u‖ < r⁻¹ → DifferentiableAt ℂ f u)
    (b : ∀ u : ℂ, ‖u‖ < r⁻¹ → ‖f u‖ ≤ B) : ‖f 1‖ ≤ B * r := by
  have i : (1 : ℂ) ∈ Metric.ball 0 r⁻¹ := by
    rw [mem_ball_zero_iff,norm_one,← one_div,one_lt_div p]
    exact k
  have t : DifferentiableOn ℂ f (Metric.ball 0 r⁻¹) :=
    fun _ j => (d _ (mem_ball_zero_iff.mp j)).differentiableWithinAt
  have u : Set.MapsTo f (Metric.ball 0 r⁻¹) (closedBall (f 0) B) := by
    intro y j
    rw [mem_closedBall,e,dist_zero_right]
    exact b _ (mem_ball_zero_iff.mp j)
  simpa only [e,dist_zero_right,norm_one,mul_one,div_inv_eq_mul] using
    Complex.dist_le_div_mul_dist_of_mapsTo_ball t u i

theorem Disk.extract (d : Disk G S z p m θ) (i : T ⊆ S)
    (h : Reduced S T z θ w) (f : Factors G S w) (e : w ∅ = 1) :
    ‖coeff w S‖ ≤ 4^S.card * ∏ y ∈ T, θ y := by
  induction T using Finset.induction_on generalizing w with
  | empty =>
    rw [prod_empty,mul_one]
    exact (d.safe h f e).coarse
  | @insert x T n ih =>
    obtain ⟨a,j⟩ := insert_subset_iff.mp i
    let F := fun u => coeff (dial w x u) S
    have y := d.pos _ a
    have g (u : ℂ) (v : ‖u‖ < (θ x)⁻¹) := d.scale h n f e v
    have t : F 0 = 0 :=
      (g 0 (by rw [norm_zero]; positivity)).vanish a
        (fun _ _ m => by simp [dial,m])
    have b (u : ℂ) (v : ‖u‖ < (θ x)⁻¹) :
        ‖F u‖ ≤ 4^S.card * ∏ y ∈ T, θ y :=
      ih j (h.scale n d.pos d.reserve.nonneg v) (g u v).factors (g u v).unit
    have l (u : ℂ) (v : ‖u‖ < (θ x)⁻¹) : DifferentiableAt ℂ F u :=
      (g u v).diff_coeff (v := dial w x) (fun U _ => dial_diff _ _ U u)
    have q := schwarz y (d.small x a) t l b
    rw [prod_insert n,mul_comm (θ x)]
    simpa only [F,dial_one,mul_assoc] using q

omit [DecidableEq α] in
lemma Disk.shrink (d : Disk G S z p m θ) (i : T ⊆ S) : Disk G T z p m θ :=
  ⟨d.reserve.shrink i,fun _ j => d.pos _ (i j),fun _ j => d.small _ (i j)⟩

lemma reduced (h : Major S w (fun x => z x * θ x)) : Reduced S S z θ w := by
  intro U i
  rw [inter_eq_left.mpr i,← prod_mul_distrib]
  exact h _ i

/-- A single bound applies simultaneously to all restrictions of the label set. -/
theorem Disk.major (d : Disk G S z p m θ) (f : Factors G S w)
    (h : Major S w (fun x => z x * θ x)) (e : w ∅ = 1) :
    Major S (coeff w) (fun x => 4 * θ x) := by
  intro U i
  rw [prod_mul_distrib,prod_const]
  exact (d.shrink i).extract (Subset.refl U) (reduced (h.shrink i)) (f.shrink i) e

theorem Safe.sum (a : Safe G S z p m w) :
    logZ w S = ∑ C ∈ chunks G S, coeff w C := by
  rw [← Mask.reconstruct (logZ w) S,Z]
  symm
  refine sum_subset (filter_subset _ _) fun C i j => ?_
  have u := mem_powerset.mp i
  exact Classical.byContradiction fun n => j (mem_chunks.mpr ⟨u,(a.shrink u).linked n⟩)

end Gibbs.Open3.Gas
