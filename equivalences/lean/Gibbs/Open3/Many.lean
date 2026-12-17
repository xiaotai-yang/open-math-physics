import Gibbs.Open3.FieldOrders
import Gibbs.Open3.Exhaust

/-!
# Many physical zeros at each successful real side parameter

The multiset is in the rescaled parameter. Its image, with the very same
cardinality, gives exactly the physical field zeros in the chart image.
-/
noncomputable section
open Real Filter
open scoped Classical Topology
namespace Gibbs.Open3
variable {d n : ℕ} {b Q : ℝ} {z : ℂ} {M : Multiset ℂ}
open Slab Zeros
namespace Construction
variable (s : Construction d)

def tubeSum (n : ℕ) := 4 * s.gain n
def countLow := Zeros.lower s.g.e.K growth / 4
def countHigh := Zeros.upper growth / 4

lemma countLow_pos : 0 < s.countLow := div_pos (lower_pos ..) (by norm_num)
lemma countHigh_pos : 0 < countHigh := div_pos (upper_pos growth_ge) (by norm_num)

def Counted (n : ℕ) (b : ℝ) : Prop :=
  ∃ M : Multiset ℂ, Records (fun z => s.partitionAt n z b) M ∧
    CountsOn (s.fieldPartition n b) (s.image n) (M.map (s.coordinate n)) ∧
    (∀ z ∈ M, s.Hit n b z) ∧
    s.countLow * s.tubeSum n ≤ M.card ∧ (M.card:ℝ) ≤ countHigh * s.tubeSum n

lemma bounds (v : (pitch s.g.e.T:ℝ) ≤ height n) (t : s.Compared n)
    (j : |b| ≤ 1) (k : |b| ≤ s.ε/2) (w : s.High n b) :
    Zeros.Bounds (fun z => s.normalized n z b) (s.loss n) (-(s.loss n))
      (growth*s.gain n) (s.gain n) := by
  obtain ⟨Γ,a⟩ := t
  have q := a.pressure (s.linear n)
  refine ⟨q.path_diff b j,q.base b j,q.small b j,?_,w,?_⟩
  · intro z i
    exact q.large b j z (mem_ball_zero_iff.mpr (by rw [i];norm_num [rim]))
  intro z i e
  have u : ‖z‖ ≤ 5 := by linarith
  have h : s.partitionAt n z b = 0 := (div_eq_zero_iff.mp e).resolve_right
    (a.nonzero z (mem_ball_zero_iff.mpr (by linarith)))
  exact (s.away v (k.trans (by linarith [s.ready.pos])) u h).trans_le
    (Complex.abs_im_le_norm _)

theorem count_at_high :
    ∀ᶠ n in atTop, ∀ b : ℝ, |b| ≤ 1 → |b| ≤ s.ε/2 → s.High n b → s.Counted n b := by
  let Q := 2 * cost s.g.e.K (2*growth)
  filter_upwards [s.pitch_eventually,s.chart,s.dominates Q,s.hits] with n v c t u
  intro b j k w
  have a := s.bounds v t.2 j k w
  have l := t.2.choose_spec.error_pos
  have p : 0 ≤ Q := by unfold Q;linarith [cost_two s.g.e.K (2*growth)]
  obtain ⟨M,r,x,y⟩ := a.count growth_ge l
    ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_right p (height_one n)) l.le).trans_lt t.1)
  have g := s.physical_records t.2 j r
  refine ⟨M,g,s.transfer_orders c g,fun z i => u b k z
    ((g.inside z i).trans (by norm_num)) (g.zero i),?_,?_⟩
  · unfold countLow tubeSum
    linarith
  unfold countHigh tubeSum
  linarith

theorem small_count :
    ∀ᶠ n in atTop, ∃ b : ℝ, |b| ≤ 1/height n ∧ s.Counted n b := by
  filter_upwards [s.count_at_high,s.small_side,eventually_small 1 (half_pos s.ready.pos)]
    with n h u k
  obtain ⟨b,i,w⟩ := u
  exact ⟨b,i,h b (i.trans (by simpa using one_div_le_one_div_of_le zero_lt_one (height_one n)))
    (i.trans k) w⟩

end Construction
end Gibbs.Open3
