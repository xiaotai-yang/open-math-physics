import Gibbs.Open3.Many
import Gibbs.Open3.Fixed

/-! # The number of zeros grows as the sum of the tube weights -/
noncomputable section
open Real Filter
open scoped Classical Topology
namespace Gibbs.Open3
variable {d n : ℕ} {b Q : ℝ} {z : ℂ} {M : Multiset ℂ}
open Slab Zeros
namespace Construction
variable (s : Construction d)

lemma tubeSum_eq (n : ℕ) :
    s.tubeSum n = ∑ x ∈ s.mesh n, weight0 s.g.e.T
      ((s.box n).reference ((s.box n).family (s.mesh n)) n s.g)
      (fun u => s.detectors n u 0) s.g.α x := by
  unfold tubeSum gain award
  ring

lemma tubeSum_grows : Tendsto s.tubeSum atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ height_grows
  filter_upwards [s.dominates 1] with n v
  have p := height_one n
  have l := le_mul_of_one_le_right (by linarith : 0 ≤ (height n:ℝ)) (s.loss_ge n)
  unfold tubeSum
  linarith [v.1]

lemma minimum_grows : Tendsto (fun n => s.countLow * s.tubeSum n) atTop atTop :=
  s.tubeSum_grows.const_mul_atTop s.countLow_pos

theorem generic_count :
    ∀ᵐ b : ℝ, |b| ≤ s.radius → s.FixedSide b ∧ ∀ᶠ n in atTop, s.Counted n b := by
  have r : s.radius ≤ 1/4 := min_le_left _ _
  filter_upwards [s.generic,s.generic_high r] with b h j
  intro i
  refine ⟨h i,?_⟩
  filter_upwards [j i,s.count_at_high] with n w k
  exact k b (i.trans (r.trans (by norm_num))) (i.trans (min_le_right _ _)) w

/-- The multiset in the physical field coordinate has the same bounds and
every one of its roots witnesses the specified order of magnitude. -/
theorem Counted.physical {s : Construction d} (a : s.Counted n b) :
    ∃ R : Multiset ℂ, CountsOn (s.fieldPartition n b) (s.image n) R ∧
      (∀ w ∈ R, Witness (s.center n b 0) (s.wires n).paths w ∧ s.rate n ‖w‖ ∧ s.rate n |w.im|) ∧
      s.countLow * s.tubeSum n ≤ R.card ∧ (R.card:ℝ) ≤ countHigh * s.tubeSum n := by
  obtain ⟨M,_,v,t,l,u⟩ := a
  refine ⟨_,v,?_,by rwa [Multiset.card_map],by rwa [Multiset.card_map]⟩
  intro w i
  obtain ⟨z,j,rfl⟩ := Multiset.mem_map.mp i
  exact ⟨(t z j).fixed,(t z j).norm_rate,(t z j).im_rate⟩

end Construction

/-- Both the shrinking real side and the almost-everywhere fixed real
side versions, with common constants in the multiplicity estimates. -/
theorem multiplicities (hd : 3 ≤ d) :
    ∃ s : Construction d, 0 < s.radius ∧
      Tendsto (fun n => s.countLow * s.tubeSum n) atTop atTop ∧
      (∀ᶠ n in atTop, ∃ b : ℝ, |b| ≤ 1/height n ∧ s.Counted n b) ∧
      (∀ᵐ b : ℝ, |b| ≤ s.radius → s.FixedSide b ∧ ∀ᶠ n in atTop, s.Counted n b) := by
  obtain ⟨s⟩ := construct hd
  exact ⟨s,s.radius_pos,s.minimum_grows,s.small_count,s.generic_count⟩

end Gibbs.Open3
