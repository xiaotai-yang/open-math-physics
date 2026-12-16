import Gibbs.Continuation.Increments

/-! # High-order equality is preserved by dividing two nonvanishing functions -/
noncomputable section
open Real Filter Metric Set
open scoped Topology
namespace Gibbs.Continuation
variable {K δ a t R r B C q : ℝ} {w z : ℂ} {f g h : ℂ → ℂ} {m n : ℕ}
theorem quotient {u v : ℂ → ℂ} (x : Vanishes m (fun z => f z - g z))
    (y : Vanishes m (fun z => u z - v z)) (a : ContinuousAt g 0)
    (b : ContinuousAt u 0) (c : ContinuousAt v 0) (d : u 0 ≠ 0) (e : v 0 ≠ 0) :
    Vanishes m (fun z => f z / u z - g z / v z) := by
  obtain ⟨H,i,j⟩ := x
  obtain ⟨T,l,r⟩ := y
  refine ⟨fun z => (H z * v z - g z * T z) / (u z * v z),
    ((i.mul c).sub (a.mul l)).div (b.mul c) (mul_ne_zero d e),?_⟩
  filter_upwards [j,r,b.eventually_ne d,c.eventually_ne e] with z s t p q
  rw [div_sub_div _ _ p q,← mul_div_assoc,mul_sub,← mul_assoc,← s,
    mul_left_comm (activity z ^ m),← t]
  congr 1
  ring

end Gibbs.Continuation
