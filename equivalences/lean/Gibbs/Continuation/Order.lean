import Gibbs.Continuation.Tube

/-! # Vanishing to a given order in the field activity -/
noncomputable section
open Real Filter Metric Set
open scoped Topology
namespace Gibbs.Continuation
variable {K δ a t R r B C q : ℝ} {w z : ℂ} {f g h : ℂ → ℂ} {m n : ℕ}
def activity (z : ℂ) := Complex.exp (-z)-1
@[simp] lemma activity_zero : activity 0 = 0 := by simp [activity]
lemma activity_diff (z : ℂ) : DifferentiableAt ℂ activity z := by
  unfold activity
  fun_prop

def Vanishes (m : ℕ) (f : ℂ → ℂ) :=
  ∃ h : ℂ → ℂ, ContinuousAt h 0 ∧
    ∀ᶠ z in 𝓝 (0:ℂ), f z = activity z ^ m * h z

lemma Vanishes.at_zero (u : Vanishes m f) (p : 0 < m) : f 0 = 0 := by
  obtain ⟨h,_,e⟩ := u
  simpa [zero_pow p.ne'] using e.self_of_nhds

lemma small_order (d : DifferentiableAt ℂ g 0) (e : g 0 = 0)
    (v : ContinuousAt h 0)
    (w : ∀ᶠ z in 𝓝 (0:ℂ), f z = g z ^ (n+1) * h z) :
    f =o[𝓝 (0:ℂ)] (fun z => z^n) := by
  have u : (fun z => g z ^ n) =O[𝓝 (0:ℂ)] (fun z => z^n) := by
    simpa only [e,sub_zero] using d.isBigO_sub.pow n
  have l : (fun z => g z*h z) =o[𝓝 (0:ℂ)] (fun _ => (1:ℂ)) := by
    apply (Asymptotics.isLittleO_one_iff ℂ).mpr
    simpa only [e,zero_mul] using d.continuousAt.tendsto.mul v.tendsto
  apply (u.mul_isLittleO l).congr'
  · filter_upwards [w] with z hz
    simp only [hz,pow_succ,mul_assoc]
  simp

lemma Vanishes.pull (v : Vanishes (n+1) f) (d : DifferentiableAt ℂ g 0)
    (e : g 0 = 0) : (f ∘ g) =o[𝓝 (0:ℂ)] (fun z => z^n) := by
  obtain ⟨h,k,y⟩ := v
  have t : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [e] using d.continuousAt.tendsto
  refine small_order ((activity_diff _).comp 0 d) (by simp [e])
    (show ContinuousAt (h ∘ g) 0 from ?_) (t.eventually y)
  exact (show ContinuousAt h (g 0) by rwa [e]).comp d.continuousAt

end Gibbs.Continuation
