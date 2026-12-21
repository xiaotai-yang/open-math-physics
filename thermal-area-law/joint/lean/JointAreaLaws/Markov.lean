import JointAreaLaws.Regularize
import JointAreaLaws.Horizontal

/-!
The global conditional mutual information bound, including the high
temperature ceiling, with the same excess term as the mutual information law.
-/
noncomputable section
namespace JointAreaLaws
open Matrix Gibbs CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder Topology

theorem tail_nonneg {b y C : ℝ} (hy : 1 ≤ y) (n : ℕ) (t : ℝ) :
    0 ≤ tailBudget n C b y t := by
  unfold tailBudget
  have hp := zero_lt_one.trans_le hy
  exact div_nonneg (by linarith [Real.add_one_le_exp (C*b*y*|t|)]) (by positivity)

namespace Box.Window
variable {D d R r : ℕ} {Λ : Box D d} {b y T L : ℝ}

theorem vertical_one (W : Λ.Window R b) (ρ : State Λ.Config) (hp : ρ.mat.PosDef)
    (t : ℝ) : ‖W.witness ρ (1+t*Complex.I)‖ ≤ 1 := by
  apply (W.ell_right ρ hp t _).trans
  have he : (1+t*Complex.I).re = 1 := by simp
  have h := (unitBall_iff _ _).mp (cp_ball W.H.σ (zero_le_one.trans_eq he.symm))
  rwa [he,sx_one] at h

theorem witness_front (W : Λ.Window R b) (ρ : State Λ.Config) (hp : ρ.mat.PosDef)
    (hr : 1 ≤ R) (hb : 0 < b) (hy : 1 ≤ y) (hd : R < r) (gap : Λ.Gap W.A W.C r)
    (hL : volumeCost D R ≤ L) (hK : 2*areaCost D d R ≤ L)
    (z : ℂ) (hz : z ∈ frontier (rect T)) :
    ‖W.witness ρ z‖ ≤ exp (L * Λ.boundary W.A * tailBudget (steps R r) (velocity D d R) b y z.im
      + if |z.im| = T then L * Λ.boundary W.A * scale b else 0) := by
  let a := (Λ.boundary W.A:ℝ)
  let g := tailBudget (steps R r) (velocity D d R) b y z.im
  let K := exp (L*a*g)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hg : 0 ≤ g := tail_nonneg hy _ _
  have hl := zero_le_one.trans ((volume_one D R).trans hL)
  have hk : 1 ≤ K := one_le_exp_iff.mpr (by positivity)
  have ho (f : TestFn Λ) (hf : W.Ordered f) :
      ‖f (cp W.H.σ (z.im*Complex.I))‖ ≤ K := by
    apply (ordered_locality W.H hr hb gap hd z.im hy f hf).trans
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL ha) hg
  have hbase : K ≤ exp (L*a*g + if |z.im| = T then L*a*scale b else 0) := by
    apply exp_le_exp.mpr
    have := scale_nonneg hb.le
    split <;> simp [show 0 ≤ L*a*scale b by positivity]
  obtain ⟨hmem,hedge⟩ := rect_frontier hz
  by_cases h0 : z.re = 0
  · have e : z = z.im*Complex.I := by simpa [h0] using (Complex.re_add_im z).symm
    conv_lhs => rw [e]
    exact (ho _ (W.ell_ordered ρ hp z.im)).trans hbase
  by_cases h1 : z.re = 1
  · have e : z = 1+z.im*Complex.I := by simpa [h1] using (Complex.re_add_im z).symm
    conv_lhs => rw [e]
    exact (W.vertical_one ρ hp z.im).trans (hk.trans hbase)
  have he := (hedge.resolve_left h0).resolve_left h1
  rw [if_pos he,Real.exp_add]
  apply (W.witness_horizontal ρ hp z (lt_of_le_of_ne hmem.1 (Ne.symm h0)) hmem.2.1 hk ho hr hb).trans
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK ha) (scale_nonneg hb.le))) (exp_pos _).le

end Box.Window

open Box.Window in
theorem rectangle_law : RectangleLaw := by
  intro D d R hr
  let C := velocity D (max d 1) R
  let L := max (volumeCost D R) (2*areaCost D d R)
  refine ⟨C,L,velocity_pos _ _ (le_max_right _ _),
    lt_of_lt_of_le (zero_lt_one.trans_le (volume_one D R)) (le_max_left _ _),?_⟩
  intro b hb Λ H A Z r _ gap hd ρ T y δ _ hy hδ
  let W := Box.window H A Z gap hd 0
  have ht := Λ.slope_limit ρ H.σ A Z
  obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds
    (show Λ.cmi ρ A Z - ρ.entropy H.σ - δ < Λ.cmi ρ A Z - ρ.entropy H.σ by linarith))).exists
  let τ := regular ρ n
  have hp := regular_pd ρ n
  refine ⟨W.witness τ,W.slopeValue τ,W.witness_diff τ hp,W.witness_zero τ hp,
    W.witness_deriv τ hp,?_,?_⟩
  · rw [W.slope_value]
    exact (sub_le_iff_le_add.mp hn.le)
  · unfold C
    rw [max_eq_left Λ.size_pos]
    exact fun z hz => W.witness_front τ hp hr hb hy hd gap (le_max_left _ _) (le_max_right _ _) z hz

/-- Theorem 2, for all input states. -/
theorem conditional_mutual_information : ConditionalInformationLaw :=
  conditional_of_rectangle rectangle_law mutual_information

end JointAreaLaws
