import JointAreaLaws.Replica.Trace
import JointAreaLaws.ComplexStrip

/-! Complex interpolation for the alternating trace. Its value at real temperature is tiny after an exponential number of copies in the slab width. -/
noncomputable section
namespace JointAreaLaws.Replica
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Complex.HadamardThreeLines
open scoped Topology ComplexOrder MatrixOrder

variable {I X Y : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty X] [Nonempty Y]
  {k u : ℕ} {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
  [∀ i,Nonempty (W i)] {b : ℝ}

theorem interpolate (F : Perm I → Op (I → X)) (hh : ∀ σ,(F σ).IsHermitian)
    (hm : ∀ σ,0 ≤ F σ) (hu : 0 < u) (hb : 0 ≤ b)
    (h : ∀ z : ℂ,0 ≤ z.re → ‖characteristic F z‖ ≤
      ((Fintype.card X:ℝ)*exp (2*‖z‖*b)/√(Fintype.card I:ℝ)^(8*u))^Fintype.card I) :
    ‖characteristic F 1‖ ≤
      ((Fintype.card X:ℝ)*exp (4*b/u/u)/(Fintype.card I:ℝ)^3)^Fintype.card I := by
  let d := Fintype.card X
  let r := Fintype.card I
  let Z := (d:ℂ)^r
  have hd : 0 < d := Fintype.card_pos
  have hr : 0 < r := Fintype.card_pos
  have hZ : ‖Z‖ = (d:ℝ)^r := by rw [show Z = _ from rfl,norm_pow,Complex.norm_natCast]
  have hz : 0 < (1:ℂ).re := by simp
  let f (w : ℂ) := characteristic F (tilt 1 u w) / Z
  have hf : DiffContOnCl ℂ f (verticalStrip 0 1) :=
    (((char_diff F hh).div_const Z).comp_differentiableOn (tilt_diff hz u)).diffContOnCl
  have ht (w : ℂ) (hw : 0 ≤ w.re) : ‖f w‖ ≤ (r:ℝ)^r := by
    unfold f;rw [norm_div,hZ,div_le_iff₀ (by positivity)]
    exact characteristic_bound _ hh hm (tilt_pos hz hw)
  have he (w : ℂ) (hw : w.re = 1) :
      ‖f w‖ ≤ (exp (4*b/u)/(r:ℝ)^(4*u))^r := by
    have hp := h (tilt 1 u w) (tilt_pos hz (by linarith))
    have hc : √(Fintype.card I:ℝ)^(8*u) = (r:ℝ)^(4*u) := by
      rw [show 8*u = 2*(4*u) by omega,pow_mul,sq_sqrt (by positivity)]
    rw [hc] at hp
    unfold f
    rw [norm_div,hZ,div_le_iff₀ (by positivity),← mul_pow]
    apply hp.trans
    apply pow_le_pow_left₀ (by positivity)
    rw [div_mul_eq_mul_div,mul_comm _ (d:ℝ)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    have hk := tilt_edge hu hz hw
    rw [norm_one,Complex.one_re,one_pow,mul_one,one_mul] at hk
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk
      (by norm_num : (0:ℝ) ≤ 2)) hb).trans_eq
    ring
  have hθ : (↑((u:ℝ)⁻¹) : ℂ) ∈ verticalClosedStrip 0 1 :=
    ⟨by rw [Complex.ofReal_re];positivity,inv_le_one_of_one_le₀ (by exact_mod_cast hu)⟩
  have hbound : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1) := by
    refine ⟨(r:ℝ)^r,?_⟩
    rintro _ ⟨w,hw,rfl⟩;exact ht w hw.1
  have hq := norm_le_interp_of_mem_verticalClosedStrip₀₁' f hθ hf hbound
    (fun w hw => ht w (le_of_eq (Eq.symm (show w.re = 0 from hw)))) he
  rw [Complex.ofReal_re] at hq
  have hi := hq.trans (interpolate_numbers hu r hr (4*b/u))
  unfold f at hi
  rw [tilt_at hu hz,norm_div,hZ,div_le_iff₀ (by positivity),← mul_pow,
    div_mul_eq_mul_div,mul_comm _ (d:ℝ)] at hi
  exact hi

theorem small {H : Energy (X × Y)} {M : Op (Space X Y W)}
    (hs : Net.LocalSum M b) (hc : ‖M‖ ≤ b) (h : 0 ≤ leftOp _ (Layer W) H.mat + M)
    (hu : 0 < u) (hk : 8*u+1 ≤ k)
    (hh : ∀ σ : Perm I,(generator H M σ).IsHermitian)
    (hm : ∀ σ : Perm I,0 ≤ generator H M σ)
    (hi : 2*(Fintype.card (Space X Y W):ℝ)*exp (4*b/u/u) ≤ Fintype.card I) :
    ‖characteristic (generator H M (I := I)) 1‖ ≤ 1/2 := by
  have hr : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have he (z : ℂ) (hz : 0 ≤ z.re) : ‖characteristic (generator H M (I := I)) z‖ ≤
      ((Fintype.card (Space X Y W):ℝ) * exp (2*‖z‖*b) / √(Fintype.card I:ℝ)^(8*u))^Fintype.card I := by
    apply (sharp I H hs hc h (j := k-1) (by omega) z hz).trans
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_right₀ (one_le_sqrt.mpr hr) (by omega))) _
  apply (interpolate _ hh hm hu hs.nonneg he).trans
  apply le_trans _ (pow_le_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (Fintype.card_pos (α := I)).ne')
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith [le_self_pow₀ hr (by decide : (3:ℕ) ≠ 0)]


end JointAreaLaws.Replica
