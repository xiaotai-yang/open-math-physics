import JointAreaLaws.Rates.Accuracy

/-! A grid of quadratic degree suffices in both regimes. Restricting the disk radius for bounded time avoids a spurious accuracy factor. -/
noncomputable section
namespace JointAreaLaws.Rates
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace Plan
variable (a : Plan) {z : ℂ} {b D : ℝ}

theorem upos : (0:ℝ) < a.u := by linarith [a.wideR]
theorem lpos : (0:ℝ) < a.L := by linarith [a.largeR]

theorem degree_pos : 0 < a.degree := by
  exact_mod_cast (show (0:ℝ)<a.degree by linarith [a.prec_deg,a.prec_min])

def dt := (a.ticks:ℝ)⁻¹
def slice (z : ℂ) := (a.dt:ℂ)*z
def disk (b : ℝ) := min 1 ((a.u:ℝ)/b)

theorem dt_pos : 0 < a.dt := inv_pos.mpr (by exact_mod_cast a.tick_pos)
theorem unit_time : a.ticks*a.dt = (1:ℝ) := mul_inv_cancel₀ (show (a.ticks:ℝ) ≠ 0 by
  have := a.tick_pos;positivity)

theorem slice_re (z : ℂ) : (a.slice z).re = a.dt*z.re := by simp [slice,Complex.mul_re]
theorem slice_sum (z : ℂ) : a.ticks * (a.slice z).re = z.re := by
  rw [slice_re,← mul_assoc,unit_time,one_mul]
theorem slice_eq (z : ℂ) : (a.ticks:ℂ)*a.slice z = z := by
  rw [slice,← mul_assoc,← Complex.ofReal_natCast,← Complex.ofReal_mul,unit_time,
    Complex.ofReal_one,one_mul]
theorem slice_norm (z : ℂ) : a.ticks*‖a.slice z‖ = ‖z‖ := by
  rw [slice,norm_mul,Complex.norm_real,Real.norm_of_nonneg a.dt_pos.le,
    ← mul_assoc,unit_time,one_mul]

def Accept (D : ℝ) (z : ℂ) :=
  0 < D ∧ 1/4 ≤ z.re ∧ Sampling.gap D z ≤ 32*(a.L:ℝ)^2*a.u ∧
    Sampling.gap D z*((a.u:ℝ)+a.p) ≤ 64*(a.L:ℝ)^2*a.u^2

theorem sample_grid (h : a.Accept D z) :
    Field.Grid a.dt D (a.dt*(3*D)) a.gridError z a.degree := by
  obtain ⟨hD,hz,hg,hh⟩ := h
  have hn : 0 < z.re := by linarith
  refine ⟨a.dt_pos.le,hD,hn,a.degree_pos,?_,by unfold gridError;linarith [a.prec_deg,a.prec_min],le_rfl⟩
  let g := Sampling.gap D z
  have hp : 0 ≤ g := le_trans zero_le_one (Sampling.gap_one hD hn)
  have h₁ : g*a.gridError ≤ 3200*(a.L:ℝ)^3*a.u^2 := by
    rw [gridError,prec,Nat.cast_mul,Nat.cast_add]
    exact le_trans (le_of_eq (by ring : g*(50*(a.L*(a.u+(a.p:ℝ)))) =
      50*a.L*(g*(a.u+(a.p:ℝ))))) ((mul_le_mul_of_nonneg_left hh
        (by positivity : (0:ℝ) ≤ 50*a.L)).trans_eq (by ring))
  have h₂ : g*g ≤ 1024*(a.L:ℝ)^4*a.u^2 :=
    (mul_self_le_mul_self hp hg).trans_eq (by ring)
  have h₃ := pow_le_pow_right₀ (by linarith [a.largeR] : (1:ℝ) ≤ a.L) (show 3 ≤ 4 by decide)
  have h₄ : (4224:ℝ) ≤ (a.L:ℝ)^2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) a.largeR 2)
  change g*(a.gridError+g) ≤ _
  rw [degree,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  have hl : 4224*(a.L:ℝ)^4*a.u^2 ≤ (a.L:ℝ)^6*a.u^2 :=
    by linarith [mul_le_mul_of_nonneg_right h₄ (by positivity : (0:ℝ) ≤ (a.L:ℝ)^4*a.u^2)]
  linarith [mul_le_mul_of_nonneg_right h₃ (sq_nonneg (a.u:ℝ))]

theorem gap_le (hD : 0 < D) (hz : 1/4 ≤ z.re) :
    Sampling.gap D z ≤ 4*(‖z‖^2/D+D) := by
  have hd : 0 < z.re := by linarith
  rw [Sampling.gap]
  apply le_trans (div_le_div_of_nonneg_left (by positivity)
    (by positivity : 0 < (1:ℝ)/4*D) (mul_le_mul_of_nonneg_right hz hD.le))
  exact le_of_eq (by field_simp)

theorem fast_grid (hb : 0 < b) (hbu : b ≤ (a.u:ℝ)^2) (hpu : b*a.p ≤ (a.u:ℝ)^3)
    (hz : 1/4 ≤ z.re) (hw : ‖z‖ ≤ a.L) : a.Accept (a.disk b) z := by
  have hu := a.upos
  have hd : 0 < a.disk b := by unfold disk;positivity
  have hl : 1 ≤ (a.L:ℝ)^2 := one_le_pow₀ (by linarith [a.largeR])
  have hi : ‖z‖^2/a.disk b ≤ (a.L:ℝ)^2*(1+b/a.u) := by
    apply le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw 2) hd.le)
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold disk
    rcases le_total (1:ℝ) (a.u/b:ℝ) with he|he
    · rw [min_eq_left he,inv_one];exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right he,inv_div];linarith
  have hgap : Sampling.gap (a.disk b) z ≤ 4*((a.L:ℝ)^2*(2+b/a.u)) := by
    apply (gap_le hd hz).trans
    have ht : a.disk b ≤ 1 := min_le_left _ _
    linarith
  have hm : b/a.u ≤ a.u := (div_le_iff₀ hu).mpr (by linarith)
  have ht : b/a.u*a.p ≤ (a.u:ℝ)^2 := by rw [div_mul_eq_mul_div,div_le_iff₀ hu];linarith
  refine ⟨hd,hz,hgap.trans ?_, (mul_le_mul_of_nonneg_right hgap (by positivity :
    (0:ℝ) ≤ a.u + (a.p:ℝ))).trans ?_⟩
  · linarith [mul_le_mul_of_nonneg_left (show 2+b/a.u ≤ 8*a.u by linarith [a.wideR])
      (sq_nonneg (a.L:ℝ))]
  have hv : (2+b/a.u)*(a.u+(a.p:ℝ)) ≤ 16*(a.u:ℝ)^2 := by
    nlinarith [a.wideR,a.accR,mul_le_mul_of_nonneg_right hm hu.le]
  linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg (a.L:ℝ))]

theorem long_grid (hb : 1 ≤ b) (hp : a.p ≤ a.u) (hz : 1/4 ≤ z.re)
    (hw : ‖z‖^2*b ≤ 4*(a.u:ℝ)^2) : a.Accept (a.u/b:ℝ) z := by
  have hu := a.upos
  have h0 : 0 < b := by linarith
  have hd : 0 < (a.u/b:ℝ) := by positivity
  have hl : 1 ≤ (a.L:ℝ)^2 := one_le_pow₀ (by linarith [a.largeR])
  have hg := gap_le hd hz
  rw [div_div_eq_mul_div] at hg
  have he : ‖z‖^2*b / a.u ≤ 4*a.u := (div_le_iff₀ hu).mpr (by linarith)
  have ht : Sampling.gap (a.u/b:ℝ) z ≤ 32*(a.L:ℝ)^2*a.u := by
    nlinarith [div_le_self hu.le hb]
  refine ⟨hd,hz,ht,?_⟩
  have ha : (a.p:ℝ) ≤ a.u := by exact_mod_cast hp
  exact (mul_le_mul ht (show (a.u:ℝ)+a.p ≤ 2*a.u by linarith)
    (by positivity) (by positivity)).trans_eq (by ring)

end Plan


end JointAreaLaws.Rates
