import Gibbs.Recovery.Quotient

/-!
# From the imaginary parts of the edges to the real part at the midpoint

Test against a fixed Hermitian contraction before applying the maximum
principle. This avoids any kernel integration or boundary smoothness
assumptions beyond the differentiability already available here.
-/
noncomputable section
open Complex Set Filter Topology
namespace Gibbs.Recovery

lemma real_box {q : ℂ → ℂ} {b T : ℝ} (ht : 0 < T)
    (hd : ∀ z : ℂ, z.re ∈ Ioo (0:ℝ) 1 → DifferentiableAt ℂ q z)
    (hc : ∀ z : ℂ, z.re ∈ Icc (0:ℝ) 1 → ContinuousAt q z)
    (hv : ∀ z : ℂ, z.re = 0 ∨ z.re = 1 → (q z).re ≤ b)
    (hh : ∀ z : ℂ, z.re ∈ Icc (0:ℝ) 1 → |z.im| = T → (q z).re ≤ b) :
    (q (1/2)).re ≤ b := by
  let S := Ioo (0:ℝ) 1 ×ℂ Ioo (-T) T
  have hs : closure S = Icc (0:ℝ) 1 ×ℂ Icc (-T) T := by
    rw [closure_reProdIm, closure_Ioo zero_ne_one, closure_Ioo (neg_lt_self ht).ne]
  have hq : DiffContOnCl ℂ (fun z => Complex.exp (q z)) S :=
    ⟨fun z hz => (hd z hz.1).cexp.differentiableWithinAt, fun z hz =>
      ((hc z (by rw [hs] at hz; exact hz.1)).cexp.continuousWithinAt)⟩
  have hb : ∀ z ∈ frontier S, ‖Complex.exp (q z)‖ ≤ Real.exp b := by
    intro z hz
    rw [Complex.norm_exp, Real.exp_le_exp]
    rw [frontier_reProdIm, closure_Ioo zero_ne_one, closure_Ioo (neg_lt_self ht).ne,
      frontier_Ioo zero_lt_one, frontier_Ioo (neg_lt_self ht)] at hz
    rcases hz with h|h
    · exact hh z h.1 ((abs_eq ht.le).mpr (Or.symm h.2))
    · exact hv z h.1
  have hmid : (1/2:ℂ) ∈ closure S := by
    rw [hs]
    refine ⟨?_,?_⟩
    · norm_num
    · simp [ht.le]
  have m := Complex.norm_le_of_forall_mem_frontier_norm_le
    ((Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)) hq hb hmid
  simpa only [Complex.norm_exp, Real.exp_le_exp] using m

theorem strip_real {f : ℂ → ℂ} (hd : Differentiable ℂ f) (he : f 1 = f 0)
    (hf : (f 0).im = 0) {M b : ℝ} (hm : 0 ≤ M) (hb : 0 < b)
    (hmf : ∀ z : ℂ, z.re ∈ Icc (0:ℝ) 1 → ‖f z‖ ≤ M)
    (h : ∀ x : ℝ, x = 0 ∨ x = 1 → ∀ t : ℝ,
      |(f (x + t*I)).im| ≤ b * |Real.sinh (Real.pi*t)|) :
    |(f (1/2) - f 0).re| ≤ b := by
  let T := (M+M)/b+1
  have ht : 0 < T := by unfold T; positivity
  have hv (z : ℂ) (hz : z.re = 0 ∨ z.re = 1) : |(midQuot f z).re| ≤ b := by
    simpa only [re_add_im] using midQuot_edge hd he hf hb.le h z.re hz z.im
  have hh (z : ℂ) (hz : z.re ∈ Icc (0:ℝ) 1) (hT : |z.im| = T) :
      |(midQuot f z).re| ≤ b := by
    have hn : ¬(z = 0 ∨ z = 1) := by
      have e := hT.trans_gt ht
      rintro (rfl|rfl) <;> simp at e
    apply (Complex.abs_re_le_norm _).trans
    rw [midQuot, if_neg hn, norm_div]
    apply div_le_of_le_mul₀ (norm_nonneg _) hb.le
    apply (norm_sub_le _ _).trans
    apply (add_le_add (hmf z hz) (hmf 0 (by simp))).trans
    rw [mul_comm, ← div_le_iff₀ hb]
    apply le_trans _ (im_le_wave z)
    rw [hT]
    exact le_add_of_nonneg_right zero_le_one
  rw [← midQuot_half]
  refine abs_le.mpr ⟨neg_le.mp ?_, real_box ht (fun _ hz => midQuot_diff hd hz)
    (fun _ hz => midQuot_cont hd he hz)
    (fun z hz => (le_abs_self _).trans (hv z hz))
    (fun z hz hT => (le_abs_self _).trans (hh z hz hT))⟩
  have p := real_box (q := fun z => -midQuot f z) ht
    (fun _ hz => (midQuot_diff hd hz).neg)
    (fun _ hz => (midQuot_cont hd he hz).neg)
    (fun z hz => by rw [neg_re]; exact (neg_le_abs _).trans (hv z hz))
    (fun z hz hT => by rw [neg_re]; exact (neg_le_abs _).trans (hh z hz hT))
  rwa [neg_re] at p

end Gibbs.Recovery
