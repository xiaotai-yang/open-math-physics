import ThermalSeparability.Information.Iterate

/-! From two edge estimates to a one-copy score comparison. In
particular the memory dimension enters only once in the n-round test. -/
noncomputable section
namespace ThermalSeparability.Transfer
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis Complex.HadamardThreeLines Filter
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

theorem slope_cap {f : ℂ → ℂ} {d : ℂ} {a : ℝ}
    (hf : Differentiable ℂ f) (hb : Uniform f) (hf0 : f 0 = 1) (hd : HasDerivAt f d 0)
    (hl : ∀ t, ‖f (axis t)‖ ≤ 1)
    (hr : ∀ z : ℂ, z.re = 1/2 → ‖f z‖ ^ 2 ≤ exp a) : d.re ≤ a := by
  obtain ⟨C,_,hc⟩ := hb
  have hu : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 (1/2)) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hc z hz.1 hz.2
  have h₀ (z : ℂ) (hz : z.re = 0) : ‖f z‖ ≤ 1 := by
    rw [show z = axis z.im by simpa [axis,hz] using (Complex.re_add_im z).symm]
    exact hl _
  have h₁ (z : ℂ) (hz : z.re = 1/2) : ‖f z‖ ≤ exp (a/2) := by
    apply le_of_sq_le_sq _ (exp_pos _).le
    rw [sq (exp _),←exp_add,add_halves]
    exact hr _ hz
  have he (x : ℝ) (hx : 0 < x) (hx' : x < 1/2) : (f x).re ≤ exp (a*x) := by
    have h := norm_le_interp_of_mem_verticalClosedStrip' (f := f) (z := x)
      (by norm_num : (0:ℝ) < 1/2) ⟨hx.le,hx'.le⟩ hf.diffContOnCl hu h₀ h₁
    rw [one_rpow,one_mul,←Real.exp_mul, Complex.ofReal_re] at h
    exact (Complex.re_le_norm _).trans (h.trans_eq (by congr 1;ring))
  have hlim := (show HasDerivAt f d (↑(0:ℝ):ℂ) from hd).real_of_complex.tendsto_slope_zero_right
  have hlim' := ((hasDerivAt_id' (0:ℝ)).const_mul a).exp.tendsto_slope_zero_right
  simp only [mul_zero,exp_zero,one_mul,mul_one] at hlim'
  apply le_of_tendsto_of_tendsto hlim hlim'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with x hx hx'
  have hpos : 0 < x := hx
  simp only [zero_add,Complex.ofReal_zero,hf0,Complex.one_re,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (he x hpos hx') le_rfl) (by positivity)

variable {X M : Type} [Fintype X] [Fintype M] [DecidableEq X] [DecidableEq M]
variable {ξ : State (X × M)} {V : ℂ → Op (X × M)} {σ : State X} {s : ℝ}

theorem value_left (h : ξ.Faithful) (hs : σ.Faithful) (hv : PowerPath ξ V s)
    (n : ℕ) (t : ℝ) : ‖value ξ σ V n (axis t)‖ ≤ 1 := by
  let μ := right ξ
  have e : matHsNorm (μ.eval sqrt * iterate ξ σ V n (axis t)) ≤ 1 := by
    induction n with
    | zero => change matHsNorm (_ * (1 : Op M)) ≤ _; rw [mul_one,root_hs]
    | succ n ih => rw [recurrence]; exact (left_edge h hs hv _ _).trans ih
  change ‖trace (μ.mat * _)‖ ≤ _
  rw [← root_sq μ,Matrix.mul_assoc]
  exact (norm_trace_mul_le_hsNorm _ _).trans (by rw [root_hs,one_mul]; exact e)

theorem value_right (h : ξ.Faithful) (σ : State X) (V : ℂ → Op (X × M))
    (n : ℕ) (z : ℂ) (hz : z.re = 1/2) :
    ‖value ξ σ V n z‖ ^ 2 ≤ (trace ((score σ (V z))^[n] 1)).re := by
  let μ := right ξ
  let A := iterate ξ σ V n z
  have hh : ‖μ.mean A‖ ≤ matHsNorm (A * μ.eval sqrt) := by
    rw [State.mean, ←root_sq μ,trace_mul_cycle]
    exact (norm_trace_mul_le_hsNorm _ _).trans_eq (by rw [root_hs,mul_one])
  apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
  rw [matHsNorm_sq,matHsNormSq,matInner,conjTranspose_mul,root_star,←Matrix.mul_assoc,
    trace_mul_cycle,← Matrix.mul_assoc,root_sq, Matrix.mul_assoc]
  exact (mean_le_trace μ (posSemidef_conjTranspose_mul_self A)).trans
    (trace_mono_re (right_iter h σ V hz n))

theorem iterate_bounded (hv : PowerPath ξ V s) (σ : State X) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1/2 → ‖iterate ξ σ V n z‖ ≤ C := by
  induction n with
  | zero => exact ⟨‖(1 : Op M)‖, norm_nonneg _, fun _ _ _ => le_rfl⟩
  | succ n ih =>
    obtain ⟨C,hC,hb⟩ := ih
    obtain ⟨D,hD,he⟩ := hv.bound
    let L := LinearMap.toContinuousLinearMap (ptr X M)
    let a := ‖cp (right ξ) (-1)‖
    refine ⟨a * (‖L‖ * (1 * (1*C)*D)),by unfold a; positivity,?_⟩
    intro z hl hr
    have h₁ : 0 ≤ (1-z).re := by simp; linarith
    have h₂ : ‖cp (right ξ) (z-1)‖ ≤ a := by
      rw [sub_eq_add_neg, ← cp_mul]
      exact (norm_mul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) ((cp_ball _ hl).op hl))
    rw [recurrence,step]
    apply (norm_mul_le _ _).trans
    refine mul_le_mul h₂ ?_ (norm_nonneg _) (norm_nonneg _)
    apply (L.le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_mul_le _ _).trans
    refine mul_le_mul ?_ (he z hl hr) (norm_nonneg _) (by positivity)
    apply (norm_mul_le _ _).trans
    refine mul_le_mul ((cp_ball _ h₁).op h₁) ?_ (norm_nonneg _) zero_le_one
    exact (op_kron_le _ _).trans
      (mul_le_mul ((cp_ball σ hl).op hl) (hb z hl hr) (norm_nonneg _) zero_le_one)

theorem value_bounded (hv : PowerPath ξ V s) (σ : State X) (n : ℕ) :
    Uniform (value ξ σ V n) := by
  obtain ⟨C,hC,hb⟩ := iterate_bounded hv σ n
  exact ⟨C,hC,fun z hl hr => ((right ξ).mean_bound _).trans (hb _ hl hr)⟩

theorem slope_iteration (h : ξ.Faithful) (hs : σ.Faithful) (hv : PowerPath ξ V s)
    (n : ℕ) {a : ℝ} (ht : ∀ z : ℂ, z.re = 1/2 →
      (trace ((score σ (V z))^[n] 1)).re ≤ exp a) :
    n * (increment ξ σ s).re ≤ a := by
  have he : Differentiable ℂ (value ξ σ V n) :=
    (right ξ).meanMap.differentiable.comp (iterate_diff h hs hv _)
  have he0 : value ξ σ V n 0 = 1 := by
    rw [value,iterate_zero h hs hv, State.mean_one]
  have hk := slope_cap he (value_bounded hv σ n) he0 (value_slope h hs hv n)
    (value_left h hs hv n) (a := a) (fun z hz => (value_right h _ _ _ _ hz).trans (ht _ hz))
  simpa using hk

theorem amortize (h : ξ.Faithful) (hs : σ.Faithful) (hv : PowerPath ξ V s)
    {C a : ℝ} (ht : ∀ n : ℕ, ∀ z : ℂ, z.re = 1/2 →
      (trace ((score σ (V z))^[n] 1)).re ≤ exp (C+n*a)) :
    (increment ξ σ s).re ≤ a := by
  by_contra! hlt
  obtain ⟨n,hn⟩ := exists_nat_gt (C / ((increment ξ σ s).re - a))
  rw [div_lt_iff₀ (sub_pos.mpr hlt)] at hn
  linarith [slope_iteration h hs hv n (ht n)]

end ThermalSeparability.Transfer
