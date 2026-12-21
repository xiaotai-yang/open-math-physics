import JointAreaLaws.CoupledHeat

/-! On the other side of the interpolation the exterior difference is
evolved as a tensor product. Only interactions meeting the layer enter
the cost of the transfer matrices. -/
noncomputable section
namespace JointAreaLaws.Net
open Matrix Gibbs CkgGap Real Finset Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty ι] [Nonempty κ] {k : ℕ} {W : Fin k → Type}
  [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [∀ i, Nonempty (W i)]
  {E : Energy (Space ι κ W)} {b : ℝ}

omit [Nonempty ι] [Nonempty κ] in
theorem bound_op_ends (L : Op ι) (R : Op κ) (h : opNorm L * opNorm R ≤ exp b) :
    Bound (matKron (matKron L R) (1 : Op (Layer W))) 0 b := by
  let P : Net ι κ W Unit := ⟨fun _ => L,fun _ => R,fun _ _ _ => 1⟩
  refine ⟨Unit,inferInstance,P,opNorm L,opNorm R,fun _ _ => 1,opNorm_nonneg _,opNorm_nonneg _,
    ⟨fun _ _ => zero_le_one,fun _ => by rw [mul_one,sx_zero],
      fun _ => by rw [mul_one,sx_zero],?_⟩,?_,?_⟩
  · intro i s t; simp [P,opNorm_one]
  · rw [eval,Fintype.sum_unique]; exact word_id_middle L R
  · simpa [weightCost] using h

theorem coupled_network_step (hc : LayerCost E b)
    (D : Energy ι) (G : Energy κ) (hk : (exterior W D G).mat ≤ E.mat)
    (z w : ℂ) (hz : 0 ≤ z.re) (hz' : z.re ≤ 1) (hw : 0 ≤ w.re) :
    let K := exterior W D G
    ∃ F : ℝ → Op (Space ι κ W), F 0 = 1 ∧ HasDerivAt F (coupledGen E K z w) 0 ∧
      ∀ n : ℕ, 0 < n → Bound (F (n:ℝ)⁻¹) (z.re/n)
        ((log K.Z*z.re+2*b*‖w‖)/n) := by
  intro K
  have hc' := hc.nonneg
  obtain ⟨A,B,hs,he⟩ := hc
  let K₀ := exterior W A B
  let J := exterior W (difference A D) (difference B G)
  obtain ⟨F,h0,hd,hf⟩ := hs.step w
  refine ⟨fun t : ℝ => heat K (t*z) * (heat J (t*w) * F t),by simp [h0],?_,?_⟩
  · have h := (heat_derivative K z).mul ((heat_derivative J w).mul hd)
    simp only [Pi.mul_apply,Complex.ofReal_zero,zero_mul,heat_zero,h0,mul_one,one_mul, ← smul_add] at h
    have e : J.mat + (E.mat - (exterior W A B).mat) = E.mat-K.mat := by
      unfold J K
      rw [exterior_diff]; abel
    rw [e] at h
    exact h
  intro n hn
  let t := (↑(n:ℝ)⁻¹ : ℂ)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht (a : ℂ) : (t*a).re = a.re/n := by
    rw [Complex.mul_re,show t.re = (n:ℝ)⁻¹ from rfl,show t.im = 0 from rfl,
      zero_mul,sub_zero,div_eq_inv_mul]
  have h₁ := exterior_bound (W := W) D G (t*z) (by rw [ht]; positivity)
  rw [ht] at h₁
  have h₂ : Bound (heat J (t*w)) 0 (b*w.re/n) := by
    unfold J
    rw [exterior_heat]
    have haux := exterior_difference_bound A D B G hk he (t*w) (by rw [ht]; positivity)
    rw [ht,← mul_div_assoc] at haux
    exact bound_op_ends _ _ haux
  have h₃ := h₂.mul (hf n hn) le_rfl le_rfl (by norm_num)
  rw [zero_add] at h₃
  have h₄ := h₁.mul h₃ (by positivity) le_rfl
    (by rw [add_zero]; exact (div_le_self hz hn').trans hz')
  rw [add_zero] at h₄
  apply h₄.mono
  rw [← mul_div_assoc,← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold K
  linarith [mul_le_mul_of_nonneg_left (Complex.re_le_norm w) hc']

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]

theorem coupled_minor (hc : LayerCost E b)
    (D : Energy ι) (G : Energy κ) (hk : (exterior W D G).mat ≤ E.mat)
    (z w : ℂ) (hz : 0 ≤ z.re) (hz' : z.re ≤ 1) (hw : 0 ≤ w.re)
    (a d : Layer W) (L : n → Op ι) (R : n → Op κ)
    (hl : ∀ i, unitBall (1-z.re) (L i)) (hr : ∀ j, unitBall (1-z.re) (R j)) :
    ‖(sectionMatrix (block (coupled E (exterior W D G) z w) a d) L R).det‖ ≤
      (exp (2*b*‖w‖) / √(Fintype.card n:ℝ)^k)^Fintype.card n := by
  let K := exterior W D G
  obtain ⟨F,h0,hd,hf⟩ := coupled_network_step hc D G hk z w hz hz' hw
  have ht := ((continuous_section a d L R).tendsto _).comp (product_formula h0 hd)
  have he : ‖(sectionMatrix (block (NormedSpace.exp (coupledGen E K z w)) a d) L R).det‖ ≤
      (exp (log K.Z*z.re+2*b*‖w‖) / √(Fintype.card n:ℝ)^k)^Fintype.card n := by
    apply le_of_tendsto ht
    filter_upwards [eventually_gt_atTop 0] with N hn
    exact (Bound.iterate N hn hz hz' (hf N hn)).det hz hz' a d L R hl hr
  rw [coupled,scale_section,det_smul,norm_mul,norm_pow,Complex.norm_exp]
  apply (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ exp (-((log K.Z:ℂ)*z)).re ^ Fintype.card n)).trans_eq
  rw [← mul_pow,← mul_div_assoc,← exp_add]
  simp

theorem coupled_entry (K : Energy (Space ι κ W)) (hk : K.mat ≤ E.mat)
    (z w : ℂ) (hz : 0 ≤ z.re) (hz' : z.re ≤ 1) (hw : 0 ≤ w.re)
    (a d : Layer W) (L : Op ι) (R : Op κ)
    (hl : unitBall (1-z.re) L) (hr : unitBall (1-z.re) R) :
    ‖trace (matKron L R * block (coupled E K z w) a d)‖ ≤ 1 := by
  have hx := sub_nonneg.mpr hz'
  have h : unitBall (1-z.re) (Matrix.single d a (1:ℂ)) :=
    (unitBall_iff _ _).mpr (sx_single _ hx _ _).le
  rw [block_entry]
  exact coupled_pair E K z w hk hz hz' hw _ (unitBall.kron hx (unitBall.kron hx hl hr) h)

end JointAreaLaws.Net
