import JointAreaLaws.AnalyticTest

/-!
Interpolation of a determinant on a curved strip. The substitution takes
w=1/u to the requested real exponent x, while making the coupling on the
right edge at most 2x/u. The extra power of n used on the left is harmless.
-/
noncomputable section
namespace JointAreaLaws
open Real Matrix CkgGap Gibbs Finset Complex.HadamardThreeLines

def coupling (x : ℝ) (u : ℕ) (w : ℂ) := (2*x : ℂ)/(1+u*w)

variable {x : ℝ} {u : ℕ}

theorem coupling_den {w : ℂ} (h : 0 ≤ w.re) :
    1 ≤ (1+(u:ℂ)*w).re := by
  simp only [Complex.add_re,Complex.one_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero]
  exact le_add_of_nonneg_right (by positivity)

theorem coupling_den_pos {w : ℂ} (h : 0 ≤ w.re) : 0 < ‖1+(u:ℂ)*w‖ :=
  lt_of_lt_of_le zero_lt_one ((coupling_den h).trans (Complex.re_le_norm _))

theorem coupling_mem (hx : 0 < x) (hx' : x ≤ 1/2) {w : ℂ} (h : 0 ≤ w.re) :
    0 < (coupling x u w).re ∧ (coupling x u w).re ≤ 1 := by
  have hp := coupling_den_pos (u := u) h
  have hr := coupling_den (u := u) h
  constructor
  · rw [coupling,Complex.div_re,Complex.normSq_eq_norm_sq]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,
      Complex.im_ofNat,Complex.mul_re,zero_mul,mul_zero,sub_zero,add_zero,zero_div]
    positivity
  · apply (Complex.re_le_norm _).trans
    rw [coupling,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hx.le,
      Complex.norm_ofNat,div_le_one hp]
    linarith [Complex.re_le_norm (1+(u:ℂ)*w)]

theorem coupling_edge (hu : 0 < u) (hx : 0 < x) {w : ℂ} (h : w.re = 1) :
    ‖coupling x u w‖ ≤ 2*x/u := by
  rw [coupling,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hx.le,
    Complex.norm_ofNat]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  apply le_trans _ (Complex.re_le_norm _)
  simp [h]

theorem coupling_at (hu : 0 < u) (x : ℝ) : coupling x u (↑((u:ℝ)⁻¹)) = x := by
  simp only [coupling, Complex.ofReal_inv,Complex.ofReal_natCast, mul_inv_cancel₀
    (by exact_mod_cast hu.ne' : (u:ℂ) ≠ 0)]
  ring

theorem coupling_diff (x : ℝ) (u : ℕ) :
    DifferentiableOn ℂ (coupling x u) (closure (verticalStrip 0 1)) := by
  have hs : closure (verticalStrip 0 1) ⊆ {w : ℂ | 0 ≤ w.re} :=
    closure_minimal (fun _ h => le_of_lt h.1) (isClosed_le continuous_const Complex.continuous_re)
  exact (differentiableOn_const _).div
    ((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id))
    (fun w hw => norm_pos_iff.mp (coupling_den_pos (hs hw)))

theorem interpolate_numbers (hu : 0 < u) (n : ℕ) (hn : 0 < n) (E : ℝ) :
    ((n:ℝ)^n) ^ (1 - (u:ℝ)⁻¹) * ( (exp E / (n:ℝ)^(4*u)) ^ n) ^ ((u:ℝ)⁻¹) ≤
      (exp (E/u) / (n:ℝ)^3)^n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : ((n:ℝ)^n) ^ (1 - (u:ℝ)⁻¹) ≤ (n:ℝ)^n := by
    simpa only [rpow_one] using Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hn' (n := n))
      (show (1:ℝ)-(u:ℝ)⁻¹ ≤ 1 by simp)
  apply (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤
    ((exp E / (n:ℝ)^(4*u))^n)^((u:ℝ)⁻¹))).trans_eq
  rw [← Real.rpow_natCast_mul (by positivity) n (u:ℝ)⁻¹,mul_comm (n:ℝ) (u:ℝ)⁻¹,
    Real.rpow_mul_natCast (by positivity),← mul_pow,
    Real.div_rpow (by positivity) (by positivity),← exp_mul,← div_eq_mul_inv,
    pow_mul,Real.pow_rpow_inv_natCast (by positivity) hu.ne']
  congr 1
  field_simp

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def sectionMatrix {α : Type} (X : Op (ι × κ)) (L : α → Op ι) (R : α → Op κ) : Op α :=
  Matrix.of fun i j => trace (matKron (L i) (R j) * X)

/-- The hypotheses used from the two estimates on each slab block. -/
structure SlabControl (X : ℂ → Op (ι × κ)) (x : ℝ) (u : ℕ) (E : ℝ) : Prop where
  entire : Entire X
  entry : ∀ z : ℂ, 0 < z.re → z.re ≤ 1 → ∀ L R,
    unitBall (1-z.re) L → unitBall (1-z.re) R → ‖trace (matKron L R * X z)‖ ≤ 1
  edge : ∀ z : ℂ, 0 < z.re → z.re ≤ 1 → ‖z‖ ≤ 2*x/u →
    ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (L : α → Op ι) (R : α → Op κ),
    (∀ i, unitBall (1-z.re) (L i)) → (∀ i, unitBall (1-z.re) (R i)) →
    ‖(sectionMatrix (X z) L R).det‖ ≤
      (exp E / (Fintype.card α : ℝ)^(4*u)) ^ Fintype.card α

theorem SlabControl.decay {X : ℂ → Op (ι × κ)} {E : ℝ} (h : SlabControl X x u E)
    (hu : 0 < u) (hx : 0 < x) (hx' : x ≤ 1/2) :
    MinorDecay (1/(1-x)) (X x) (exp (E/u)) := by
  intro P hn
  letI : Nonempty P.I := Fintype.card_pos_iff.mp hn
  let n := Fintype.card P.I
  choose L hl el bl using fun i => interpolate_dual (by linarith : x < 1) (P.row i)
  choose R hr er br using fun i => interpolate_dual (by linarith : x < 1) (P.col i)
  let M := fun z : ℂ => sectionMatrix (X z) (fun i => L i z) (fun i => R i z)
  have hm : Entire M := fun i j => (((hl i).kron (hr j)).mul h.entire).trace
  let f := fun w : ℂ => (M (coupling x u w)).det
  have hf : DiffContOnCl ℂ f (verticalStrip 0 1) :=
    (hm.det.comp_differentiableOn (coupling_diff x u)).diffContOnCl
  have ht (w : ℂ) (hw : 0 ≤ w.re) : ‖f w‖ ≤ (n:ℝ)^n := by
    let z := coupling x u w
    obtain ⟨hp,hq⟩ := coupling_mem (u := u) hx hx' hw
    let Q : Pivot (fun i j => M z i j) := ⟨P.I,id,id⟩
    have hc : Q.mass ≤ (√(n:ℝ) * 1)^n :=
      Q.entry_bound zero_le_one fun i j => h.entry z hp hq _ _ (bl i z hq) (br j z hq)
    rw [mul_one] at hc
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
    exact hc.trans (pow_le_pow_left₀ (sqrt_nonneg _) (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩) _)
  have hright (w : ℂ) (hw : w.re = 1) :
      ‖f w‖ ≤ (exp E / (n:ℝ)^(4*u))^n := by
    have hw' : 0 ≤ w.re := by linarith
    obtain ⟨hp,hq⟩ := coupling_mem (u := u) hx hx' hw'
    exact h.edge _ hp hq (coupling_edge hu hx hw) P.I _ _ (fun i => bl i _ hq)
      (fun i => br i _ hq)
  have hθ : (↑((u:ℝ)⁻¹) : ℂ) ∈ verticalClosedStrip 0 1 := by
    change (↑((u:ℝ)⁻¹) : ℂ).re ∈ Set.Icc (0:ℝ) 1
    rw [Complex.ofReal_re]
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast hu)⟩
  have hb : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1) := by
    refine ⟨(n:ℝ)^n,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact ht w hw.1
  have he := norm_le_interp_of_mem_verticalClosedStrip₀₁' f hθ hf hb
    (fun w hw => ht w (le_of_eq (Eq.symm (show w.re = 0 from hw)))) hright
  rw [Complex.ofReal_re] at he
  have heq : f (↑((u:ℝ)⁻¹)) = P.mat.det := by
    unfold f M
    rw [coupling_at hu]
    simp only [el,er]
    rfl
  rw [heq] at he
  exact he.trans (interpolate_numbers hu n hn E)

theorem SlabControl.cheap {X : ℂ → Op (ι × κ)} {E : ℝ} (h : SlabControl X x u E)
    (hu : 0 < u) (hx : 0 < x) (hx' : x ≤ 1/2) :
    Cheap (1/x) (X x) (16 * exp (E/u)) := by
  apply (h.decay hu hx hx').cheap (exp_pos _)
  · exact (one_lt_div hx).mpr (by linarith)
  · simp

end JointAreaLaws
