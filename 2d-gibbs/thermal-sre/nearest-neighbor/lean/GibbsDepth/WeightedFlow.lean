import GibbsDepth.FlowProducts

/-!
# Restoration estimates in a general submultiplicative norm

The estimates for propagators in Section 7 use only that the norm is submultiplicative. This file proves
them for an arbitrary such norm that dominates the operator norm. The main example is the
support-weighted norm of `CellWeights.lean`, which is used for the geometric form of Proposition 6.
-/

noncomputable section
open Matrix Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-- A submultiplicative norm on matrices that dominates the operator norm. -/
structure MatNorm (n : Type*) [Fintype n] [DecidableEq n] where
  toFun : Matrix n n ℂ → ℝ
  add_le' : ∀ A B, toFun (A + B) ≤ toFun A + toFun B
  smul' : ∀ (c : ℂ) (A), toFun (c • A) = ‖c‖ * toFun A
  mul_le' : ∀ A B, toFun (A * B) ≤ toFun A * toFun B
  one_le' : toFun 1 ≤ 1
  norm_le' : ∀ A, ‖A‖ ≤ toFun A

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace MatNorm

instance : CoeFun (MatNorm n) fun _ => Matrix n n ℂ → ℝ := ⟨toFun⟩

/-- The operator norm. -/
def op (n : Type*) [Fintype n] [DecidableEq n] : MatNorm n where
  toFun A := ‖A‖
  add_le' := norm_add_le
  smul' := norm_smul
  mul_le' := norm_mul_le
  one_le' := norm_one_matrix_le
  norm_le' _ := le_rfl

theorem op_apply (A : Matrix n n ℂ) : op n A = ‖A‖ := rfl

variable (p : MatNorm n)

theorem add_le (A B : Matrix n n ℂ) : p (A + B) ≤ p A + p B := p.add_le' A B
theorem csmul (c : ℂ) (A : Matrix n n ℂ) : p (c • A) = ‖c‖ * p A := p.smul' c A
theorem mul_le (A B : Matrix n n ℂ) : p (A * B) ≤ p A * p B := p.mul_le' A B
theorem one_le : p 1 ≤ 1 := p.one_le'
theorem norm_le (A : Matrix n n ℂ) : ‖A‖ ≤ p A := p.norm_le' A
theorem nonneg (A : Matrix n n ℂ) : 0 ≤ p A := (norm_nonneg A).trans (p.norm_le A)
theorem zero : p 0 = 0 := by have := p.csmul 0 0; simpa using this
theorem neg (A : Matrix n n ℂ) : p (-A) = p A := by
  have := p.csmul (-1) A; rwa [neg_one_smul, norm_neg, norm_one, one_mul] at this
theorem sub_le (A B : Matrix n n ℂ) : p (A - B) ≤ p A + p B := by
  rw [sub_eq_add_neg]; exact (p.add_le _ _).trans_eq (by rw [p.neg])

theorem mul_three_le (A B C : Matrix n n ℂ) : p (A * B * C) ≤ p A * p B * p C :=
  (p.mul_le _ _).trans (mul_le_mul_of_nonneg_right (p.mul_le _ _) (p.nonneg _))

theorem sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ) : p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [p.zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha]; exact (p.add_le _ _).trans (by linarith)

theorem mul_sub_one_le {A B : Matrix n n ℂ} {a b : ℝ} (ha : p (A - 1) ≤ Real.exp a - 1)
    (hb : p (B - 1) ≤ Real.exp b - 1) : p (A * B - 1) ≤ Real.exp (a + b) - 1 := by
  have e : A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
  have h0 := (p.nonneg _).trans ha
  have h1 := (p.nonneg _).trans hb
  rw [e, Real.exp_add]
  calc p ((A - 1) * (B - 1) + (A - 1) + (B - 1)) ≤ p (A - 1) * p (B - 1) + p (A - 1) + p (B - 1) :=
        (p.add_le _ _).trans (add_le_add ((p.add_le _ _).trans
          (add_le_add (p.mul_le _ _) le_rfl)) le_rfl)
    _ ≤ (Real.exp a - 1) * (Real.exp b - 1) + (Real.exp a - 1) + (Real.exp b - 1) := by
        have := p.nonneg (B - 1)
        gcongr
    _ = _ := by ring

/-! ### The normed space of a matrix norm -/

/-- The matrices with the norm `p`. -/
def Space (_ : MatNorm n) : Type _ := Matrix n n ℂ

instance : AddCommGroup p.Space := inferInstanceAs (AddCommGroup (Matrix n n ℂ))
instance : Module ℂ p.Space := inferInstanceAs (Module ℂ (Matrix n n ℂ))
instance : Norm p.Space := ⟨p.toFun⟩

theorem core : NormedSpace.Core ℂ p.Space where
  norm_nonneg := p.nonneg
  norm_smul := p.csmul
  norm_triangle := p.add_le
  norm_eq_zero_iff x := by
    constructor
    · intro h
      have h1 : ‖(show Matrix n n ℂ from x)‖ ≤ 0 := (p.norm_le _).trans_eq h
      exact norm_le_zero_iff.mp h1
    · rintro rfl; exact p.zero

instance : NormedAddCommGroup p.Space := NormedAddCommGroup.ofCore p.core
instance : NormedSpace ℂ p.Space := NormedSpace.ofCore p.core
instance : FiniteDimensional ℂ p.Space := inferInstanceAs (FiniteDimensional ℂ (Matrix n n ℂ))
instance : CompleteSpace p.Space := FiniteDimensional.complete ℂ _

/-- The identity as a continuous linear map into the space with norm `p`. -/
def incl : Matrix n n ℂ →L[ℂ] p.Space :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun A => A
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl } : Matrix n n ℂ →ₗ[ℂ] p.Space)

theorem norm_incl (A : Matrix n n ℂ) : ‖p.incl A‖ = p A := rfl

/-- The same map over the real numbers. -/
def inclR : Matrix n n ℂ →L[ℝ] p.Space :=
  LinearMap.toContinuousLinearMap
    (({ toFun := fun A => A
        map_zero' := rfl
        map_add' := fun _ _ => rfl } :
      Matrix n n ℂ →+ p.Space).toRealLinearMap p.incl.continuous).toLinearMap

theorem norm_inclR (A : Matrix n n ℂ) : ‖p.inclR A‖ = p A := rfl

/-- A norm of an integral is at most the integral of any majorant. -/
theorem integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → Matrix n n ℂ}
    (hf : Integrable f μ) {g : α → ℝ} (hg : Integrable g μ) (h : ∀ᵐ x ∂μ, p (f x) ≤ g x) :
    p (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ := by
  rw [← p.norm_incl, ← p.incl.integral_comp_comm hf]
  exact norm_integral_le_of_norm_le hg h

/-- Grönwall's inequality in the norm `p`, on the unit interval. -/
theorem gronwall {Y Y' : ℝ → Matrix n n ℂ} (hY : ∀ s, HasDerivAt Y (Y' s) s) {M ε : ℝ}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, p (Y' s) ≤ M * p (Y s) + ε) :
    p (Y 1) ≤ gronwallBound (p (Y 0)) M ε 1 := by
  have hZ : ∀ s, HasDerivAt (fun s => p.inclR (Y s)) (p.inclR (Y' s)) s := fun s =>
    p.inclR.hasFDerivAt.comp_hasDerivAt s (hY s)
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s => p.inclR (Y s))
    (f' := fun s => p.inclR (Y' s)) (δ := p (Y 0)) (K := M) (ε := ε) (a := 0) (b := 1)
    (fun s _ => (hZ s).continuousAt.continuousWithinAt) (fun s _ => (hZ s).hasDerivWithinAt)
    (p.norm_inclR _).le (fun s hs => h s ⟨hs.1, hs.2.le⟩) 1 ⟨zero_le_one, le_rfl⟩
  rw [sub_zero, p.norm_inclR] at hg
  exact hg

theorem gronwallBound_exp {M : ℝ} (hM : 0 ≤ M) : gronwallBound 0 M M 1 = Real.exp M - 1 := by
  rcases eq_or_lt_of_le hM with h0 | h0
  · rw [← h0]; simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 h0.ne']; simp [div_self h0.ne']

section Propagator
variable {A : ℝ → Matrix n n ℂ} (hA : Continuous A) {M : ℝ} (hM : 0 ≤ M)
  (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, p (A s) ≤ M)
include hA hM h

theorem prop_sub_one_le : p (prop A 1 - 1) ≤ Real.exp M - 1 := by
  have hg := p.gronwall (Y := fun s => prop A s - 1) (Y' := fun s => prop A s * A s) (M := M) (ε := M)
    (fun s => (hasDerivAt_prop hA s).sub_const 1) (fun s hs => by
      have h1 := h s hs
      have h2 : prop A s * A s = (prop A s - 1) * A s + A s := by
        rw [Matrix.sub_mul, Matrix.one_mul, sub_add_cancel]
      beta_reduce
      rw [h2]
      have h3 := p.nonneg (prop A s - 1)
      calc p ((prop A s - 1) * A s + A s) ≤ p (prop A s - 1) * p (A s) + p (A s) :=
            (p.add_le _ _).trans (add_le_add (p.mul_le _ _) le_rfl)
        _ ≤ p (prop A s - 1) * M + M := by gcongr
        _ = M * p (prop A s - 1) + M := by ring)
  beta_reduce at hg
  rwa [prop_zero, sub_self, p.zero, gronwallBound_exp hM] at hg

theorem propInv_sub_one_le : p (propInv A 1 - 1) ≤ Real.exp M - 1 := by
  have hg := p.gronwall (Y := fun s => propInv A s - 1) (Y' := fun s => -(A s * propInv A s))
    (M := M) (ε := M) (fun s => (hasDerivAt_propInv hA s).sub_const 1) (fun s hs => by
      have h1 := h s hs
      have h2 : A s * propInv A s = A s * (propInv A s - 1) + A s := by
        rw [Matrix.mul_sub, Matrix.mul_one, sub_add_cancel]
      beta_reduce
      rw [p.neg, h2]
      have h3 := p.nonneg (propInv A s - 1)
      calc p (A s * (propInv A s - 1) + A s) ≤ p (A s) * p (propInv A s - 1) + p (A s) :=
            (p.add_le _ _).trans (add_le_add (p.mul_le _ _) le_rfl)
        _ ≤ _ := by gcongr)
  beta_reduce at hg
  rwa [propInv_zero, sub_self, p.zero, gronwallBound_exp hM] at hg

theorem prop_le : p (prop A 1) ≤ Real.exp M := by
  have h1 := p.prop_sub_one_le hA hM h
  have h2 : prop A 1 = (prop A 1 - 1) + 1 := by rw [sub_add_cancel]
  rw [h2]; linarith [p.add_le (prop A 1 - 1) 1, p.one_le]

theorem propInv_le : p (propInv A 1) ≤ Real.exp M := by
  have h1 := p.propInv_sub_one_le hA hM h
  have h2 : propInv A 1 = (propInv A 1 - 1) + 1 := by rw [sub_add_cancel]
  rw [h2]; linarith [p.add_le (propInv A 1 - 1) 1, p.one_le]

end Propagator

/-! ### Generators and steps -/

/-- The similarity by an invertible matrix, followed by the identity into the space with norm `p`. -/
def conjMap (M Mi : Matrix n n ℂ) : Matrix n n ℂ →L[ℂ] p.Space :=
  p.incl.comp (LinearMap.toContinuousLinearMap
    ({ toFun := fun A => Mi * A * M
       map_add' := fun A B => by simp only [Matrix.mul_add, Matrix.add_mul]
       map_smul' := fun c A => by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] } :
      Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ))

theorem norm_conjMap (M Mi A : Matrix n n ℂ) : ‖p.conjMap M Mi A‖ = p (Mi * A * M) := rfl

section Gen
variable {ν : ℝ → ℂ} (hν : RapidKernel ν) {K K' : Matrix n n ℂ} (hK : K.IsHermitian)
  (hK' : K'.IsHermitian) (P : Matrix n n ℂ) {T δ M : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
include hν hK hT hδ hM

/-- A generator in the norm `p`. The bound `δ` is needed up to real time `T` only, and the crude bound
`M` at all times is multiplied by the kernel tail. -/
theorem flowGen_le (h1 : ∀ t, |t| ≤ T → p (evo K t P) ≤ δ) (h2 : ∀ t, p (evo K t P) ≤ M) :
    p (flowGen ν K P) ≤ flowConst * (δ + M * Real.exp (-(1 / 5) * Real.exp T)) := by
  rw [← p.norm_incl, flowGen, map_smul, ← p.incl.integral_comp_comm (integrable_flow hν.flow hK P),
    norm_smul, norm_neg, Complex.norm_I, one_mul, flowConst, mul_comm, ← integral_const_mul]
  have b1 : ∀ u, |u| ≤ T → ‖p.incl (timeInt K P u)‖ ≤ δ * |u| := by
    intro u hu
    have hi : IntervalIntegrable (fun t => evo K t P) volume 0 u :=
      (continuous_evo K P).intervalIntegrable 0 u
    rw [timeInt, ← p.incl.intervalIntegral_comp_comm hi]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u) (C := δ)
      (f := fun t => p.incl (evo K t P)) (fun t ht => h1 t ?_)
    · rwa [sub_zero] at this
    · rcases le_total 0 u with h0 | h0
      · rw [Set.uIoc_of_le h0] at ht
        rw [abs_of_pos ht.1]; rw [abs_of_nonneg h0] at hu; exact ht.2.trans hu
      · rw [Set.uIoc_of_ge h0] at ht
        rw [abs_of_nonpos ht.2]; rw [abs_of_nonpos h0] at hu; linarith [ht.1]
  have b2 : ∀ u, ‖p.incl (timeInt K P u)‖ ≤ M * |u| := by
    intro u
    have hi : IntervalIntegrable (fun t => evo K t P) volume 0 u :=
      (continuous_evo K P).intervalIntegrable 0 u
    rw [timeInt, ← p.incl.intervalIntegral_comp_comm hi]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u) (C := M)
      (f := fun t => p.incl (evo K t P)) (fun t _ => h2 t)
    rwa [sub_zero] at this
  refine norm_integral_le_of_norm_le (integrable_moment.const_mul _) (Eventually.of_forall fun u => ?_)
  rw [map_smul, norm_smul]
  exact hν.pointwise hT hδ hM (b1 u) (b2 u)

include hK' in
/-- The difference of two generators after a similarity, in the norm `p`. -/
theorem flowGen_sub_le (G Gi : Matrix n n ℂ)
    (h1 : ∀ t, |t| ≤ T → p (Gi * (evo K t P - evo K' t P) * G) ≤ δ)
    (h2 : ∀ t, p (Gi * (evo K t P - evo K' t P) * G) ≤ M) :
    p (Gi * (flowGen ν K P - flowGen ν K' P) * G) ≤
      flowConst * (δ + M * Real.exp (-(1 / 5) * Real.exp T)) := by
  have h := norm_map_flowGen_sub_le hν (p.conjMap G Gi) hK hK' P hT hδ hM h1 h2
  exact h

end Gen

/-! ### Comparison of two schedules -/

/-- `interval_compare` in the norm `p`. -/
theorem interval_le {A B : ℝ → Matrix n n ℂ} (hA : Continuous A) (hB : Continuous B)
    {M Mi : Matrix n n ℂ} (hM : M * Mi = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ w ∈ Set.Icc (0 : ℝ) 1, p (Mi * (propInv B 1 * prop B w) * (A w - B w) *
      (propInv B w * prop B 1) * M) ≤ ε) :
    p (Mi * (propInv A 1 * prop B 1) * M - 1) ≤ Real.exp ε - 1 ∧
      p (Mi * (propInv B 1 * prop A 1) * M - 1) ≤ Real.exp ε - 1 := by
  obtain ⟨h1, h2⟩ := interval_ratio hA hB hM
  have hDc := continuous_ratioGen hA hB M Mi
  exact ⟨by rw [h1]; exact p.propInv_sub_one_le hDc hε h,
    by rw [h2]; exact p.prop_sub_one_le hDc hε h⟩

/-- `propagator_compare` in the norm `p`: Eq. (250) for a whole schedule. -/
theorem propagator_le (l : List ((ℝ → Matrix n n ℂ) × (ℝ → Matrix n n ℂ)))
    (hc : ∀ s ∈ l, Continuous s.1 ∧ Continuous s.2) {G Gi : Matrix n n ℂ} (hG : G * Gi = 1) {ε : ℝ}
    (hε : 0 ≤ ε)
    (h : ∀ (l₁ : List ((ℝ → Matrix n n ℂ) × (ℝ → Matrix n n ℂ)))
      (s : (ℝ → Matrix n n ℂ) × (ℝ → Matrix n n ℂ)) (l₂ : List _), l = l₁ ++ s :: l₂ →
      ∀ w ∈ Set.Icc (0 : ℝ) 1,
      p (Gi * propListInv (l₂.map Prod.snd) * (propInv s.2 1 * prop s.2 w) * (s.1 w - s.2 w) *
        (propInv s.2 w * prop s.2 1) * (propList (l₂.map Prod.snd) * G)) ≤ ε) :
    p (Gi * (propListInv (l.map Prod.fst) * propList (l.map Prod.snd)) * G - 1) ≤
        Real.exp (l.length * ε) - 1 ∧
      p (Gi * (propListInv (l.map Prod.snd) * propList (l.map Prod.fst)) * G - 1) ≤
        Real.exp (l.length * ε) - 1 := by
  have hG' : Gi * G = 1 := mul_eq_one_comm.mp hG
  induction l with
  | nil => simp [propList, propListInv, hG', p.zero]
  | cons s l ih =>
    have hs := hc s (by simp)
    have hcl : ∀ t ∈ l, Continuous t.1 ∧ Continuous t.2 := fun t ht => hc t (by simp [ht])
    obtain ⟨i1, i2⟩ := ih hcl fun l₁ t l₂ e => h (s :: l₁) t l₂ (by rw [e]; rfl)
    have hB : propList (l.map Prod.snd) * propListInv (l.map Prod.snd) = 1 :=
      propList_mul_inv fun B hB => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hB; exact (hcl t ht).2
    have hM : propList (l.map Prod.snd) * G * (Gi * propListInv (l.map Prod.snd)) = 1 := by
      calc _ = propList (l.map Prod.snd) * (G * Gi) * propListInv (l.map Prod.snd) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hG, Matrix.mul_one, hB]
    obtain ⟨j1, j2⟩ := p.interval_le hs.1 hs.2 hM hε (h [] s l rfl)
    have c1 : propListInv ((s :: l).map Prod.fst) = propListInv (l.map Prod.fst) * propInv s.1 1 := by
      simp [propListInv]
    have c2 : propList ((s :: l).map Prod.snd) = prop s.2 1 * propList (l.map Prod.snd) := by
      simp [propList]
    have c3 : propListInv ((s :: l).map Prod.snd) = propListInv (l.map Prod.snd) * propInv s.2 1 := by
      simp [propListInv]
    have c4 : propList ((s :: l).map Prod.fst) = prop s.1 1 * propList (l.map Prod.fst) := by
      simp [propList]
    set PB := propList (l.map Prod.snd)
    set PBi := propListInv (l.map Prod.snd)
    set PA := propList (l.map Prod.fst)
    set PAi := propListInv (l.map Prod.fst)
    have hlen : ((s :: l).length : ℝ) * ε = l.length * ε + ε := by
      rw [List.length_cons]; push_cast; ring
    constructor
    · have e : Gi * (propListInv ((s :: l).map Prod.fst) * propList ((s :: l).map Prod.snd)) * G =
          (Gi * (PAi * PB) * G) * (Gi * PBi * (propInv s.1 1 * prop s.2 1) * (PB * G)) := by
        rw [c1, c2]
        calc Gi * (PAi * propInv s.1 1 * (prop s.2 1 * PB)) * G
            = Gi * PAi * ((PB * PBi) * (propInv s.1 1 * prop s.2 1)) * PB * G := by
              rw [hB, Matrix.one_mul]; simp only [Matrix.mul_assoc]
          _ = Gi * PAi * (PB * ((G * Gi) * PBi) * (propInv s.1 1 * prop s.2 1)) * PB * G := by
              rw [hG, Matrix.one_mul]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [e, hlen]
      exact p.mul_sub_one_le i1 j1
    · have e : Gi * (propListInv ((s :: l).map Prod.snd) * propList ((s :: l).map Prod.fst)) * G =
          (Gi * PBi * (propInv s.2 1 * prop s.1 1) * (PB * G)) * (Gi * (PBi * PA) * G) := by
        rw [c3, c4]
        calc Gi * (PBi * propInv s.2 1 * (prop s.1 1 * PA)) * G
            = Gi * PBi * (propInv s.2 1 * prop s.1 1) * ((PB * PBi) * PA) * G := by
              rw [hB, Matrix.one_mul]; simp only [Matrix.mul_assoc]
          _ = Gi * PBi * (propInv s.2 1 * prop s.1 1) * (PB * ((G * Gi) * PBi) * PA) * G := by
              rw [hG, Matrix.one_mul]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [e, hlen, add_comm]
      exact p.mul_sub_one_le j2 i2

end MatNorm

end GibbsDepth
