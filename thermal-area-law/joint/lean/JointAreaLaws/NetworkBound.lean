import JointAreaLaws.Network
import JointAreaLaws.Heat

/-! Products of networks, passage to a thermal limit, and the block estimate. -/
noncomputable section
namespace JointAreaLaws.Net
open Matrix Gibbs CkgGap Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

variable {ι κ : Type} {k : ℕ} {W : Fin k → Type}
variable [Fintype ι] [Fintype κ] [∀ i, Fintype (W i)]
  [DecidableEq ι] [DecidableEq κ] [∀ i, DecidableEq (W i)]

/-- There is a finite network whose two exterior costs times the total
bond cost are at most exp b. -/
def Bound (X : Op (Space ι κ W)) (x b : ℝ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (P : Net ι κ W α) (A B : ℝ) (w : Fin (k+1) → α → ℝ),
    0 ≤ A ∧ 0 ≤ B ∧ P.Control x A B w ∧ P.eval = X ∧ A*B*weightCost w ≤ exp b

variable {x y b c : ℝ} {X Y : Op (Space ι κ W)}

theorem Bound.mul (hp : Bound X x b) (hq : Bound Y y c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ 1) :
    Bound (X*Y) (x+y) (b+c) := by
  obtain ⟨α,ia,P,A,B,w,ha,hb,hp,rfl,h⟩ := hp
  obtain ⟨γ,ig,Q,C,D,v,hc,hd,hq,rfl,h'⟩ := hq
  refine ⟨α × γ,inferInstance,P.fuse Q,A*C,B*D,_,by positivity,by positivity,
    hp.fuse hq hx hy (by assumption) ha hb,eval_fuse _ _,?_⟩
  rw [weightCost_fuse,exp_add]
  apply le_trans _ (mul_le_mul h h' (mul_nonneg (by positivity) (weightCost_nonneg _))
    (exp_pos _).le)
  exact le_of_eq (by ring)

theorem Bound.pow (hp : Bound X x b) (hx : 0 ≤ x) (n : ℕ) (hn : 0 < n)
    (h : n*x ≤ 1) : Bound (X^n) (n*x) (n*b) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n; simpa
    rw [Nat.cast_succ, add_mul, one_mul] at h
    rw [pow_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact (ih (by omega) (by linarith)).mul hp (by positivity) hx h

theorem Bound.iterate (n : ℕ) (hn : 0 < n) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (h : Bound X (x/n) (b/n)) : Bound (X^n) x b := by
  have hne : (n:ℝ) ≠ 0 := by positivity
  have h' := h.pow (by positivity) n hn (by rwa [mul_div_cancel₀ _ hne])
  rwa [mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne] at h'

variable [Nonempty ι] [Nonempty κ] {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]

theorem Bound.det (hp : Bound X x b) (hx : 0 ≤ x) (hx' : x ≤ 1) (a d : Layer W)
    (L : n → Op ι) (R : n → Op κ)
    (hl : ∀ i, unitBall (1-x) (L i)) (hr : ∀ j, unitBall (1-x) (R j)) :
    ‖(sectionMatrix (block X a d) L R).det‖ ≤
      (exp b / √(Fintype.card n:ℝ)^k)^Fintype.card n := by
  obtain ⟨α,ia,P,A,B,w,ha,hb,hp,rfl,h⟩ := hp
  refine (hp.det hx hx' ha hb a d L R hl hr).trans ?_
  exact pow_le_pow_left₀ (div_nonneg (mul_nonneg (by positivity) (weightCost_nonneg _))
    (by positivity)) (div_le_div_of_nonneg_right h (by positivity)) _

omit [Nonempty ι] [Nonempty κ] [Nonempty n] [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [DecidableEq ι] [DecidableEq κ] in
theorem continuous_section (a d : Layer W) (L : n → Op ι) (R : n → Op κ) :
    Continuous (fun X : Op (Space ι κ W) => ‖(sectionMatrix (block X a d) L R).det‖) := by
  apply Continuous.norm
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  apply Continuous.matrix_trace
  apply Continuous.matrix_mul
  · exact continuous_const
  · exact continuous_matrix fun p q => continuous_id.matrix_elem (p,a) (q,d)

variable [∀ i, Nonempty (W i)]

/-- A first-order network gives a determinant inequality for the *exact*
exponential. No uniform bound on the number of virtual states is required. -/
theorem limit_det (E : Energy (Space ι κ W)) (z : ℂ) (hz : 0 ≤ z.re) (hz' : z.re ≤ 1)
    (F : ℝ → Op (Space ι κ W)) (h0 : F 0 = 1)
    (hd : HasDerivAt F ((-z) • E.mat) 0)
    (hs : ∀ N : ℕ, 0 < N → Bound (F (N:ℝ)⁻¹) (z.re/N) (b/N))
    (a d : Layer W) (L : n → Op ι) (R : n → Op κ)
    (hl : ∀ i, unitBall (1-z.re) (L i)) (hr : ∀ j, unitBall (1-z.re) (R j)) :
    ‖(sectionMatrix (block (heat E z) a d) L R).det‖ ≤
    (exp b / √(Fintype.card n:ℝ)^k)^Fintype.card n := by
  have ht := ((continuous_section a d L R).tendsto _).comp (product_formula h0 hd)
  apply le_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with N hn
  exact (Bound.iterate N hn hz hz' (hs N hn)).det hz hz' a d L R hl hr

omit [Nonempty ι] [Nonempty κ] [∀ i, Nonempty (W i)] [DecidableEq ι] [DecidableEq κ] in
theorem block_entry (X : Op (Space ι κ W)) (a d : Layer W) (L : Op ι) (R : Op κ) :
    trace (matKron L R * block X a d) =
      trace (matKron (matKron L R) (Matrix.single d a 1) * X) := by
  rw [trace_pair,trace_pair]
  simp only [Fintype.sum_prod_type,matKron,Matrix.single_apply,ite_and,mul_ite,
    mul_one,mul_zero,ite_mul,zero_mul,block,of_apply]
  simp

theorem thermal_entry (E : Energy (Space ι κ W)) (z : ℂ) (hz : 0 < z.re)
    (hz' : z.re ≤ 1) (a d : Layer W) (L : Op ι) (R : Op κ)
    (hl : unitBall (1-z.re) L) (hr : unitBall (1-z.re) R) :
    ‖trace (matKron L R * block (cp E.gibbs z) a d)‖ ≤ 1 := by
  have hx := sub_nonneg.mpr hz'
  have h : unitBall (1-z.re) (Matrix.single d a (1:ℂ)) :=
    (unitBall_iff _ _).mpr (sx_single _ hx _ _).le
  have hu := unitBall.kron hx (unitBall.kron hx hl hr) h
  rw [block_entry]
  exact (trace_pair_le hz.le hz' _ _).trans
    (mul_le_one₀ ((unitBall_iff _ _).mp hu) (sx_nonneg _ _) ((unitBall_iff _ _).mp (cp_ball _ hz.le)))

omit [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [Nonempty ι] [Nonempty κ] [Nonempty n] [Fintype n] [DecidableEq n] [∀ i, Nonempty (W i)] in
theorem scale_section (a d : Layer W) (L : n → Op ι) (R : n → Op κ)
    (c : ℂ) (X : Op (Space ι κ W)) :
    sectionMatrix (block (c • X) a d) L R = c • sectionMatrix (block X a d) L R := by
  have h : block (c • X) a d = c • block X a d := rfl
  rw [h]
  ext i j
  simp [sectionMatrix]

end JointAreaLaws.Net
