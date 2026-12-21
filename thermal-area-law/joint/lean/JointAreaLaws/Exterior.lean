import JointAreaLaws.Link

/-! Exteriors and a perturbation that is a sum of adjacent tensor products. -/
noncomputable section
namespace JointAreaLaws
open Gibbs Matrix CkgGap Finset Real
open scoped Matrix.Norms.L2Operator Kronecker

variable {ι κ : Type} {k : ℕ} {W : Fin k → Type}
variable [Fintype ι] [Fintype κ] [∀ i, Fintype (W i)]
  [DecidableEq ι] [DecidableEq κ] [∀ i, DecidableEq (W i)]

omit [Fintype ι] [Fintype κ] [∀ i, Fintype (W i)] [DecidableEq ι] [DecidableEq κ] in
theorem word_id_middle (L : Op ι) (R : Op κ) :
    word L R (fun i => (1 : Op (W i))) = matKron (matKron L R) (1 : Op (Layer W)) := by
  ext a b
  change _ * (∏ i, (1 : Op (W i)) (a.2 i) (b.2 i)) =
    _ * (1 : Op (Layer W)) a.2 b.2
  congr 1
  by_cases h : a.2 = b.2
  · rw [h, Matrix.one_apply_eq, prod_eq_one (fun _ _ => Matrix.one_apply_eq _)]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [prod_eq_zero (f := fun i => (1 : Op (W i)) (a.2 i) (b.2 i)) (mem_univ i) (Matrix.one_apply_ne hi), Matrix.one_apply_ne h]

omit [Fintype ι] [Fintype κ] [∀ i, Fintype (W i)] in
theorem word_one : word (1 : Op ι) (1 : Op κ) (fun i => (1 : Op (W i))) = 1 := by
  rw [word_id_middle,matKron_one,matKron_one]

def zeroEnergy (ν : Type) [Fintype ν] [DecidableEq ν] : Energy ν where
  U := 1
  unit := (unitary _).one_mem
  E _ := 0

@[simp] theorem zeroEnergy_mat : (zeroEnergy ι).mat = 0 := by simp [Energy.mat,zeroEnergy]
@[simp] theorem zeroEnergy_heat (z : ℂ) : heat (zeroEnergy ι) z = 1 := by simp [heat]
@[simp] theorem zeroEnergy_Z : (zeroEnergy ι).Z = Fintype.card ι := by
  simp [Energy.Z,zeroEnergy]

namespace Net

variable [Nonempty ι] [Nonempty κ] [∀ i, Nonempty (W i)]

omit [Nonempty ι] [Nonempty κ] in
theorem bound_ends {x : ℝ} (L : Op ι) (R : Op κ) {a b : ℝ}
    (hl : sx x L ≤ exp a) (hr : sx x R ≤ exp b) :
    Bound (matKron (matKron L R) (1 : Op (Layer W))) x (a+b) := by
  let P : Net ι κ W Unit := ⟨fun _ => L,fun _ => R,fun _ _ _ => 1⟩
  refine ⟨Unit,inferInstance,P,exp a,exp b,fun _ _ => 1,(exp_pos _).le,(exp_pos _).le,
    ⟨fun _ _ => zero_le_one,fun _ => by rw [mul_one];exact hl,
      fun _ => by rw [mul_one];exact hr,?_⟩,?_,?_⟩
  · intro i s t
    simp [P,opNorm_one]
  · rw [eval,Fintype.sum_unique]; exact word_id_middle L R
  · simp [weightCost,exp_add]

/-- The perturbation budget is the sum of the absolute coefficients of
local product words. The identity expansion consumes no budget. -/
inductive LocalSum : Op (Space ι κ W) → ℝ → Prop
  | zero : LocalSum 0 0
  | single {X} (hx : Link X) (c : ℂ) : LocalSum (c • X) ‖c‖
  | add {X Y b c} : LocalSum X b → LocalSum Y c → LocalSum (X+Y) (b+c)
  | mono {X b c} : LocalSum X b → b ≤ c → LocalSum X c

variable {X : Op (Space ι κ W)} {b : ℝ}

omit [Nonempty ι] [Nonempty κ] [∀ i, Nonempty (W i)] in
theorem LocalSum.nonneg (h : LocalSum X b) : 0 ≤ b := by
  induction h with
  | zero => exact le_rfl
  | single => exact norm_nonneg _
  | add _ _ ih ik => exact add_nonneg ih ik
  | mono _ he ih => exact ih.trans he

omit [Nonempty ι] [Nonempty κ] [∀ i, Nonempty (W i)] in
theorem LocalSum.sum {α : Type} (s : Finset α) (f : α → Op (Space ι κ W)) (c : α → ℝ)
    (h : ∀ i ∈ s, LocalSum (f i) (c i)) : LocalSum (∑ i ∈ s, f i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (LocalSum.zero (ι := ι) (κ := κ) (W := W))
  | @insert a s hst ih =>
    rw [sum_insert hst,sum_insert hst]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

omit [Nonempty ι] [Nonempty κ] [∀ i, Nonempty (W i)] in
theorem Bound.mono {x c : ℝ} (h : Bound X x b) (e : b ≤ c) : Bound X x c := by
  obtain ⟨α,inst,P,A,B,w,ha,hb,hp,he,hc⟩ := h
  exact ⟨α,inst,P,A,B,w,ha,hb,hp,he,hc.trans (exp_le_exp.mpr e)⟩

theorem LocalSum.step (h : LocalSum X b) (z : ℂ) :
    ∃ F : ℝ → Op (Space ι κ W), F 0 = 1 ∧ HasDerivAt F ((-z) • X) 0 ∧
      ∀ N : ℕ, 0 < N → Bound (F (N:ℝ)⁻¹) 0 (‖z‖ * b/N) := by
  induction h with
  | zero =>
    refine ⟨fun _ => 1,rfl,by simpa using hasDerivAt_const (0:ℝ) (1:Op (Space ι κ W)),?_⟩
    intro N hn
    have e := bound_ends (W := W) (x := 0) (1:Op ι) (1:Op κ) (a := 0) (b := 0)
      (by simp [opNorm_one]) (by simp [opNorm_one])
    simpa [matKron_one] using e
  | @single Y hy c =>
    refine ⟨fun t : ℝ => 1 + t • ((-z) • c • Y),by dsimp only; exact congrArg (fun a => (1:Op (Space ι κ W)) + a) (zero_smul ℝ _) |>.trans (add_zero _),?_,?_⟩
    · simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const ((-z) • c • Y)).const_add
        (1:Op (Space ι κ W)))
    · intro N hn
      have k := hy.bound (((N:ℂ)⁻¹) * (-z*c))
      rw [norm_mul,norm_inv,Complex.norm_natCast,norm_mul,norm_neg,
        ← smul_smul,← smul_smul,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.coe_smul] at k
      rw [div_eq_inv_mul]
      exact k
  | add _ _ ih ik =>
    obtain ⟨F,hf,df,bf⟩ := ih
    obtain ⟨G,hg,dg,bg⟩ := ik
    refine ⟨fun t => F t * G t,by simp [hf,hg],?_,?_⟩
    · simpa only [hf,hg,one_mul,mul_one,smul_add] using df.mul dg
    · intro N hn
      have e := (bf N hn).mul (bg N hn) le_rfl le_rfl (by norm_num)
      rwa [mul_add,add_div,← zero_add (0:ℝ)]
  | mono _ he ih =>
    obtain ⟨F,hf,df,bf⟩ := ih
    exact ⟨F,hf,df,fun N hn => (bf N hn).mono (by gcongr)⟩

def exterior (W : Fin k → Type) [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    [∀ i, Nonempty (W i)] (D : Energy ι) (G : Energy κ) : Energy (Space ι κ W) :=
  (D.pair G).pair (zeroEnergy (Layer W))

theorem exterior_mat (D : Energy ι) (G : Energy κ) :
    (exterior W D G).mat = matKron
      (matKron D.mat (1 : Op κ) + matKron (1 : Op ι) G.mat) (1 : Op (Layer W)) := by
  rw [exterior, Energy.pair_mat, Energy.pair_mat, zeroEnergy_mat, kronecker_zero, add_zero]
  rfl

theorem exterior_heat (D : Energy ι) (G : Energy κ) (z : ℂ) :
    heat (exterior W D G) z = matKron (matKron (heat D z) (heat G z)) (1 : Op (Layer W)) := by
  rw [exterior,heat_product,heat_product,zeroEnergy_heat]

theorem exterior_bound (D : Energy ι) (G : Energy κ) (z : ℂ) (hz : 0 ≤ z.re) :
    Bound (heat (exterior W D G) z) z.re (log (exterior W D G).Z * z.re) := by
  rw [exterior_heat]
  apply (bound_ends _ _ (heat_bound D hz) (heat_bound G hz)).mono
  rw [exterior,Energy.pair_Z,Energy.pair_Z,zeroEnergy_Z,log_mul
    (mul_pos D.Z_pos G.Z_pos).ne' (by positivity),log_mul D.Z_pos.ne' G.Z_pos.ne']
  have hm : 0 ≤ log (Fintype.card (Layer W)) := log_nonneg (by
    exact_mod_cast (Fintype.card_pos (α := Layer W)))
  nlinarith

end Net
end JointAreaLaws
