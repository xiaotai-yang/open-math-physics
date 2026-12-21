import JointAreaLaws.Rates.Normal
import JointAreaLaws.Shadow.Represent

/-! A global error estimate for the rounded physical output at the chosen local precision. -/
noncomputable section
namespace JointAreaLaws.Rates
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process Port Channel Loop
namespace Plan
variable {I J A : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype A] [DecidableEq A] [Nonempty A]
    {a : Plan} {p : Perm I} {z : ℂ} {E : Finset I → Energy (I → a.Physical A)}
    {B : I → Op (a.Register A × a.Register A)} {P : I → a.Package A J}

def unitError (a : Plan) (X : Type) [Fintype X] :=
  (Fintype.card X:ℝ)*(4/2^(3*a.size))

omit [DecidableEq J] [DecidableEq A] in
theorem emitted (a : Plan) {m : ℕ} (hn : (m:ℝ) ≤ exp a.prec)
    (ha : Alphabet A a) (hj : a.Fits J) :
    m * Emit.cost (Active J) a.fault a.inverse (a.unitError (a.Physical A)) ≤ a.margin := by
  let L := a.logSize
  have h₁ : (m:ℝ) ≤ exp L := hn.trans (exp_le_exp.mpr a.prec_log)
  have h₂ := power_exp hj.card (Nat.cast_nonneg _) 2 (y := 2*L) (by push_cast;linarith)
  have h₃ := ha.physical_bound
  have h₄ : (4:ℝ) ≤ exp L := bound_exp (by unfold L;linarith [a.log_min])
  have h₅ := power_exp a.fault_le (zero_le_one.trans a.fault_one) 2 (y := 8*L)
    (by push_cast;unfold L;linarith)
  have ht := mul_exp h₁ (mul_exp h₂ (mul_exp (mul_exp h₃ h₄ (by norm_num) le_rfl)
    (mul_exp a.inverse_le h₅ (sq_nonneg _) le_rfl) (mul_nonneg a.inverse_pos.le (sq_nonneg _))
      le_rfl) (by have := a.inverse_pos;positivity) le_rfl)
      (by have := a.inverse_pos;positivity) (z := 100*a.logSize) (by unfold L;linarith [a.log_min])
  unfold Emit.cost unitError
  apply le_trans _ (a.fp ht)
  simp only [← mul_div_assoc,div_mul_eq_mul_div]
  apply div_le_div₀ (by have := a.inverse_pos;positivity) (by exact le_of_eq (by ring)) (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem margin_scaled (a : Plan) {t : ℝ} (ht : t ≤ 1/2) :
    2*a.margin*exp (2+1*t) + a.margin*exp (1*t) ≤ a.error := by
  have hx := mul_exp (bound_exp (by norm_num : (2:ℝ) ≤ 1+1)) (le_refl (exp (-(20*a.prec:ℝ))))
    (exp_pos _).le le_rfl
  apply add_exp (mul_exp hx le_rfl (exp_pos _).le le_rfl)
    (mul_exp le_rfl le_rfl (exp_pos _).le le_rfl)
    <;> linarith [a.prec_min]

theorem error_one (a : Plan) : a.error ≤ 1 := exp_le_one_iff.mpr (by linarith [a.prec_min])
theorem error_pos (a : Plan) : 0 < a.error := exp_pos _

def output (a : Plan) (p : Perm I) (U : I → Tile (Active J) (a.Physical A)) :=
  renameOp (order p (a.Register A) (a.Register A) (a.Register A)) (evaluate p U)

omit [DecidableEq J] in
theorem Certificate.raw (h : a.Certificate p B P E z) (hz : z.re ≤ 1/2)
    (hu : Process.total a.weight E univ ≤ exp 1 * (E ∅).Z) :
    Estimate (E ∅) z (Data.chainOp a.levels p B P) a.error := by
  apply (h.step hz hu).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left
    (by unfold margin;positivity : 0 ≤ 2*a.margin*exp (2+1*z.re))).trans
    (a.margin_scaled hz)) (exp_pos _).le

theorem Certificate.emitted (h : a.Certificate p B P E z) (ha : Alphabet A a)
    (hz : z.re ≤ 1/2) (hp : 0 < z.re)
    (hu : Process.total a.weight E univ ≤ exp 1 * (E ∅).Z)
    (j : J) (U : I → Tile (Active J) (a.Physical A))
    (he : ∀ i l r x y,‖U i l r x y -
      Port.gate exclude (fun i => Port.raw (tables a.levels p B P j i)) i l r x y‖ ≤
        4/2^(3*a.size)) :
    Estimate (E ∅) z (a.output p U) a.error := by
  have ht := h.limit j hz hu
  have hi := h.invert j
  letI : Nonempty J := ⟨j⟩
  have hg := Emit.perturb_le ht.physical hp (by linarith) a.fault_one
    (mul_nonneg (exp_pos _).le (exp_pos _).le) ht.weights a.inverse_pos hi
    (show 0 ≤ a.unitError (a.Physical A) by unfold unitError;positivity)
    (U := U) (fun i l r => Shadow.norm_from_entries _ (by positivity) (he i l r))
    (a.emitted h.groups ha h.labels) a.margin_small
  let Q := Data.chainOp a.levels p B P
  have hd : sx z.re (a.output p U-Q) ≤ 2*a.margin *
      (exp (2+1*z.re)*Process.volume (E ∅) z.re) := by
    unfold Q output
    rw [Port.chain p B P j,← map_sub]
    exact (sx_relabel _ _ _).trans_le hg
  unfold Estimate
  rw [show a.output p U - heat (E ∅) z =
    (a.output p U - Q)+(Q-heat (E ∅) z) by abel]
  apply (sx_triangle hp (by linarith) _ _).trans
  apply (add_le_add hd (h.step hz hu)).trans
  rw [← mul_assoc,← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (a.margin_scaled hz) (exp_pos _).le

end Plan


end JointAreaLaws.Rates
