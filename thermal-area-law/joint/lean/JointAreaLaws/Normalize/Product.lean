import JointAreaLaws.Normalize.Exp

/-! Relative error of the product of rational scale factors. A logarithmic estimate absorbs the number of groups before returning to the original scale. -/
noncomputable section
namespace JointAreaLaws.Normalize
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine Wiring CkgGap
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {d R t : ℕ} {M : Mode} {C : Context I} {T : Tape I}
    {D : Context J} {g : J → I} {f : I → Job M d R t}
variable {X K : I → Type} {B : Type} [Format B] [∀ i,Fintype (K i)]
    [∀ i,DecidableEq (K i)] {U : Device C T f X B} {soft : Bool}
    {V : Shadow.Shape (Engine.zero U.setup.known) K} {seed : ∀ i,K i}

variable (j : Job M d R t) {q z : ℚ}

def Close (j : Job M d R t) (q : ℚ) :=
  |(q:ℝ)^rows j / Rates.scalar j.energy - 1| ≤ 6*j.slack

theorem relative (hm : Packing.Suitable M d R t)
    (hz : |(z:ℝ)-log j.energy.Z| ≤ 2*j.plan.delta)
    (hq : |(q:ℝ)-exp (power j z)| ≤ tiny (extra j)) :
    |(q:ℝ)-exp (power j z)| * (exp (power j z))⁻¹ ≤ exp (-(4*j.plan.prec:ℝ)) := by
  have ht : tiny (extra j) ≤ exp (-((window j:ℝ)+4*j.plan.prec)) :=
    tiny_upper (by unfold extra;push_cast;exact le_rfl)
  have he := (abs_le.mp (power_bound j hm hz)).1
  rw [← exp_neg]
  apply (mul_le_mul (hq.trans ht) (exp_le_exp.mpr (show -((power j z:ℝ)) ≤ window j by linarith))
    (exp_pos _).le (exp_pos _).le).trans
  rw [← exp_add];exact exp_le_exp.mpr (by linarith)

theorem group_log (hm : Packing.Suitable M d R t)
    (hz : |(z:ℝ)-log j.energy.Z| ≤ 2*j.plan.delta)
    (hq : |(q:ℝ)-exp (power j z)| ≤ tiny (extra j)) :
    0 < (q:ℝ) ∧ |(rows j:ℝ)*log q - (-(z:ℝ)/2)| ≤ 2*j.plan.delta := by
  have hr := relative j hm hz hq
  have hl : exp (-(4*j.plan.prec:ℝ)) ≤ j.plan.delta :=
    exp_le_exp.mpr (by linarith [j.plan.prec_min])
  have hb := log_continuity (exp_pos _) (hr.trans (hl.trans j.plan.delta_small))
  refine ⟨hb.1,?_⟩
  have hv : (rows j:ℝ) ≤ exp j.plan.prec :=
    (Nat.cast_le.mpr (geometry j hm.radius).bound).trans
      (j.n_le.trans (exp_le_exp.mpr j.plan.p_prec))
  have hn : 0 < (rows j:ℝ) := by exact_mod_cast row_pos j
  have he : -(z:ℝ)/2 = (rows j:ℝ) * (power j z:ℝ) := by
    unfold power;push_cast;field_simp
  rw [he,← mul_sub,abs_mul,abs_of_pos hn]
  have hd := hb.2.trans (mul_le_mul_of_nonneg_left hr (by norm_num))
  rw [Real.log_exp] at hd
  apply (mul_le_mul hv hd (abs_nonneg _) (exp_pos _).le).trans
  rw [mul_left_comm,← exp_add,Plan.delta]
  exact le_of_eq (by congr 2;ring)

theorem close (hm : Packing.Suitable M d R t)
    (hz : |(z:ℝ)-log j.energy.Z| ≤ 2*j.plan.delta)
    (hq : |(q:ℝ)-exp (power j z)| ≤ tiny (extra j)) :
    Close j q := by
  obtain ⟨hp,hl⟩ := group_log j hm hz hq
  let v := (q:ℝ)^rows j/Rates.scalar j.energy
  have hv : 0 < v := div_pos (pow_pos hp _) (scalar_pos _)
  have ht : |log v| ≤ 3*j.slack := by
    unfold v;rw [log_div (pow_pos hp _).ne' (scalar_pos _).ne',
      Real.log_pow,Rates.scalar,Real.log_exp]
    rw [abs_le] at hz hl ⊢
    constructor <;> linarith [delta_small j hm.enough]
  have he := abs_exp_sub_one_le (ht.trans (by linarith [j.slack_small,j.slack_pos]))
  rw [exp_log hv] at he
  change |v-1| ≤ _
  linarith

theorem parameters (h : U.Ready soft V seed) :
    ∃ z q : I → ℚ,Output.Local C T z ∧ Output.Local C T q ∧ ∀ i,
      |(z i:ℝ)-log (f i).H.E.Z| ≤ (f i).ε ∧ Close (f i) (q i) := by
  obtain ⟨z,hz,he⟩ := logZ h
  obtain ⟨q,hq,ha⟩ := scale_value U.setup U.ok hz he
  refine ⟨z,q,hz,hq,fun i => ⟨(physical_log _ U.ok.enough (he i)).trans ?_,
    close _ U.ok (he i) (ha i)⟩⟩
  unfold Job.slack;linarith [(f i).ask.eps]


end JointAreaLaws.Normalize
