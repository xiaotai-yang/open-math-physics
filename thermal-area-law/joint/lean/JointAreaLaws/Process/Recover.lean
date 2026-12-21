import JointAreaLaws.Process.Flags

/-! Accuracy on the original chain once the total flag weight is bounded. This includes the real half step and both complex quarter steps. -/
noncomputable section
namespace JointAreaLaws.Process
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]
    {G : I → Energy X} {E : Finset I → Energy (I → X)}
    {A : Op (I → X)} {z : ℂ} {n : ℕ} {x η a d ε t u : ℝ}
    {V : I → Op (Fin n → X)}

theorem weight_compare (hd : 0 < d) (hd' : d ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hu : total d E univ ≤ exp u * (E ∅).Z) (F : Finset I) :
    d^F.card * volume (E F) t ≤ exp (u*t)*volume (E ∅) t := by
  have hp : 0 < d^F.card := pow_pos hd _
  have hk : (d^F.card)^2 * (E F).Z ≤ exp u * (E ∅).Z :=
    (single_le_sum (f := fun S : Finset I => (d^S.card)^2 * (E S).Z)
      (fun _ _ => mul_nonneg (sq_nonneg _) (Energy.Z_pos _).le) (mem_univ F)).trans hu
  have he := log_le_log (mul_pos (pow_pos hp _) (Energy.Z_pos _)) hk
  rw [log_mul (pow_pos hp _).ne' (Energy.Z_pos _).ne',log_pow,log_mul (exp_pos _).ne'
    (Energy.Z_pos _).ne',log_exp] at he
  have hh := log_nonpos hp.le (pow_le_one₀ hd.le hd')
  norm_num only [Nat.cast_ofNat] at he
  rw [volume,volume,← exp_log hp,← exp_add,← exp_add,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right he ht,mul_le_mul_of_nonpos_right ht' hh]

theorem Circuit.original (h : Circuit A G E z n x η) (ht : n*z.re ≤ 1/2)
    (hd : 0 < d) (hd' : d ≤ 1) (ha : 0 ≤ a)
    (he : overhead (Fintype.card I) a (n*η) d ≤ ε)
    (hu : total d E univ ≤ exp u * (E ∅).Z)
    (hv : ∀ i, Bound history (V i - trajectory (Fin n) (G i) z) a) :
    sx (n*z.re) (connect A n V - heat (E ∅) (n*z)) ≤
      ε * (exp (u*(n*z.re))*volume (E ∅) (n*z.re)) := by
  have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ((stepLoss_nonneg _).trans h.budget)
  have hf := h.approximate ∅ V ha (fun i _ => hv i)
  have hh := weighted_residual hd ∅ a (n*η) (fun S => volume (E S) (n*z.re)) hf
  simp only [branch,piecewise_empty,card_empty,pow_zero,one_mul,disjoint_empty_left,if_true,
    empty_union,weighted] at hh
  have hl := weight_compare hd hd' (mul_nonneg (Nat.cast_nonneg _) h.time.le) ht hu
  refine hh.trans ((sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hl S)
    (mul_nonneg (exp_pos _).le (price_nonneg (by positivity) hm S))).trans ?_)
  rw [← Finset.sum_mul,← Finset.mul_sum,price_sum]
  exact mul_le_mul_of_nonneg_right he (mul_nonneg (exp_pos _).le (exp_pos _).le)

theorem normalize_error {M : Op X} {D : Energy X} (hz : 0 ≤ z.re)
    (h : sx z.re (M - heat D z) ≤ ε * volume D z.re) :
    sx z.re (Complex.exp (-(log D.Z*z)) • M - cp D.gibbs z) ≤ ε := by
  rw [cp_from_heat,← smul_sub,sx_smul hz,Complex.norm_exp,Complex.neg_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,exp_neg]
  exact (inv_mul_le_iff₀ (exp_pos _)).mpr (by rw [mul_comm];exact h)


end JointAreaLaws.Process
