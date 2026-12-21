import JointAreaLaws.Rates.Search

/-! One schedule for both time regimes. Only the sampling radius and the choice of boundary fields depend on the regime. -/
noncomputable section
namespace JointAreaLaws.Rates
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Field
namespace Plan
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (a : Plan)
    {b r c : ℝ} {z : ℂ}

def schedule (f : Step.Side.Alpha A ↪ Fin a.dim) : Schedule A A (a.Inner A) a.dim where
  left := f
  right := f
  weight := a.gate
  budget := a.bulk
  ends := a.endCost
  threshold := a.cutoff
  initial := a.initial
  power := a.levels
  rank := a.rank

theorem length_cap : (a.dim:ℝ) ≤ exp (24*a.length:ℝ) := by
  rw [dim,Nat.cast_pow,Nat.cast_ofNat]
  exact bit_upper (by push_cast;linarith)

theorem length_floor : exp (12*a.length:ℝ) ≤ (a.dim:ℝ) := by
  rw [dim,Nat.cast_pow,Nat.cast_ofNat]
  exact bit_lower (by push_cast;linarith)

theorem lbase : (a.L:ℝ) ≤ a.base := by
  rw [base,Nat.cast_mul];exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [a.wideR])

theorem disk_size (hb : 0 < b) : a.disk b*b ≤ a.u :=
  (mul_le_mul_of_nonneg_right (min_le_right _ _) hb.le).trans_eq (div_mul_cancel₀ _ hb.ne')

theorem weak_bulk (_hr : 0 ≤ r) (hz : a.ticks*r*b ≤ a.base) :
    r*(2*a.link b) ≤ a.bulk := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr a.tick_pos : 0 < (a.ticks:ℝ))
  rw [bulk_exact,link]
  linarith [mul_le_mul_of_nonneg_right hz a.base_pos.le,sq_nonneg (a.base:ℝ)]

theorem filtered_bulk (hb : 1 ≤ b) (hr : 0 ≤ r) (hz : a.ticks*r*b ≤ 3*a.u) :
    r*(2*a.link b+a.fields b) ≤ a.bulk := by
  have hu : a.ticks*r*b ≤ 3*(a.base:ℝ) := hz.trans (by linarith [a.u_base])
  have ht : (a.ticks:ℝ)*r ≤ 3*(a.base:ℝ) :=
    (le_mul_of_one_le_right (by positivity) hb).trans hu
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr a.tick_pos : 0 < (a.ticks:ℝ))
  rw [bulk_exact,link,fields]
  linarith [mul_le_mul_of_nonneg_right hu a.base_pos.le,
    mul_le_mul_of_nonneg_right ht a.base_pos.le,sq_nonneg (a.base:ℝ)]

variable {a}

omit [DecidableEq A] in
theorem Alphabet.capacity (ha : Alphabet A a) : Fintype.card (Step.Side.Alpha A) ≤ a.dim := by
  have hl : (Fintype.card A:ℝ) ≤ exp a.base :=
    (log_dim (le_trans (by linarith [log_nonneg (Kernel.dim_one A),a.lbase,ha.cost] :
      log (Fintype.card A) ≤ (a.base:ℝ)) le_rfl))
  have h₂ := power_exp hl (Nat.cast_nonneg _) 2 (y := 2*a.base) (by norm_num)
  have ht := add_exp h₂ (le_of_eq exp_zero.symm)
    (by linarith [a.length_base,a.base_min] : 1+2*(a.base:ℝ) ≤ 12*a.length)
    (by linarith [a.length_base,a.base_min])
  unfold Step.Side.Alpha;rw [Fintype.card_option,Fintype.card_prod,← sq]
  exact_mod_cast ht.trans a.length_floor

omit [DecidableEq A] in
theorem Alphabet.fits (ha : Alphabet A a) (f : Step.Side.Alpha A ↪ Fin a.dim)
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hz : r*(2*a.link b+c) ≤ a.bulk) :
    (a.schedule f).Fits (2*a.link b) c r := by
  have he : (Fintype.card (A × A):ℝ)*a.gate^2 ≤ a.endCost := by
    rw [endCost,bulk,Fintype.card_prod,Nat.cast_mul,← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast ha.size) _)
      (sq_nonneg _)
  refine ⟨a.gate_pos,?_,hz,he,he,a.scan (ha.register.trans (by linarith [a.base_min]))⟩
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc) hr).trans hz

omit [DecidableEq A] in
theorem Alphabet.direct (ha : Alphabet A a) (f : Step.Side.Alpha A ↪ Fin a.dim)
    (hz : ‖z‖*b ≤ a.base) :
    (a.schedule f).Fits (2*a.link b) 0 ‖a.slice z‖ := by
  apply ha.fits _ (norm_nonneg _) le_rfl
  rw [add_zero];exact a.weak_bulk (norm_nonneg _) (by rwa [slice_norm])

omit [DecidableEq A] in
theorem Alphabet.sample (ha : Alphabet A a) (f : Step.Side.Alpha A ↪ Fin a.dim)
    {D : ℝ} (hb : 1 ≤ b) (hd : 0 < D) (hD : D*b ≤ a.u) :
    (a.schedule f).Fits (2*a.link b) (a.fields b) (a.dt*(3*D)) := by
  have hr : 0 ≤ a.dt*(3*D) := by have := a.dt_pos;positivity
  apply ha.fits _ hr (a.fields_nn (by linarith))
  apply a.filtered_bulk hb hr
  rw [← mul_assoc,unit_time,one_mul,mul_assoc];linarith

end Plan


end JointAreaLaws.Rates
