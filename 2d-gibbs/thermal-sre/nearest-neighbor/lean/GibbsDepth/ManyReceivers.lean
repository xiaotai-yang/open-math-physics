import GibbsDepth.BoundedTests
import GibbsDepth.RegisterChannels

/-!
# Lemma 10: averaging over many receivers, and its version given a record

`many_receivers` is Eq. (174). For a state on a reference `R` and a nonempty list of `n` receivers, the
mean of the scores `P(ω_{R i})` is at most `J(F → R) + 8 √(I(R : F) / n)`. The receivers may have different
dimensions. `many_regions` is the same statement for disjoint regions of a family of registers.

`recorded_receivers` is Eq. (201). For `n` batches and `m` disjoint receivers in each batch the bound is
`3 √(k/n) + 8 √(k/m)`, so it is `11 √(k/n)` for `m = n`. The measurement of the earlier batches has Kraus
matrices `M x b` that may depend on the reading `x` of the classical record. The variants are
`recorded_receivers_fin` (for `m = n`), `recorded_receivers_povm` (effects instead of Kraus matrices),
`recorded_receivers_joint` (one measurement of the record and the earlier batches together) and
`batch_receivers` (no record).

The section on `steer` contains the facts that its supremum is finite (`steer_bddAbove`), that it bounds
every measurement (`le_steer`) and that it does not increase under a channel or a partial trace on the
measured system (`steer_send_le`, `steer_part_le`).

The proof follows the paper, with these changes.

* `double_step`: the new list consists of the outputs that were not used and of the outputs of one channel
  of Lemma 9, instead of the outputs of two channels. The number of receivers grows by the factor 3/2 in
  both cases.
* The receivers are not embedded into a common space or permuted at random. The inputs of the channel are
  selected one after another (`select`). The potential of this selection is the information in the selected
  registers plus a multiple of the change of the mean score of the others.
* `long_list`: the bound for a very long list uses the conditional purity of the reference in place of the
  mutual information, since only a bounded potential is needed. The measurement is the informationally
  complete one of `ThermalSeparability.Receivers.effect`. The constant depends on the dimensions, and it
  disappears in the limit.
* The induction in `short_list` runs from long lists to short ones.
* `info_gain` is the inequality behind the choice of the batch: the information that is left after a
  measurement, plus half of the squared mean trace norm by which it moves the reference, is at most the
  original information.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset Gibbs JointAreaLaws CkgGap ThermalSeparability Real
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker MatrixOrder Pointwise

namespace GibbsDepth

namespace ManyReceivers

/-! ### Measurements of one factor -/

theorem sum_four {I J K L M : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [AddCommMonoid M]
    (f : I → J → K → L → M) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ j, ∑ i, f i j k l := by
  have h1 : ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ p : J × I, ∑ q : K × L, f p.2 p.1 q.1 q.2 := by
    simp only [Fintype.sum_prod_type]
    exact sum_comm
  rw [h1, sum_comm]
  simp only [Fintype.sum_prod_type]

section Measure
variable {R F G A C κ : Type} [Fintype R] [Fintype F] [Fintype G] [Fintype A] [Fintype C] [Fintype κ]
  [DecidableEq R] [DecidableEq F] [DecidableEq G] [DecidableEq A] [DecidableEq C]

theorem after_eq (X : Gibbs.Op (R × F)) (E : Gibbs.Op F) : after X E = Receivers.sample X E := by
  rw [after, ← snd_eq]; rfl

theorem after_apply (X : Gibbs.Op (R × F)) (E : Gibbs.Op F) (r s : R) :
    after X E r s = ∑ i, ∑ j, X (r, i) (s, j) * E j i := by
  rw [after_eq, Receivers.sample_apply]

theorem after_psd {X : Gibbs.Op (R × F)} (hX : X.PosSemidef) {E : Gibbs.Op F} (hE : E.PosSemidef) :
    (after X E).PosSemidef := by
  rw [after_eq]; exact Receivers.sample_pos hX hE

theorem after_sum {X : Gibbs.Op (R × F)} {E : κ → Gibbs.Op F} (hE : IsPOVM E) :
    ∑ b, after X (E b) = matPtrace2 X := by
  simp only [after_eq]
  rw [← map_sum, hE.2, Receivers.sample_one]

/-- The trace norm by which a measurement moves the reference. -/
def moved (X : Gibbs.Op (R × F)) (E : κ → Gibbs.Op F) : ℝ :=
  ∑ b, trNorm (after X (E b) - (trace (after X (E b))) • matPtrace2 X)

theorem moved_nonneg (X : Gibbs.Op (R × F)) (E : κ → Gibbs.Op F) : 0 ≤ moved X E :=
  sum_nonneg fun _ _ => trNorm_nonneg _

theorem trNorm_sub_le (X Y : Gibbs.Op R) : trNorm (X - Y) ≤ trNorm X + trNorm Y := by
  have h := trNorm_add_le X ((-1 : ℂ) • Y)
  rw [trNorm_smul, norm_neg, norm_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at h
  exact h

theorem moved_le_two (ω : State (R × F)) {E : κ → Gibbs.Op F} (hE : IsPOVM E) : moved ω.mat E ≤ 2 := by
  have h1 : ∀ b, trNorm (after ω.mat (E b) - (trace (after ω.mat (E b))) • matPtrace2 ω.mat) ≤
      2 * (trace (after ω.mat (E b))).re := fun b => by
    have hp := after_psd ω.psd (hE.1 b)
    have h0 := Complex.nonneg_iff.mp hp.trace_nonneg
    refine (trNorm_sub_le _ _).trans ?_
    rw [trNorm_smul, ← left_mat, trNorm_state, mul_one, trNorm_of_posSemidef hp,
      show trace (after ω.mat (E b)) = (((trace (after ω.mat (E b))).re : ℝ) : ℂ) from
        Complex.ext rfl h0.2.symm, Complex.norm_real, Real.norm_of_nonneg h0.1, Complex.ofReal_re]
    linarith
  have h2 : ∑ b, (trace (after ω.mat (E b))).re = 1 := by
    rw [← Complex.re_sum, ← trace_sum, after_sum hE, trace_matPtrace2, ω.trace_mat, Complex.one_re]
  calc moved ω.mat E ≤ ∑ b, 2 * (trace (after ω.mat (E b))).re := sum_le_sum fun b _ => h1 b
    _ = 2 := by rw [← mul_sum, h2, mul_one]

end Measure
end ManyReceivers

/-! ### Basic properties of `steer` -/

section Steer
open ManyReceivers
variable {R F G A C κ : Type} [Fintype R] [Fintype F] [Fintype G] [Fintype A] [Fintype C] [Fintype κ]
  [DecidableEq R] [DecidableEq F] [DecidableEq G] [DecidableEq A] [DecidableEq C]

/-- `J(F → R)` is nonnegative. -/
theorem steer_nonneg (X : Gibbs.Op (R × F)) : 0 ≤ steer X := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨κ, _, E, -, rfl⟩
  exact moved_nonneg X E

/-- The supremum in the definition of `steer` is finite. -/
theorem steer_bddAbove (ω : State (R × F)) :
    BddAbove {s | ∃ (κ : Type) (_ : Fintype κ) (E : κ → Gibbs.Op F), IsPOVM E ∧
      s = ∑ b, trNorm (after ω.mat (E b) - (trace (after ω.mat (E b))) • matPtrace2 ω.mat)} := by
  refine ⟨2, ?_⟩
  rintro _ ⟨κ, _, E, hE, rfl⟩
  exact moved_le_two ω hE

/-- Every measurement of `F` moves the reference by at most `J(F → R)`. -/
theorem le_steer (ω : State (R × F)) {E : κ → Gibbs.Op F} (hE : IsPOVM E) :
    ∑ b, trNorm (after ω.mat (E b) - (trace (after ω.mat (E b))) • matPtrace2 ω.mat) ≤
      steer ω.mat :=
  le_csSup (steer_bddAbove ω) ⟨κ, inferInstance, E, hE, rfl⟩

theorem isPOVM_one : IsPOVM fun _ : Unit => (1 : Gibbs.Op F) :=
  ⟨fun _ => PosSemidef.one, by simp⟩

/-- A bound for all measurements is a bound for `steer`. -/
theorem steer_le {X : Gibbs.Op (R × F)} {c : ℝ}
    (h : ∀ (κ : Type) [Fintype κ] (E : κ → Gibbs.Op F), IsPOVM E → moved X E ≤ c) : steer X ≤ c := by
  refine csSup_le ⟨_, Unit, inferInstance, _, isPOVM_one, rfl⟩ ?_
  rintro _ ⟨κ, _, E, hE, rfl⟩
  exact h κ E hE

theorem steer_le_two (ω : State (R × F)) : steer ω.mat ≤ 2 := steer_le fun _ _ _ hE => moved_le_two ω hE

/-- `steer` does not increase if every measurement of the new system comes from one of the old. -/
theorem steer_le_of_pull {ω : State (R × F)} {X : Gibbs.Op (R × G)}
    (h : ∀ (κ : Type) [Fintype κ] (E : κ → Gibbs.Op G), IsPOVM E →
      ∃ E' : κ → Gibbs.Op F, IsPOVM E' ∧ ∀ b, after X (E b) = after ω.mat (E' b)) :
    steer X ≤ steer ω.mat := by
  have hr : matPtrace2 X = matPtrace2 ω.mat := by
    obtain ⟨E', hE', e⟩ := h Unit _ isPOVM_one
    rw [← after_sum (X := X) isPOVM_one, ← after_sum (X := ω.mat) hE']
    exact sum_congr rfl fun b _ => e b
  refine steer_le fun κ _ E hE => ?_
  obtain ⟨E', hE', e⟩ := h κ E hE
  refine le_trans (le_of_eq ?_) (le_steer ω hE')
  simp only [moved, e, hr]

/-- A measurement after the channel with matrix `T` is a measurement before it. -/
theorem after_send (T : Gibbs.Op (F × G)) (X : Gibbs.Op (R × F)) (E : Gibbs.Op G) :
    after (send T X) E = after X (after T Eᵀ) := by
  ext r s
  simp only [after_apply, send, of_apply, transpose_apply, sum_mul, mul_sum]
  rw [sum_four]
  exact sum_congr rfl fun b _ => sum_congr rfl fun d _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun i _ => mul_assoc _ _ _

/-- The effects of a measurement after a channel, before the channel. -/
theorem IsPOVM.pull {T : Gibbs.Op (F × G)} (hT : T.PosSemidef) (h1 : matPtrace2 T = 1) {E : κ → Gibbs.Op G}
    (hE : IsPOVM E) : IsPOVM fun b => after T (E b)ᵀ := by
  refine ⟨fun b => after_psd hT (hE.1 b).transpose, ?_⟩
  simp only [after_eq]
  rw [← map_sum, ← transpose_sum, hE.2, transpose_one, Receivers.sample_one, h1]

/-- `steer` does not increase under a channel on the measured system. -/
theorem steer_send_le {T : Gibbs.Op (F × G)} (hT : T.PosSemidef) (h1 : matPtrace2 T = 1)
    (ω : State (R × F)) : steer (send T ω.mat) ≤ steer ω.mat :=
  steer_le_of_pull fun _ _ E hE => ⟨_, hE.pull hT h1, fun b => after_send T ω.mat (E b)⟩

/-- A measurement of a factor is a measurement of the whole system. -/
theorem after_read (e : A × C ≃ F) (X : Gibbs.Op (R × F)) (E : Gibbs.Op A) :
    after (Receivers.read R e X) E = after X (includeAt e E) := by
  have h : ∀ p q, includeAt e E (e p) (e q) = E p.1 q.1 * if p.2 = q.2 then 1 else 0 := fun p q => by
    simp [includeAt, onFactor_apply, kroneckerMap_apply, one_apply]
  ext r s
  simp only [after_apply, Receivers.read_apply]
  rw [← e.sum_comp]
  simp_rw [← e.sum_comp (fun j => _ * includeAt e E j _)]
  simp only [Fintype.sum_prod_type, h, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    if_true, sum_mul]
  exact sum_congr rfl fun i _ => sum_comm

theorem IsPOVM.include (e : A × C ≃ F) {E : κ → Gibbs.Op A} (hE : IsPOVM E) :
    IsPOVM fun b => includeAt e (E b) := by
  refine ⟨fun b => ?_, by rw [← map_sum, hE.2, map_one]⟩
  obtain ⟨K, hK⟩ := psd_gram (hE.1 b)
  change (includeAt e (E b)).PosSemidef
  rw [← hK, map_mul, embed_star]
  exact posSemidef_conjTranspose_mul_self _

/-- `steer` does not increase if a part of the measured system is discarded. -/
theorem steer_part_le (ω : State (R × F)) (e : A × C ≃ F) :
    steer (Receivers.part ω e).mat ≤ steer ω.mat := by
  rw [Receivers.part_mat]
  exact steer_le_of_pull fun _ _ E hE => ⟨_, hE.include e, fun b => after_read e ω.mat (E b)⟩

end Steer

namespace ManyReceivers

section Defect
variable {R B W A C Y : Type} [Fintype R] [Fintype B] [Fintype W] [Fintype A] [Fintype C] [Fintype Y]
  [DecidableEq R] [DecidableEq B] [DecidableEq W] [DecidableEq A] [DecidableEq C] [DecidableEq Y]

/-! ### The score of the bounded tests -/

theorem prodMarg_state (σ : State (R × Y)) :
    prodMarg σ.mat = ((left σ).prod (right σ)).mat := by
  rw [prodMarg, σ.trace_mat, inv_one, one_smul, State.prod_mat, left_mat, right_mat]

theorem eval_defect (σ : State (R × Y)) (M : Gibbs.Op (R × Y)) :
    evaluation M (σ.mat - prodMarg σ.mat) =
      (σ.mean M).re - (((left σ).prod (right σ)).mean M).re := by
  rw [prodMarg_state, map_sub, eval_mean, eval_mean]

/-- Every admissible test is bounded by the score of Eq. (156). -/
theorem test_le_pptDefect (σ : State (R × Y)) {M : Gibbs.Op (R × Y)} (hM : Admissible M) :
    (σ.mean M).re - (((left σ).prod (right σ)).mean M).re ≤ pptDefect σ.mat := by
  letI := nonempty_state σ
  rw [← eval_defect]
  exact ppt_test _ hM

theorem pptDefect_le (σ : State (R × Y)) {c : ℝ} (h : ∀ M : Gibbs.Op (R × Y), Admissible M →
    (σ.mean M).re - (((left σ).prod (right σ)).mean M).re ≤ c) : pptDefect σ.mat ≤ c :=
  ppt_le fun M hM => by rw [eval_defect]; exact h M hM

theorem S_eq_ent {X : Type} [Fintype X] [DecidableEq X] (ω : State X) : S ω = Reg.ent ω.mat := by
  rw [S_eq_vn, Reg.ent_eq ω.psd]

/-- Homogeneity of the score of Eq. (156). -/
theorem pptDefect_smul (X : Gibbs.Op (R × Y)) {c : ℝ} (hc : 0 ≤ c) :
    pptDefect ((c : ℂ) • X) = c * pptDefect X := by
  rcases hc.eq_or_lt with rfl | hc
  · have h : pptScores (0 : Gibbs.Op (R × Y)) = {0} := by
      ext r
      constructor
      · rintro ⟨M, -, rfl⟩; exact map_zero _
      · rintro rfl; exact pptScores_zero _
    have h2 : prodMarg (0 : Gibbs.Op (R × Y)) = 0 := by
      have : matPtrace2 (0 : Gibbs.Op (R × Y)) = 0 := by ext; simp [matPtrace2]
      rw [prodMarg, this, zero_kronecker, smul_zero]
    rw [Complex.ofReal_zero, zero_smul, zero_mul, pptDefect, h2, sub_zero, pptNorm, h, csSup_singleton]
  · have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have h1 : (c : ℂ) • X - prodMarg ((c : ℂ) • X) = (c : ℂ) • (X - prodMarg X) := by
      rw [prodMarg, prodMarg, trace_smul, matPtrace1_smul, matPtrace2_smul, smul_kronecker,
        kronecker_smul, smul_smul, smul_smul, smul_eq_mul, mul_inv, smul_sub, smul_smul]
      congr 2
      field_simp
    have h2 : pptScores ((c : ℂ) • (X - prodMarg X)) = c • pptScores (X - prodMarg X) := by
      have e : ∀ M : Gibbs.Op (R × Y), evaluation M ((c : ℂ) • (X - prodMarg X)) =
          c * evaluation M (X - prodMarg X) := fun M => by
        rw [Complex.coe_smul, map_smul, smul_eq_mul]
      ext r
      rw [Set.mem_smul_set]
      constructor
      · rintro ⟨M, hM, rfl⟩
        exact ⟨_, ⟨M, hM, rfl⟩, (e M).symm⟩
      · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
        exact ⟨M, hM, (e M).symm⟩
    rw [pptDefect, h1, pptNorm, h2, Real.sSup_smul_of_nonneg hc.le, smul_eq_mul]
    rfl

/-! ### The score after a channel -/

/-- A channel does not change the reference. -/
theorem ptr2_send {T : Gibbs.Op (B × W)} (h1 : matPtrace2 T = 1) (X : Gibbs.Op (R × B)) :
    matPtrace2 (send T X) = matPtrace2 X := by
  ext r s
  have h : ∀ d b, ∑ y, T (d, y) (b, y) = if d = b then 1 else 0 := fun d b =>
    (congrFun (congrFun h1 d) b).trans (one_apply)
  simp only [matPtrace2, send, of_apply]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, h, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]

theorem ptr2_read (e : A × C ≃ W) (X : Gibbs.Op (R × W)) :
    matPtrace2 (Receivers.read R e X) = matPtrace2 X := by
  ext r s
  simp only [matPtrace2, Receivers.read_apply]
  rw [← e.sum_comp, Fintype.sum_prod_type]

theorem ptr1_read (e : A × C ≃ W) (X : Gibbs.Op (R × W)) :
    matPtrace1 (Receivers.read R e X) = restrictTo e (matPtrace1 X) := by
  ext a a'
  simp only [matPtrace1, Receivers.read_apply, restrictTo, matPtrace2, submatrix_apply]
  exact sum_comm

theorem restrictTo_transpose (e : A × C ≃ W) (X : Gibbs.Op W) : restrictTo e Xᵀ = (restrictTo e X)ᵀ := rfl

theorem ptRight_kron (X : Gibbs.Op R) (Z : Gibbs.Op Y) : ptRight (X ⊗ₖ Zᵀ) = X ⊗ₖ Z := rfl

theorem left_rim (ρ : State ((R × B) × W)) : (left (rimState ρ)).mat = (left (left ρ)).mat := by
  ext r s
  simp only [rimState, left_mat, State.relabel_mat, matPtrace2, submatrix_apply, outerEquiv,
    Equiv.coe_fn_symm_mk]
  exact sum_comm

theorem right_rim (ρ : State ((R × B) × W)) : (right (rimState ρ)).mat = (right ρ).mat := by
  ext r s
  simp only [rimState, left_mat, right_mat, State.relabel_mat, matPtrace2, matPtrace1, submatrix_apply,
    outerEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]

/-- The new receiver has almost the score of the old one. The product terms agree exactly, since the
channel sends the marginal of its input to the transposed marginal of the output. -/
theorem pptDefect_transfer {ρ : State ((R × B) × W)} {T : Gibbs.Op (B × W)}
    (h : Transfers ρ T) (e : A × C ≃ W) {σ : State (R × A)}
    (hσ : σ.mat = Receivers.read R e (send T (left ρ).mat)) :
    pptDefect (rimState (Receivers.part ρ e)).mat ≤
      pptDefect σ.mat + √(2 * conditional (Receivers.part ρ e)) := by
  set τ := rimState (Receivers.part ρ e)
  have hl : (left σ).mat = (left τ).mat := by
    rw [left_mat, hσ, ptr2_read, ptr2_send h.trace_one, left_rim, left_mat (left _), Receivers.part_ref]
  have hr : (right σ).mat = (right τ).matᵀ := by
    rw [right_mat, hσ, ptr1_read, h.marginal, restrictTo_transpose, right_rim, right_mat (Receivers.part ρ e),
      Receivers.part_mat, ptr1_read, right_mat]
  refine pptDefect_le τ fun M hM => ?_
  have k1 := (abs_le.mp (h.tests A C e M hM)).2
  have k2 := test_le_pptDefect σ (pt_preserves hM)
  have k3 : ((left σ).prod (right σ)).mean (ptRight M) = ((left τ).prod (right τ)).mean M := by
    rw [State.mean, State.mean, State.prod_mat, State.prod_mat, hl, hr, trace_mul_comm, ← pt_trace,
      ptRight_kron, trace_mul_comm]
  have k4 : σ.mean (ptRight M) = trace (ptRight M * Receivers.read R e (send T (left ρ).mat)) := by
    rw [State.mean, hσ, trace_mul_comm]
  rw [k3, k4] at k2
  linarith

end Defect

/-! ### Selecting the receivers that are used as inputs -/

section Select
variable {ι P : Type*} [Fintype ι] [DecidableEq ι] {B : P → Finset ι} {Φ : P → ℝ} {Δ : P → ι → ℝ}
  {k : ℝ} {m : ℕ}

/-- One step of the selection. The first term of the potential collects information, the second one
is a multiple of the mean of `a` over the receivers that are left. -/
theorem select_step (step : ∀ p, ∀ i ∉ B p, ∃ p', B p' = insert i (B p) ∧ Φ p + Δ p i ≤ Φ p')
    (a : ι → ℝ) (hm : m ≤ Fintype.card ι) (lam : ℝ) {p : P} (hp : #(B p) < m)
    (h : 0 < ∑ i ∈ (B p)ᶜ, (Δ p i - lam * a i - k / m)) :
    ∃ p', #(B p') = #(B p) + 1 ∧
      Φ p + (m - #(B p)) * lam * ((∑ i ∈ (B p)ᶜ, a i) / (Fintype.card ι - #(B p))) + k / m <
      Φ p' + (m - #(B p')) * lam * ((∑ i ∈ (B p')ᶜ, a i) / (Fintype.card ι - #(B p'))) := by
  have hc : #(B p)ᶜ = Fintype.card ι - #(B p) := card_compl _
  have hr : (0:ℝ) < Fintype.card ι - #(B p) := by
    rw [sub_pos]; exact_mod_cast hp.trans_le hm
  have hcr : (#(B p)ᶜ : ℝ) = Fintype.card ι - #(B p) := by
    rw [hc, Nat.cast_sub (hp.le.trans hm)]
  set A := ∑ i ∈ (B p)ᶜ, a i
  set l := #(B p)
  set n := Fintype.card ι
  choose q hq hq' using step p
  have key : ∑ i ∈ (B p)ᶜ, (Φ p + (m - l) * lam * (A / (n - l)) + k / m) <
      ∑ i ∈ (B p)ᶜ, (Φ p + Δ p i + (m - l - 1) * lam * ((A - a i) / (n - l - 1))) := by
    have e1 : ∑ i ∈ (B p)ᶜ, (Φ p + (m - l) * lam * (A / (n - l)) + k / m) =
        (n - l) * (Φ p + k / m) + (m - l) * lam * A := by
      rw [sum_const, nsmul_eq_mul, hcr]; field_simp; ring
    have e2 : ∑ i ∈ (B p)ᶜ, ((m - l - 1) * lam * ((A - a i) / (n - l - 1))) =
        (m - l - 1) * lam * A := by
      rw [← mul_sum, ← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul, hcr]
      change (m - l - 1) * lam * (((n - l) * A - A) / (n - l - 1)) = _
      by_cases h1 : (n:ℝ) - l - 1 = 0
      · have h2 : (m:ℝ) - l - 1 = 0 := by
          have h3 : n = l + 1 := by
            have : (n:ℝ) = l + 1 := by linarith
            exact_mod_cast this
          have h4 : m = l + 1 := by omega
          rw [h4]; push_cast; ring
        rw [h2]; ring
      · field_simp
    rw [e1, sum_add_distrib, sum_add_distrib, e2, sum_const, nsmul_eq_mul, hcr]
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcr] at h
    linarith
  obtain ⟨i, hi, hlt⟩ := exists_lt_of_sum_lt key
  have hi' : i ∉ B p := mem_compl.mp hi
  have hB := hq i hi'
  have hcard : #(B (q i hi')) = l + 1 := by rw [hB, card_insert_of_notMem hi']
  refine ⟨q i hi', hcard, hlt.trans_le ?_⟩
  have h5 : ∑ j ∈ (B (q i hi'))ᶜ, a j = A - a i := by
    rw [hB, compl_insert, eq_sub_iff_add_eq, sum_erase_add _ _ hi]
  rw [h5, hcard]
  push_cast
  have h6 := hq' i hi'
  have h7 : (m : ℝ) - (l + 1) = m - l - 1 := by ring
  have h8 : (n : ℝ) - (l + 1) = n - l - 1 := by ring
  rw [h7, h8]
  linarith

/-- The selection. Some short list has little information left on average, up to a multiple of the
change of the mean of `a`. This replaces the random permutation in the proof of Lemma 10. -/
theorem select {p₀ : P} (h0 : B p₀ = ∅) (h0' : 0 ≤ Φ p₀)
    (step : ∀ p, ∀ i ∉ B p, ∃ p', B p' = insert i (B p) ∧ Φ p + Δ p i ≤ Φ p')
    (hk : ∀ p, Φ p ≤ k) (a : ι → ℝ) (ha : ∑ i, a i = 0) (hm : 0 < m) (hm' : m ≤ Fintype.card ι)
    (lam : ℝ) : ∃ p, #(B p) < m ∧ ∑ i ∈ (B p)ᶜ, (Δ p i - lam * a i - k / m) ≤ 0 := by
  by_contra! hcon
  let Ψ : P → ℝ := fun p =>
    Φ p + (m - #(B p)) * lam * ((∑ i ∈ (B p)ᶜ, a i) / (Fintype.card ι - #(B p)))
  have h1 : ∀ p, #(B p) < m → ∃ p', #(B p') = #(B p) + 1 ∧ Ψ p + k / m < Ψ p' := fun p hp =>
    select_step step a hm' lam hp (hcon p hp)
  have h2 : ∀ l ≤ m, ∃ p, #(B p) = l ∧ l * (k / m) ≤ Ψ p := by
    intro l
    induction l with
    | zero =>
      intro _
      refine ⟨p₀, by rw [h0, card_empty], ?_⟩
      simp only [Ψ, h0, compl_empty, ha, zero_div, mul_zero, add_zero, Nat.cast_zero, zero_mul]
      exact h0'
    | succ l ih =>
      intro hl
      obtain ⟨p, hp, hle⟩ := ih (by omega)
      obtain ⟨p', hp', hlt⟩ := h1 p (by omega)
      refine ⟨p', by omega, ?_⟩
      push_cast
      linarith
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  obtain ⟨p, hp, hle⟩ := h2 l (by omega)
  obtain ⟨p', hp', hlt⟩ := h1 p (by omega)
  have h3 : Ψ p' = Φ p' := by
    have : ((l + 1 : ℕ) : ℝ) - #(B p') = 0 := by rw [hp', hp]; ring
    simp only [Ψ, this, zero_mul, add_zero]
  have h5 := hk p'
  rw [h3] at hlt
  have h6 : (l : ℝ) * (k / (l + 1 : ℕ)) + k / (l + 1 : ℕ) = k := by
    have h7 : (l : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  linarith

/-- The selection in the form used below. On the receivers that are left, the mean of
`a i - c √(2 Δ i)` is at least the mean of `a` over all receivers minus `c √(2 k / m)`. -/
theorem select_sqrt {p₀ : P} (h0 : B p₀ = ∅) (h0' : 0 ≤ Φ p₀)
    (step : ∀ p, ∀ i ∉ B p, ∃ p', B p' = insert i (B p) ∧ Φ p + Δ p i ≤ Φ p')
    (hΔ : ∀ p, ∀ i ∉ B p, 0 ≤ Δ p i) (hk : ∀ p, Φ p ≤ k) (hk0 : 0 < k) (a : ι → ℝ) (hm : 0 < m)
    (hm' : m ≤ Fintype.card ι) {c : ℝ} (hc : 0 < c) :
    ∃ p, #(B p) < m ∧ #(B p)ᶜ * ((∑ i, a i) / Fintype.card ι - c * √(2 * (k / m))) ≤
      ∑ i ∈ (B p)ᶜ, (a i - c * √(2 * Δ p i)) := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast hm.trans_le hm'
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  set s := √(2 * (k / m))
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = 2 * (k / m) := Real.sq_sqrt (by positivity)
  set avg := (∑ i, a i) / Fintype.card ι
  have hl : 0 < s / c := by positivity
  obtain ⟨p, hp, h⟩ := select (Δ := Δ) h0 h0' step hk (fun i => a i - avg)
    (by rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ]; simp only [avg]; field_simp; ring)
    hm hm' (s / c)
  refine ⟨p, hp, ?_⟩
  have h1 : ∀ i ∈ (B p)ᶜ, c * √(2 * Δ p i) ≤ (Δ p i - s / c * (a i - avg) - k / m) / (s / c) +
      (a i - avg) + c * s := by
    intro i hi
    have hD := hΔ p i (mem_compl.mp hi)
    set x := √(2 * Δ p i)
    have hx : x ^ 2 = 2 * Δ p i := Real.sq_sqrt (by positivity)
    have e : (Δ p i - s / c * (a i - avg) - k / m) / (s / c) + (a i - avg) + c * s - c * x =
        c * (x - s) ^ 2 / (2 * s) := by
      have h2 : Δ p i = x ^ 2 / 2 := by linarith
      have h3 : k / m = s ^ 2 / 2 := by linarith
      rw [h2, h3]
      field_simp
      ring
    have : 0 ≤ c * (x - s) ^ 2 / (2 * s) := by positivity
    linarith
  have h2 := sum_le_sum h1
  have h3 : (∑ i ∈ (B p)ᶜ, (Δ p i - s / c * (a i - avg) - k / m)) / (s / c) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg h hl.le
  have h4 : ∑ i ∈ (B p)ᶜ, (a i - avg) = ∑ i ∈ (B p)ᶜ, a i - #(B p)ᶜ * avg := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, h4, sum_const, nsmul_eq_mul] at h2
  rw [sum_sub_distrib]
  linarith

end Select

/-! ### A channel on one factor, with the other factor retained -/

section Amplify
variable {R B W Y : Type} [Fintype R] [Fintype B] [Fintype W] [Fintype Y]
  [DecidableEq R] [DecidableEq B] [DecidableEq W] [DecidableEq Y]

/-- The matrix of the channel that applies `T` to the first factor and keeps the second one. -/
def amplify (T : Gibbs.Op (B × Y)) : Gibbs.Op ((B × W) × (Y × W)) :=
  of fun p q => if p.1.2 = p.2.2 ∧ q.1.2 = q.2.2 then T (p.1.1, p.2.1) (q.1.1, q.2.1) else 0

theorem amplify_psd {T : Gibbs.Op (B × Y)} (hT : T.PosSemidef) : (amplify (W := W) T).PosSemidef := by
  let D : Gibbs.Op ((B × W) × (Y × W)) := diagonal fun p => if p.1.2 = p.2.2 then 1 else 0
  have h : amplify (W := W) T =
      D * T.submatrix (fun p => (p.1.1, p.2.1)) (fun p => (p.1.1, p.2.1)) * Dᴴ := by
    ext p q
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul, amplify, of_apply, Pi.star_apply,
      submatrix_apply]
    split_ifs with h1 h2 h3 <;> simp_all
  rw [h]
  exact (hT.submatrix _).mul_mul_conjTranspose_same D

theorem amplify_trace {T : Gibbs.Op (B × Y)} (h1 : matPtrace2 T = 1) :
    matPtrace2 (amplify (W := W) T) = 1 := by
  ext ⟨b, w⟩ ⟨b', w'⟩
  have h : ∑ y, T (b, y) (b', y) = if b = b' then 1 else 0 :=
    (congrFun (congrFun h1 b) b').trans one_apply
  simp only [matPtrace2, amplify, of_apply, Fintype.sum_prod_type]
  rw [sum_comm]
  by_cases hw : w = w'
  · subst hw
    simp only [and_self, one_apply, Prod.mk.injEq, and_true, ← h]
    rw [sum_eq_single w (fun v _ hv => by simp [hv.symm]) (by simp)]
    simp
  · rw [one_apply, if_neg (fun h => hw (congrArg Prod.snd h))]
    refine sum_eq_zero fun v _ => sum_eq_zero fun y _ => if_neg fun h => hw (h.1.trans h.2.symm)

theorem send_amplify (T : Gibbs.Op (B × Y)) (X : Gibbs.Op (R × (B × W))) (r r' : R) (y y' : Y) (w w' : W) :
    send (amplify T) X (r, (y, w)) (r', (y', w')) =
      ∑ b, ∑ d, X (r, (b, w)) (r', (d, w')) * T (d, y') (b, y) := by
  simp only [send, amplify, of_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single w]
  · refine sum_congr rfl fun d _ => ?_
    rw [sum_eq_single w']
    · simp
    · intro v _ hv; simp [hv]
    · simp
  · intro v _ hv
    exact sum_eq_zero fun d _ => sum_eq_zero fun v' _ => by simp [hv]
  · simp

/-- Forgetting the retained factor. -/
theorem send_amplify_first (T : Gibbs.Op (B × Y)) (X : Gibbs.Op (R × (B × W))) (r r' : R) (y y' : Y) :
    ∑ w, send (amplify T) X (r, (y, w)) (r', (y', w)) =
      send T (of fun p q => ∑ w, X (p.1, (p.2, w)) (q.1, (q.2, w))) (r, y) (r', y') := by
  simp only [send_amplify]
  simp only [send, of_apply, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_comm

/-- Forgetting the output of the channel. -/
theorem send_amplify_second {T : Gibbs.Op (B × Y)} (h1 : matPtrace2 T = 1) (X : Gibbs.Op (R × (B × W)))
    (r r' : R) (w w' : W) :
    ∑ y, send (amplify T) X (r, (y, w)) (r', (y, w')) = ∑ b, X (r, (b, w)) (r', (b, w')) := by
  have h : ∀ d b, ∑ y, T (d, y) (b, y) = if d = b then 1 else 0 := fun d b =>
    (congrFun (congrFun h1 d) b).trans one_apply
  simp only [send_amplify]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, h, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]

end Amplify
end ManyReceivers

/-- The basis of all receivers, as pairs of a letter of the receiver `i` and one of the others. -/
def siteEquiv {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Type} (i : ι) :
    S i × Reg.Part S {i}ᶜ ≃ Reg.Joint S :=
  ((Reg.letter i).prodCongr (Equiv.refl _)).trans (Reg.glue {i})

namespace ManyReceivers
open Reg

/-! ### Lists of receivers -/

section Sites
variable {R ι C : Type} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι] [Fintype C]
  {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] {B : Finset ι} {i : ι}

theorem siteEquiv_same (a : S i) (z : Part S {i}ᶜ) : siteEquiv i (a, z) i = a :=
  glue_apply_mem _ _ (mem_singleton_self i)

theorem siteEquiv_ne (a : S i) (z : Part S {i}ᶜ) {j : ι} (hj : j ≠ i) :
    siteEquiv i (a, z) j = z ⟨j, by simpa using hj⟩ :=
  glue_apply_notMem _ _ (by simpa using hj)

/-- The reduction to one receiver does not depend on how the other receivers are listed. -/
theorem read_site (e : S i × C ≃ Joint S) (h1 : ∀ a c, e (a, c) i = a)
    (h2 : ∀ a a' c j, j ≠ i → e (a, c) j = e (a', c) j) (X : Gibbs.Op (R × Joint S)) :
    Receivers.read R e X = Receivers.read R (siteEquiv i) X := by
  ext ⟨r, a⟩ ⟨r', a'⟩
  rw [Receivers.read_apply, Receivers.read_apply]
  let f : C → Part S {i}ᶜ := fun c => ({i}ᶜ : Finset ι).restrict (e (a, c))
  have hf : ∀ b c, siteEquiv i (b, f c) = e (b, c) := by
    intro b c
    funext j
    by_cases hj : j = i
    · subst hj; rw [siteEquiv_same, h1]
    · rw [siteEquiv_ne _ _ hj]; exact h2 a b c j hj
  refine Fintype.sum_bijective f ⟨fun c c' h => ?_, fun z => ?_⟩ _ _ fun c => by
    change X (r, e (a, c)) (r', e (a', c)) = X (r, siteEquiv i (a, f c)) (r', siteEquiv i (a', f c))
    rw [hf, hf]
  · have h3 : e (a, c) = e (a, c') := by rw [← hf, ← hf, h]
    exact congrArg Prod.snd (e.injective h3)
  · obtain ⟨⟨b, c⟩, hw⟩ := e.surjective (siteEquiv i (a, z))
    have hb : b = a := by
      have := congrFun hw i
      rwa [h1, siteEquiv_same] at this
    subst hb
    refine ⟨c, ?_⟩
    have h4 : siteEquiv i (b, f c) = siteEquiv i (b, z) := (hf b c).trans hw
    exact congrArg Prod.snd ((siteEquiv i).injective h4)

/-- The state of the reference and the receiver `i`. -/
def recv (ω : State (R × Joint S)) (i : ι) : State (R × S i) := Receivers.part ω (siteEquiv i)

theorem recv_mat (ω : State (R × Joint S)) (i : ι) :
    (recv ω i).mat = Receivers.read R (siteEquiv i) ω.mat := Receivers.part_mat _ _

theorem union_singleton (B : Finset ι) (i : ι) : B ∪ {i} = insert i B := by
  rw [union_comm]; rfl

/-- The letters outside `B`, as pairs of a letter at `i` and one of the rest. -/
def outEquiv (hi : i ∉ B) : S i × Part S (insert i B)ᶜ ≃ Part S Bᶜ :=
  ((letter i).prodCongr (Equiv.refl _)).trans
    (join (disjoint_compl_union (union_singleton B i))
      (union_compl_eq (disjoint_singleton_right.mpr hi) (union_singleton B i)))

theorem glue_out (hi : i ∉ B) (x : Part S B) (a : S i) (z : Part S (insert i B)ᶜ) :
    glue B (x, outEquiv hi (a, z)) =
      glue (insert i B) (join (disjoint_singleton_right.mpr hi) (union_singleton B i)
        (x, letter i a), z) :=
  (glue_join (disjoint_singleton_right.mpr hi) (union_singleton B i) x (letter i a) z).symm

theorem outEquiv_same (hi : i ∉ B) (a : S i) (z : Part S (insert i B)ᶜ) :
    outEquiv hi (a, z) ⟨i, mem_compl.mpr hi⟩ = a :=
  join_apply_left (disjoint_compl_union (union_singleton B i))
    (union_compl_eq (disjoint_singleton_right.mpr hi) (union_singleton B i)) (letter i a) z
    (mem_singleton_self i) (mem_compl.mpr hi)

theorem outEquiv_ne (hi : i ∉ B) (a a' : S i) (z : Part S (insert i B)ᶜ) {j : ι} (hj : j ∈ Bᶜ)
    (hji : j ≠ i) : outEquiv hi (a, z) ⟨j, hj⟩ = outEquiv hi (a', z) ⟨j, hj⟩ := by
  have h : j ∈ (insert i B)ᶜ := by
    rw [mem_compl, mem_insert, not_or]; exact ⟨hji, mem_compl.mp hj⟩
  have h1 : ∀ a, outEquiv hi (a, z) ⟨j, hj⟩ = z ⟨j, h⟩ := fun a =>
    join_apply_right (disjoint_compl_union (union_singleton B i))
      (union_compl_eq (disjoint_singleton_right.mpr hi) (union_singleton B i)) (letter i a) z h hj
  rw [h1, h1]

/-- The state with the registers in `B` as memory and the others as outputs. -/
def split (ω : State (R × Joint S)) (B : Finset ι) : State ((R × Part S B) × Part S Bᶜ) :=
  (onRight ω (glue B)).relabel (Equiv.prodAssoc R (Part S B) (Part S Bᶜ))

theorem split_mat (ω : State (R × Joint S)) (B : Finset ι) (p q : (R × Part S B) × Part S Bᶜ) :
    (split ω B).mat p q = ω.mat (p.1.1, glue B (p.1.2, p.2)) (q.1.1, glue B (q.1.2, q.2)) := by
  rw [split, State.relabel_mat, onRight, State.relabel_mat]; rfl

/-- The information about the reference in the registers of `B`. -/
def memInfo (ω : State (R × Joint S)) (B : Finset ι) : ℝ := mutualInfo (Receivers.part ω (glue B))

/-- `I(R : i | B)`, for `i` outside `B`. -/
def gain (ω : State (R × Joint S)) (B : Finset ι) (i : ι) : ℝ :=
  if hi : i ∉ B then conditional (Receivers.part (split ω B) (outEquiv hi)) else 0

theorem gain_eq (ω : State (R × Joint S)) (hi : i ∉ B) :
    gain ω B i = conditional (Receivers.part (split ω B) (outEquiv hi)) := dif_pos hi

theorem gain_nonneg (ω : State (R × Joint S)) (B : Finset ι) (i : ι) : 0 ≤ gain ω B i := by
  by_cases hi : i ∉ B
  · rw [gain, dif_pos hi]; exact conditional_all _
  · rw [gain, dif_neg hi]

/-- The chain rule for one more register. -/
theorem memInfo_insert (ω : State (R × Joint S)) (hi : i ∉ B) :
    memInfo ω (insert i B) = memInfo ω B + gain ω B i := by
  have h := (mi_chain (Receivers.part (split ω B) (outEquiv hi))).1
  rw [gain_eq ω hi, memInfo, memInfo]
  have h1 : mutualInfo (left (Receivers.part (split ω B) (outEquiv hi))) =
      mutualInfo (Receivers.part ω (glue B)) := by
    refine mi_congr ?_
    rw [Receivers.part_ref, left_mat, Receivers.part_mat]
    ext p q
    simp only [matPtrace2, split_mat, Receivers.read_apply]
  let e : Part S B × S i ≃ Part S (insert i B) := ((Equiv.refl _).prodCongr (letter i)).trans
    (join (disjoint_singleton_right.mpr hi) (union_singleton B i))
  have h2 : mutualInfo (ungroup (Receivers.part (split ω B) (outEquiv hi))) =
      mutualInfo (Receivers.part ω (glue (insert i B))) := by
    rw [← onRight_info _ e]
    refine mi_congr ?_
    rw [ungroup, State.relabel_mat, onRight, State.relabel_mat, Receivers.part_mat, Receivers.part_mat]
    ext ⟨r, x, a⟩ ⟨r', x', a'⟩
    simp only [submatrix_apply, Receivers.read_apply, split_mat, Equiv.prodAssoc_symm_apply, glue_out]
    rfl
  rw [h1, h2] at h
  exact h

theorem memInfo_nonneg (ω : State (R × Joint S)) (B : Finset ι) : 0 ≤ memInfo ω B := mutual_nonneg _

theorem memInfo_le (ω : State (R × Joint S)) (B : Finset ι) : memInfo ω B ≤ mutualInfo ω :=
  Receivers.part_info _ _

/-- The receiver `i` outside `B`, as an output of the split state. -/
theorem recv_split (ω : State (R × Joint S)) (hi : i ∉ B) :
    (rimState (Receivers.part (split ω B) (outEquiv hi))).mat = (recv ω i).mat := by
  let e : S i × (Part S B × Part S (insert i B)ᶜ) ≃ Joint S :=
    { toFun := fun p => glue B (p.2.1, outEquiv hi (p.1, p.2.2))
      invFun := fun w => (((outEquiv hi).symm ((glue B).symm w).2).1, ((glue B).symm w).1,
        ((outEquiv hi).symm ((glue B).symm w).2).2)
      left_inv := fun p => by simp
      right_inv := fun w => by simp }
  rw [recv_mat, ← read_site e]
  · ext ⟨r, a⟩ ⟨r', a'⟩
    rw [Receivers.rim_part, Receivers.read_apply, Receivers.read_apply, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [rimState, left_mat, State.relabel_mat]
    simp only [matPtrace2, submatrix_apply, split_mat]
    rfl
  · intro a c
    exact (glue_apply_notMem _ _ hi).trans (outEquiv_same hi a c.2)
  · intro a a' c j hj
    change glue B (c.1, _) j = glue B (c.1, _) j
    by_cases h : j ∈ B
    · rw [glue_apply_mem _ _ h, glue_apply_mem _ _ h]
    · rw [glue_apply_notMem _ _ h, glue_apply_notMem _ _ h]
      exact outEquiv_ne hi a a' c.2 (mem_compl.mpr h) hj

end Sites

/-! ### Making more receivers -/

section Double
variable {R F G ι : Type} [Fintype R] [DecidableEq R] [Fintype F] [DecidableEq F] [Fintype G]
  [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] {B : Finset ι} {i : ι}

theorem steer_onRight_le (ω : State (R × F)) (e : G ≃ F) : steer (onRight ω e).mat ≤ steer ω.mat := by
  refine steer_le_of_pull fun κ _ E hE => ⟨fun b => (E b).submatrix e.symm e.symm, ⟨fun b =>
    (hE.1 b).submatrix _, ?_⟩, fun b => ?_⟩
  · have h : ∑ b, (E b).submatrix e.symm e.symm = (∑ b, E b).submatrix e.symm e.symm := by
      ext x y; simp [Matrix.sum_apply]
    rw [h, hE.2, submatrix_one_equiv]
  · ext r s
    rw [after_apply, after_apply, onRight, State.relabel_mat, ← e.sum_comp]
    refine sum_congr rfl fun x _ => ?_
    rw [← e.sum_comp]
    exact sum_congr rfl fun y _ => by simp

/-- The receivers of the doubled list: two copies of those outside `B`. -/
abbrev Twice (S : ι → Type) (B : Finset ι) : ↥Bᶜ ⊕ ↥Bᶜ → Type :=
  fun j => S (Sum.elim (fun i : ↥Bᶜ => (i : ι)) (fun i : ↥Bᶜ => (i : ι)) j)

/-- The letters of the doubled list as pairs. -/
def twiceEquiv (S : ι → Type) (B : Finset ι) :
    Joint (Twice S B) ≃ Part S Bᶜ × Part S Bᶜ where
  toFun w := (fun i => w (Sum.inl i), fun i => w (Sum.inr i))
  invFun p := fun j => match j with
    | Sum.inl i => p.1 i
    | Sum.inr i => p.2 i
  left_inv w := by funext j; cases j <;> rfl
  right_inv p := rfl

/-- The doubled list. One copy consists of the old outputs, the other one of the outputs of the channel
`T` that reads the registers in `B`. -/
theorem exists_doubled (ω : State (R × Joint S)) {T : Gibbs.Op (Part S B × Part S Bᶜ)}
    (hT : T.PosSemidef) (h1 : matPtrace2 T = 1) :
    ∃ ν : State (R × Joint (Twice S B)), mutualInfo ν ≤ mutualInfo ω ∧ steer ν.mat ≤ steer ω.mat ∧
      (∀ i : ↥Bᶜ, (recv ν (Sum.inr i)).mat = (recv ω (i : ι)).mat) ∧
      ∀ i : ↥Bᶜ, (recv ν (Sum.inl i)).mat =
        Receivers.read R (outEquiv (mem_compl.mp i.2)) (send T (left (split ω B)).mat) := by
  obtain ⟨τ, hτ, -, hi⟩ := channel_output (onRight ω (glue B)) (amplify_psd (W := Part S Bᶜ) hT)
    (amplify_trace h1)
  refine ⟨onRight τ (twiceEquiv S B), ?_, ?_, ?_, ?_⟩
  · rw [onRight_info]
    exact hi.trans_eq (onRight_info _ _)
  · refine (steer_onRight_le _ _).trans ?_
    rw [hτ]
    exact (steer_send_le (amplify_psd hT) (amplify_trace h1) _).trans (steer_onRight_le _ _)
  · intro i
    have hiB : (i : ι) ∉ B := mem_compl.mp i.2
    let e : Twice S B (Sum.inr i) × (Part S Bᶜ × Part S (insert (i : ι) B)ᶜ) ≃ Joint (Twice S B) :=
      { toFun := fun p => (twiceEquiv S B).symm (p.2.1, outEquiv hiB (p.1, p.2.2))
        invFun := fun w => (((outEquiv hiB).symm (twiceEquiv S B w).2).1, (twiceEquiv S B w).1,
          ((outEquiv hiB).symm (twiceEquiv S B w).2).2)
        left_inv := fun p => by simp
        right_inv := fun w => by simp }
    rw [recv_mat, ← read_site e]
    · rw [← recv_split ω hiB]
      ext ⟨r, a⟩ ⟨r', a'⟩
      rw [Receivers.read_apply, Fintype.sum_prod_type, sum_comm, Receivers.rim_part,
        Receivers.read_apply]
      refine sum_congr rfl fun z _ => ?_
      have h2 : ∀ y, (onRight τ (twiceEquiv S B)).mat (r, e (a, (y, z))) (r', e (a', (y, z))) =
          τ.mat (r, (y, outEquiv hiB (a, z))) (r', (y, outEquiv hiB (a', z))) := fun y => by
        rw [onRight, State.relabel_mat]
        change τ.mat (r, twiceEquiv S B ((twiceEquiv S B).symm _))
          (r', twiceEquiv S B ((twiceEquiv S B).symm _)) = _
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [sum_congr rfl fun y _ => h2 y, hτ, send_amplify_second h1, rimState, left_mat,
        State.relabel_mat]
      simp only [matPtrace2, submatrix_apply, split_mat, onRight, State.relabel_mat]
      rfl
    · intro a c
      exact outEquiv_same hiB a c.2
    · intro a a' c j hj
      rcases j with j | j
      · rfl
      · exact outEquiv_ne hiB a a' c.2 j.2 fun h => hj (congrArg Sum.inr (Subtype.ext h))
  · intro i
    have hiB : (i : ι) ∉ B := mem_compl.mp i.2
    let e : Twice S B (Sum.inl i) × (Part S (insert (i : ι) B)ᶜ × Part S Bᶜ) ≃ Joint (Twice S B) :=
      { toFun := fun p => (twiceEquiv S B).symm (outEquiv hiB (p.1, p.2.1), p.2.2)
        invFun := fun w => (((outEquiv hiB).symm (twiceEquiv S B w).1).1,
          ((outEquiv hiB).symm (twiceEquiv S B w).1).2, (twiceEquiv S B w).2)
        left_inv := fun p => by simp
        right_inv := fun w => by simp }
    rw [recv_mat, ← read_site e]
    · ext ⟨r, a⟩ ⟨r', a'⟩
      rw [Receivers.read_apply, Fintype.sum_prod_type, Receivers.read_apply]
      refine sum_congr rfl fun z _ => ?_
      have h2 : ∀ y, (onRight τ (twiceEquiv S B)).mat (r, e (a, (z, y))) (r', e (a', (z, y))) =
          τ.mat (r, (outEquiv hiB (a, z), y)) (r', (outEquiv hiB (a', z), y)) := fun y => by
        rw [onRight, State.relabel_mat]
        change τ.mat (r, twiceEquiv S B ((twiceEquiv S B).symm _))
          (r', twiceEquiv S B ((twiceEquiv S B).symm _)) = _
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [sum_congr rfl fun y _ => h2 y, hτ, send_amplify_first]
      congr 1
      ext p q
      rw [left_mat]
      simp only [matPtrace2, split_mat, onRight, State.relabel_mat, of_apply, submatrix_apply]
      rfl
    · intro a c
      exact outEquiv_same hiB a c.1
    · intro a a' c j hj
      rcases j with j | j
      · exact outEquiv_ne hiB a a' c.1 j.2 fun h => hj (congrArg Sum.inl (Subtype.ext h))
      · rfl

/-- One step of the proof of Lemma 10. A list of receivers can be replaced by a list that is longer by
the factor 3/2, at the cost of an error `√(2k/n)` in the mean score. -/
theorem double_step [Nonempty ι] (ω : State (R × Joint S)) {k : ℝ} (hk0 : 0 < k)
    (hk : mutualInfo ω ≤ k) : ∃ (B : Finset ι) (ν : State (R × Joint (Twice S B))),
      4 * #B < Fintype.card ι ∧ mutualInfo ν ≤ mutualInfo ω ∧ steer ν.mat ≤ steer ω.mat ∧
      (∑ i, pptDefect (recv ω i).mat) / Fintype.card ι ≤
        (∑ j, pptDefect (recv ν j).mat) / (2 * #Bᶜ : ℕ) + √2 * √(k / Fintype.card ι) := by
  set n := Fintype.card ι
  have hn : 0 < n := Fintype.card_pos
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set m := (n + 3) / 4
  have hm : 0 < m := by omega
  have hmn : m ≤ n := by omega
  have hm4 : n ≤ 4 * m := by omega
  have hm4' : (n:ℝ) ≤ 4 * m := by exact_mod_cast hm4
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨B, hB, hsel⟩ := select_sqrt (B := fun B : Finset ι => B) (Φ := memInfo ω) (Δ := gain ω)
    (p₀ := ∅) rfl (memInfo_nonneg ω ∅)
    (fun B i hi => ⟨insert i B, rfl, (memInfo_insert ω hi).ge⟩) (fun B i _ => gain_nonneg ω B i)
    (fun B => (memInfo_le ω B).trans hk) hk0 (fun i => pptDefect (recv ω i).mat) hm hmn
    (c := 1 / 2) (by norm_num)
  obtain ⟨T, hT⟩ := bounded_tests_channel (split ω B)
  obtain ⟨ν, hν1, hν2, hν3, hν4⟩ := exists_doubled ω hT.psd hT.trace_one
  refine ⟨B, ν, by omega, hν1, hν2, ?_⟩
  have hc : 0 < #Bᶜ := by rw [card_compl]; omega
  have hc' : (0:ℝ) < #Bᶜ := by exact_mod_cast hc
  -- the scores of the new list
  have h1 : ∑ j, pptDefect (recv ν j).mat ≥
      2 * ∑ i ∈ Bᶜ, (pptDefect (recv ω i).mat - 1 / 2 * √(2 * gain ω B i)) := by
    have h2 : ∀ i : ↥Bᶜ, pptDefect (recv ω (i : ι)).mat - √(2 * gain ω B i) ≤
        pptDefect (recv ν (Sum.inl i)).mat := fun i => by
      have hi := mem_compl.mp i.2
      have h := pptDefect_transfer hT (outEquiv hi) (hν4 i)
      rw [recv_split ω hi, ← gain_eq ω hi] at h
      exact sub_le_iff_le_add.mpr h
    have h3 : ∀ i : ↥Bᶜ, pptDefect (recv ν (Sum.inr i)).mat = pptDefect (recv ω (i : ι)).mat :=
      fun i => congrArg pptDefect (hν3 i)
    rw [Fintype.sum_sum_type, ← sum_add_distrib, mul_sum,
      ← sum_coe_sort Bᶜ fun i => 2 * (pptDefect (recv ω i).mat - 1 / 2 * √(2 * gain ω B i))]
    exact sum_le_sum fun i _ => by rw [h3]; linarith [h2 i]
  have h4 : 1 / 2 * √(2 * (k / m)) ≤ √2 * √(k / n) := by
    rw [← Real.sqrt_mul zero_le_two]
    have h5 : 2 * (k / m) ≤ 4 * (2 * (k / n)) := by
      rw [show (4:ℝ) * (2 * (k / n)) = 2 * (k / (n / 4)) by field_simp]
      gcongr
      linarith
    have h6 : √(2 * (k / m)) ≤ 2 * √(2 * (k / n)) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, h5.trans_eq ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      norm_num
    linarith
  rw [← sub_le_iff_le_add, le_div_iff₀ (by exact_mod_cast (by omega : 0 < 2 * #Bᶜ))]
  push_cast
  have h7 := mul_le_mul_of_nonneg_left h4 hc'.le
  nlinarith

end Double

/-! ### Purity as a potential -/

section Purity
variable {R Y V : Type} [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y] [Fintype V]

/-- The trace norm of a product with a positive factor. -/
theorem trNorm_kron_psd (A : Gibbs.Op R) {Z : Gibbs.Op Y} (hZ : Z.PosSemidef) :
    trNorm (A ⊗ₖ Z) = trNorm A * Z.trace.re := by
  have h : matAbs (A ⊗ₖ Z) = matAbs A ⊗ₖ Z := by
    refine posSemidef_sqrt_unique ((matAbs_posSemidef A).kronecker hZ) (matAbs_posSemidef _) ?_
    rw [matAbs_sq, ← mul_kronecker_mul, matAbs_sq, conjTranspose_kronecker, ← mul_kronecker_mul, hZ.1.eq]
  have h1 := trNorm_eq_trace_matAbs (A ⊗ₖ Z)
  rw [h, trace_kronecker, ← trNorm_eq_trace_matAbs] at h1
  have h2 := congrArg Complex.re h1
  rwa [Complex.ofReal_re, Complex.re_ofReal_mul] at h2

theorem trace_coe {X : Gibbs.Op R} (hX : X.PosSemidef) : ((X.trace.re : ℝ) : ℂ) = X.trace :=
  Complex.ext rfl (Complex.nonneg_iff.mp hX.trace_nonneg).2

theorem eq_zero_of_trace {X : Gibbs.Op R} (hX : X.PosSemidef) (h : X.trace.re = 0) : X = 0 := by
  rw [← hX.trace_eq_zero_iff, ← trace_coe hX, h, Complex.ofReal_zero]

theorem hs_le_trace {X : Gibbs.Op R} (hX : X.PosSemidef) : matHsNorm X ≤ X.trace.re := by
  by_cases h : X.trace.re = 0
  · rw [eq_zero_of_trace hX h]; simp [matHsNorm, matHsNormSq, matInner]
  · obtain ⟨ρ, he, hp⟩ := density_scale hX fun h0 => h (by rw [h0, trace_zero, Complex.zero_re])
    have he' : X = ((X.trace.re : ℝ) : ℂ) • ρ.mat := he.trans (Complex.coe_smul _ _).symm
    have h1 : matHsNorm X ^ 2 ≤ X.trace.re ^ 2 := by
      conv_lhs => rw [he', hs_scale]
      exact mul_le_of_le_one_right (sq_nonneg _) (purity_le_one ρ)
    exact le_of_sq_le_sq h1 hp.le

/-- The purity of an unnormalized state, in the form homogeneous of degree one. -/
def pur (X : Gibbs.Op R) : ℝ := matHsNorm X ^ 2 / X.trace.re

theorem pur_le {X : Gibbs.Op R} (hX : X.PosSemidef) : pur X ≤ X.trace.re := by
  have h0 := (Complex.nonneg_iff.mp hX.trace_nonneg).1
  have h1 := pow_le_pow_left₀ (matHsNorm_nonneg X) (hs_le_trace hX) 2
  rw [pur]
  exact div_le_of_le_mul₀ h0 h0 (by rw [← sq]; exact h1)

theorem pur_nonneg {X : Gibbs.Op R} (hX : X.PosSemidef) : 0 ≤ pur X :=
  div_nonneg (sq_nonneg _) (Complex.nonneg_iff.mp hX.trace_nonneg).1

/-- The purity that is gained when the parts `X v` of a state are distinguished. -/
def spread (X : V → Gibbs.Op R) : ℝ :=
  ∑ v, matHsNorm (X v - (((X v).trace.re / (∑ w, X w).trace.re : ℝ) : ℂ) • ∑ w, X w) ^ 2 / (X v).trace.re

theorem spread_nonneg {X : V → Gibbs.Op R} (hX : ∀ v, (X v).PosSemidef) : 0 ≤ spread X :=
  sum_nonneg fun v _ => div_nonneg (sq_nonneg _) (Complex.nonneg_iff.mp (hX v).trace_nonneg).1

/-- The purity gained by a label is a variance. -/
theorem sum_pur {X : V → Gibbs.Op R} (hX : ∀ v, (X v).PosSemidef) :
    ∑ v, pur (X v) = pur (∑ v, X v) + spread X := by
  set T := ∑ v, X v with hT
  set t := T.trace.re
  have ht : ∑ v, (X v).trace.re = t := by
    simp only [t, hT, trace_sum, Complex.re_sum]
  have h1 : ∀ v, matHsNorm (X v - (((X v).trace.re / t : ℝ) : ℂ) • T) ^ 2 / (X v).trace.re =
      pur (X v) - 2 / t * (trace ((X v)ᴴ * T)).re + (X v).trace.re / t ^ 2 * matHsNorm T ^ 2 := by
    intro v
    by_cases h0 : (X v).trace.re = 0
    · rw [h0, eq_zero_of_trace (hX v) h0]
      simp [pur, matHsNorm, matHsNormSq, matInner]
    · rw [hs_diff, hs_scale, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, pur]
      by_cases ht0 : t = 0
      · rw [ht0]; simp
      · field_simp
        ring
  have h2 : ∑ v, (trace ((X v)ᴴ * T)).re = matHsNorm T ^ 2 := by
    rw [← Complex.re_sum, ← trace_sum, ← sum_mul, ← conjTranspose_sum, matHsNorm_sq]; rfl
  have h3 : spread X = ∑ v, pur (X v) - 2 / t * matHsNorm T ^ 2 + t / t ^ 2 * matHsNorm T ^ 2 := by
    rw [spread, sum_congr rfl fun v _ => h1 v, sum_add_distrib, sum_sub_distrib, ← mul_sum, h2,
      ← sum_mul, ← sum_div, ht]
  rw [h3]
  change ∑ v, pur (X v) = matHsNorm T ^ 2 / t + _
  by_cases ht0 : t = 0
  · rw [ht0]; simp
  · field_simp
    ring

end Purity

/-! ### An informationally complete measurement of each receiver -/

section Tomography
variable {R Y : Type} [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] {i j : ι}

/-- An operator on the receiver `i`, as an operator on the whole list. -/
abbrev siteOp (i : ι) : Gibbs.Op (S i) →⋆ₐ[ℂ] Gibbs.Op (Joint S) := includeAt (siteEquiv i)

theorem siteOp_eq_place (i : ι) (G : Gibbs.Op (S i)) :
    siteOp i G = place {i} (G.submatrix (letter i).symm (letter i).symm) := by
  ext w w'
  obtain ⟨⟨a, z⟩, rfl⟩ := (siteEquiv i).surjective w
  obtain ⟨⟨a', z'⟩, rfl⟩ := (siteEquiv i).surjective w'
  have h1 : siteOp i G (siteEquiv i (a, z)) (siteEquiv i (a', z')) =
      G a a' * if z = z' then 1 else 0 := by
    simp [siteOp, includeAt, onFactor_apply, kroneckerMap_apply, one_apply]
  have h2 : ∀ (b : S i) y, siteEquiv i (b, y) = glue {i} (letter i b, y) := fun _ _ => rfl
  rw [h1, h2, h2, place_glue_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  split_ifs <;> simp

theorem siteOp_commute (h : i ≠ j) (G : Gibbs.Op (S i)) (G' : Gibbs.Op (S j)) :
    Commute (siteOp i G) (siteOp j G') := by
  rw [siteOp_eq_place, siteOp_eq_place]
  exact place_commute (disjoint_singleton.mpr h) _ _

/-- A measurement of some of the receivers, with finitely many outcomes. -/
structure Meas (S : ι → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] where
  B : Finset ι
  κ : Type
  [fin : Fintype κ]
  E : κ → Gibbs.Op (Joint S)
  povm : IsPOVM E
  comm : ∀ u, ∀ i ∉ B, ∀ G : Gibbs.Op (S i), Commute (E u) (siteOp i G)

attribute [instance] Meas.fin

/-- A product of commuting positive operators, one of them on a single receiver, is positive. -/
theorem mul_siteOp_psd {E : Gibbs.Op (Joint S)} (hE : E.PosSemidef) {i : ι}
    (hc : ∀ G : Gibbs.Op (S i), Commute E (siteOp i G)) {G : Gibbs.Op (S i)} (hG : G.PosSemidef) :
    (E * siteOp i G).PosSemidef := by
  obtain ⟨K, rfl⟩ := psd_gram hG
  have h1 : siteOp i Kᴴ = (siteOp i K)ᴴ := embed_star _ K
  have h2 : E * siteOp i (Kᴴ * K) = (siteOp i K)ᴴ * E * siteOp i K := by
    rw [map_mul, ← Matrix.mul_assoc, (hc Kᴴ).eq, h1]
  rw [h2]
  exact hE.conjTranspose_mul_mul_same _

/-- No measurement. -/
def Meas.trivial (S : ι → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] : Meas S where
  B := ∅
  κ := Unit
  E _ := 1
  povm := isPOVM_one
  comm _ _ _ _ := Commute.one_left _

/-- Measure one more receiver. -/
def Meas.next (p : Meas S) (i : ι) (hi : i ∉ p.B) [Nonempty (S i)] : Meas S where
  B := insert i p.B
  κ := p.κ × Receivers.Outcome (S i)
  E uv := p.E uv.1 * siteOp i (Receivers.effect uv.2)
  povm := by
    refine ⟨fun uv => mul_siteOp_psd (p.povm.1 _) (p.comm _ i hi) (Receivers.effect_psd _), ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, ← map_sum, Receivers.effect_sum, map_one, Matrix.mul_one, p.povm.2]
  comm uv j hj G := by
    rw [mem_insert, not_or] at hj
    exact (p.comm _ j hj.2 G).mul_left (siteOp_commute (Ne.symm hj.1) _ _)

/-- The purity of the reference given the outcome. -/
def Meas.purity (ω : State (R × Joint S)) (p : Meas S) : ℝ := ∑ u, pur (after ω.mat (p.E u))

/-- The gain of purity when the receiver `i` is measured as well. -/
def Meas.gain (ω : State (R × Joint S)) (p : Meas S) (i : ι) : ℝ :=
  ∑ u, spread fun v : Receivers.Outcome (S i) => after ω.mat (p.E u * siteOp i (Receivers.effect v))

theorem after_mul_sum {F V : Type} [Fintype F] [DecidableEq F] [Fintype V] (X : Gibbs.Op (R × F))
    (E : Gibbs.Op F) (G : V → Gibbs.Op F) : ∑ v, after X (E * G v) = after X (E * ∑ v, G v) := by
  simp only [after_eq, mul_sum, map_sum]

theorem Meas.sum_outcome (ω : State (R × Joint S)) (p : Meas S) (i : ι) [Nonempty (S i)] (u : p.κ) :
    ∑ v : Receivers.Outcome (S i), after ω.mat (p.E u * siteOp i (Receivers.effect v)) =
      after ω.mat (p.E u) := by
  rw [after_mul_sum, ← map_sum, Receivers.effect_sum, map_one, Matrix.mul_one]

theorem Meas.purity_next (ω : State (R × Joint S)) (p : Meas S) (hi : i ∉ p.B) [Nonempty (S i)] :
    (p.next i hi).purity ω = p.purity ω + p.gain ω i := by
  change ∑ uv : p.κ × Receivers.Outcome (S i),
    pur (after ω.mat (p.E uv.1 * siteOp i (Receivers.effect uv.2))) = _
  rw [Fintype.sum_prod_type, Meas.purity, Meas.gain, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_pur fun v => after_psd ω.psd
    (mul_siteOp_psd (p.povm.1 u) (p.comm u i hi) (Receivers.effect_psd v)), p.sum_outcome]

theorem Meas.purity_le (ω : State (R × Joint S)) (p : Meas S) : p.purity ω ≤ 1 := by
  refine (sum_le_sum fun u _ => pur_le (after_psd ω.psd (p.povm.1 u))).trans_eq ?_
  rw [← Complex.re_sum, ← trace_sum, after_sum p.povm, trace_matPtrace2, ω.trace_mat, Complex.one_re]

theorem Meas.purity_nonneg (ω : State (R × Joint S)) (p : Meas S) : 0 ≤ p.purity ω :=
  sum_nonneg fun u _ => pur_nonneg (after_psd ω.psd (p.povm.1 u))

theorem Meas.gain_nonneg (ω : State (R × Joint S)) (p : Meas S) (hi : i ∉ p.B) : 0 ≤ p.gain ω i :=
  sum_nonneg fun u _ => spread_nonneg fun v => after_psd ω.psd
    (mul_siteOp_psd (p.povm.1 u) (p.comm u i hi) (Receivers.effect_psd v))

/-- The constant in the preliminary bound. It depends on the dimensions, and disappears from the final
estimate. -/
def tomo (R : Type) [Fintype R] (d : ℕ) : ℝ := ((Fintype.card R : ℝ) * d) ^ 2 * (2 * d)

theorem tomo_nonneg (R : Type) [Fintype R] (d : ℕ) : 0 ≤ tomo R d := by unfold tomo; positivity

/-- An operator is controlled by the outcomes of the informationally complete measurement. -/
theorem trace_le_tomo (D : Gibbs.Op (R × Y)) {M : Gibbs.Op (R × Y)} (hM : ‖M‖ ≤ 1) {d : ℕ}
    (hd : Fintype.card Y ≤ d) :
    ‖trace (D * M)‖ ≤ tomo R d * ∑ v : Receivers.Outcome Y, matHsNorm (after D (Receivers.effect v)) := by
  set T := ∑ v : Receivers.Outcome Y, matHsNorm (after D (Receivers.effect v))
  have hT : 0 ≤ T := sum_nonneg fun _ _ => matHsNorm_nonneg _
  have h1 : ∀ p q : R × Y, ‖D p q‖ ≤ 2 * Fintype.card Y * T := by
    rintro ⟨r, a⟩ ⟨s, b⟩
    rw [← Receivers.sample_single D r s a b, Receivers.effect_single, map_smul, map_sum,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, norm_mul, norm_mul,
      show ‖(2:ℂ)‖ = 2 by norm_num, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
    have h2 : ∀ z, ‖Receivers.sample D (Hot.phase z • Receivers.effect (b, a, z)) r s‖ ≤
        matHsNorm (after D (Receivers.effect (b, a, z))) := fun z => by
      rw [map_smul, Matrix.smul_apply, smul_eq_mul, norm_mul, Hot.norm_phase, one_mul, after_eq]
      exact Receivers.hs_entry _ _ _
    refine (sum_le_sum fun z _ => h2 z).trans ?_
    have h3 : ∑ z, matHsNorm (after D (Receivers.effect (b, a, z))) =
        ∑ v ∈ univ.map (⟨fun z => (b, a, z), fun _ _ h => congrArg (fun p => p.2.2) h⟩ :
          Fin 4 ↪ Receivers.Outcome Y), matHsNorm (after D (Receivers.effect v)) := by
      rw [sum_map]; rfl
    rw [h3]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => matHsNorm_nonneg _
  refine (Receivers.trace_entry_bound D M hM h1).trans ?_
  have hd' : (Fintype.card Y : ℝ) ≤ d := by exact_mod_cast hd
  rw [Fintype.card_prod, Nat.cast_mul, tomo, mul_assoc _ (2 * (d:ℝ)) T]
  gcongr

/-- The unnormalized state of the reference and the receiver `i` after an outcome elsewhere. -/
def Meas.outcome (ω : State (R × Joint S)) (p : Meas S) (i : ι) (u : p.κ) : Gibbs.Op (R × S i) :=
  Receivers.read R (siteEquiv i) (ω.mat * ((1 : Gibbs.Op R) ⊗ₖ p.E u))

theorem Meas.after_outcome (ω : State (R × Joint S)) (p : Meas S) (i : ι) (u : p.κ)
    (G : Gibbs.Op (S i)) : after (p.outcome ω i u) G = after ω.mat (p.E u * siteOp i G) := by
  rw [Meas.outcome, after_read, after, after, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]

theorem Meas.sum_outcomes (ω : State (R × Joint S)) (p : Meas S) (i : ι) :
    ∑ u, p.outcome ω i u = (recv ω i).mat := by
  have h : ∑ u, (1 : Gibbs.Op R) ⊗ₖ p.E u = 1 := by
    have h1 : ∑ u, (1 : Gibbs.Op R) ⊗ₖ p.E u = (1 : Gibbs.Op R) ⊗ₖ ∑ u, p.E u := by
      ext x y; simp [Matrix.sum_apply, kroneckerMap_apply, mul_sum]
    rw [h1, p.povm.2, one_kronecker_one]
  simp only [Meas.outcome]
  rw [← map_sum, ← mul_sum, h, Matrix.mul_one, recv_mat]

theorem trace_ptr1_eq (X : Gibbs.Op (R × Y)) (G : Gibbs.Op Y) :
    trace (matPtrace1 X * G) = trace (after X G) := by
  rw [BoundedTests.trace_ptr1_mul, after, trace_matPtrace2, snd_eq]

theorem after_sub_smul_kron (X : Gibbs.Op (R × Y)) (c : ℂ) (A : Gibbs.Op R) (Z G : Gibbs.Op Y) :
    after (X - c • (A ⊗ₖ Z)) G = after X G - (c * trace (Z * G)) • A := by
  ext r s
  simp only [after_apply, Matrix.sub_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, sub_mul,
    sum_sub_distrib, trace, diag_apply, Matrix.mul_apply, mul_sum, sum_mul]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The bound for one receiver. Given the outcome of the measurement of other receivers, the product
of the conditional marginals is close to the state, up to a multiple of the gain. Forgetting the
outcome costs at most `J(F → R)`. -/
theorem Meas.score_le (ω : State (R × Joint S)) (p : Meas S) (hi : i ∉ p.B) [Nonempty (S i)] {d : ℕ}
    (hd : Fintype.card (S i) ≤ d) :
    pptDefect (recv ω i).mat ≤ steer ω.mat + tomo R d * √(p.gain ω i) := by
  set Q := fun u => p.outcome ω i u
  set X := fun u => after ω.mat (p.E u)
  set Z := fun u => matPtrace1 (Q u)
  set t := fun u => (trace (X u)).re
  have hX : ∀ u, (X u).PosSemidef := fun u => after_psd ω.psd (p.povm.1 u)
  have ht0 : ∀ u, 0 ≤ t u := fun u => (Complex.nonneg_iff.mp (hX u).trace_nonneg).1
  have hZt : ∀ u G, trace (Z u * G) = trace (after ω.mat (p.E u * siteOp i G)) := fun u G => by
    rw [trace_ptr1_eq, p.after_outcome]
  have hZ : ∀ u, (Z u).PosSemidef := fun u => by
    refine Gibbs.psd_of_pairings fun G hG => ?_
    rw [hZt]
    exact (after_psd ω.psd (mul_siteOp_psd (p.povm.1 u) (p.comm u i hi) hG)).trace_nonneg
  have hZ1 : ∀ u, trace (Z u) = ((t u : ℝ) : ℂ) := fun u => by
    have h := hZt u 1
    rw [Matrix.mul_one, map_one, Matrix.mul_one] at h
    rw [h]
    exact (trace_coe (hX u)).symm
  set D := fun u => Q u - (((t u)⁻¹ : ℝ) : ℂ) • (X u ⊗ₖ Z u)
  have hXv : ∀ u (v : Receivers.Outcome (S i)),
      (after ω.mat (p.E u * siteOp i (Receivers.effect v))).PosSemidef := fun u v =>
    after_psd ω.psd (mul_siteOp_psd (p.povm.1 u) (p.comm u i hi) (Receivers.effect_psd v))
  set τ := fun u (v : Receivers.Outcome (S i)) =>
    (trace (after ω.mat (p.E u * siteOp i (Receivers.effect v)))).re
  have hτ0 : ∀ u v, 0 ≤ τ u v := fun u v => (Complex.nonneg_iff.mp (hXv u v).trace_nonneg).1
  have hD : ∀ u v, after (D u) (Receivers.effect v) =
      after ω.mat (p.E u * siteOp i (Receivers.effect v)) - ((τ u v / t u : ℝ) : ℂ) • X u := fun u v => by
    rw [after_sub_smul_kron, p.after_outcome, hZt, ← trace_coe (hXv u v), ← Complex.ofReal_mul,
      inv_mul_eq_div]
  -- the errors of the products of the conditional marginals
  have hCS : ∑ u, ∑ v, matHsNorm (after (D u) (Receivers.effect v)) ≤ √(p.gain ω i) := by
    have h1 : p.gain ω i = ∑ u, ∑ v, matHsNorm (after (D u) (Receivers.effect v)) ^ 2 / τ u v := by
      rw [Meas.gain]
      refine sum_congr rfl fun u _ => ?_
      rw [spread, p.sum_outcome]
      exact sum_congr rfl fun v _ => by rw [hD]
    have h2 : ∑ u, ∑ v, τ u v = 1 := by
      have h3 : ∀ u, ∑ v, τ u v = t u := fun u => by
        simp only [τ, t, X]
        rw [← Complex.re_sum, ← trace_sum, p.sum_outcome]
      rw [sum_congr rfl fun u _ => h3 u]
      simp only [t, X]
      rw [← Complex.re_sum, ← trace_sum, after_sum p.povm, trace_matPtrace2, ω.trace_mat, Complex.one_re]
    refine Real.le_sqrt_of_sq_le ?_
    have h4 := sum_sq_le_sum_mul_sum_of_sq_eq_mul (univ : Finset (p.κ × Receivers.Outcome (S i)))
      (r := fun q => matHsNorm (after (D q.1) (Receivers.effect q.2)))
      (f := fun q => matHsNorm (after (D q.1) (Receivers.effect q.2)) ^ 2 / τ q.1 q.2)
      (g := fun q => τ q.1 q.2) (fun q _ => div_nonneg (sq_nonneg _) (hτ0 _ _)) (fun q _ => hτ0 _ _)
      fun q _ => by
        by_cases h0 : τ q.1 q.2 = 0
        · have h5 : after (D q.1) (Receivers.effect q.2) = 0 := by
            rw [hD, h0, eq_zero_of_trace (hXv q.1 q.2) h0, zero_div, Complex.ofReal_zero, zero_smul,
              sub_zero]
          change matHsNorm (after (D q.1) (Receivers.effect q.2)) ^ 2 = _ / _ * τ q.1 q.2
          rw [h5, h0]; simp [matHsNorm, matHsNormSq, matInner]
        · exact (div_mul_cancel₀ _ h0).symm
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, h2, mul_one] at h4
    rw [h1]
    exact h4
  -- one outcome
  have hone : ∀ (M : Gibbs.Op (R × S i)), ‖M‖ ≤ 1 → ∀ u,
      (trace ((Q u - matPtrace2 ω.mat ⊗ₖ Z u) * M)).re ≤
        tomo R d * ∑ v, matHsNorm (after (D u) (Receivers.effect v)) +
          trNorm (X u - (trace (X u)) • matPtrace2 ω.mat) := by
    intro M hM u
    have h1 := trace_le_tomo (D u) hM hd
    have h2 : ‖trace (((((t u)⁻¹ : ℝ) : ℂ) • (X u - (trace (X u)) • matPtrace2 ω.mat)) ⊗ₖ Z u * M)‖ ≤
        trNorm (X u - (trace (X u)) • matPtrace2 ω.mat) := by
      rw [trace_mul_comm]
      refine (norm_trace_mul_le_opNorm_mul_trNorm _ _).trans ?_
      refine (mul_le_of_le_one_left (trNorm_nonneg _) hM).trans ?_
      rw [trNorm_kron_psd _ (hZ u), hZ1, Complex.ofReal_re, trNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (ht0 u))]
      by_cases h0 : t u = 0
      · rw [h0, mul_zero]; exact trNorm_nonneg _
      · refine le_of_eq ?_
        field_simp
    have h3 : Q u - matPtrace2 ω.mat ⊗ₖ Z u = D u +
        ((((t u)⁻¹ : ℝ) : ℂ) • (X u - (trace (X u)) • matPtrace2 ω.mat)) ⊗ₖ Z u := by
      by_cases h0 : t u = 0
      · have h4 : Z u = 0 := eq_zero_of_trace (hZ u) (by rw [hZ1, h0]; simp)
        simp only [D, h4, h0]
        simp
      · have h5 : ((t u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
        rw [← trace_coe (hX u)]
        ext x y
        simp only [D, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply,
          smul_eq_mul, Complex.ofReal_inv]
        change _ = _ + (((t u : ℝ) : ℂ))⁻¹ * (_ - ((t u : ℝ) : ℂ) * _) * _
        field_simp
        ring
    rw [h3, Matrix.add_mul, trace_add, Complex.add_re]
    exact add_le_add ((Complex.re_le_norm _).trans h1) ((Complex.re_le_norm _).trans h2)
  refine pptDefect_le _ fun M hM => ?_
  have h1 : (recv ω i).mat - ((left (recv ω i)).prod (right (recv ω i))).mat =
      ∑ u, (Q u - matPtrace2 ω.mat ⊗ₖ Z u) := by
    have h2 : (right (recv ω i)).mat = ∑ u, Z u := by
      rw [right_mat, ← p.sum_outcomes ω i]
      ext a b; simp [Z, Q, matPtrace1, Matrix.sum_apply, sum_comm (s := (univ : Finset R))]
    have h3 : (left (recv ω i)).mat = matPtrace2 ω.mat := (Receivers.part_ref _ _).trans (left_mat _)
    rw [State.prod_mat, h2, h3, sum_sub_distrib, ← p.sum_outcomes ω i]
    congr 1
    ext x y; simp [Matrix.sum_apply, kroneckerMap_apply, mul_sum]
  have h2 : ((recv ω i).mean M).re - (((left (recv ω i)).prod (right (recv ω i))).mean M).re =
      ∑ u, (trace ((Q u - matPtrace2 ω.mat ⊗ₖ Z u) * M)).re := by
    rw [← Complex.sub_re, State.mean, State.mean, ← trace_sub, ← Matrix.sub_mul, h1, sum_mul, trace_sum,
      Complex.re_sum]
  rw [h2]
  refine (sum_le_sum fun u _ => hone M hM.2.1 u).trans ?_
  rw [sum_add_distrib, ← mul_sum, add_comm]
  exact add_le_add (le_steer ω p.povm) (mul_le_mul_of_nonneg_left hCS (tomo_nonneg R d))

end Tomography

/-! ### Lemma 10 -/

section Average
variable {R ι : Type} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
  {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

/-- The preliminary estimate from measurements of the receivers. It is only used for very long lists,
since its constant depends on the dimensions. -/
theorem long_list [Nonempty ι] (ω : State (R × Joint S)) {d : ℕ} (hd : ∀ i, Fintype.card (S i) ≤ d) :
    (∑ i, pptDefect (recv ω i).mat) / Fintype.card ι ≤
      steer ω.mat + (tomo R d + 1) * √(2 * (1 / Fintype.card ι)) := by
  have hne : ∀ i, Nonempty (S i) := fun i => (nonempty_state ω).map fun p => p.2 i
  have hc : 0 < tomo R d + 1 := by linarith [tomo_nonneg R d]
  obtain ⟨p, hp, h⟩ := select_sqrt (P := Meas S) (B := Meas.B) (Φ := Meas.purity ω)
    (Δ := Meas.gain ω) (p₀ := Meas.trivial S) rfl (Meas.purity_nonneg ω _)
    (fun p i hi => ⟨p.next i hi, rfl, (p.purity_next ω hi).ge⟩)
    (fun p i hi => p.gain_nonneg ω hi) (fun p => p.purity_le ω) one_pos
    (fun i => pptDefect (recv ω i).mat) (Fintype.card_pos (α := ι)) le_rfl hc
  have h1 : ∑ i ∈ p.Bᶜ, (pptDefect (recv ω i).mat - (tomo R d + 1) * √(2 * p.gain ω i)) ≤
      ∑ _i ∈ p.Bᶜ, steer ω.mat := by
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_compl.mp hi
    have h2 := p.score_le ω hi' (hd i)
    have h3 := p.gain_nonneg ω hi'
    have h4 : √(p.gain ω i) ≤ √(2 * p.gain ω i) := Real.sqrt_le_sqrt (by linarith)
    have h5 := mul_le_mul_of_nonneg_left h4 (tomo_nonneg R d)
    have h6 := Real.sqrt_nonneg (2 * p.gain ω i)
    linarith
  have hB : (0:ℝ) < #p.Bᶜ := by
    rw [card_compl]
    exact_mod_cast Nat.sub_pos_of_lt hp
  rw [sum_const, nsmul_eq_mul] at h1
  have h2 := le_of_mul_le_mul_left (h.trans h1) hB
  linarith

theorem sqrt_step {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 2 / 3 * x) : 8 * √y + √2 * √x ≤ 8 * √x := by
  have h1 : √y ≤ 817 / 1000 * √x := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hx]
    linarith
  have h2 : √2 ≤ 1415 / 1000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg x)
  linarith [Real.sqrt_nonneg x]

/-- The induction. The number `l` bounds what is missing to a very long list. -/
theorem short_list (R : Type) [Fintype R] [DecidableEq R] {d N : ℕ} {j k ε : ℝ} (hk : 0 < k)
    (hN : ∀ n : ℕ, N ≤ n → 0 < n → (tomo R d + 1) * √(2 * (1 / n)) ≤ ε) (l : ℕ) :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : ι → Type) [∀ i, Fintype (S i)]
      [∀ i, DecidableEq (S i)] (ω : State (R × Joint S)), N ≤ Fintype.card ι + l →
      (∀ i, Fintype.card (S i) ≤ d) → steer ω.mat ≤ j → mutualInfo ω ≤ k →
      (∑ i, pptDefect (recv ω i).mat) / Fintype.card ι ≤ j + 8 * √(k / Fintype.card ι) + ε := by
  induction l with
  | zero =>
    intro ι _ _ _ S _ _ ω hl hd hj _
    have h1 := long_list ω hd
    have h2 := hN _ (by simpa using hl) (Fintype.card_pos (α := ι))
    have h3 := Real.sqrt_nonneg (k / Fintype.card ι)
    linarith
  | succ l ih =>
    intro ι _ _ _ S _ _ ω hl hd hj hk'
    obtain ⟨B, ν, hB, h1, h2, h3⟩ := double_step ω hk hk'
    have hc : #Bᶜ = Fintype.card ι - #B := card_compl _
    have hn : 0 < Fintype.card ι := Fintype.card_pos
    have hcard : Fintype.card (↥Bᶜ ⊕ ↥Bᶜ) = 2 * #Bᶜ := by
      rw [Fintype.card_sum, Fintype.card_coe]; ring
    haveI : Nonempty (↥Bᶜ ⊕ ↥Bᶜ) := by
      rw [← Fintype.card_pos_iff, hcard]; omega
    have h4 := ih (↥Bᶜ ⊕ ↥Bᶜ) (Twice S B) ν (by rw [hcard]; omega) (fun i => hd _) (h2.trans hj)
      (h1.trans hk')
    rw [hcard] at h4
    have h5 : k / (2 * #Bᶜ : ℕ) ≤ 2 / 3 * (k / Fintype.card ι) := by
      have h6 : (3:ℝ) / 2 * Fintype.card ι ≤ (2 * #Bᶜ : ℕ) := by
        have h7 : 3 * Fintype.card ι ≤ 2 * (2 * #Bᶜ) := by omega
        have h8 : (3:ℝ) * Fintype.card ι ≤ 2 * (2 * #Bᶜ : ℕ) := by exact_mod_cast h7
        linarith
      have hn' : (0:ℝ) < Fintype.card ι := by exact_mod_cast hn
      calc k / (2 * #Bᶜ : ℕ) ≤ k / (3 / 2 * Fintype.card ι) := by gcongr
        _ = 2 / 3 * (k / Fintype.card ι) := by field_simp
    have h9 := sqrt_step (by positivity) h5
    linarith

end Average
end ManyReceivers

open ManyReceivers in
/-- **Lemma 10 (averaging over many receivers).** Let `ω` be a state on `R` and a nonempty finite list
of receivers `S i`, possibly of different dimensions. Then
`(1/n) ∑ i, P(ω_{R i}) ≤ J(F → R) + 8 √(I(R : F) / n)`, Eq. (174). Here `P` is the score of
Eq. (156) for tests with bounded partial transpose, and `J` of Eq. (157) refers to joint
measurements of the whole list `F`. -/
theorem many_receivers {R ι : Type} [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (ω : State (R × Reg.Joint S)) :
    (∑ i, pptDefect (Receivers.part ω (siteEquiv i)).mat) / Fintype.card ι ≤
      steer ω.mat + 8 * √(mutualInfo ω / Fintype.card ι) := by
  set n := Fintype.card ι
  have hn : (0:ℝ) < n := by exact_mod_cast (Fintype.card_pos (α := ι))
  set d := univ.sup fun i => Fintype.card (S i)
  have hd : ∀ i, Fintype.card (S i) ≤ d := fun i => le_sup (f := fun i => Fintype.card (S i)) (mem_univ i)
  have key : ∀ ε : ℝ, 0 < ε → (∑ i, pptDefect (recv ω i).mat) / n ≤
      steer ω.mat + 8 * √((mutualInfo ω + ε) / n) + ε := by
    intro ε hε
    have hc : 0 < tomo R d + 1 := by linarith [tomo_nonneg R d]
    obtain ⟨N, hN⟩ := exists_nat_ge (2 * (tomo R d + 1) ^ 2 / ε ^ 2)
    refine short_list R (N := N) (l := N) (by linarith [mutual_nonneg ω]) ?_ ι S ω (by omega) hd le_rfl
      (by linarith)
    intro m hm hm0
    have hm0' : (0:ℝ) < m := by exact_mod_cast hm0
    have h1 : 2 * (tomo R d + 1) ^ 2 / ε ^ 2 ≤ m := hN.trans (by exact_mod_cast hm)
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : √(2 * (1 / m)) ≤ ε / (tomo R d + 1) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_pow, ← mul_div_assoc, mul_one, div_le_div_iff₀ hm0' (by positivity)]
      linarith
    rw [le_div_iff₀ hc] at h2
    linarith
  have hcont : Continuous fun ε : ℝ => steer ω.mat + 8 * √((mutualInfo ω + ε) / n) + ε := by fun_prop
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact key ε hε

namespace ManyReceivers
open Reg

/-! ### The information gained by a measurement -/

section CQ
variable {X κ : Type} [Fintype X] [DecidableEq X] [Fintype κ] [DecidableEq κ]

/-- Pinsker's inequality for a label: the entropy lost by the distinction of the parts `Y c` of a
density bounds the square of the mean trace distance from the density. -/
theorem label_pinsker {Y : κ → Gibbs.Op X} (hY : ∀ c, (Y c).PosSemidef)
    (h1 : (∑ c, Y c).trace = 1) :
    (∑ c, trNorm (Y c - (trace (Y c)) • ∑ c, Y c)) ^ 2 ≤
      2 * (ent (∑ c, Y c) + ∑ c, negMulLog (trace (Y c)).re - ∑ c, ent (Y c)) := by
  set ω := blockDiagonal Y
  have e2 : matPtrace2 ω = ∑ c, Y c := by
    ext i j; simp [ω, matPtrace2, blockDiagonal_apply, Matrix.sum_apply]
  have e1 : matPtrace1 ω = diagonal fun c => (((trace (Y c)).re : ℝ) : ℂ) := by
    ext c c'
    rw [diagonal_apply]
    split_ifs with h
    · subst h
      rw [trace_coe (hY c)]
      simp [ω, matPtrace1, blockDiagonal_apply, trace]
    · simp [ω, matPtrace1, blockDiagonal_apply, h]
  have hω : IsDensity ω := ⟨blockDiagonal_posSemidef hY, by rw [← trace_matPtrace2, e2, h1]⟩
  have h := pinsker_prod hω
  rw [e2, e1, ent_blockDiagonal hY,
    ent_diagonal fun c => (Complex.nonneg_iff.mp (hY c).trace_nonneg).1] at h
  have e3 : ω - (∑ c, Y c) ⊗ₖ diagonal (fun c => (((trace (Y c)).re : ℝ) : ℂ)) =
      blockDiagonal fun c => Y c - (trace (Y c)) • ∑ c, Y c := by
    ext ⟨i, c⟩ ⟨j, c'⟩
    simp only [ω, Matrix.sub_apply, blockDiagonal_apply, kroneckerMap_apply, diagonal_apply,
      Matrix.smul_apply, smul_eq_mul]
    split_ifs with h0
    · rw [trace_coe (hY c)]; ring
    · simp
  rwa [e3, trNorm_blockDiagonal] at h

end CQ

section Gain
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] [Fintype κ] {A C C' D S : Finset ι}
  {ρ τ W : Matrix (Joint R) (Joint R) ℂ}

/-- An operator on `B`, seen from a larger region. -/
theorem place_amp_join {B : Finset ι} (hd : Disjoint A B) (hS : A ∪ B = S)
    (Q : Matrix (Part R A) (Part R A) ℂ) : place S (Registers.amp (join hd hS) Q) = place A Q := by
  rw [ext_iff_trace_mul_left]
  intro ρ
  rw [← trace_marg_mul, ← Registers.trace_ptr_mul, ptr_join, trace_marg_mul]

/-- The state of the reference after an effect on `D`, in the two notations. -/
theorem after_pair (hd : Disjoint A D) (W : Matrix (Joint R) (Joint R) ℂ)
    (E : Matrix (Part R D) (Part R D) ℂ) : after (pair hd W) E = marg A (W * place D E) := by
  have hS : D ∪ A = A ∪ D := union_comm D A
  have h1 : (Registers.amp (join (R := R) hd.symm hS) E).submatrix (join hd rfl) (join hd rfl) =
      (1 : Matrix (Part R A) (Part R A) ℂ) ⊗ₖ E := by
    ext ⟨x, y⟩ ⟨x', y'⟩
    rw [submatrix_apply, join_swap hd rfl x y, join_swap hd rfl x' y', Registers.amp_apply,
      kroneckerMap_apply, one_apply]
    split_ifs <;> simp
  rw [← place_amp_join hd.symm hS E, ← matPtrace2_pair hd, pair_eq hd (W * _), marg_mul_place,
    ← submatrix_mul_equiv _ _ _ (join hd rfl), h1]
  rfl

/-- For regions off `D` only the effect of a Kraus matrix matters. -/
theorem marg_conj_of_disjoint (hd : Disjoint A D) (W : Matrix (Joint R) (Joint R) ℂ)
    (N : Matrix (Part R D) (Part R D) ℂ) :
    marg A (place D N * W * (place D N)ᴴ) = marg A (W * place D (Nᴴ * N)) := by
  refine JointAreaLaws.trace_ext fun Q => ?_
  rw [trace_marg_mul, trace_marg_mul, map_mul, place_conjTranspose]
  have h1 : (place D N)ᴴ * place A Q * place D N = (place D N)ᴴ * place D N * place A Q := by
    rw [Matrix.mul_assoc, (place_commute hd Q N).eq, Matrix.mul_assoc]
  calc (place D N * W * (place D N)ᴴ * place A Q).trace
      = (W * ((place D N)ᴴ * place A Q * place D N)).trace := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    _ = _ := by rw [h1, Matrix.mul_assoc W]

/-- A measurement with Kraus matrices `N c`, as effects. -/
theorem isPOVM_kraus {F : Type} [Fintype F] [DecidableEq F] {N : κ → Gibbs.Op F}
    (hN : ∑ c, (N c)ᴴ * N c = 1) : IsPOVM fun c => (N c)ᴴ * N c :=
  ⟨fun _ => posSemidef_conjTranspose_mul_self _, hN⟩

/-- **The information gained by a measurement.** What is left on average after a measurement of `D`,
plus half of the squared mean trace norm by which it moves the reference, is at most the original
information. -/
theorem info_gain (hτ : IsDensity τ) (hAC : Disjoint A C) (hDC : D ⊆ C)
    {N : κ → Matrix (Part R D) (Part R D) ℂ} (hN : ∑ c, (N c)ᴴ * N c = 1) :
    ∑ c, outcomeProb D N c τ * mi (outcomeState D N c τ) A C +
      moved (pair (hAC.mono_right hDC) τ) (fun c => (N c)ᴴ * N c) ^ 2 / 2 ≤ mi τ A C := by
  classical
  have hAD : Disjoint A D := hAC.mono_right hDC
  have h1 := H_sub_le_sum_outcome hτ hN hDC (subset_union_right : C ⊆ A ∪ C)
  set Y : κ → Matrix (Part R A) (Part R A) ℂ := fun c => marg A (place D (N c) * τ * (place D (N c))ᴴ)
  have hY : ∀ c, (Y c).PosSemidef := fun _ =>
    marg_posSemidef A (hτ.psd.mul_mul_conjTranspose_same _)
  have hYs : ∑ c, Y c = marg A τ := by
    simp only [Y]
    rw [← map_sum]
    exact marg_chan_of_disjoint hN hAD τ
  have hYt : ∀ c, (trace (Y c)).re = outcomeProb D N c τ := fun c => by
    simp only [Y, trace_marg]; rfl
  have hYe : ∀ c, ent (Y c) = outcomeProb D N c τ * H (outcomeState D N c τ) A +
      negMulLog (outcomeProb D N c τ) := fun c => by
    simp only [Y]
    rw [← outcomeProb_smul_outcomeState hτ, map_smul]
    by_cases h : outcomeProb D N c τ = 0
    · simp [h]
    · exact ent_smul ((isDensity_outcomeState hτ h).marg A) (outcomeProb_nonneg hτ N c)
  have h2 := label_pinsker hY (by rw [hYs, trace_marg, hτ.tr])
  have h3 : ∑ c, trNorm (Y c - (trace (Y c)) • ∑ c, Y c) =
      moved (pair hAD τ) (fun c => (N c)ᴴ * N c) := by
    refine sum_congr rfl fun c _ => ?_
    rw [after_pair, ← marg_conj_of_disjoint hAD, hYs, matPtrace2_pair]
  rw [h3, hYs, sum_congr rfl fun c _ => hYe c, sum_congr rfl fun c _ => by rw [hYt c],
    sum_add_distrib] at h2
  have h4 : ∑ c, outcomeProb D N c τ * mi (outcomeState D N c τ) A C =
      ∑ c, outcomeProb D N c τ * H (outcomeState D N c τ) A -
      ∑ c, outcomeProb D N c τ * (H (outcomeState D N c τ) (A ∪ C) - H (outcomeState D N c τ) C) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun c _ => by rw [mi]; ring
  rw [h4, mi]
  change _ ≤ ent (marg A τ) + _ - _
  linarith

end Gain

/-! ### Lemma 10 for regions of a family of registers -/

section Near
variable {R F : Type} [Fintype R] [DecidableEq R] [Fintype F] [DecidableEq F]

theorem moved_sub_zero {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : Gibbs.Op (R × F)) (φ : κ ↪ κ')
    (K : κ → Gibbs.Op F) :
    moved X (fun n => (Function.extend φ K 0 n)ᴴ * Function.extend φ K 0 n) =
      moved X (fun c => (K c)ᴴ * K c) := by
  refine (Fintype.sum_of_injective φ φ.injective _ _ (fun n hn => ?_) fun c => ?_).symm
  · have h : Function.extend φ K 0 n = 0 := Function.extend_apply' _ _ _ hn
    have h0 : after X (0 : Gibbs.Op F) = 0 := by rw [after_eq, map_zero]
    simp only [h, conjTranspose_zero, Matrix.mul_zero, h0, trace_zero, zero_smul, sub_zero]
    exact (trNorm_eq_zero_iff _).mpr rfl
  · have h : Function.extend φ K 0 (φ c) = K c := φ.injective.extend_apply _ _ _
    simp only [h]

/-- A measurement that attains at least half of the score `J`, with a prescribed large number of
outcomes. -/
theorem exists_near_optimal (ω : State (R × F)) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
    ∃ K : Fin N → Gibbs.Op F, ∑ c, (K c)ᴴ * K c = 1 ∧
      steer ω.mat ≤ 2 * moved ω.mat (fun c => (K c)ᴴ * K c) := by
  have h1 : ∃ (κ : Type) (_ : Fintype κ) (E : κ → Gibbs.Op F), IsPOVM E ∧
      steer ω.mat ≤ 2 * moved ω.mat E := by
    rcases (steer_nonneg ω.mat).eq_or_lt with h | h
    · refine ⟨Unit, inferInstance, _, isPOVM_one, ?_⟩
      rw [← h]
      have := moved_nonneg ω.mat fun _ : Unit => (1 : Gibbs.Op F)
      positivity
    · by_contra hcon
      push Not at hcon
      have h2 : steer ω.mat ≤ steer ω.mat / 2 := steer_le fun κ _ E hE => by
        have := hcon κ inferInstance E hE
        linarith
      linarith
  obtain ⟨κ, _, E, hE, hle⟩ := h1
  choose K hK using fun c => psd_gram (hE.1 c)
  refine ⟨Fintype.card κ, fun N hN => ?_⟩
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin N) (by simpa using hN)
  refine ⟨Function.extend φ K 0, ?_, ?_⟩
  · rw [← hE.2, ← sum_congr rfl fun c _ => hK c]
    refine (Fintype.sum_of_injective φ φ.injective _ _ (fun n hn => ?_) fun c => ?_).symm
    · rw [Function.extend_apply' _ _ _ hn]; simp
    · have h : Function.extend φ K 0 (φ c) = K c := φ.injective.extend_apply _ _ _
      rw [h]
  · rw [moved_sub_zero]
    simp only [hK]
    exact hle

end Near

section Regions
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] [Fintype κ] [DecidableEq κ] {A G : Finset ι} {F : κ → Finset ι}
  {τ : Matrix (Joint R) (Joint R) ℂ}

theorem includeAt_eq_amp {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W] [DecidableEq X]
    [DecidableEq Y] [DecidableEq W] (e : X × Y ≃ W) (E : Gibbs.Op X) :
    includeAt e E = Registers.amp e E := by
  ext w w'
  obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective w
  obtain ⟨⟨x', y'⟩, rfl⟩ := e.surjective w'
  rw [Registers.amp_apply]
  simp only [includeAt, onFactor_apply, submatrix_apply, Equiv.symm_apply_apply, kroneckerMap_apply,
    one_apply]
  split_ifs <;> simp

theorem eq_of_after {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {M N : Gibbs.Op (X × Y)} (h : ∀ E, after M E = after N E) : M = N := by
  ext ⟨r, i⟩ ⟨s, j⟩
  rw [← Receivers.sample_single M r s i j, ← Receivers.sample_single N r s i j, ← after_eq, ← after_eq, h]

/-- The letters of a region as letters of its disjoint parts `F i` and of the rest. -/
def groupEquiv (hF : ∀ i, F i ⊆ G) (hd : Pairwise fun i j => Disjoint (F i) (F j)) :
    (Joint fun i => Part R (F i)) × Part R (G \ univ.biUnion F) ≃ Part R G where
  toFun p j := if h : ∃ i, (j : ι) ∈ F i then p.1 h.choose ⟨j, h.choose_spec⟩ else
    p.2 ⟨j, mem_sdiff.mpr ⟨j.2, fun h' => h (by simpa using h')⟩⟩
  invFun u := (fun i j => u ⟨j, hF i j.2⟩, fun j => u ⟨j, (mem_sdiff.mp j.2).1⟩)
  left_inv p := by
    refine Prod.ext (funext fun i => funext fun j => ?_) (funext fun j => ?_)
    · have h : ∃ i, (j : ι) ∈ F i := ⟨i, j.2⟩
      have key : ∀ i' (h' : (j : ι) ∈ F i'), p.1 i' ⟨j, h'⟩ = p.1 i j := by
        intro i' h'
        obtain rfl : i' = i := by
          by_contra hne
          exact disjoint_left.mp (hd hne) h' j.2
        rfl
      exact (dif_pos h).trans (key _ _)
    · have h : ¬ ∃ i, (j : ι) ∈ F i := fun h => (mem_sdiff.mp j.2).2 (by simpa using h)
      exact dif_neg h
  right_inv u := by
    funext j
    by_cases h : ∃ i, (j : ι) ∈ F i
    · exact dif_pos h
    · exact dif_neg h

theorem amp_def {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W] [DecidableEq X] [DecidableEq Y]
    [DecidableEq W] (e : X × Y ≃ W) (M : Gibbs.Op X) (w w' : W) : Registers.amp e M w w' =
      if (e.symm w).2 = (e.symm w').2 then M (e.symm w).1 (e.symm w').1 else 0 := rfl

theorem amp_group (hF : ∀ i, F i ⊆ G) (hd : Pairwise fun i j => Disjoint (F i) (F j)) (i : κ)
    (E : Gibbs.Op (Part R (F i))) :
    Registers.amp (groupEquiv hF hd) (Registers.amp (siteEquiv (S := fun i => Part R (F i)) i) E) =
      Registers.amp (join (R := R) disjoint_sdiff (union_sdiff_of_subset (hF i))) E := by
  ext u u'
  rw [amp_def, amp_def, amp_def, ← ite_and]
  refine if_congr ⟨fun h => funext fun j => ?_, fun h => ⟨funext fun j => ?_, funext fun l => ?_⟩⟩ rfl rfl
  · -- a letter outside `F i` belongs to another part or to the rest
    obtain ⟨h1, h2⟩ := h
    have hj := mem_sdiff.mp j.2
    change u ⟨j, hj.1⟩ = u' ⟨j, hj.1⟩
    by_cases hl : ∃ l, (j : ι) ∈ F l
    · obtain ⟨l, hl⟩ := hl
      have hli : l ∈ ({i}ᶜ : Finset κ) := by
        rw [mem_compl, mem_singleton]
        rintro rfl
        exact hj.2 hl
      exact congrFun (congrFun h2 ⟨l, hli⟩) ⟨j, hl⟩
    · exact congrFun h1 ⟨j, mem_sdiff.mpr ⟨hj.1, fun h' => hl (by simpa using h')⟩⟩
  · have hj := mem_sdiff.mp j.2
    exact congrFun h ⟨j, mem_sdiff.mpr ⟨hj.1, fun h' => hj.2 (mem_biUnion.mpr ⟨i, mem_univ i, h'⟩)⟩⟩
  · have hl : (l : κ) ≠ i := fun h' => (mem_compl.mp l.2) (mem_singleton.mpr h')
    funext j
    exact congrFun h ⟨j, mem_sdiff.mpr ⟨hF l j.2, fun h' => disjoint_left.mp (hd hl) j.2 h'⟩⟩

/-- The receivers of a region, as marginals of the state of the whole region. -/
theorem part_group (hAG : Disjoint A G) (hF : ∀ i, F i ⊆ G)
    (hd : Pairwise fun i j => Disjoint (F i) (F j)) {ω : State (Part R A × Part R G)}
    (hω : ω.mat = pair hAG τ) (i : κ) :
    (Receivers.part (Receivers.part ω (groupEquiv hF hd)) (siteEquiv i)).mat =
      pair (hAG.mono_right (hF i)) τ := by
  refine eq_of_after fun E => ?_
  rw [Receivers.part_mat, after_read, Receivers.part_mat, after_read, hω, after_pair, after_pair,
    ← place_amp_join disjoint_sdiff (union_sdiff_of_subset (hF i)) E, includeAt_eq_amp, includeAt_eq_amp,
    amp_group hF hd i E]

theorem mutualInfo_eq_mi (hAG : Disjoint A G) {ω : State (Part R A × Part R G)}
    (hω : ω.mat = pair hAG τ) : mutualInfo ω = mi τ A G := by
  rw [mutualInfo, S_eq_ent, S_eq_ent, S_eq_ent, left_mat, right_mat, hω, matPtrace2_pair, matPtrace1_pair,
    ent_pair]
  rfl

end Regions
end ManyReceivers

section Regions
open Reg ManyReceivers
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] [Fintype κ] [DecidableEq κ] [Nonempty κ] {A G : Finset ι} {F : κ → Finset ι}
  {τ : Matrix (Joint R) (Joint R) ℂ}

/-- Lemma 10 for a density on a family of registers. The reference is the region `A`, and the receivers
are disjoint parts `F i` of the measured region `G`. -/
theorem many_regions (hτ : IsDensity τ) (hAG : Disjoint A G) (hF : ∀ i, F i ⊆ G)
    (hd : Pairwise fun i j => Disjoint (F i) (F j)) :
    (∑ i, pptDefect (pair (hAG.mono_right (hF i)) τ)) / Fintype.card κ ≤
      steer (pair hAG τ) + 8 * √(mi τ A G / Fintype.card κ) := by
  let ω : State (Part R A × Part R G) := State.ofMatrix (pair hAG τ) (hτ.pair hAG).psd (hτ.pair hAG).tr
  have hω : ω.mat = pair hAG τ := State.ofMatrix_mat _ _ _
  have h := many_receivers (Receivers.part ω (groupEquiv hF hd))
  rw [sum_congr rfl fun i _ => congrArg pptDefect (part_group hAG hF hd hω i)] at h
  refine h.trans (add_le_add ?_ ?_)
  · rw [← hω]
    exact steer_part_le ω _
  · have h1 : mutualInfo (Receivers.part ω (groupEquiv hF hd)) ≤ mi τ A G :=
      (Receivers.part_info _ _).trans_eq (mutualInfo_eq_mi hAG hω)
    gcongr

end Regions

namespace ManyReceivers
open Reg

/-! ### Measuring batch after batch -/

section Weights
variable {ι κ β : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] [Fintype κ] [Fintype β] {A C C' D G P X : Finset ι}
  {ρ W : Matrix (Joint R) (Joint R) ℂ}

/-- The weight of an unnormalized state. -/
def wt (W : Matrix (Joint R) (Joint R) ℂ) : ℝ := W.trace.re

/-- The normalized state. It is zero if the weight is zero. -/
def nrm (W : Matrix (Joint R) (Joint R) ℂ) : Matrix (Joint R) (Joint R) ℂ := (((wt W)⁻¹ : ℝ) : ℂ) • W

theorem wt_nonneg (hW : W.PosSemidef) : 0 ≤ wt W := (Complex.nonneg_iff.mp hW.trace_nonneg).1

theorem coe_wt (hW : W.PosSemidef) : ((wt W : ℝ) : ℂ) = W.trace :=
  Complex.ext rfl (Complex.nonneg_iff.mp hW.trace_nonneg).2

theorem eq_zero_of_wt (hW : W.PosSemidef) (h : wt W = 0) : W = 0 := by
  rw [← hW.trace_eq_zero_iff, ← coe_wt hW, h, Complex.ofReal_zero]

theorem isDensity_nrm (hW : W.PosSemidef) (h : wt W ≠ 0) : IsDensity (nrm W) where
  psd := posSemidef_smul_nonneg hW (inv_nonneg.mpr (wt_nonneg hW))
  tr := by rw [nrm, trace_smul, ← coe_wt hW, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ h,
    Complex.ofReal_one]

theorem wt_smul_nrm (hW : W.PosSemidef) : ((wt W : ℝ) : ℂ) • nrm W = W := by
  by_cases h : wt W = 0
  · rw [h, eq_zero_of_wt hW h]; simp
  · rw [nrm, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h, Complex.ofReal_one, one_smul]

/-- The information of an unnormalized state, homogeneous of degree one. -/
def info (A C : Finset ι) (W : Matrix (Joint R) (Joint R) ℂ) : ℝ := wt W * mi (nrm W) A C

theorem info_nonneg (hW : W.PosSemidef) (A C : Finset ι) : 0 ≤ info A C W := by
  by_cases h : wt W = 0
  · rw [info, h, zero_mul]
  · exact mul_nonneg (wt_nonneg hW) (mi_nonneg (isDensity_nrm hW h) A C)

theorem info_mono (hW : W.PosSemidef) (hAC : Disjoint A C) (h : C' ⊆ C) : info A C' W ≤ info A C W := by
  by_cases h0 : wt W = 0
  · rw [info, info, h0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (mi_mono (isDensity_nrm hW h0) hAC subset_rfl h) (wt_nonneg hW)

/-- `info_gain` for unnormalized states. -/
theorem info_step (hW : W.PosSemidef) (hAC : Disjoint A C) (hDC : D ⊆ C)
    {N : κ → Matrix (Part R D) (Part R D) ℂ} (hN : ∑ c, (N c)ᴴ * N c = 1) :
    ∑ c, info A C (place D (N c) * W * (place D (N c))ᴴ) +
      wt W * moved (pair (hAC.mono_right hDC) (nrm W)) (fun c => (N c)ᴴ * N c) ^ 2 / 2 ≤
      info A C W := by
  by_cases h : wt W = 0
  · have h0 := eq_zero_of_wt hW h
    have h1 : wt (0 : Matrix (Joint R) (Joint R) ℂ) = 0 := by simp [wt]
    simp only [h0, Matrix.mul_zero, info, h1, zero_mul, sum_const_zero, zero_div,
      add_zero, le_refl]
  · have hτ := isDensity_nrm hW h
    have hpos : 0 < wt W := lt_of_le_of_ne (wt_nonneg hW) (Ne.symm h)
    have h1 := mul_le_mul_of_nonneg_left (info_gain hτ hAC hDC hN) hpos.le
    have h2 : ∀ c, place D (N c) * nrm W * (place D (N c))ᴴ =
        (((wt W)⁻¹ : ℝ) : ℂ) • (place D (N c) * W * (place D (N c))ᴴ) := fun c => by
      rw [nrm, Matrix.mul_smul, Matrix.smul_mul]
    have h3 : ∀ c, outcomeProb D N c (nrm W) = (wt W)⁻¹ * wt (place D (N c) * W * (place D (N c))ᴴ) :=
      fun c => by
        rw [outcomeProb, h2, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; rfl
    have h4 : ∀ c, outcomeState D N c (nrm W) = nrm (place D (N c) * W * (place D (N c))ᴴ) := fun c => by
      rw [outcomeState, h3, h2, nrm, smul_smul, ← Complex.ofReal_mul, mul_inv, inv_inv]
      congr 3
      field_simp
    have h5 : wt W * ∑ c, outcomeProb D N c (nrm W) * mi (outcomeState D N c (nrm W)) A C =
        ∑ c, info A C (place D (N c) * W * (place D (N c))ᴴ) := by
      rw [mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [h3, h4, info]
      field_simp
    rw [mul_add, h5] at h1
    rw [info, mul_div_assoc]
    exact h1

theorem pair_smul_defect (hW : W.PosSemidef) (hd : Disjoint A C) :
    pptDefect (pair hd W) = wt W * pptDefect (pair hd (nrm W)) := by
  rw [← pptDefect_smul _ (wt_nonneg hW), ← map_smul, wt_smul_nrm hW]

/-- The unnormalized states given a reading `x` of the record and an outcome of a measurement of `P`
that may depend on it. -/
def branch (X P : Finset ι) (ρ : Matrix (Joint R) (Joint R) ℂ)
    (M : Part R X → β → Matrix (Part R P) (Part R P) ℂ) (q : Part R X × β) :
    Matrix (Joint R) (Joint R) ℂ :=
  place P (M q.1 q.2) * blockOn X q.1 ρ * (place P (M q.1 q.2))ᴴ

theorem branch_psd (hρ : IsDensity ρ) (M : Part R X → β → Matrix (Part R P) (Part R P) ℂ)
    (q : Part R X × β) : (branch X P ρ M q).PosSemidef :=
  (blockOn_posSemidef hρ.psd q.1).mul_mul_conjTranspose_same _

theorem sum_wt_branch (hρ : IsDensity ρ) {M : Part R X → β → Matrix (Part R P) (Part R P) ℂ}
    (hM : ∀ x, ∑ b, (M x b)ᴴ * M x b = 1) : ∑ q, wt (branch X P ρ M q) = 1 := by
  rw [Fintype.sum_prod_type, ← sum_probOn hρ X]
  refine sum_congr rfl fun x _ => ?_
  have h := trace_chan (hM x) (blockOn X x ρ)
  rw [chan_apply, trace_sum, trace_blockOn] at h
  have h1 := congrArg Complex.re h
  rw [Complex.re_sum] at h1
  exact h1

/-- Jensen's inequality for weights with sum one. -/
theorem sum_mul_sqrt_le {w a : β → ℝ} (hw : ∀ q, 0 ≤ w q) (h1 : ∑ q, w q = 1) (ha : ∀ q, w q ≠ 0 → 0 ≤ a q) :
    ∑ q, w q * √(a q) ≤ √(∑ q, w q * a q) := by
  refine Real.le_sqrt_of_sq_le ?_
  refine (Real.pow_arith_mean_le_arith_mean_pow univ _ _ (fun q _ => hw q) h1
    (fun q _ => Real.sqrt_nonneg _) 2).trans (sum_le_sum fun q _ => ?_)
  by_cases h : w q = 0
  · rw [h, zero_mul, zero_mul]
  · rw [Real.sq_sqrt (ha q h)]

/-- Measurements of `D` that attain at least half of the score `J` for finitely many states at once. -/
theorem near_optimal_family (hρ : IsDensity ρ) (hAD : Disjoint A D)
    {W : β → Matrix (Joint R) (Joint R) ℂ} (hW : ∀ q, (W q).PosSemidef) :
    ∃ (N : ℕ) (K : β → Fin N → Matrix (Part R D) (Part R D) ℂ), ∀ q, ∑ c, (K q c)ᴴ * K q c = 1 ∧
      wt (W q) * steer (pair hAD (nrm (W q))) ≤
        2 * (wt (W q) * moved (pair hAD (nrm (W q))) fun c => (K q c)ᴴ * K q c) := by
  have h : ∀ q, ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∃ K : Fin N → Matrix (Part R D) (Part R D) ℂ,
      ∑ c, (K c)ᴴ * K c = 1 ∧ wt (W q) * steer (pair hAD (nrm (W q))) ≤
        2 * (wt (W q) * moved (pair hAD (nrm (W q))) fun c => (K c)ᴴ * K c) := by
    intro q
    by_cases h0 : wt (W q) = 0
    · obtain ⟨N₀, hN₀⟩ := exists_near_optimal
        (State.ofMatrix (pair hAD ρ) (hρ.pair hAD).psd (hρ.pair hAD).tr)
      refine ⟨N₀, fun N hN => ?_⟩
      obtain ⟨K, hK, -⟩ := hN₀ N hN
      exact ⟨K, hK, by rw [h0, zero_mul, zero_mul, mul_zero]⟩
    · have hτ := (isDensity_nrm (hW q) h0).pair hAD
      obtain ⟨N₀, hN₀⟩ := exists_near_optimal (State.ofMatrix (pair hAD (nrm (W q))) hτ.psd hτ.tr)
      refine ⟨N₀, fun N hN => ?_⟩
      obtain ⟨K, hK, hle⟩ := hN₀ N hN
      rw [State.ofMatrix_mat] at hle
      refine ⟨K, hK, ?_⟩
      have := mul_le_mul_of_nonneg_left hle (wt_nonneg (hW q))
      linarith
  choose N₀ hN₀ using h
  choose K hK using fun q => hN₀ q (univ.sup N₀) (le_sup (mem_univ q))
  exact ⟨_, K, hK⟩

/-- One stage of the adaptive measurement. If the mean score `J` of the next batch `D` is not small,
then a measurement of `D` takes a definite part of the information. -/
theorem stage_step (hρ : IsDensity ρ) {L L' P' : Finset ι} (hAL : Disjoint A L) (hD : D ⊆ L)
    (hL : L' ⊆ L) (hP' : D ∪ P = P') {M : Part R X → β → Matrix (Part R P) (Part R P) ℂ}
    (hM : ∀ x, ∑ b, (M x b)ᴴ * M x b = 1) :
    ∃ (β' : Type) (_ : Fintype β') (M' : Part R X → β' → Matrix (Part R P') (Part R P') ℂ),
      (∀ x, ∑ b, (M' x b)ᴴ * M' x b = 1) ∧
      ∑ q, info A L' (branch X P' ρ M' q) + (∑ q, wt (branch X P ρ M q) *
        steer (pair (hAL.mono_right hD) (nrm (branch X P ρ M q)))) ^ 2 / 8 ≤
      ∑ q, info A L (branch X P ρ M q) := by
  classical
  have h1 : D ⊆ P' := hP' ▸ subset_union_left
  have h2 : P ⊆ P' := hP' ▸ subset_union_right
  have hAD := hAL.mono_right hD
  set W := branch X P ρ M
  have hW : ∀ q, (W q).PosSemidef := branch_psd hρ M
  obtain ⟨N, K, hK⟩ := near_optimal_family hρ hAD hW
  let M' : Part R X → β × Fin N → Matrix (Part R P') (Part R P') ℂ := fun x bc =>
    placeSub h1 (K (x, bc.1) bc.2) * placeSub h2 (M x bc.1)
  have hW' : ∀ x b c, branch X P' ρ M' (x, (b, c)) =
      place D (K (x, b) c) * W (x, b) * (place D (K (x, b) c))ᴴ := fun x b c => by
    simp only [branch, M', W, map_mul, place_placeSub, conjTranspose_mul, Matrix.mul_assoc]
  refine ⟨β × Fin N, inferInstance, M', fun x => ?_, ?_⟩
  · have h3 : ∀ b c, (M' x (b, c))ᴴ * M' x (b, c) =
        (placeSub h2 (M x b))ᴴ * placeSub h1 ((K (x, b) c)ᴴ * K (x, b) c) * placeSub h2 (M x b) :=
      fun b c => by
        simp only [M', conjTranspose_mul, map_mul, placeSub_conjTranspose, Matrix.mul_assoc]
    rw [Fintype.sum_prod_type]
    simp only [h3, ← sum_mul, ← mul_sum, ← map_sum, (hK _).1, map_one, Matrix.mul_one]
    simp only [← placeSub_conjTranspose, ← map_mul, ← map_sum, hM, map_one]
  · set m : Part R X × β → ℝ := fun q => moved (pair hAD (nrm (W q))) fun c => (K q c)ᴴ * K q c
    have h4 : ∑ q, info A L' (branch X P' ρ M' q) + ∑ q, wt (W q) * m q ^ 2 / 2 ≤
        ∑ q, info A L (W q) := by
      have h5 : ∑ q, info A L' (branch X P' ρ M' q) ≤
          ∑ q, ∑ c, info A L (place D (K q c) * W q * (place D (K q c))ᴴ) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine sum_le_sum fun x _ => ?_
        rw [Fintype.sum_prod_type]
        refine sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
        rw [hW']
        exact info_mono ((hW _).mul_mul_conjTranspose_same _) hAL hL
      refine (add_le_add_left h5 _).trans ?_
      rw [← sum_add_distrib]
      exact sum_le_sum fun q _ => info_step (hW q) hAL hD (hK q).1
    have h6 : (∑ q, wt (W q) * steer (pair hAD (nrm (W q)))) ^ 2 / 8 ≤
        ∑ q, wt (W q) * m q ^ 2 / 2 := by
      have h7 : ∑ q, wt (W q) * steer (pair hAD (nrm (W q))) ≤ 2 * ∑ q, wt (W q) * m q := by
        rw [mul_sum]
        exact sum_le_sum fun q _ => (hK q).2
      have h8 : 0 ≤ ∑ q, wt (W q) * steer (pair hAD (nrm (W q))) :=
        sum_nonneg fun q _ => mul_nonneg (wt_nonneg (hW q)) (steer_nonneg _)
      have h9 : (∑ q, wt (W q) * m q) ^ 2 ≤ ∑ q, wt (W q) * m q ^ 2 :=
        Real.pow_arith_mean_le_arith_mean_pow univ _ _ (fun q _ => wt_nonneg (hW q))
          (sum_wt_branch hρ hM) (fun q _ => moved_nonneg _ _) 2
      rw [← sum_div]
      nlinarith [pow_le_pow_left₀ h8 h7 2]
    linarith

end Weights

section Batches
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A X : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ} {n : ℕ}

/-- The first `j` batches. -/
def firstBatches (G : Fin n → Finset ι) (j : ℕ) : Finset ι := ({i | (i : ℕ) < j} : Finset (Fin n)).biUnion G

/-- The batches from the index `j` on. -/
def lastBatches (G : Fin n → Finset ι) (j : ℕ) : Finset ι := ({i | j ≤ (i : ℕ)} : Finset (Fin n)).biUnion G

theorem firstBatches_eq (G : Fin n → Finset ι) (j : Fin n) :
    firstBatches G j = (Iio j).biUnion G := by
  rw [firstBatches]
  congr 1
  ext i
  simp

theorem batch_union (G : Fin n → Finset ι) (j : Fin n) :
    G j ∪ firstBatches G j = firstBatches G (j + 1) := by
  ext a
  simp only [firstBatches, mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
  constructor
  · rintro (h | ⟨i, hi, h⟩)
    · exact ⟨j, Nat.lt_succ_self _, h⟩
    · exact ⟨i, by omega, h⟩
  · rintro ⟨i, hi, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
    · exact .inr ⟨i, h1, h⟩
    · exact .inl (Fin.ext h1 ▸ h)

theorem batch_subset (G : Fin n → Finset ι) (j : Fin n) : G j ⊆ lastBatches G j := fun a ha =>
  mem_biUnion.mpr ⟨j, by simp, ha⟩

theorem lastBatches_anti (G : Fin n → Finset ι) (j : ℕ) : lastBatches G (j + 1) ⊆ lastBatches G j :=
  biUnion_subset_biUnion_of_subset_left _ fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    omega

/-- Some batch has a small mean score `J` after a measurement of the earlier batches. The measurements
are chosen one after another, and each of them is nearly optimal for the score `J` of its batch. -/
theorem exists_good_batch (hρ : IsDensity ρ) (hX : ∀ i ∈ X, Classical i ρ) (hn : 0 < n)
    (G : Fin n → Finset ι) (hAG : ∀ j, Disjoint A (G j)) {k : ℝ}
    (hk : cmi ρ A (univ.biUnion G) X ≤ k) :
    ∃ (j : Fin n) (β : Type) (_ : Fintype β)
      (M : Part R X → β → Matrix (Part R (firstBatches G j)) (Part R (firstBatches G j)) ℂ),
      (∀ x, ∑ b, (M x b)ᴴ * M x b = 1) ∧
      ∑ q, info A (G j) (branch X (firstBatches G j) ρ M q) ≤ k ∧
      ∑ q, wt (branch X (firstBatches G j) ρ M q) *
        steer (pair (hAG j) (nrm (branch X (firstBatches G j) ρ M q))) ≤ √(8 * (k / n)) := by
  by_contra! hcon
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hAL : ∀ j, Disjoint A (lastBatches G j) := fun j =>
    (disjoint_biUnion_right _ _ _).mpr fun i _ => hAG i
  have hAU : Disjoint A (univ.biUnion G) := (disjoint_biUnion_right _ _ _).mpr fun i _ => hAG i
  have hk0 : 0 ≤ k := (cmi_nonneg hρ hAU X).trans hk
  let Stage : ℕ → ℝ → Prop := fun j c => ∃ (β : Type) (_ : Fintype β)
    (M : Part R X → β → Matrix (Part R (firstBatches G j)) (Part R (firstBatches G j)) ℂ),
    (∀ x, ∑ b, (M x b)ᴴ * M x b = 1) ∧
      ∑ q, info A (lastBatches G j) (branch X (firstBatches G j) ρ M q) = c
  have hstep : ∀ j < n, ∀ c, Stage j c → c ≤ k → ∃ c', Stage (j + 1) c' ∧ c' + k / n < c := by
    rintro j hj c ⟨β, _, M, hM, rfl⟩ hc
    have h1 := hcon ⟨j, hj⟩ β inferInstance M hM ((sum_le_sum fun q _ =>
      info_mono (branch_psd hρ M q) (hAL j) (batch_subset G ⟨j, hj⟩)).trans hc)
    obtain ⟨β', _, M', hM', hle⟩ := stage_step hρ (hAL j) (batch_subset G ⟨j, hj⟩) (lastBatches_anti G j)
      (batch_union G ⟨j, hj⟩) hM
    refine ⟨_, ⟨β', inferInstance, M', hM', rfl⟩, ?_⟩
    have h2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (by positivity)] at h2
    linarith
  have h0 : Stage 0 (cmi ρ A (univ.biUnion G) X) := by
    refine ⟨Unit, inferInstance, fun _ _ => 1, fun x => by simp, ?_⟩
    have hL : lastBatches G 0 = univ.biUnion G := by simp [lastBatches]
    rw [Fintype.sum_prod_type, cmi_classical hρ hX]
    refine sum_congr rfl fun x _ => ?_
    have hb : branch X (firstBatches G 0) ρ (fun _ (_ : Unit) => 1) (x, ()) = blockOn X x ρ := by
      simp [branch]
    have hw : wt (blockOn X x ρ) = probOn X x ρ := by rw [wt, trace_blockOn]; rfl
    rw [Fintype.sum_unique]
    change info A _ (branch X (firstBatches G 0) ρ (fun _ (_ : Unit) => 1) (x, ())) = _
    rw [hb, hL, info, nrm, hw]
    rfl
  have hall : ∀ j ≤ n, ∃ c, Stage j c ∧ c + j * (k / n) ≤ k := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨_, h0, by simpa using hk⟩
    | succ j ih =>
      intro hj
      obtain ⟨c, hc, hle⟩ := ih (by omega)
      obtain ⟨c', hc', hlt⟩ := hstep j (by omega) c hc (by
        have : (0:ℝ) ≤ j * (k / n) := by positivity
        linarith)
      exact ⟨c', hc', by push_cast; linarith⟩
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c, hc, hle⟩ := hall l (by omega)
  obtain ⟨c', ⟨β, _, M, hM, rfl⟩, hlt⟩ := hstep l (by omega) c hc (by
    have : (0:ℝ) ≤ l * (k / (l + 1 : ℕ)) := by positivity
    linarith)
  have h1 : 0 ≤ ∑ q, info A (lastBatches G (l + 1)) (branch X (firstBatches G (l + 1)) ρ M q) :=
    sum_nonneg fun q _ => info_nonneg (branch_psd hρ M q) _ _
  have h2 : (l : ℝ) * (k / (l + 1 : ℕ)) + k / (l + 1 : ℕ) = k := by
    push_cast
    field_simp
  linarith

/-- The mean score of disjoint receivers in the batch `G`, given the mean of `J` and the information. -/
theorem mean_score_le {κ β : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype β] {P G : Finset ι}
    (hρ : IsDensity ρ) {M : Part R X → β → Matrix (Part R P) (Part R P) ℂ}
    (hM : ∀ x, ∑ b, (M x b)ᴴ * M x b = 1) (hAG : Disjoint A G) {F : κ → Finset ι} (hF : ∀ i, F i ⊆ G)
    (hd : Pairwise fun i i' => Disjoint (F i) (F i')) {k c : ℝ}
    (h1 : ∑ q, info A G (branch X P ρ M q) ≤ k)
    (h2 : ∑ q, wt (branch X P ρ M q) * steer (pair hAG (nrm (branch X P ρ M q))) ≤ c) :
    (∑ i, ∑ q, pptDefect (pair (hAG.mono_right (hF i)) (branch X P ρ M q))) / Fintype.card κ ≤
      c + 8 * √(k / Fintype.card κ) := by
  have hm : (0:ℝ) < Fintype.card κ := by exact_mod_cast (Fintype.card_pos (α := κ))
  generalize hW' : branch X P ρ M = W at h1 h2 ⊢
  have hW : ∀ q, (W q).PosSemidef := fun q => hW' ▸ branch_psd hρ M q
  have hw1 : ∑ q, wt (W q) = 1 := hW' ▸ sum_wt_branch hρ hM
  have h3 : (∑ i, ∑ q, pptDefect (pair (hAG.mono_right (hF i)) (W q))) / Fintype.card κ =
      ∑ q, wt (W q) * ((∑ i, pptDefect (pair (hAG.mono_right (hF i)) (nrm (W q)))) /
        Fintype.card κ) := by
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun q _ => ?_
    rw [← mul_div_assoc, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => pair_smul_defect (hW q) _
  have h5 : ∀ q, wt (W q) * ((∑ i, pptDefect (pair (hAG.mono_right (hF i)) (nrm (W q)))) /
      Fintype.card κ) ≤ wt (W q) * steer (pair hAG (nrm (W q))) +
        8 * (wt (W q) * √(mi (nrm (W q)) A G / Fintype.card κ)) := fun q => by
    by_cases h0 : wt (W q) = 0
    · rw [h0]; simp
    · have h6 := mul_le_mul_of_nonneg_left (many_regions (isDensity_nrm (hW q) h0) hAG hF hd)
        (wt_nonneg (hW q))
      linarith
  rw [h3]
  refine (sum_le_sum fun q _ => h5 q).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  refine add_le_add h2 (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (sum_mul_sqrt_le (fun q => wt_nonneg (hW q)) hw1 fun q h0 =>
    div_nonneg (mi_nonneg (isDensity_nrm (hW q) h0) A G) hm.le).trans ?_
  refine Real.sqrt_le_sqrt ?_
  have h7 : ∑ q, wt (W q) * (mi (nrm (W q)) A G / Fintype.card κ) =
      (∑ q, info A G (W q)) / Fintype.card κ := by
    rw [sum_div]
    exact sum_congr rfl fun q _ => (mul_div_assoc _ _ _).symm
  rw [h7]
  gcongr

end Batches
end ManyReceivers

section Recorded
open Reg ManyReceivers
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] [Fintype κ] [DecidableEq κ] [Nonempty κ] {A X : Finset ι}
  {ρ : Matrix (Joint R) (Joint R) ℂ} {n : ℕ}

/-- **Lemma 10 given a record, and Eq. (201).** Let `ρ` be a density on a family of registers, `A` a
reference and `X` a classical record. Let the list be divided into `n` batches `G j`, and let the batch
`G j` contain disjoint receivers `F j i`. If `I(A : all batches | X) ≤ k`, then there are a batch `j` and
a finite measurement of the earlier batches, with Kraus matrices `M x b` that may depend on the reading
`x` of the record, such that the mean score of the receivers of the batch `j` is at most
`3 √(k/n) + 8 √(k/#receivers)`. The mean is a sum over the unnormalized states
`M x b ρ_x (M x b)ᴴ`, where `ρ_x` is the part of `ρ` on which the record reads `x`. -/
theorem recorded_receivers (hρ : IsDensity ρ) (hX : ∀ i ∈ X, Classical i ρ) (hn : 0 < n)
    (G : Fin n → Finset ι) (hAG : ∀ j, Disjoint A (G j)) (F : Fin n → κ → Finset ι)
    (hF : ∀ j i, F j i ⊆ G j) (hd : ∀ j, Pairwise fun i i' => Disjoint (F j i) (F j i')) {k : ℝ}
    (hk : cmi ρ A (univ.biUnion G) X ≤ k) :
    ∃ (j : Fin n) (β : Type) (_ : Fintype β)
      (M : Part R X → β → Matrix (Part R ((Iio j).biUnion G)) (Part R ((Iio j).biUnion G)) ℂ),
      (∀ x, ∑ b, (M x b)ᴴ * M x b = 1) ∧
      (∑ i, ∑ x, ∑ b, pptDefect (pair ((hAG j).mono_right (hF j i))
        (place _ (M x b) * blockOn X x ρ * (place _ (M x b))ᴴ))) / Fintype.card κ ≤
        3 * √(k / n) + 8 * √(k / Fintype.card κ) := by
  obtain ⟨j, β, _, M, hM, h1, h2⟩ := exists_good_batch hρ hX hn G hAG hk
  have h3 : √(8 * (k / n)) ≤ 3 * √(k / n) := by
    rw [Real.sqrt_mul (by norm_num)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have key := mean_score_le hρ hM (hAG j) (hF j) (hd j) h1 (h2.trans h3)
  have hP := firstBatches_eq G j
  clear h1 h2
  revert M
  rw [hP]
  intro M hM key
  refine ⟨j, β, inferInstance, M, hM, ?_⟩
  simpa only [branch, Fintype.sum_prod_type] using key

end Recorded

/-! ### Other forms of the statements -/

/-- Lemma 10 for a list indexed by `Fin n`. -/
theorem many_receivers_fin {R : Type} [Fintype R] [DecidableEq R] {n : ℕ} (hn : 0 < n)
    {Fs : Fin n → Type} [∀ i, Fintype (Fs i)] [∀ i, DecidableEq (Fs i)]
    (ω : State (R × (∀ i, Fs i))) :
    (1 / n : ℝ) * ∑ i, pptDefect (Receivers.part ω (siteEquiv i)).mat ≤
      steer ω.mat + 8 * √(mutualInfo ω / n) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := many_receivers ω
  rwa [Fintype.card_fin, div_eq_mul_inv, mul_comm, ← one_div] at h

namespace ManyReceivers
open Reg

section Effects
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A C P X : Finset ι} {ρ W : Matrix (Joint R) (Joint R) ℂ}

/-- Kraus matrices on other registers may be replaced by the effect. -/
theorem pair_conj (hd : Disjoint A C) (h : Disjoint (A ∪ C) P) (W : Matrix (Joint R) (Joint R) ℂ)
    (N : Matrix (Part R P) (Part R P) ℂ) :
    pair hd (place P N * W * (place P N)ᴴ) = pair hd (W * place P (Nᴴ * N)) := by
  rw [pair_eq, pair_eq, marg_conj_of_disjoint h]

/-- Reading a record is the effect of a projection. -/
theorem pair_blockOn (hd : Disjoint A C) (h : Disjoint (A ∪ C) X) (hXP : Disjoint X P) (x : Part R X)
    (ρ : Matrix (Joint R) (Joint R) ℂ) (E : Matrix (Part R P) (Part R P) ℂ) :
    pair hd (blockOn X x ρ * place P E) =
      pair hd (ρ * (place X (Matrix.single x x 1) * place P E)) := by
  have h1 : (Matrix.single x x (1:ℂ))ᴴ * Matrix.single x x 1 = Matrix.single x x 1 := by simp
  have h2 : (place X (Matrix.single x x (1:ℂ)))ᴴ = place X (Matrix.single x x 1) := by
    rw [← place_conjTranspose]; simp
  have h3 : blockOn X x ρ * place P E =
      place X (Matrix.single x x 1) * (ρ * place P E) * (place X (Matrix.single x x 1))ᴴ := by
    rw [blockOn_eq_place, h2, Matrix.mul_assoc _ (place X _) (place P E), (place_commute hXP _ E).eq]
    simp only [Matrix.mul_assoc]
  rw [h3, pair_conj hd h, h1, Matrix.mul_assoc, (place_commute hXP _ E).eq]

theorem psd_of_place [Nonempty (Joint R)] {M : Matrix (Part R P) (Part R P) ℂ}
    (h : (place P M).PosSemidef) : M.PosSemidef := by
  obtain ⟨w⟩ := ‹Nonempty (Joint R)›
  have e : M = (place P M).submatrix (fun x => glue P (x, Pᶜ.restrict w)) fun x =>
      glue P (x, Pᶜ.restrict w) := by
    ext x x'
    rw [submatrix_apply, place_glue_apply, if_pos rfl]
  rw [e]
  exact h.submatrix _

/-- The effects of a measurement of `P` that depends on the reading of `X` form one measurement. -/
theorem isPOVM_joint [Nonempty (Joint R)] {β : Type} [Fintype β] (hXP : Disjoint X P)
    {E : Part R X → β → Matrix (Part R P) (Part R P) ℂ} (hE : ∀ x, IsPOVM (E x)) :
    IsPOVM fun q : Part R X × β => placeSub (subset_union_left : X ⊆ X ∪ P) (Matrix.single q.1 q.1 1) *
      placeSub (subset_union_right : P ⊆ X ∪ P) (E q.1 q.2) := by
  constructor
  · rintro ⟨x, b⟩
    apply psd_of_place
    obtain ⟨K, hK⟩ := psd_gram ((hE x).1 b)
    have hS : (Matrix.single x x (1:ℂ)).PosSemidef := by
      have h : (Matrix.single x x (1:ℂ))ᴴ * Matrix.single x x 1 = Matrix.single x x 1 := by simp
      rw [← h]
      exact posSemidef_conjTranspose_mul_self _
    have h1 : place (X ∪ P) (placeSub subset_union_left (Matrix.single x x 1) *
        placeSub subset_union_right (E x b)) =
        (place P K)ᴴ * place X (Matrix.single x x 1) * place P K := by
      rw [map_mul, place_placeSub, place_placeSub, ← hK, map_mul, place_conjTranspose,
        ← Matrix.mul_assoc, ← place_conjTranspose, (place_commute hXP _ Kᴴ).eq]
    rw [h1]
    have h2 : (place X (Matrix.single x x (1:ℂ))).PosSemidef := by
      obtain ⟨S, hS⟩ := psd_gram hS
      rw [← hS, map_mul, place_conjTranspose]
      exact posSemidef_conjTranspose_mul_self _
    exact h2.conjTranspose_mul_mul_same _
  · rw [Fintype.sum_prod_type]
    simp only [← mul_sum, ← map_sum, (hE _).2, map_one, Matrix.mul_one]
    have h : ∑ x : Part R X, Matrix.single x x (1:ℂ) = 1 := by
      ext u v
      simp [Matrix.sum_apply, Matrix.single_apply, one_apply, ite_and]
    rw [h, map_one]

end Effects
end ManyReceivers

section Recorded
open Reg ManyReceivers
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] [Fintype κ] [DecidableEq κ] [Nonempty κ] {A X : Finset ι}
  {ρ : Matrix (Joint R) (Joint R) ℂ} {n : ℕ}

/-- Eq. (201) as in the paper: `n` batches with `n` receivers in each of them. -/
theorem recorded_receivers_fin (hρ : IsDensity ρ) (hX : ∀ i ∈ X, Classical i ρ) (hn : 0 < n)
    (G : Fin n → Finset ι) (hAG : ∀ j, Disjoint A (G j)) (F : Fin n → Fin n → Finset ι)
    (hF : ∀ j i, F j i ⊆ G j) (hd : ∀ j, Pairwise fun i i' => Disjoint (F j i) (F j i')) {k : ℝ}
    (hk : cmi ρ A (univ.biUnion G) X ≤ k) :
    ∃ (j : Fin n) (β : Type) (_ : Fintype β)
      (M : Part R X → β → Matrix (Part R ((Iio j).biUnion G)) (Part R ((Iio j).biUnion G)) ℂ),
      (∀ x, ∑ b, (M x b)ᴴ * M x b = 1) ∧
      (1 / n : ℝ) * ∑ i, ∑ x, ∑ b, pptDefect (pair ((hAG j).mono_right (hF j i))
        (place _ (M x b) * blockOn X x ρ * (place _ (M x b))ᴴ)) ≤ 11 * √(k / n) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j, β, _, M, hM, h⟩ := recorded_receivers hρ hX hn G hAG F hF hd hk
  refine ⟨j, β, inferInstance, M, hM, ?_⟩
  rw [Fintype.card_fin, div_eq_inv_mul, ← one_div] at h
  linarith

/-- Eq. (201) with effects in place of Kraus matrices. The batches are disjoint. The measurement of the
earlier batches has the effects `E x b`, and depends on the reading `x` of the record. -/
theorem recorded_receivers_povm (hρ : IsDensity ρ) (hX : ∀ i ∈ X, Classical i ρ) (hn : 0 < n)
    (G : Fin n → Finset ι) (hAG : ∀ j, Disjoint A (G j)) (hG : Pairwise fun j j' => Disjoint (G j) (G j'))
    (F : Fin n → κ → Finset ι) (hF : ∀ j i, F j i ⊆ G j)
    (hd : ∀ j, Pairwise fun i i' => Disjoint (F j i) (F j i')) {k : ℝ}
    (hk : cmi ρ A (univ.biUnion G) X ≤ k) :
    ∃ (j : Fin n) (β : Type) (_ : Fintype β)
      (E : Part R X → β → Matrix (Part R ((Iio j).biUnion G)) (Part R ((Iio j).biUnion G)) ℂ),
      (∀ x, IsPOVM (E x)) ∧
      (∑ i, ∑ x, ∑ b, pptDefect (pair ((hAG j).mono_right (hF j i))
        (blockOn X x ρ * place _ (E x b)))) / Fintype.card κ ≤
        3 * √(k / n) + 8 * √(k / Fintype.card κ) := by
  obtain ⟨j, β, _, M, hM, h⟩ := recorded_receivers hρ hX hn G hAG F hF hd hk
  refine ⟨j, β, inferInstance, fun x b => (M x b)ᴴ * M x b, fun x => isPOVM_kraus (hM x), ?_⟩
  refine le_trans (le_of_eq (congrArg (fun z : ℝ => z / Fintype.card κ) ?_)) h
  have h1 : ∀ i, Disjoint (A ∪ F j i) ((Iio j).biUnion G) := fun i =>
    disjoint_union_left.mpr ⟨(disjoint_biUnion_right _ _ _).mpr fun l _ => hAG l,
      (disjoint_biUnion_right _ _ _).mpr fun l hl =>
        (hG (mem_Iio.mp hl).ne').mono_left (hF j i)⟩
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => sum_congr rfl fun b _ =>
    congrArg pptDefect (pair_conj _ (h1 i) _ (M x b)).symm

/-- Eq. (201) with one measurement of the record and the earlier batches together. -/
theorem recorded_receivers_joint (hρ : IsDensity ρ) (hX : ∀ i ∈ X, Classical i ρ) (hn : 0 < n)
    (hAX : Disjoint A X) (G : Fin n → Finset ι) (hAG : ∀ j, Disjoint A (G j))
    (hXG : ∀ j, Disjoint X (G j)) (hG : Pairwise fun j j' => Disjoint (G j) (G j'))
    (F : Fin n → κ → Finset ι) (hF : ∀ j i, F j i ⊆ G j)
    (hd : ∀ j, Pairwise fun i i' => Disjoint (F j i) (F j i')) {k : ℝ}
    (hk : cmi ρ A (univ.biUnion G) X ≤ k) :
    ∃ (j : Fin n) (β : Type) (_ : Fintype β)
      (E : β → Matrix (Part R (X ∪ (Iio j).biUnion G)) (Part R (X ∪ (Iio j).biUnion G)) ℂ),
      IsPOVM E ∧
      (∑ i, ∑ b, pptDefect (pair ((hAG j).mono_right (hF j i)) (ρ * place _ (E b)))) /
        Fintype.card κ ≤ 3 * √(k / n) + 8 * √(k / Fintype.card κ) := by
  obtain ⟨j, β, _, E, hE, h⟩ := recorded_receivers_povm hρ hX hn G hAG hG F hF hd hk
  have hXP : Disjoint X ((Iio j).biUnion G) := (disjoint_biUnion_right _ _ _).mpr fun l _ => hXG l
  haveI := hρ.nonempty
  refine ⟨j, Part R X × β, inferInstance, _, isPOVM_joint hXP hE, ?_⟩
  refine le_trans (le_of_eq (congrArg (fun z : ℝ => z / Fintype.card κ) ?_)) h
  refine sum_congr rfl fun i _ => ?_
  have h1 : Disjoint (A ∪ F j i) X :=
    disjoint_union_left.mpr ⟨hAX, ((hXG j).mono_right (hF j i)).symm⟩
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun b _ => congrArg pptDefect ?_
  have h2 : place (X ∪ (Iio j).biUnion G) (placeSub subset_union_left (Matrix.single x x 1) *
      placeSub subset_union_right (E x b)) =
      place X (Matrix.single x x 1) * place ((Iio j).biUnion G) (E x b) := by
    rw [map_mul, place_placeSub, place_placeSub]
  rw [pair_blockOn _ h1 hXP, ← h2]

/-- Eq. (201) without a record. -/
theorem batch_receivers (hρ : IsDensity ρ) (hn : 0 < n) (G : Fin n → Finset ι)
    (hAG : ∀ j, Disjoint A (G j)) (hG : Pairwise fun j j' => Disjoint (G j) (G j'))
    (F : Fin n → κ → Finset ι) (hF : ∀ j i, F j i ⊆ G j)
    (hd : ∀ j, Pairwise fun i i' => Disjoint (F j i) (F j i')) {k : ℝ}
    (hk : mi ρ A (univ.biUnion G) ≤ k) :
    ∃ (j : Fin n) (β : Type) (_ : Fintype β)
      (E : β → Matrix (Part R ((Iio j).biUnion G)) (Part R ((Iio j).biUnion G)) ℂ), IsPOVM E ∧
      (∑ i, ∑ b, pptDefect (pair ((hAG j).mono_right (hF j i)) (ρ * place _ (E b)))) /
        Fintype.card κ ≤ 3 * √(k / n) + 8 * √(k / Fintype.card κ) := by
  obtain ⟨j, β, _, E, hE, h⟩ := recorded_receivers_povm (X := ∅) hρ (by simp) hn G hAG hG F hF hd
    (k := k) (by rwa [← mi_eq_cmi hρ])
  let x₀ : Part R (∅ : Finset ι) := fun i => absurd i.2 (notMem_empty _)
  have h1 : ∀ x : Part R (∅ : Finset ι), blockOn ∅ x ρ = ρ := fun x => by
    ext u v
    rw [blockOn_apply, if_pos ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩]
  have h2 : ∀ f : Part R (∅ : Finset ι) → ℝ, ∑ x, f x = f x₀ := fun f =>
    Fintype.sum_eq_single x₀ fun x hx => absurd (Subsingleton.elim x x₀) hx
  simp only [h2, h1] at h
  exact ⟨j, β, inferInstance, E x₀, hE x₀, h⟩

end Recorded

end GibbsDepth
