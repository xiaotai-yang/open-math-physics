import GibbsDepth.StripSplit

/-!
# Lemma 20 and Proposition 11 without a reference state

The hypotheses of Section 12.5 on a reference density, Eqs. (285) and (286), are replaced by `StripSplit`. The
common region is `C = M ∪ C'`. The strip `M ∩ C'` stays away from the overlap `J = A ∩ C` and from the few
registers `D₀` near the vacancies. The pressure estimate (311) holds across this strip for `KM - P` with every
field `P` on `J` of norm at most `H₀`.

**Main results**
* `partially_matched_strip_of_split`: Lemma 20, with the error `30 (η' + Λ₀ d^{1/4} + Λ √e + Λ² / √H₀)`.
* `pressure_le_of_fields_of_split`: Proposition 11, Eq. (325), with the error
  `42 (η' + Λ₀ d^{1/4} + Λ √e + Λ² / √H₀)`.

The size `Λ` of the whole system multiplies only the error `e` off `D₀` and the power of `H₀`. The full error
`d` is multiplied by the size `Λ₀` of `D₀`.

**Steps of the proof**, in the namespace `StripByFields`. The state `D` on the accessible part `Q` of `M` is
given. It has the reduction `X_J` of the trial `X` to the overlap.
* `exists_near_extension`: an extension `ρ` of `D` to `M`, close to `σ`.
* `le_pressure_field`: the states `ρ` on `M` and `σ` on `C'` agree on the strip up to `e`. This gives a lower
  bound for the pressure of `Kc - P`. Only `σ` is corrected on the strip, so the field enters through
  `Tr P X_J`, and its norm does not matter.
* `exists_state_of_bound`, `exists_completion`: minimize `pressure (Kc - P) - Tr P X_J` over the fields. The
  free entropy of the Gibbs state `ξ` at the minimum is at least the minimum plus `H₀ ‖ξ_J - X_J‖₁`, as in
  Eqs. (327)-(330).
* `overlap_cost_le`: hence `‖ξ_J - X_J‖₁` is at most of order `Λ / H₀`, and `X` and `ξ` can be joined on `J`.
* `freeEnt_le_split`, `abs_energy_sub_le`: strong subadditivity for `σ`, and the comparison of the energies of
  `ρ` and `σ` in `M`. They bound the free entropy of `ξ` from below by the one of `σ`.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### Technical lemmas -/

namespace StripByFields
open Reg Registers MarginalFix FieldsToPressure

/-! #### The minimization over one field -/

section Minimize
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **A state with a nearly prescribed reduction.** The map `pl` places a field on the smaller system in the
large one, and `pt` is the dual reduction. If `b + Tr P τ` is a lower bound for the pressure of `K - P` for
all fields `P` of norm at most `H₀`, then some state `ξ` has a free entropy of at least `b`, with a gain of
`H₀` times the distance of its reduction to `τ`. This is the argument of Eqs. (327)-(330) for one field. The
state is the Gibbs state at the minimum of `pressure (K - P) - Tr P τ`. -/
theorem exists_state_of_bound [Nonempty n] (pl : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (pt : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (hpl : ∀ X, X.IsHermitian → (pl X).IsHermitian)
    (hpt : ∀ M, M.IsHermitian → (pt M).IsHermitian)
    (hadj : ∀ M X, (pt M * X).trace = (M * pl X).trace) {K : Matrix n n ℂ} (hK : K.IsHermitian)
    {τ : Matrix m m ℂ} (hτ : τ.IsHermitian) {H₀ b : ℝ} (hH : 0 ≤ H₀)
    (hb : ∀ P : Matrix m m ℂ, P.IsHermitian → ‖P‖ ≤ H₀ → b + (P * τ).trace.re ≤ pressure (K - pl P)) :
    ∃ ξ : Matrix n n ℂ, IsDensity ξ ∧ b + H₀ * trNorm (pt ξ - τ) ≤ freeEnt K ξ := by
  have cpl : Continuous pl := pl.continuous_of_finiteDimensional
  have cpt : Continuous pt := pt.continuous_of_finiteDimensional
  have herm : ∀ P ∈ {X : Matrix m m ℂ | X.IsHermitian ∧ ‖X‖ ≤ H₀}, (K - pl P).IsHermitian :=
    fun P hP => hK.sub (hpl P hP.1)
  have hexp : ∀ (P : Matrix m m ℂ) (Z : Matrix n n ℂ), (pl P * Z).trace.re = (P * pt Z).trace.re :=
    fun P Z => by rw [trace_mul_comm, ← hadj, trace_mul_comm]
  -- the minimum
  obtain ⟨P, hP, hmin⟩ := (isCompact_hermitian_ball H₀).exists_isMinOn
    (f := fun P : Matrix m m ℂ => pressure (K - pl P) - (P * τ).trace.re)
    ⟨0, isHermitian_zero, by simpa using hH⟩
    ((continuousOn_pressure.comp (continuous_const.sub cpl).continuousOn herm).sub
      (Complex.continuous_re.comp
        (continuous_id.matrix_mul continuous_const).matrix_trace).continuousOn)
  have hξ : IsDensity (gibbsState (K - pl P)) := isDensity_gibbsState (herm P hP)
  set ξ := gibbsState (K - pl P) with hξe
  -- the opposite sign of the difference
  obtain ⟨q, q1, q2, q3⟩ := exists_sign ((hpt _ hξ.psd.1).sub hτ)
  set Q := ((-H₀ : ℝ) : ℂ) • q with hQe
  have hh : ∀ (c : ℝ) {X : Matrix m m ℂ}, X.IsHermitian → ((c : ℂ) • X).IsHermitian := fun c X hX => by
    rw [IsHermitian, conjTranspose_smul, hX.eq, Complex.star_def, Complex.conj_ofReal]
  have hQ : ‖Q‖ ≤ H₀ := by
    rw [hQe, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hH]
    exact mul_le_of_le_one_right hH q2
  have hconv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (P + (t : ℂ) • (Q - P)).IsHermitian ∧
      ‖P + (t : ℂ) • (Q - P)‖ ≤ H₀ := fun t ht => by
    have e : P + (t : ℂ) • (Q - P) = ((1 - t : ℝ) : ℂ) • P + (t : ℂ) • Q := by
      rw [smul_sub, Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
      abel
    rw [e]
    refine ⟨(hh _ hP.1).add (hh _ (hh _ q1)), (norm_add_le _ _).trans ?_⟩
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_pos ht.1]
    have k1 := mul_le_mul_of_nonneg_left hP.2 (sub_nonneg.mpr ht.2)
    have k2 := mul_le_mul_of_nonneg_left hQ ht.1.le
    linarith
  -- the first-order condition
  have hstep : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      0 ≤ ((Q - P) * (pt (gibbsState (K - pl (P + (t : ℂ) • (Q - P)))) - τ)).trace.re := by
    intro t ht
    have h1 := hmin (hconv t ht)
    have h2 := pressure_ge (herm _ (hconv t ht)) (herm P hP)
    simp only [Set.mem_setOf_eq] at h1
    set G := gibbsState (K - pl (P + (t : ℂ) • (Q - P)))
    have e1 : K - pl P - (K - pl (P + (t : ℂ) • (Q - P))) = (t : ℂ) • pl (Q - P) := by
      rw [map_add, map_smul]; abel
    rw [e1, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hexp] at h2
    rw [Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul, Complex.add_re,
      Complex.re_ofReal_mul] at h1
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
    refine nonneg_of_mul_nonneg_right (a := t) ?_ ht.1
    linarith
  have hfirst : 0 ≤ ((Q - P) * (pt ξ - τ)).trace.re := by
    have c1 : ContinuousAt (fun t : ℝ => gibbsState (K - pl (P + (t : ℂ) • (Q - P)))) 0 := by
      refine ContinuousAt.comp (g := gibbsState) (f := fun t : ℝ => K - pl (P + (t : ℂ) • (Q - P))) ?_
        (continuous_const.sub (cpl.comp (continuous_const.add
          (Complex.continuous_ofReal.smul continuous_const)))).continuousAt
      have e0 : K - pl (P + ((0 : ℝ) : ℂ) • (Q - P)) = K - pl P := by simp
      dsimp only
      rw [e0]
      exact continuousAt_gibbsState (herm P hP)
    have c2 : Continuous fun Z : Matrix n n ℂ => ((Q - P) * (pt Z - τ)).trace.re :=
      Complex.continuous_re.comp (continuous_const.matrix_mul (cpt.sub continuous_const)).matrix_trace
    have c3 := ContinuousAt.comp (g := fun Z : Matrix n n ℂ => ((Q - P) * (pt Z - τ)).trace.re)
      c2.continuousAt c1
    have h0 : ((Q - P) * (pt ξ - τ)).trace.re = ((fun Z : Matrix n n ℂ => ((Q - P) * (pt Z - τ)).trace.re) ∘
        fun t : ℝ => gibbsState (K - pl (P + (t : ℂ) • (Q - P)))) 0 := by
      simp [hξe]
    rw [h0]
    refine ge_of_tendsto (c3.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using hstep t ht
  -- the free entropy at the minimum
  refine ⟨ξ, hξ, ?_⟩
  have h1 := ent_gibbsState_sub (herm P hP)
  rw [← hξe, Matrix.sub_mul, trace_sub, Complex.sub_re, hexp] at h1
  have h2 := hb P hP.1 hP.2
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re, hQe, Matrix.smul_mul, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, q3, Matrix.mul_sub, trace_sub, Complex.sub_re] at hfirst
  rw [freeEnt]
  linarith

end Minimize

/-! #### The free entropies on the two sides of the strip -/

section Strip
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {C M C' J D₀ : Finset ι} {hM : M ⊆ C} {hC' : C' ⊆ C} {hJ : J ⊆ M}
  {Kc : Matrix (Part R C) (Part R C) ℂ} {KM : Matrix (Part R M) (Part R M) ℂ}
  {K' : Matrix (Part R C') (Part R C') ℂ} {η' H₀ Λ Λ₀ : ℝ} {ρ σ : Matrix (Joint R) (Joint R) ℂ}

theorem union_eq (s : StripSplit hM hC' hJ D₀ Kc KM K' η' H₀ Λ Λ₀) : C = M ∪ C' :=
  s.cover.antisymm (union_subset hM hC')

theorem Kc_isHermitian (s : StripSplit hM hC' hJ D₀ Kc KM K' η' H₀ Λ Λ₀) : Kc.IsHermitian := by
  rw [s.split]
  exact (placeSub_isHermitian _ s.herm).add (placeSub_isHermitian _ s.herm')

theorem norm_Kc_le (s : StripSplit hM hC' hJ D₀ Kc KM K' η' H₀ Λ Λ₀) : ‖Kc‖ ≤ 2 * Λ := by
  rw [s.split]
  have h1 := (norm_placeSub_le hM KM).trans s.norm_le
  have h2 := (norm_placeSub_le hC' K').trans s.norm_le'
  exact (norm_add_le _ _).trans (by linarith)

theorem sum_log_le_of_subset (s : StripSplit hM hC' hJ D₀ Kc KM K' η' H₀ Λ Λ₀) {Z : Finset ι} (hZ : Z ⊆ C) :
    ∑ i ∈ Z, Real.log (Fintype.card (R i)) ≤ Λ :=
  (sum_le_sum_of_subset_of_nonneg hZ fun i _ _ => log_card_nonneg i).trans s.dim_le

/-- The pressure of `Kc - P` is the pressure of the sum of `KM - P` and `K'`. -/
theorem pressure_split (s : StripSplit hM hC' hJ D₀ Kc KM K' η' H₀ Λ Λ₀)
    (P : Matrix (Part R J) (Part R J) ℂ) :
    pressure (totalHam (KM - placeSub hJ P) K') = pressure (Kc - placeSub (hJ.trans hM) P) := by
  obtain rfl := union_eq s
  rw [s.split, totalHam, map_sub, placeSub_placeSub, sub_add_eq_add_sub]

/-- The loss across the strip is nonnegative. -/
theorem loss_nonneg [Nonempty (Joint R)] (s : StripSplit hM hC' hJ D₀ Kc KM K' η' H₀ Λ Λ₀) (hH : 0 ≤ H₀) :
    0 ≤ η' := by
  have h1 := s.joint 0 isHermitian_zero (by simpa using hH)
  rw [map_zero, sub_zero] at h1
  exact joint_loss_nonneg s.herm s.herm' h1

/-- Strong subadditivity, as in Eq. (337): the free entropy of a state on `C` is at most that of its two
reductions to `M` and `C'`. -/
theorem freeEnt_le_split (s : StripSplit hM hC' hJ D₀ Kc KM K' η' H₀ Λ Λ₀) (hσ : IsDensity σ) :
    freeEnt Kc (marg C σ) ≤ freeEnt KM (marg M σ) + freeEnt K' (marg C' σ) - H σ (M ∩ C') := by
  have h1 := H_submod hσ M C'
  rw [← union_eq s] at h1
  have h2 : (Kc * marg C σ).trace.re = (KM * marg M σ).trace.re + (K' * marg C' σ).trace.re := by
    rw [s.split, Matrix.add_mul, trace_add, Complex.add_re, trace_placeSub_mul_marg, trace_placeSub_mul_marg]
  rw [freeEnt, freeEnt, freeEnt, h2, ← H, ← H, ← H]
  linarith

/-- **The lower bound for the pressure with a field.** The states `ρ` on `M` and `σ` on `C'` nearly agree on
the strip `M ∩ C'`. The second one is corrected on the strip, so the field `P` enters only through its
expectation in `ρ`, and its norm does not matter. -/
theorem le_pressure_field (s : StripSplit hM hC' hJ D₀ Kc KM K' η' H₀ Λ Λ₀) (hΛ : 1 ≤ Λ)
    {P : Matrix (Part R J) (Part R J) ℂ} (hP : P.IsHermitian) (hP' : ‖P‖ ≤ H₀) (hρ : IsDensity ρ)
    (hσ : IsDensity σ) {t : ℝ} (ht : trNorm (marg (M ∩ C') ρ - marg (M ∩ C') σ) / 2 ≤ t) :
    freeEnt KM (marg M ρ) + freeEnt K' (marg C' σ) - H ρ (M ∩ C') - η' - 6 * (Λ * √t) +
      (P * marg J ρ).trace.re ≤ pressure (Kc - placeSub (hJ.trans hM) P) := by
  have h1 := joint_le hΛ s.norm_le' (sum_log_le_of_subset s hC') (s.joint P hP hP') (hρ.marg M) hσ (t := t)
    (by rwa [margSub_marg, trNorm_sub_comm])
  have h2 : freeEnt (KM - placeSub hJ P) (marg M ρ) = freeEnt KM (marg M ρ) + (P * marg J ρ).trace.re := by
    rw [freeEnt, freeEnt, Matrix.sub_mul, trace_sub, Complex.sub_re, trace_placeSub_mul_marg]
    ring
  rw [margSub_marg, pressure_split s, h2, ← H] at h1
  linarith

/-- **Completing a state of `M`.** The field on the overlap `J` is chosen by minimization. The result `ξ` has
nearly the reduction of `ρ` to `J`. -/
theorem exists_completion [Nonempty (Joint R)] (s : StripSplit hM hC' hJ D₀ Kc KM K' η' H₀ Λ Λ₀)
    (hΛ : 1 ≤ Λ) (hH : 0 ≤ H₀) (hρ : IsDensity ρ) (hσ : IsDensity σ) {t : ℝ}
    (ht : trNorm (marg (M ∩ C') ρ - marg (M ∩ C') σ) / 2 ≤ t) :
    ∃ ξ : Matrix (Joint R) (Joint R) ℂ, IsDensity ξ ∧
      freeEnt KM (marg M ρ) + freeEnt K' (marg C' σ) - H ρ (M ∩ C') - η' - 6 * (Λ * √t) +
        H₀ * trNorm (marg J ξ - marg J ρ) ≤ freeEnt Kc (marg C ξ) := by
  haveI : Nonempty (Part R C) := ‹Nonempty (Joint R)›.map C.restrict
  have hJC := hJ.trans hM
  obtain ⟨ξ, hξ, h1⟩ := exists_state_of_bound (placeSub hJC).toAlgHom.toLinearMap (margSub hJC)
    (fun X hX => placeSub_isHermitian hJC hX) (fun X hX => margSub_isHermitian hJC hX)
    (fun X Y => trace_margSub_mul hJC X Y) (Kc_isHermitian s) (hρ.marg J).psd.1 hH
    fun P hP hP' => le_pressure_field s hΛ hP hP' hρ hσ ht
  obtain ⟨ξ', hξ', rfl⟩ := exists_lift C hξ
  rw [margSub_marg] at h1
  exact ⟨ξ', hξ', h1⟩

/-- The energies in `M`. The part of `KM` that acts on the few registers `D₀` is small, and the states are
closer to each other off `D₀`. This replaces Eqs. (317) and (318). -/
theorem abs_energy_sub_le (s : StripSplit hM hC' hJ D₀ Kc KM K' η' H₀ Λ Λ₀) {u w : ℝ}
    (hu : trNorm (marg M ρ - marg M σ) ≤ u) (hw : trNorm (marg (M \ D₀) ρ - marg (M \ D₀) σ) ≤ w) :
    |(KM * marg M ρ).trace.re - (KM * marg M σ).trace.re| ≤ Λ₀ * u + Λ * w := by
  obtain ⟨Kf, -, h1, h2⟩ := s.local_
  have e : (KM * marg M ρ).trace.re - (KM * marg M σ).trace.re =
      (((KM - placeSub sdiff_subset Kf) * marg M ρ).trace.re -
        ((KM - placeSub sdiff_subset Kf) * marg M σ).trace.re) +
      ((Kf * marg (M \ D₀) ρ).trace.re - (Kf * marg (M \ D₀) σ).trace.re) := by
    rw [Matrix.sub_mul, Matrix.sub_mul, trace_sub, trace_sub, Complex.sub_re, Complex.sub_re,
      trace_placeSub_mul_marg, trace_placeSub_mul_marg]
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_trace_mul_sub_le _ _ _).trans
      (mul_le_mul h2 hu (trNorm_nonneg _) ((norm_nonneg _).trans h2))
  · exact (abs_trace_mul_sub_le _ _ _).trans
      (mul_le_mul h1 hw (trNorm_nonneg _) ((norm_nonneg _).trans h1))

/-- The extension of a state on `Q` to all registers, close to `σ`, by the channel of Eq. (307). -/
theorem exists_near_extension {Q : Finset ι} {D : Matrix (Part R Q) (Part R Q) ℂ} (hσ : IsDensity σ)
    (hD : IsDensity D) : ∃ ρ : Matrix (Joint R) (Joint R) ℂ, IsDensity ρ ∧ marg Q ρ = D ∧
      ∀ Z, trNorm (marg Z ρ - marg Z σ) ≤ 2 * (3 / 2 * √(trNorm (D - marg Q σ) / 2)) := by
  obtain ⟨K, hK, hK'⟩ := exists_chan_marg_eq Q (hσ.marg Q) hD
  obtain ⟨g1, -, g2, -⟩ := hK' σ hσ rfl
  refine ⟨_, isDensity_chan hσ hK, g1, fun Z => (trNorm_marg_sub_le Z _ σ).trans (g2.trans ?_)⟩
  rw [trNorm_sub_comm]
  set x := trNorm (D - marg Q σ) / 2 with hx
  have hx0 : 0 ≤ x := div_nonneg (trNorm_nonneg _) zero_le_two
  have hx1 : x ≤ 1 := by
    have := hD.trNorm_sub_le (hσ.marg Q)
    rw [hx]; linarith
  have hsx : x ≤ √x := Real.le_sqrt_of_sq_le (by nlinarith)
  linarith

end Strip

/-- The cost of the last correction. The distance `x` of the two reductions to the overlap is at most of order
`Λ / H₀`, unless the loss `η'` exceeds `Λ / 2` and nothing is to be shown. -/
theorem overlap_cost_le {x η' H₀ Λ : ℝ} (hx1 : x ≤ 1) (hη : 0 ≤ η') (hH : 0 < H₀) (hΛ : 1 ≤ Λ)
    (h : H₀ * (2 * x) ≤ 12 * Λ + η') : 6 * (2 * Λ * √x) ≤ 24 * η' + 30 * (Λ ^ 2 / √H₀) := by
  have hq : 0 < √H₀ := Real.sqrt_pos.mpr hH
  have hq0 : 0 ≤ Λ ^ 2 / √H₀ := by positivity
  by_cases h1 : η' ≤ Λ / 2
  · have h2 : √x ≤ 5 / 2 * Λ / √H₀ := by
      rw [le_div_iff₀ hq, ← Real.sqrt_mul' _ hH.le]
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ Λ)
    have h4 : Λ * (5 / 2 * Λ / √H₀) = 5 / 2 * (Λ ^ 2 / √H₀) := by ring
    linarith
  · have h2 : √x ≤ 1 := Real.sqrt_le_one.mpr hx1
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ Λ)
    linarith

end StripByFields

/-! ### Main results -/

namespace Reg
open StripByFields FieldsToPressure MarginalFix Registers

/-- **Lemma 20 (Completing a partially matched strip), without a reference state.** The Hamiltonians `Kp` on
`A` and `Kc` on `C` overlap in `J = A ∩ C`, and `joint` is Eq. (311). The common region is `C = M ∪ C'`, and
the strip `M ∩ C'` avoids `J` and the few registers `D₀`, see `StripSplit`. A trial `X` on `A` and a state `D`
on `Q` agree on `J`, where `Q` is the accessible part of `M`, and the rest of `M` lies in `D₀`. If `D` is
close to the marginal of `σ` up to `d`, and up to `e` off `D₀`, then `X` can be completed almost as well as
`σ`. -/
theorem partially_matched_strip_of_split {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*}
    [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] {A C M C' Q D₀ : Finset ι}
    {Kp : Matrix (Part R A) (Part R A) ℂ} {Kc : Matrix (Part R C) (Part R C) ℂ}
    {KM : Matrix (Part R M) (Part R M) ℂ} {K' : Matrix (Part R C') (Part R C') ℂ}
    [Nonempty (Joint R)] {η η' H₀ Λ Λ₀ d e : ℝ} (hMC : M ⊆ C) (hC' : C' ⊆ C) (hJQ : A ∩ C ⊆ Q)
    (hQM : Q ⊆ M) (hDQ : M \ D₀ ⊆ Q)
    (ref : StripSplit hMC hC' (hJQ.trans hQM) D₀ Kc KM K' η' H₀ Λ Λ₀)
    (joint : CompatiblePressure Kp Kc η) (hH : 0 < H₀) (hΛ : 1 ≤ Λ) (hΛ₀ : 1 ≤ Λ₀)
    {X : Matrix (Part R A) (Part R A) ℂ} {D : Matrix (Part R Q) (Part R Q) ℂ}
    {σ : Matrix (Part R C) (Part R C) ℂ} (hX : IsDensity X) (hD : IsDensity D) (hσ : IsDensity σ)
    (hXD : margSub inter_subset_left X = margSub hJQ D)
    (hd : trNorm (D - margSub (hQM.trans hMC) σ) / 2 ≤ d)
    (he : trNorm (margSub hDQ D - margSub (hDQ.trans (hQM.trans hMC)) σ) / 2 ≤ e) :
    freeEnt Kp X + freeEnt Kc σ - ent (margSub (inter_subset_right : A ∩ C ⊆ C) σ) - η -
      30 * (η' + Λ₀ * d ^ (1 / 4 : ℝ) + Λ * √e + Λ ^ 2 / √H₀) ≤ pressure (totalHam Kp Kc) := by
  have hΛ' := zero_le_one.trans hΛ
  -- all states as states of all registers
  obtain ⟨σ', hσ', rfl⟩ := exists_lift C hσ
  simp only [margSub_marg] at hd he ⊢
  -- the extension of `D` to the strip
  obtain ⟨ρ, hρ, rfl, hρσ⟩ := exists_near_extension hσ' hD
  rw [margSub_marg] at he hXD
  set x := trNorm (marg Q ρ - marg Q σ') / 2 with hx
  have hx0 : 0 ≤ x := div_nonneg (trNorm_nonneg _) zero_le_two
  have hx1 : x ≤ 1 := by
    have := (hρ.marg Q).trNorm_sub_le (hσ'.marg Q)
    rw [hx]; linarith
  -- the states off `D₀`, and on the strip `M ∩ C'`
  set w := trNorm (marg (M \ D₀) ρ - marg (M \ D₀) σ') / 2 with hw
  have hw0 : 0 ≤ w := div_nonneg (trNorm_nonneg _) zero_le_two
  have hw1 : w ≤ 1 := by
    have := (hρ.marg (M \ D₀)).trNorm_sub_le (hσ'.marg (M \ D₀))
    rw [hw]; linarith
  have hse : √w ≤ √e := Real.sqrt_le_sqrt he
  have hwe : w ≤ √e := (Real.le_sqrt_of_sq_le (by nlinarith)).trans hse
  have hsub : M ∩ C' ⊆ M \ D₀ := fun a ha => mem_sdiff.mpr ⟨(mem_inter.mp ha).1, fun h =>
    disjoint_left.mp ref.avoid ha (mem_union_right _ h)⟩
  have hstrip : trNorm (marg (M ∩ C') ρ - marg (M ∩ C') σ') / 2 ≤ w :=
    div_le_div_of_nonneg_right (trNorm_marg_mono hsub ρ σ') zero_le_two
  -- the completed trial
  obtain ⟨ξ, hξ, hmin⟩ := exists_completion ref hΛ hH.le hρ hσ' hstrip
  have hη' := loss_nonneg ref hH.le
  have hcap : M ∩ C' ⊆ C := inter_subset_left.trans hMC
  set z := trNorm (marg (A ∩ C) ξ - marg (A ∩ C) ρ) / 2 with hz
  have hz1 : z ≤ 1 := by
    have := (hξ.marg (A ∩ C)).trNorm_sub_le (hρ.marg (A ∩ C))
    rw [hz]; linarith
  have hz2 : trNorm (marg (A ∩ C) ξ - marg (A ∩ C) ρ) = 2 * z := by rw [hz]; ring
  rw [hz2] at hmin
  have hcost := overlap_cost_le hz1 hη' hH hΛ (by
    have k1 := freeEnt_le (K := Kc) (hξ.marg C)
    rw [log_card_part hξ] at k1
    have k2 := le_freeEnt (K := KM) (hρ.marg M)
    have k3 := le_freeEnt (K := K') (hσ'.marg C')
    have k4 := (H_le_sum_log_card hρ (M ∩ C')).trans (sum_log_le_of_subset ref hcap)
    have k5 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hw1) hΛ'
    linarith [norm_Kc_le ref, ref.norm_le, ref.norm_le', ref.dim_le])
  have k1 := joint_le (Λ := 2 * Λ) (by linarith) (norm_Kc_le ref) (ref.dim_le.trans (by linarith)) joint hX hξ
    (t := z) (by rw [hXD])
  rw [hXD, ← H] at k1
  -- the comparison with `σ`, split at the endpoints
  have k2 := freeEnt_le_split ref hσ'
  have k3 := (abs_le.mp (H_continuity_single_of_marg hρ hσ' (M ∩ C') (hstrip.trans he))).2
  have k4 := (abs_le.mp (abs_H_sub_le_split hρ hσ' M D₀ (u := 3 / 2 * √x) (e := e)
    ((div_le_iff₀ two_pos).mpr ((hρσ M).trans_eq (mul_comm _ _))) he)).1
  have k5 := (abs_le.mp (abs_H_sub_le_split hρ hσ' (A ∩ C) D₀ (u := x) (e := e)
    (div_le_div_of_nonneg_right (trNorm_marg_mono hJQ ρ σ') zero_le_two)
    ((div_le_div_of_nonneg_right (trNorm_marg_mono (sdiff_subset_sdiff (hJQ.trans hQM) Subset.rfl) ρ σ')
      zero_le_two).trans he))).2
  have k6 := (abs_le.mp (abs_energy_sub_le ref (hρσ M) (w := 2 * w) (by rw [hw]; linarith))).2
  -- collect the errors
  have k7 := strip_errors_le hx0 hx1 hd hΛ hΛ₀ hwe ref.dim_near_le (sum_log_le_of_subset ref hMC)
    (sum_log_le_of_subset ref (inter_subset_right : A ∩ C ⊆ C))
  have k8 : (1 + ∑ i ∈ M ∩ C', Real.log (Fintype.card (R i))) * √e ≤ 2 * Λ * √e :=
    mul_le_mul_of_nonneg_right (by linarith [sum_log_le_of_subset ref hcap]) (Real.sqrt_nonneg _)
  have k9 := mul_le_mul_of_nonneg_left hse hΛ'
  have m1 : 0 ≤ Λ₀ * d ^ (1 / 4 : ℝ) := mul_nonneg (by linarith) (Real.rpow_nonneg (hx0.trans hd) _)
  have m2 : 0 ≤ Λ * √e := mul_nonneg hΛ' (Real.sqrt_nonneg _)
  have m3 : 0 ≤ H₀ * (2 * z) := mul_nonneg hH.le (hz2 ▸ trNorm_nonneg _)
  have e1 : freeEnt KM (marg M ρ) = H ρ M - (KM * marg M ρ).trace.re := rfl
  have e2 : freeEnt KM (marg M σ') = H σ' M - (KM * marg M σ').trace.re := rfl
  rw [e1] at hmin
  rw [e2] at k2
  rw [← H]
  linarith

section Comparison
variable {ι 𝒥 : Type*} [Fintype ι] [DecidableEq ι] [Fintype 𝒥] [DecidableEq 𝒥]
  {R : ι → Type*} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] {L : Overlap ι 𝒥}
  {Kp Km : Matrix (Part R L.A) (Part R L.A) ℂ} {Kc : Matrix (Part R L.C) (Part R L.C) ℂ}
  {ω : Matrix (Joint R) (Joint R) ℂ} {η η₀ H₀ Λ : ℝ}

/-- **Proposition 11, Eq. (325): from separate fields to a joint pressure, without a reference state.** The
common region is `L.C = M ∪ C'`, as in `partially_matched_strip_of_split`. The set `Q` is the accessible part
of `M`. It contains the overlap and some of the registers `Fᵢ` in `C`. The pieces in Eqs. (322) and (323) are
`Rᵢ = (Bᵢ ∪ Fᵢ) ∩ Q` and `Rᵢ \ D₀`. The missing sites of `M` lie in `D₀`. The full defect `d` is multiplied
only by the size `Λ₀` of `D₀`, and the defect `e` off `D₀` by `Λ`. The state `ω` has the marginals of `σ` on
`A` and on `Q`, Eq. (321). -/
theorem pressure_le_of_fields_of_split (h : FieldComparison L Kp Km Kc ω η η₀ H₀ Λ)
    {M C' Q D₀ : Finset ι} (hMC : M ⊆ L.C) (hC' : C' ⊆ L.C) (hJQ : L.A ∩ L.C ⊆ Q) (hQM : Q ⊆ M)
    (hQS : Q ⊆ L.S) (hDQ : M \ D₀ ⊆ Q) {KM : Matrix (Part R M) (Part R M) ℂ}
    {K' : Matrix (Part R C') (Part R C') ℂ} {η' Λ₀ : ℝ}
    (ref : StripSplit hMC hC' (hJQ.trans hQM) D₀ Kc KM K' η' H₀ Λ Λ₀) (hΛ₀ : 1 ≤ Λ₀)
    (hσ : marg Q ω =
      margSub ((hQM.trans hMC).trans subset_union_right) (gibbsState (totalHam Km Kc))) {d e : ℝ}
    (hd : L.defect ω (fun i => L.G i ∩ Q) ≤ d) (he : L.defect ω (fun i => (L.G i ∩ Q) \ D₀) ≤ e) :
    pressure (totalHam Km Kc) - η₀ - η - L.cost ω -
      42 * (η' + Λ₀ * d ^ (1 / 4 : ℝ) + Λ * √e + Λ ^ 2 / √H₀) ≤ pressure (totalHam Kp Kc) := by
  have hω := h.dens
  haveI := hω.nonempty
  have hΛ := h.one_le
  have hd0 : 0 ≤ d := (defect_nonneg hω _).trans hd
  have hη' := loss_nonneg ref h.field_pos.le
  have hq : 0 ≤ Λ ^ 2 / √H₀ := by positivity
  have p1 : 0 ≤ Λ₀ * d ^ (1 / 4 : ℝ) := mul_nonneg (by linarith) (Real.rpow_nonneg hd0 _)
  have p2 : 0 ≤ Λ * √e := by positivity
  by_cases h0 : η₀ ≤ 2 * Λ ∧ 1 ≤ H₀
  swap
  · linarith [trivial_regime h h0]
  obtain ⟨ξ, hξ, hR, hm, hS, hX⟩ := exists_trial h h0.1 h0.2
  -- the comparison of the joint overlaps, on all accessible sites and off the endpoints
  have hall := hX (fun i => L.G i ∩ Q) fun i => inter_subset_left
  have hfar := hX (fun i => (L.G i ∩ Q) \ D₀) fun i => sdiff_subset.trans inter_subset_left
  have hall' := biUnion_accessible L hQS (hQM.trans hMC) ∅
  simp only [sdiff_empty] at hall'
  rw [hall'] at hall
  rw [biUnion_accessible L hQS (hQM.trans hMC)] at hfar
  set x := trNorm (marg (L.Rec ∪ Q) ξ - marg (L.Rec ∪ Q) ω) / 2 with hx
  have hx0 : 0 ≤ x := div_nonneg (trNorm_nonneg _) zero_le_two
  have hx1 : x ≤ 1 := by
    have := (hξ.marg (L.Rec ∪ Q)).trNorm_sub_le (hω.marg _)
    rw [hx]; linarith
  have hxd : x ≤ d := by rw [hx]; linarith
  have hu : ∀ Z ⊆ L.Rec ∪ Q, trNorm (marg Z ξ - marg Z ω) / 2 ≤ x := fun Z hZ =>
    div_le_div_of_nonneg_right (trNorm_marg_mono hZ ξ ω) zero_le_two
  have hue : ∀ Z ⊆ L.Rec ∪ Q \ D₀, trNorm (marg Z ξ - marg Z ω) / 2 ≤ e := fun Z hZ => by
    have h1 := (trNorm_marg_mono hZ ξ ω).trans hfar
    exact (div_le_iff₀ two_pos).mpr (h1.trans (by linarith))
  -- the comparison on `A`
  have k1 := free_entropy_le (δ := η₀ + 12 * (Λ ^ 2 / √H₀)) hξ hω hR hm (by rw [← sub_sub]; exact hS)
  have hYR : L.Y ⊆ L.Rec := L.Y_sub_Rec
  have k2 := (abs_le.mp (abs_mi_sub_le_split hξ hω (L.A ∩ L.C) D₀ L.Y (u := x) (e := e)
    (hu _ (union_subset (hJQ.trans subset_union_right) (hYR.trans subset_union_left)))
    (hue _ (union_subset ((sdiff_subset_sdiff hJQ Subset.rfl).trans subset_union_right)
      (hYR.trans subset_union_left))))).1
  -- the Gibbs state on all registers
  obtain ⟨σ, hσd, hσP⟩ := exists_gibbs h.Km_herm h.Kc_herm
  have hσA : marg L.A ω = marg L.A σ := by rw [h.marg_A, ← hσP, margSub_marg]
  have hσQ : marg Q ω = marg Q σ := by rw [hσ, ← hσP, margSub_marg]
  have k3 := pressure_le_of_marg h.Km_herm h.Kc_herm hσd hσP
  have k4 := partially_matched_strip_of_split hMC hC' hJQ hQM hDQ ref h.joint h.field_pos hΛ hΛ₀
    (hξ.marg L.A) (hξ.marg Q) (hσd.marg L.C) (by rw [margSub_marg, margSub_marg]) (d := d)
    (e := e) (by rw [margSub_marg, ← hσQ]; exact (hu _ subset_union_right).trans hxd)
    (by
      rw [margSub_marg, margSub_marg, ← marg_eq_of_subset hDQ hσQ]
      exact hue _ ((subset_sdiff.mpr ⟨hDQ, sdiff_disjoint⟩).trans subset_union_right))
  rw [margSub_marg, ← H] at k4
  rw [hσA] at k1
  -- collect the errors
  have hs1 : √x ≤ d ^ (1 / 4 : ℝ) := by
    rw [← sqrt_sqrt_eq d hd0]
    refine (Real.le_sqrt_of_sq_le ?_).trans (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hxd))
    rw [sq]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hx1)
  have m1 : (1 + ∑ i ∈ D₀, Real.log (Fintype.card (R i))) * √x ≤ 2 * Λ₀ * d ^ (1 / 4 : ℝ) :=
    mul_le_mul (by linarith [ref.dim_near_le]) hs1 (Real.sqrt_nonneg _) (by linarith)
  have m2 : (1 + ∑ i ∈ L.A ∩ L.C, Real.log (Fintype.card (R i))) * √e ≤ 2 * Λ * √e :=
    mul_le_mul_of_nonneg_right
      (by linarith [sum_log_le h ((inter_subset_left : L.A ∩ L.C ⊆ L.A).trans L.A_sub)])
      (Real.sqrt_nonneg _)
  linarith

end Comparison

end Reg
end GibbsDepth
