import GibbsDepth.EarlierEmissions
import GibbsDepth.SweepStep

/-!
# Proposition 7 and Section 10.5: a measurement of a thermal memory

Let `σ` be a density on a family of registers, `Q` a set of registers (the memory) and `Qᶜ` its complement.
`Φ = ket (vecJoint (rootOf σ))` is the canonical vector on the registers and their copies. All measurements
act on the copy `copy Q` of the memory. The paired complement is `both Qᶜ`.

## Main results

* `copy_measurement` is Eq. (207). If some isometry with the identity on `R₁ ⊆ Q` reproduces `Φ` from the
  canonical purification of `σ_Q` up to a vector error `f^{-100}`, and `4 (1 + log dim) ≤ f^{1/10}`, then some
  finite measurement of `copy Q` has mean trace defect at most `13 f^{-1/3}` and mean mutual information at
  most `6 (1 + log dim) f^{-1/6}` between `R₁` and the paired complement. The hypothesis on the vector error
  has the form of the conclusion of `exists_isometry_vnorm_le`.
* `copy_measurement_two_scales` is Eq. (206), for `R₁ = a ∪ A` and two sample counts `p`, `f`. The first bound
  holds for every region of the paired complement, not only for one physical register `B₁`.
* `exterior_information` is Eq. (213), with the hypothesis (209). `exterior_information_of` is the same for
  any measurement that satisfies (206), so one measurement can be used with several choices of the belts.
* The outcome as a classical register: `copyRecord` is the measurement as a `Reg.Measurement` in the family
  `WithRecords R L`, which has the additional registers `L k`. `cmi_copyRecord` and
  `sum_traceDefect_copyRecord` identify the conditional information and the mean trace defect given the record
  with the means over the outcomes. `copy_measurement_record` is Eq. (207) in this form, and
  `cmi_runAll_copyRecord_le` combines it with measurements of the copies of other memories.

All results hold for every density `σ`, singular ones included. The isometry (204) is `emission`, and the
measurement has one more outcome of probability zero that accounts for the kernel of `σ_Q`.

## The proof

* `chain N V w₀ σ k` is the state after `k` applications of `V`. The emissions are written into `N` further
  registers. The memory keeps its state (`marg_mem_chain`), a run of emissions has rank at most `(dim Q)²`
  (`rank_run_le`), and `trNorm_chain_sub_le` removes later emissions.
* `single_ensemble` and `two_ensemble` are the two arguments in the proof of Proposition 7. They split `σ_Q`
  into positive matrices, the memories conditioned on the outcomes, without normalization.
* `exists_copy_measurement` turns such an ensemble into a measurement of the copy.
* `family_receivers` is Eq. (201) for a family of unnormalized states in place of a classical record.
* `belts` is Eq. (212) for an arbitrary measurement. It uses Lemma 11 and `recovery_regions`, which is the
  recovery principle (210), (211).
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset Gibbs JointAreaLaws CkgGap ThermalSeparability
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker MatrixOrder

namespace GibbsDepth

namespace CopyMeasurement
open Reg PairedInformation EarlierEmissions Registers

/-! ### Measurements of a subfamily of registers, in the larger family -/

section Lift
variable {ι ι' κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {R : ι → Type}
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] [Fintype κ] {φ : ι' ↪ ι} {A C D : Finset ι'} {s : ι}
  {ρ : Matrix (Joint R) (Joint R) ℂ}

theorem notMem_map (hs : s ∉ Set.range φ) (T : Finset ι') : s ∉ T.map φ := fun h => by
  obtain ⟨j, -, h⟩ := mem_map.mp h
  exact hs ⟨j, h⟩

/-- An operator on the registers `D` of a subfamily, as an operator on the image of `D`. -/
def liftOp (φ : ι' ↪ ι) (D : Finset ι')
    (M : Matrix (Part (fun j => R (φ j)) D) (Part (fun j => R (φ j)) D) ℂ) :
    Matrix (Part R (D.map φ)) (Part R (D.map φ)) ℂ :=
  M.submatrix (mapPart φ rfl).symm (mapPart φ rfl).symm

theorem sum_liftOp {M : κ → Matrix (Part (fun j => R (φ j)) D) (Part (fun j => R (φ j)) D) ℂ}
    (hM : ∑ a, (M a)ᴴ * M a = 1) : ∑ a, (liftOp φ D (M a))ᴴ * liftOp φ D (M a) = 1 := by
  have h : ∀ a, (liftOp φ D (M a))ᴴ * liftOp φ D (M a) =
      ((M a)ᴴ * M a).submatrix (mapPart φ rfl).symm (mapPart φ rfl).symm := fun a => by
    rw [liftOp, conjTranspose_submatrix, submatrix_mul_equiv]
  simp only [h]
  rw [← submatrix_one_equiv (mapPart (R := R) φ (rfl : D.map φ = D.map φ)).symm, ← hM]
  ext x y
  simp only [Matrix.sum_apply, submatrix_apply]

theorem mapPart_symm_apply (u : Part R (D.map φ)) (j : ι') (hj : j ∈ D) :
    (mapPart φ rfl).symm u ⟨j, hj⟩ = u ⟨φ j, mem_map_of_mem φ hj⟩ := by
  obtain ⟨w, rfl⟩ := (mapPart (R := R) φ (rfl : D.map φ = D.map φ)).surjective u
  rw [Equiv.symm_apply_apply, mapPart_apply φ rfl w hj]

theorem pull_smul (φ : ι' ↪ ι) (c : ℂ) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    pull φ (c • ρ) = c • pull φ ρ := by
  rw [Reg.pull, map_smul]
  rfl

/-- Operators on the image of a region can be applied before or after the restriction to the subfamily. -/
theorem pull_conj_liftOp (φ : ι' ↪ ι) (M : Matrix (Part (fun j => R (φ j)) D) (Part (fun j => R (φ j)) D) ℂ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    pull φ (place (D.map φ) (liftOp φ D M) * ρ * (place (D.map φ) (liftOp φ D M))ᴴ) =
      place D M * pull φ ρ * (place D M)ᴴ := by
  have h : D.map φ ⊆ univ.map φ := map_subset_map.mpr (subset_univ D)
  set ψ := univEquiv.symm.trans (mapPart (R := R) φ (rfl : univ.map φ = univ.map φ)) with hψ
  have hψa : ∀ (w : Joint fun j => R (φ j)) (j : ι') (hj : φ j ∈ univ.map φ), ψ w ⟨φ j, hj⟩ = w j :=
    fun w j hj => mapPart_apply φ rfl (univEquiv.symm w) (mem_univ j) hj
  have h1 : (placeSub h (liftOp φ D M)).submatrix ψ ψ = place D M := by
    ext w w'
    have k1 : ∀ w : Joint fun j => R (φ j), (mapPart φ rfl).symm (restrict₂ h (ψ w)) = D.restrict w :=
      fun w => funext fun ⟨j, hj⟩ => (mapPart_symm_apply (restrict₂ h (ψ w)) j hj).trans (hψa w j _)
    rw [submatrix_apply, placeSub_apply, place_apply, liftOp, submatrix_apply, k1, k1]
    refine if_congr ⟨fun h2 j hj => ?_, fun h2 i hi => ?_⟩ rfl rfl
    · have h3 := h2 ⟨φ j, mem_map_of_mem φ (mem_univ j)⟩ fun h4 => hj ((mem_map' φ).mp h4)
      rwa [hψa, hψa] at h3
    · obtain ⟨i, hi'⟩ := i
      obtain ⟨j, -, rfl⟩ := mem_map.mp hi'
      rw [hψa, hψa]
      exact h2 j fun h4 => hi (mem_map_of_mem φ h4)
  rw [Reg.pull, marg_place_conj h, ← hψ, ← submatrix_mul_equiv _ _ _ ψ, ← submatrix_mul_equiv _ _ _ ψ,
    ← conjTranspose_submatrix, h1]
  rfl

theorem outcomeProb_liftOp (φ : ι' ↪ ι)
    (M : κ → Matrix (Part (fun j => R (φ j)) D) (Part (fun j => R (φ j)) D) ℂ) (a : κ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    outcomeProb (D.map φ) (fun a => liftOp φ D (M a)) a ρ = outcomeProb D M a (pull φ ρ) := by
  rw [outcomeProb, ← trace_pull φ, pull_conj_liftOp, outcomeProb]

theorem pull_outcomeState (φ : ι' ↪ ι)
    (M : κ → Matrix (Part (fun j => R (φ j)) D) (Part (fun j => R (φ j)) D) ℂ) (a : κ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    pull φ (outcomeState (D.map φ) (fun a => liftOp φ D (M a)) a ρ) = outcomeState D M a (pull φ ρ) := by
  rw [outcomeState, pull_smul, pull_conj_liftOp, outcomeProb_liftOp, outcomeState]

theorem mi_pull (φ : ι' ↪ ι) (ρ : Matrix (Joint R) (Joint R) ℂ) (A C : Finset ι') :
    mi (pull φ ρ) A C = mi ρ (A.map φ) (C.map φ) := by
  rw [mi, mi, H_pull, H_pull, H_pull, map_union]

theorem pair_pull (φ : ι' ↪ ι) (hd : Disjoint A C) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    pair hd (pull φ ρ) = (pair ((disjoint_map φ).mpr hd) ρ).submatrix
      ((mapPart φ rfl).prodCongr (mapPart φ rfl)) ((mapPart φ rfl).prodCongr (mapPart φ rfl)) := by
  ext ⟨a, c⟩ ⟨a', c'⟩
  rw [pair_eq, submatrix_apply, marg_pull, submatrix_apply, submatrix_apply, pair_eq, submatrix_apply]
  have key : ∀ (a : Part (fun j => R (φ j)) A) (c : Part (fun j => R (φ j)) C) (i : ι)
      (hi : i ∈ (A ∪ C).map φ) (hi' : i ∈ A.map φ ∪ C.map φ),
      mapPart φ rfl (join hd rfl (a, c)) ⟨i, hi⟩ =
        join ((disjoint_map φ).mpr hd) rfl (mapPart φ rfl a, mapPart φ rfl c) ⟨i, hi'⟩ := by
    intro a c i hi hi'
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    rw [mapPart_apply φ rfl _ hj]
    rcases mem_union.mp hj with h | h
    · rw [join_apply_left _ _ _ _ h, join_apply_left _ _ _ _ (mem_map_of_mem φ h), mapPart_apply φ rfl _ h]
    · rw [join_apply_right _ _ _ _ h, join_apply_right _ _ _ _ (mem_map_of_mem φ h),
        mapPart_apply φ rfl _ h]
  exact marg_congr (map_union A C) ρ (key a c) (key a' c')

theorem traceDefect_pull (φ : ι' ↪ ι) (hρ : IsDensity ρ) (hd : Disjoint A C) :
    traceDefect (pull φ ρ) A C = traceDefect ρ (A.map φ) (C.map φ) := by
  rw [← defect_pair (hρ.pull φ) hd, pair_pull φ hd, defect_relabel, defect_pair hρ]

/-- **The information given the record.** Measure the image of `D` in a larger family and write the outcome
into a further register `s`. The conditional mutual information given `s` is the mean over the outcomes of
the measurement of the subfamily. -/
theorem cmi_record_liftOp (hρ : IsDensity ρ)
    {M : κ → Matrix (Part (fun j => R (φ j)) D) (Part (fun j => R (φ j)) D) ℂ}
    (hM : ∑ a, (M a)ᴴ * M a = 1) {r : κ → R s} (hr : r.Injective) (hs : s ∉ Set.range φ)
    (A C : Finset ι') :
    cmi (record s r (D.map φ) (fun a => liftOp φ D (M a)) ρ) (A.map φ) (C.map φ) {s} =
      ∑ a, outcomeProb D M a (pull φ ρ) * mi (outcomeState D M a (pull φ ρ)) A C := by
  rw [cmi_record_eq_mean hρ (sum_liftOp hM) (by rw [← map_union]; exact notMem_map hs _) hr]
  exact sum_congr rfl fun a _ => by rw [outcomeProb_liftOp, ← pull_outcomeState, mi_pull]

/-- **The mean trace defect given the record**, as a mean over the outcomes. -/
theorem sum_traceDefect_record_liftOp (hρ : IsDensity ρ)
    {M : κ → Matrix (Part (fun j => R (φ j)) D) (Part (fun j => R (φ j)) D) ℂ}
    (hM : ∑ a, (M a)ᴴ * M a = 1) {r : κ → R s} (hr : r.Injective) (hs : s ∉ Set.range φ)
    (hd : Disjoint A C) :
    ∑ c, probAt s c (record s r (D.map φ) (fun a => liftOp φ D (M a)) ρ) *
        traceDefect (condAt s c (record s r (D.map φ) (fun a => liftOp φ D (M a)) ρ)) (A.map φ) (C.map φ) =
      ∑ a, outcomeProb D M a (pull φ ρ) * traceDefect (outcomeState D M a (pull φ ρ)) A C := by
  rw [sum_traceDefect_record hρ (sum_liftOp hM) ((disjoint_map φ).mpr hd)
    (by rw [← map_union]; exact notMem_map hs _) hr]
  refine sum_congr rfl fun a _ => ?_
  rw [outcomeProb_liftOp]
  by_cases h0 : outcomeProb D M a (pull φ ρ) = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [← pull_outcomeState, traceDefect_pull φ (isDensity_outcomeState hρ (by rwa [outcomeProb_liftOp])) hd]

/-- A measurement of some registers of a subfamily, with its record in the register `s` of the larger
family, as one of the measurements of `GibbsDepth.SweepStep`. -/
def liftMeasurement (φ : ι' ↪ ι) (D : Finset ι')
    (M : κ → Matrix (Part (fun j => R (φ j)) D) (Part (fun j => R (φ j)) D) ℂ)
    (hM : ∑ a, (M a)ᴴ * M a = 1) (s : ι) (r : κ → R s) : Measurement R where
  Out := κ
  dom := D.map φ
  kraus := fun a => liftOp φ D (M a)
  sum_kraus := sum_liftOp hM
  site := s
  letter := r

theorem cmi_liftMeasurement (hρ : IsDensity ρ)
    {M : κ → Matrix (Part (fun j => R (φ j)) D) (Part (fun j => R (φ j)) D) ℂ}
    (hM : ∑ a, (M a)ᴴ * M a = 1) {r : κ → R s} (hr : r.Injective) (hs : s ∉ Set.range φ)
    (A C : Finset ι') :
    cmi ((liftMeasurement φ D M hM s r).run ρ) (A.map φ) (C.map φ) {s} =
      ∑ a, outcomeProb D M a (pull φ ρ) * mi (outcomeState D M a (pull φ ρ)) A C :=
  cmi_record_liftOp hρ hM hr hs A C

end Lift

/-! ### Two families of registers side by side -/

instance instFintypeSumElim {ι K : Type} (R : ι → Type) (L : K → Type) [∀ i, Fintype (R i)]
    [∀ k, Fintype (L k)] : ∀ i, Fintype (Sum.elim R L i)
  | .inl i => inferInstanceAs (Fintype (R i))
  | .inr k => inferInstanceAs (Fintype (L k))

instance instDecidableEqSumElim {ι K : Type} (R : ι → Type) (L : K → Type) [∀ i, DecidableEq (R i)]
    [∀ k, DecidableEq (L k)] : ∀ i, DecidableEq (Sum.elim R L i)
  | .inl i => inferInstanceAs (DecidableEq (R i))
  | .inr k => inferInstanceAs (DecidableEq (L k))

/-! ### Ranks -/

section Rank
variable {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W] [DecidableEq X] [DecidableEq Y] [DecidableEq W]

theorem rank_submatrix_le' (M : Matrix W W ℂ) (f : X → W) : (M.submatrix f f).rank ≤ M.rank := by
  have h : M.submatrix f f = (1 : Matrix W W ℂ).submatrix f id * (M * (1 : Matrix W W ℂ).submatrix id f) := by
    ext x y
    simp [mul_apply, one_apply]
  rw [h]
  exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)

theorem rank_add_le' (A B : Matrix X X ℂ) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_sum_le {K : Type} (s : Finset K) (f : K → Matrix X X ℂ) {r : ℕ} (h : ∀ k ∈ s, (f k).rank ≤ r) :
    (∑ k ∈ s, f k).rank ≤ s.card * r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha, add_mul, one_mul, add_comm (_ * r)]
    exact (rank_add_le' _ _).trans
      (add_le_add (h a (mem_insert_self a s)) (ih fun k hk => h k (mem_insert_of_mem hk)))

/-- The rank of a partial trace. -/
theorem rank_ptr_le (e : X × Y ≃ W) (M : Matrix W W ℂ) :
    (Registers.ptr e M).rank ≤ Fintype.card Y * M.rank := by
  have h : Registers.ptr e M = ∑ y, M.submatrix (fun x => e (x, y)) fun x => e (x, y) := by
    ext x x'; simp [Registers.ptr_apply, Matrix.sum_apply]
  rw [h]
  exact rank_sum_le _ _ fun y _ => rank_submatrix_le' M _

end Rank

/-! ### A memory with a list of emissions -/

section Chain
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {E : Type} [Fintype E] [DecidableEq E] {N : ℕ}

/-- The registers of the family `R` and `N` further registers with the basis `E` for the emissions. -/
abbrev Chain (R : ι → Type) (E : Type) (N : ℕ) : ι ⊕ Fin N → Type := Sum.elim R fun _ => E

/-- The registers of `R` in the chain. -/
def mem (N : ℕ) : ι ↪ ι ⊕ Fin N := Function.Embedding.inl

/-- The registers of some emissions. -/
def slots (T : Finset (Fin N)) : Finset (ι ⊕ Fin N) := T.map Function.Embedding.inr

variable {Q S : Finset ι} {T T' : Finset (Fin N)}

theorem mem_slots {k : Fin N} : (Sum.inr k : ι ⊕ Fin N) ∈ slots T ↔ k ∈ T := by
  simp [slots]

theorem inl_notMem_slots (i : ι) : (Sum.inl i : ι ⊕ Fin N) ∉ slots T := by
  simp [slots]

theorem disjoint_mem_slots (Q : Finset ι) (T : Finset (Fin N)) : Disjoint (Q.map (mem N)) (slots T) := by
  rw [disjoint_left]
  intro a ha
  obtain ⟨i, -, rfl⟩ := mem_map.mp ha
  exact inl_notMem_slots i

theorem disjoint_slots (h : Disjoint T T') : Disjoint (slots T : Finset (ι ⊕ Fin N)) (slots T') :=
  (disjoint_map _).mpr h

theorem slots_union (T T' : Finset (Fin N)) :
    (slots (T ∪ T') : Finset (ι ⊕ Fin N)) = slots T ∪ slots T' := map_union _ _

theorem slots_mono (h : T ⊆ T') : (slots T : Finset (ι ⊕ Fin N)) ⊆ slots T' := map_subset_map.mpr h

/-- Letters of a region of `R`, in the chain. -/
def memPart (N : ℕ) (E : Type) (Q : Finset ι) : Part R Q ≃ Part (Chain R E N) (Q.map (mem N)) :=
  mapPart (R := Chain R E N) (mem N) rfl

/-- The letter of an emission. -/
def slotPart (R : ι → Type) (E : Type) (k : Fin N) : E ≃ Part (Chain R E N) (slots {k}) :=
  letter (R := Chain R E N) (Sum.inr k)

/-- The isometry `V` on the memory, with the emission written into the register `k`. -/
def stepOp (V : Matrix (Part R Q × E) (Part R Q) ℂ) (k : Fin N) :
    Matrix (Part (Chain R E N) (Q.map (mem N)) × Part (Chain R E N) (slots {k}))
      (Part (Chain R E N) (Q.map (mem N))) ℂ :=
  V.submatrix ((memPart N E Q).symm.prodCongr (slotPart R E k).symm) (memPart N E Q).symm

theorem stepOp_isometry {V : Matrix (Part R Q × E) (Part R Q) ℂ} (hV : Vᴴ * V = 1) (k : Fin N) :
    (stepOp V k)ᴴ * stepOp V k = 1 := by
  rw [stepOp, conjTranspose_submatrix, submatrix_mul_equiv, hV, submatrix_one_equiv]

/-- The state after `k` emissions. -/
def chain (N : ℕ) (V : Matrix (Part R Q × E) (Part R Q) ℂ) (w₀ : Joint (Chain R E N))
    (σ : Matrix (Joint R) (Joint R) ℂ) : ℕ → Matrix (Joint (Chain R E N)) (Joint (Chain R E N)) ℂ
  | 0 => extend (R := Chain R E N) (mem N) w₀ σ
  | k + 1 => if h : k < N then emit (Q.map (mem N)) (slots {⟨k, h⟩}) (stepOp V ⟨k, h⟩) (chain N V w₀ σ k)
      else chain N V w₀ σ k

variable {V : Matrix (Part R Q × E) (Part R Q) ℂ} {w₀ : Joint (Chain R E N)}
  {σ : Matrix (Joint R) (Joint R) ℂ}

theorem chain_succ {k : ℕ} (h : k < N) : chain N V w₀ σ (k + 1) =
    emit (Q.map (mem N)) (slots {⟨k, h⟩}) (stepOp V ⟨k, h⟩) (chain N V w₀ σ k) := by
  rw [chain, dif_pos h]

theorem isDensity_chain (hσ : IsDensity σ) (hV : Vᴴ * V = 1) (k : ℕ) :
    IsDensity (chain N V w₀ σ k) := by
  induction k with
  | zero => exact isDensity_extend (R := Chain R E N) hσ w₀
  | succ k ih =>
    by_cases h : k < N
    · rw [chain_succ h]
      exact isDensity_emit ih (disjoint_mem_slots Q _) (stepOp_isometry hV _)
    · rw [chain, dif_neg h]
      exact ih

/-- The memory stays in the same state. -/
theorem marg_mem_chain (hl : matPtrace2 (V * marg Q σ * Vᴴ) = marg Q σ) (k : ℕ) :
    marg (Q.map (mem N)) (chain N V w₀ σ k) =
      (marg Q σ).submatrix (memPart N E Q).symm (memPart N E Q).symm := by
  induction k with
  | zero =>
    have h := marg_pull (R := Chain R E N) (mem N) (extend (R := Chain R E N) (mem N) w₀ σ) Q
    rw [pull_extend] at h
    change marg Q σ = _ at h
    rw [h]
    ext x y
    simp only [submatrix_apply]
    change marg _ _ x y = marg _ _ (memPart N E Q ((memPart N E Q).symm x))
      (memPart N E Q ((memPart N E Q).symm y))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  | succ k ih =>
    by_cases h : k < N
    · rw [chain_succ h, marg_memory_emit (disjoint_mem_slots Q _), ih, stepOp, submatrix_mul_equiv,
        conjTranspose_submatrix, submatrix_mul_equiv]
      ext x y
      conv_rhs => rw [← hl]
      exact (slotPart R E ⟨k, h⟩).symm.sum_comp fun z =>
        (V * marg Q σ * Vᴴ) ((memPart N E Q).symm x, z) ((memPart N E Q).symm y, z)
    · rw [chain, dif_neg h]
      exact ih

/-- **Removing the later emissions.** A region `B` that avoids the registers `S` of the memory and the
emissions from `k` on sees each later emission only through the comparison of `V` with an isometry that acts
on `S` alone. -/
theorem trNorm_chain_sub_le (hσ : IsDensity σ) (hV : Vᴴ * V = 1)
    (hl : matPtrace2 (V * marg Q σ * Vᴴ) = marg Q σ) (hS : S ⊆ Q)
    {V' : Matrix (Part R S × E) (Part R S) ℂ} (hV' : V'ᴴ * V' = 1) {e : ℝ}
    (he : matHsNorm ((V - idOn hS V') * rootOf (marg Q σ)) ≤ e) {B : Finset (ι ⊕ Fin N)}
    (hB : Disjoint B (S.map (mem N))) {k : ℕ} (hBk : ∀ r : Fin N, k ≤ r → Sum.inr r ∉ B) (l : ℕ) :
    trNorm (marg B (chain N V w₀ σ (k + l)) - marg B (chain N V w₀ σ k)) ≤ 2 * e * l := by
  have he0 : 0 ≤ e := (matHsNorm_nonneg _).trans he
  induction l with
  | zero => simp [(trNorm_eq_zero_iff _).mpr rfl]
  | succ l ih =>
    have h1 : trNorm (marg B (chain N V w₀ σ (k + l + 1)) - marg B (chain N V w₀ σ (k + l))) ≤ 2 * e := by
      by_cases h : k + l < N
      · rw [chain_succ h]
        have hd : Disjoint B (S.map (mem N) ∪ slots {⟨k + l, h⟩}) := by
          refine disjoint_union_right.mpr ⟨hB, ?_⟩
          rw [slots, map_singleton, disjoint_singleton_right]
          exact hBk _ (Nat.le_add_right k l)
        have h2 := trNorm_marg_emit_sub_le (isDensity_chain (w₀ := w₀) hσ hV (k + l))
          (disjoint_mem_slots Q _) (map_subset_map.mpr hS) (stepOp_isometry hV ⟨k + l, h⟩)
          (stepOp_isometry hV' ⟨k + l, h⟩) hd
        refine h2.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
        have h3 : idOn (map_subset_map.mpr hS) (stepOp V' ⟨k + l, h⟩) = stepOp (idOn hS V') ⟨k + l, h⟩ :=
          idOn_map (R := Chain R E N) (mem N) hS (slotPart R E ⟨k + l, h⟩).symm V'
        rw [h3, marg_mem_chain hl, rootOf_submatrix _ (hσ.marg Q).psd]
        have h4 : (stepOp V ⟨k + l, h⟩ - stepOp (idOn hS V') ⟨k + l, h⟩) *
            (rootOf (marg Q σ)).submatrix (memPart N E Q).symm (memPart N E Q).symm =
            ((V - idOn hS V') * rootOf (marg Q σ)).submatrix
              ((memPart N E Q).symm.prodCongr (slotPart R E ⟨k + l, h⟩).symm) (memPart N E Q).symm := by
          rw [← submatrix_mul_equiv _ _ _ (memPart N E Q).symm]
          rfl
        rw [h4, ThermalSeparability.hs_reindex]
        exact he
      · rw [chain, dif_neg h, sub_self, (trNorm_eq_zero_iff _).mpr rfl]
        positivity
    have h2 := trNorm_add_le (marg B (chain N V w₀ σ (k + l + 1)) - marg B (chain N V w₀ σ (k + l)))
      (marg B (chain N V w₀ σ (k + l)) - marg B (chain N V w₀ σ k))
    rw [sub_add_sub_cancel] at h2
    push_cast
    rw [← add_assoc]
    linarith

/-- Emissions do not change earlier ones. -/
theorem marg_slots_chain (hV : Vᴴ * V = 1) {k : ℕ} (hT : ∀ r ∈ T, (r : ℕ) < k) (l : ℕ) :
    marg (slots T) (chain N V w₀ σ (k + l)) = marg (slots T) (chain N V w₀ σ k) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [← ih, ← add_assoc]
    by_cases h : k + l < N
    · rw [chain_succ h]
      refine marg_emit_of_disjoint (disjoint_mem_slots Q _) (stepOp_isometry hV _) ?_ _
      refine disjoint_union_right.mpr ⟨(disjoint_mem_slots Q T).symm, disjoint_slots ?_⟩
      rw [disjoint_singleton_right]
      intro h1
      have := hT _ h1
      simp only at this
      omega
    · rw [chain, dif_neg h]

/-- The emissions with `a ≤ r < b`. -/
def runSlots (N a b : ℕ) : Finset (Fin N) := univ.filter fun r => a ≤ r ∧ (r : ℕ) < b

theorem mem_runSlots {a b : ℕ} {r : Fin N} : r ∈ runSlots N a b ↔ a ≤ r ∧ (r : ℕ) < b := by
  simp [runSlots]

/-- The memory together with a run of emissions has the rank of the memory. -/
theorem rank_mem_run_le (a l : ℕ) (hl : a + l ≤ N) :
    (marg (Q.map (mem N) ∪ slots (runSlots N a (a + l))) (chain N V w₀ σ (a + l))).rank ≤
      Fintype.card (Part R Q) := by
  induction l with
  | zero =>
    have h0 : runSlots N a (a + 0) = ∅ := by
      ext r; simp only [mem_runSlots, add_zero, notMem_empty, iff_false]; omega
    rw [h0, slots, map_empty, union_empty]
    refine (rank_le_card_width _).trans (le_of_eq ?_)
    exact Fintype.card_congr (memPart N E Q).symm
  | succ l ih =>
    have h : a + l < N := by omega
    set Z : Finset (ι ⊕ Fin N) := slots (runSlots N a (a + l)) with hZ
    have hs : runSlots N a (a + (l + 1)) = {⟨a + l, h⟩} ∪ runSlots N a (a + l) := by
      ext r
      simp only [mem_runSlots, mem_union, mem_singleton, Fin.ext_iff]
      omega
    have hQZ : Disjoint (Q.map (mem N)) Z := disjoint_mem_slots Q _
    have hdZ : Disjoint (slots {⟨a + l, h⟩}) Z := by
      refine disjoint_slots ?_
      rw [disjoint_singleton_left, mem_runSlots]
      simp
    have hd : Disjoint (Q.map (mem N) ∪ slots {⟨a + l, h⟩}) Z := disjoint_union_left.mpr ⟨hQZ, hdZ⟩
    have e : Q.map (mem N) ∪ slots (runSlots N a (a + (l + 1))) =
        Q.map (mem N) ∪ slots {⟨a + l, h⟩} ∪ Z := by
      rw [hs, slots_union, union_assoc]
    have h1 := congrArg Matrix.rank (marg_emit (disjoint_mem_slots Q {⟨a + l, h⟩}) hd hQZ
      (stepOp V ⟨a + l, h⟩) (chain N V w₀ σ (a + l)))
    rw [rank_submatrix, ← chain_succ h] at h1
    rw [e, ← add_assoc, h1]
    refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
    rw [pair_eq, rank_submatrix]
    exact ih (by omega)

/-- **The rank bound of Section 10.4.** Any run of consecutive emissions has rank at most `(dim Q)²`. -/
theorem rank_run_le (hV : Vᴴ * V = 1) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    (marg (slots (runSlots N a b)) (chain N V w₀ σ N)).rank ≤ Fintype.card (Part R Q) ^ 2 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hb
  have h1 : marg (slots (runSlots N a (a + l))) (chain N V w₀ σ N) =
      marg (slots (runSlots N a (a + l))) (chain N V w₀ σ (a + l)) := by
    have h2 := marg_slots_chain (V := V) (w₀ := w₀) (σ := σ) (T := runSlots N a (a + l)) (k := a + l) hV
      (fun r hr => (mem_runSlots.mp hr).2) m
    rwa [← hm] at h2
  have hd : Disjoint (slots (runSlots N a (a + l))) (Q.map (mem N)) := (disjoint_mem_slots Q _).symm
  rw [h1, ← ptr_join hd (union_comm _ _)]
  refine (rank_ptr_le _ _).trans ?_
  rw [Fintype.card_congr (memPart N E Q).symm, pow_two]
  exact Nat.mul_le_mul_left _ (rank_mem_run_le a l hb)

end Chain

section Output
variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {R : ι → Type}
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] {E κ : Type} [Fintype E] [DecidableEq E] [Fintype κ]

/-- The reduction of an operator on the memory `Q` and an emission to the registers `S ⊆ Q` and the
emission. -/
def onPart {R : ι → Type} [∀ i, Fintype (R i)] {S Q : Finset ι} (h : S ⊆ Q)
    (X : Matrix (Part R Q × E) (Part R Q × E) ℂ) : Matrix (Part R S × E) (Part R S × E) ℂ :=
  of fun p p' => ∑ z : Part R (Q \ S), X (join disjoint_sdiff (union_sdiff_of_subset h) (p.1, z), p.2)
    (join disjoint_sdiff (union_sdiff_of_subset h) (p'.1, z), p'.2)

/-- For a memory that is embedded into a larger family, the reduction to some of its registers and the
emission is computed from the state of the memory and the emission. -/
theorem pair_onPart (φ : ι' ↪ ι) {S Q : Finset ι'} (hS : S ⊆ Q) {U : Finset ι}
    (hd : Disjoint (Q.map φ) U) (g : E ≃ Part R U) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    (pair (hd.mono_left (map_subset_map.mpr hS)) ρ).submatrix ((mapPart φ rfl).prodCongr g)
        ((mapPart φ rfl).prodCongr g) =
      onPart (R := fun j => R (φ j)) hS ((pair hd ρ).submatrix ((mapPart φ rfl).prodCongr g)
        ((mapPart φ rfl).prodCongr g)) := by
  have hsd : (Q \ S).map φ = Q.map φ \ S.map φ := map_sdiff _ _
  haveI : Unique (Part R (U \ U)) :=
    { default := fun i => absurd i.2 (by simp)
      uniq := fun z => funext fun i => absurd i.2 (by simp) }
  ext ⟨s, x⟩ ⟨s', x'⟩
  have h1 := pair_eq_ptr hd (map_subset_map.mpr hS) (Subset.refl U) ρ
  have h2 := congrFun (congrFun h1 (mapPart φ rfl s, g x)) (mapPart φ rfl s', g x')
  rw [Registers.ptr_apply, Fintype.sum_prod_type, ← (mapPart φ hsd).sum_comp] at h2
  simp only [Fintype.sum_unique] at h2
  refine h2.trans ?_
  refine sum_congr rfl fun z _ => ?_
  have k1 : ∀ s : Part (fun j => R (φ j)) S,
      join (R := R) disjoint_sdiff (union_sdiff_of_subset (map_subset_map.mpr hS))
        (mapPart φ rfl s, mapPart φ hsd z) =
      mapPart φ rfl (join (R := fun j => R (φ j)) disjoint_sdiff (union_sdiff_of_subset hS) (s, z)) := by
    intro s
    funext ⟨i, hi⟩
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    rw [mapPart_apply φ rfl _ hj]
    by_cases h : j ∈ S
    · rw [join_apply_left _ _ _ _ (mem_map_of_mem φ h), join_apply_left _ _ _ _ h, mapPart_apply φ rfl _ h]
    · have h' : j ∈ Q \ S := mem_sdiff.mpr ⟨hj, h⟩
      rw [join_apply_right _ _ _ _ (hsd ▸ mem_map_of_mem φ h'), join_apply_right _ _ _ _ h',
        mapPart_apply φ hsd _ h']
  have k2 : ∀ x : E, join (R := R) disjoint_sdiff (union_sdiff_of_subset (Subset.refl U))
      (g x, default) = g x := by
    intro x
    funext ⟨i, hi⟩
    rw [join_apply_left _ _ _ _ hi]
  change pair hd ρ (join _ _ (mapPart φ rfl s, mapPart φ hsd z), join _ _ (g x, default))
    (join _ _ (mapPart φ rfl s', mapPart φ hsd z), join _ _ (g x', default)) = _
  rw [k1, k1, k2, k2]
  rfl

/-- The state of the memory and the emission. -/
theorem pair_emit {Q U : Finset ι} (hd : Disjoint Q U) (V : Matrix (Part R Q × Part R U) (Part R Q) ℂ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : pair hd (emit Q U V ρ) = V * marg Q ρ * Vᴴ := by
  have h := congrArg matPtrace2 (marg_emit hd (disjoint_empty_right _) (disjoint_empty_right _) V ρ)
  rw [show matPtrace2 ((marg (Q ∪ U ∪ ∅) (emit Q U V ρ)).submatrix
      (chart hd (disjoint_empty_right _) rfl) (chart hd (disjoint_empty_right _) rfl)) =
      (marg (Q ∪ U) (emit Q U V ρ)).submatrix (join hd rfl) (join hd rfl) from
        matPtrace2_join₃ hd (disjoint_empty_right _) _, matPtrace2_kron_conj, matPtrace2_pair] at h
  exact h

/-- Emissions commute with operators on other registers. -/
theorem emit_conj {Q U P : Finset ι} (h : Disjoint P (Q ∪ U))
    (V : Matrix (Part R Q × Part R U) (Part R Q) ℂ) (O : Matrix (Part R P) (Part R P) ℂ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    emit Q U V (place P O * ρ * (place P O)ᴴ) = place P O * emit Q U V ρ * (place P O)ᴴ := by
  have h1 := chan_comm h.symm (emitKraus Q U V) (fun _ : Unit => O) ρ
  simp only [chan_apply P, Fintype.sum_unique] at h1
  exact h1

end Output

section ChainOutput
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {E κ : Type} [Fintype E] [DecidableEq E] [Fintype κ] {N : ℕ} {Q S : Finset ι}
  {T : Finset (Fin N)} {V : Matrix (Part R Q × E) (Part R Q) ℂ} {w₀ : Joint (Chain R E N)}
  {σ : Matrix (Joint R) (Joint R) ℂ} {P : Finset (ι ⊕ Fin N)}

/-- The state of the memory before the emission `k`, after the Kraus matrix `O` on earlier emissions, without
normalization. -/
def condMem (V : Matrix (Part R Q × E) (Part R Q) ℂ) (w₀ : Joint (Chain R E N))
    (σ : Matrix (Joint R) (Joint R) ℂ) (k : ℕ) (O : Matrix (Part (Chain R E N) P) (Part (Chain R E N) P) ℂ) :
    Matrix (Part R Q) (Part R Q) ℂ :=
  (marg (Q.map (mem N)) (place P O * chain N V w₀ σ k * (place P O)ᴴ)).submatrix (memPart N E Q)
    (memPart N E Q)

theorem condMem_posSemidef (hσ : IsDensity σ) (hV : Vᴴ * V = 1) (k : ℕ)
    (O : Matrix (Part (Chain R E N) P) (Part (Chain R E N) P) ℂ) : (condMem V w₀ σ k O).PosSemidef :=
  (marg_posSemidef _ (conj_psd (isDensity_chain hσ hV k).psd O)).submatrix _

/-- The conditional memories average to the state of the memory. -/
theorem sum_condMem (hl : matPtrace2 (V * marg Q σ * Vᴴ) = marg Q σ) (hP : Disjoint (Q.map (mem N)) P)
    (k : ℕ) {O : κ → Matrix (Part (Chain R E N) P) (Part (Chain R E N) P) ℂ}
    (hO : ∑ b, (O b)ᴴ * O b = 1) : ∑ b, condMem V w₀ σ k (O b) = marg Q σ := by
  have h1 := marg_chan_of_disjoint hO hP (chain N V w₀ σ k)
  rw [chan_apply, map_sum, marg_mem_chain hl] at h1
  ext x y
  have h2 := congrFun (congrFun h1 (memPart N E Q x)) (memPart N E Q y)
  rw [Matrix.sum_apply] at h2 ⊢
  refine h2.trans ?_
  rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The state of some registers of the memory and of the emission `k`, after an operator on the earlier
emissions: apply `V` to the conditional memory. -/
theorem pair_chain (hS : S ⊆ Q) {k : ℕ} (hk : k < N) (hP : Disjoint P (Q.map (mem N) ∪ slots {⟨k, hk⟩}))
    (O : Matrix (Part (Chain R E N) P) (Part (Chain R E N) P) ℂ) :
    (pair ((disjoint_mem_slots Q {⟨k, hk⟩}).mono_left (map_subset_map.mpr hS))
        (place P O * chain N V w₀ σ (k + 1) * (place P O)ᴴ)).submatrix
      ((memPart N E S).prodCongr (slotPart R E ⟨k, hk⟩)) ((memPart N E S).prodCongr (slotPart R E ⟨k, hk⟩)) =
      onPart hS (V * condMem V w₀ σ k O * Vᴴ) := by
  have h1 := pair_onPart (R := Chain R E N) (mem N) hS (disjoint_mem_slots Q {⟨k, hk⟩})
    (slotPart R E ⟨k, hk⟩) (place P O * chain N V w₀ σ (k + 1) * (place P O)ᴴ)
  refine h1.trans ?_
  have h2 : (pair (disjoint_mem_slots Q {⟨k, hk⟩})
      (place P O * chain N V w₀ σ (k + 1) * (place P O)ᴴ)).submatrix
        ((memPart N E Q).prodCongr (slotPart R E ⟨k, hk⟩))
        ((memPart N E Q).prodCongr (slotPart R E ⟨k, hk⟩)) =
      V * condMem V w₀ σ k O * Vᴴ := by
    rw [chain_succ hk, ← emit_conj hP, pair_emit, condMem]
    generalize marg (Q.map (mem N)) (place P O * chain N V w₀ σ k * (place P O)ᴴ) = μ
    have h3 : V = (stepOp V ⟨k, hk⟩).submatrix ((memPart N E Q).prodCongr (slotPart R E ⟨k, hk⟩))
        (memPart N E Q) := by
      ext ⟨q, x⟩ q'
      simp [stepOp]
    conv_rhs => rw [h3]
    rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
  exact congrArg (onPart hS) h2

/-- The trace defect in the normal form. -/
theorem defect_chain (hS : S ⊆ Q) {k : ℕ} (hk : k < N) (hP : Disjoint P (Q.map (mem N) ∪ slots {⟨k, hk⟩}))
    (O : Matrix (Part (Chain R E N) P) (Part (Chain R E N) P) ℂ) :
    defect (pair ((disjoint_mem_slots Q {⟨k, hk⟩}).mono_left (map_subset_map.mpr hS))
        (place P O * chain N V w₀ σ (k + 1) * (place P O)ᴴ)) =
      defect (onPart hS (V * condMem V w₀ σ k O * Vᴴ)) := by
  rw [← pair_chain hS hk hP O, defect_relabel]

theorem pptDefect_chain (hS : S ⊆ Q) {k : ℕ} (hk : k < N)
    (hP : Disjoint P (Q.map (mem N) ∪ slots {⟨k, hk⟩}))
    (O : Matrix (Part (Chain R E N) P) (Part (Chain R E N) P) ℂ) :
    pptDefect (pair ((disjoint_mem_slots Q {⟨k, hk⟩}).mono_left (map_subset_map.mpr hS))
        (place P O * chain N V w₀ σ (k + 1) * (place P O)ᴴ)) =
      pptDefect (onPart hS (V * condMem V w₀ σ k O * Vᴴ)) := by
  rw [← pair_chain hS hk hP O, pptDefect_relabel]

end ChainOutput

section Scale
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {E κ : Type} [Fintype E] [DecidableEq E] [Fintype κ] {N : ℕ} {Q S : Finset ι}
  {V : Matrix (Part R Q × E) (Part R Q) ℂ} {w₀ : Joint (Chain R E N)}
  {σ : Matrix (Joint R) (Joint R) ℂ} {P Y : Finset (ι ⊕ Fin N)}

/-- The region consists of emissions before the step `k`. -/
def Before (k : ℕ) (P : Finset (ι ⊕ Fin N)) : Prop := ∀ a ∈ P, ∃ r : Fin N, (r : ℕ) < k ∧ a = Sum.inr r

theorem Before.disjoint_mem {k : ℕ} (h : Before k P) (Q : Finset ι) : Disjoint (Q.map (mem N)) P := by
  rw [disjoint_right]
  intro a ha
  obtain ⟨r, -, rfl⟩ := h a ha
  rw [mem_map]
  rintro ⟨i, -, hi⟩
  exact Sum.inl_ne_inr hi

theorem Before.disjoint_slot {k : ℕ} (h : Before k P) {r : Fin N} (hr : k ≤ r) :
    Disjoint P (slots {r}) := by
  rw [disjoint_left]
  intro a ha h1
  obtain ⟨r', hr', rfl⟩ := h a ha
  rw [mem_slots, mem_singleton] at h1
  subst h1
  omega

theorem Before.mono {k l : ℕ} (h : Before k P) (hkl : k ≤ l) : Before l P := fun a ha => by
  obtain ⟨r, hr, e⟩ := h a ha
  exact ⟨r, hr.trans_le hkl, e⟩

theorem before_slots {k : ℕ} {T : Finset (Fin N)} (h : ∀ r ∈ T, (r : ℕ) < k) :
    Before k (slots T : Finset (ι ⊕ Fin N)) := by
  intro a ha
  obtain ⟨r, hr, rfl⟩ := mem_map.mp ha
  exact ⟨r, h r hr, rfl⟩

/-- Stopping earlier changes the summed states of the outcomes by at most `2 e` per step in trace norm. -/
theorem sum_trNorm_transfer (hσ : IsDensity σ) (hV : Vᴴ * V = 1)
    (hl : matPtrace2 (V * marg Q σ * Vᴴ) = marg Q σ)
    {V' : Matrix (Part R (Q \ S) × E) (Part R (Q \ S)) ℂ} (hV' : V'ᴴ * V' = 1) {e : ℝ}
    (he : matHsNorm ((V - idOn sdiff_subset V') * rootOf (marg Q σ)) ≤ e) {k l : ℕ} (hkl : k ≤ l)
    (hP : Before k P) (hY : Before k Y) (hPY : Disjoint P Y) (hd : Disjoint (S.map (mem N)) Y)
    {O : κ → Matrix (Part (Chain R E N) P) (Part (Chain R E N) P) ℂ} (hO : ∑ b, (O b)ᴴ * O b = 1) :
    ∑ b, trNorm (pair hd (place P (O b) * chain N V w₀ σ k * (place P (O b))ᴴ) -
      pair hd (place P (O b) * chain N V w₀ σ l * (place P (O b))ᴴ)) ≤ 2 * e * (l - k : ℕ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [Nat.add_sub_cancel_left]
  have dSP : Disjoint (S.map (mem N)) P := hP.disjoint_mem S
  have dU : Disjoint (S.map (mem N) ∪ P) Y := disjoint_union_left.mpr ⟨hd, hPY⟩
  have dV : Disjoint (S.map (mem N) ∪ Y) P := disjoint_union_left.mpr ⟨dSP, hPY.symm⟩
  set Z := chain N V w₀ σ k - chain N V w₀ σ (k + m) with hZ
  have hZh : Z.IsHermitian := (isDensity_chain hσ hV k).psd.1.sub (isDensity_chain hσ hV _).psd.1
  have h1 : ∀ b, pair hd (place P (O b) * chain N V w₀ σ k * (place P (O b))ᴴ) -
      pair hd (place P (O b) * chain N V w₀ σ (k + m) * (place P (O b))ᴴ) =
        pair hd (Z * place P ((O b)ᴴ * O b)) := fun b => by
    rw [← map_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, ManyReceivers.pair_conj hd dV]
  simp only [h1]
  refine (sum_trNorm_pair_le dSP dU hd hZh (ManyReceivers.isPOVM_kraus hO)).trans ?_
  rw [hZ, map_sub, tr_reverse]
  refine trNorm_chain_sub_le hσ hV hl sdiff_subset hV' he ?_ ?_ m
  · refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (disjoint_map _).mpr disjoint_sdiff
    · exact (hP.disjoint_mem _).symm
    · exact (hY.disjoint_mem _).symm
  · intro r hr h2
    rcases mem_union.mp h2 with h2 | h2
    · rcases mem_union.mp h2 with h2 | h2
      · obtain ⟨i, -, hi⟩ := mem_map.mp h2
        exact Sum.inl_ne_inr hi
      · obtain ⟨r', hr', h3⟩ := hP _ h2
        obtain rfl := Sum.inr_injective h3
        omega
    · obtain ⟨r', hr', h3⟩ := hY _ h2
      obtain rfl := Sum.inr_injective h3
      omega

/-- The mean trace defect after stopping earlier. -/
theorem sum_defect_transfer (hσ : IsDensity σ) (hV : Vᴴ * V = 1)
    (hl : matPtrace2 (V * marg Q σ * Vᴴ) = marg Q σ)
    {V' : Matrix (Part R (Q \ S) × E) (Part R (Q \ S)) ℂ} (hV' : V'ᴴ * V' = 1) {e : ℝ}
    (he : matHsNorm ((V - idOn sdiff_subset V') * rootOf (marg Q σ)) ≤ e) {k l : ℕ} (hkl : k ≤ l)
    (hP : Before k P) (hY : Before k Y) (hPY : Disjoint P Y) (hd : Disjoint (S.map (mem N)) Y)
    {O : κ → Matrix (Part (Chain R E N) P) (Part (Chain R E N) P) ℂ} (hO : ∑ b, (O b)ᴴ * O b = 1) :
    ∑ b, defect (pair hd (place P (O b) * chain N V w₀ σ k * (place P (O b))ᴴ)) ≤
      ∑ b, defect (pair hd (place P (O b) * chain N V w₀ σ l * (place P (O b))ᴴ)) + 8 * e * (l - k : ℕ) := by
  have h1 := sum_trNorm_transfer (w₀ := w₀) hσ hV hl hV' he hkl hP hY hPY hd hO
  have h2 := fun b => defect_le_add (pair_psd hd (conj_psd (isDensity_chain (w₀ := w₀) hσ hV k).psd (O b)))
    (pair_psd hd (conj_psd (isDensity_chain (w₀ := w₀) hσ hV l).psd (O b)))
  refine (sum_le_sum fun b _ => h2 b).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  linarith

/-- The mean score of the bounded tests after stopping earlier. -/
theorem sum_pptDefect_transfer (hσ : IsDensity σ) (hV : Vᴴ * V = 1)
    (hl : matPtrace2 (V * marg Q σ * Vᴴ) = marg Q σ)
    {V' : Matrix (Part R (Q \ S) × E) (Part R (Q \ S)) ℂ} (hV' : V'ᴴ * V' = 1) {e : ℝ}
    (he : matHsNorm ((V - idOn sdiff_subset V') * rootOf (marg Q σ)) ≤ e) {k l : ℕ} (hkl : k ≤ l)
    (hP : Before k P) (hY : Before k Y) (hPY : Disjoint P Y) (hd : Disjoint (S.map (mem N)) Y)
    {O : κ → Matrix (Part (Chain R E N) P) (Part (Chain R E N) P) ℂ} (hO : ∑ b, (O b)ᴴ * O b = 1) :
    ∑ b, pptDefect (pair hd (place P (O b) * chain N V w₀ σ k * (place P (O b))ᴴ)) ≤
      ∑ b, pptDefect (pair hd (place P (O b) * chain N V w₀ σ l * (place P (O b))ᴴ)) +
        8 * e * (l - k : ℕ) := by
  have h1 := sum_trNorm_transfer (w₀ := w₀) hσ hV hl hV' he hkl hP hY hPY hd hO
  have h2 := fun b => pptDefect_le_add (pair_psd hd (conj_psd (isDensity_chain (w₀ := w₀) hσ hV k).psd (O b)))
    (pair_psd hd (conj_psd (isDensity_chain (w₀ := w₀) hσ hV l).psd (O b)))
  refine (sum_le_sum fun b _ => h2 b).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  linarith

/-- An isometry has a nonempty output. -/
theorem nonempty_emission (hσ : IsDensity σ) (hV : Vᴴ * V = 1) : Nonempty E := by
  by_contra h
  rw [not_nonempty_iff] at h
  obtain ⟨w⟩ := hσ.nonempty
  have h1 : V = 0 := by ext ⟨q, x⟩; exact h.elim x
  have h2 := congrFun (congrFun hV (Q.restrict w)) (Q.restrict w)
  rw [h1, conjTranspose_zero, Matrix.zero_mul, one_apply_eq, Matrix.zero_apply] at h2
  exact zero_ne_one h2

/-- The rank of a run of emissions, in the form of the hypothesis of Lemma 12. -/
theorem rank_run_le_exp (hσ : IsDensity σ) (hV : Vᴴ * V = 1) {g : ℝ}
    (hQ : Real.log (Fintype.card (Part R Q)) ≤ g) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    ((marg (slots (runSlots N a b)) (chain N V w₀ σ N)).rank : ℝ) ≤ Real.exp (2 * g) := by
  have h1 : ((marg (slots (runSlots N a b)) (chain N V w₀ σ N)).rank : ℝ) ≤
      (Fintype.card (Part R Q) : ℝ) ^ 2 := by
    exact_mod_cast rank_run_le (w₀ := w₀) (σ := σ) hV hab hb
  haveI := hσ.nonempty_part Q
  have h2 : (0 : ℝ) < Fintype.card (Part R Q) := Nat.cast_pos.mpr Fintype.card_pos
  refine h1.trans ?_
  rw [← Real.exp_log h2, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by push_cast; linarith)

/-- Numbers for one scale. -/
theorem single_error {f : ℕ} {g e : ℝ} (hg : 1 ≤ g) (hf : 4 * g ≤ (f : ℝ) ^ (1 / 10 : ℝ))
    (hef : e ≤ (f : ℝ) ^ (-100 : ℝ)) (he0 : 0 ≤ e) :
    8 * e * ((f ^ 18 : ℕ) : ℝ) ≤ (f : ℝ) ^ (-(1 / 3) : ℝ) := by
  set L : ℝ := (f : ℝ) with hL
  have hL0 : 0 ≤ L := Nat.cast_nonneg f
  have h4 : 4 ≤ L ^ (1 / 10 : ℝ) := by linarith
  have hroot : (L ^ (1 / 10 : ℝ)) ^ 10 = L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num
  have hbig : (4 : ℝ) ^ 10 ≤ L := by
    rw [← hroot]; exact pow_le_pow_left₀ (by norm_num) h4 10
  have hL1 : 1 ≤ L := le_trans (by norm_num) hbig
  have hLp : 0 < L := by linarith
  have h1 : 8 * e * ((f ^ 18 : ℕ) : ℝ) ≤ L * L ^ (-100 : ℝ) * L ^ (18 : ℝ) := by
    have h2 : ((f ^ 18 : ℕ) : ℝ) = L ^ (18 : ℝ) := by
      rw [Nat.cast_pow, ← hL, ← Real.rpow_natCast]; norm_num
    rw [h2]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL0 _)
    exact mul_le_mul (le_trans (by norm_num) hbig) hef he0 hL0
  refine h1.trans ?_
  have h3 : L * L ^ (-100 : ℝ) * L ^ (18 : ℝ) = L ^ (-81 : ℝ) := by
    conv_lhs => rw [show L * L ^ (-100 : ℝ) = L ^ (1 : ℝ) * L ^ (-100 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
    norm_num
  rw [h3]
  exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)

/-- **One scale, for an ensemble of memories.** Let `V` be an isometry on the memory `Q` that keeps the state
`σ_Q`, and suppose that on the canonical purification of `σ_Q` it is within `e ≤ f^{-100}` of an isometry that
acts identically on `S ⊆ Q`. Then `σ_Q` is a sum of positive matrices `μ b` such that after one more
application of `V` the registers in `S` and the emission have a small mean trace defect. -/
theorem single_ensemble (hσ : IsDensity σ) (hV : Vᴴ * V = 1)
    (hl : matPtrace2 (V * marg Q σ * Vᴴ) = marg Q σ) (hS : S ⊆ Q)
    {V' : Matrix (Part R (Q \ S) × E) (Part R (Q \ S)) ℂ} (hV' : V'ᴴ * V' = 1) {e : ℝ}
    (he : matHsNorm ((V - idOn sdiff_subset V') * rootOf (marg Q σ)) ≤ e) {f : ℕ} {g : ℝ} (hg : 1 ≤ g)
    (hQ : Real.log (Fintype.card (Part R Q)) ≤ g) (hf : 4 * g ≤ (f : ℝ) ^ (1 / 10 : ℝ))
    (hef : e ≤ (f : ℝ) ^ (-100 : ℝ)) :
    ∃ (κ : Type) (_ : Fintype κ) (μ : κ → Matrix (Part R Q) (Part R Q) ℂ), (∀ b, (μ b).PosSemidef) ∧
      ∑ b, μ b = marg Q σ ∧
      ∑ b, defect (onPart hS (V * μ b * Vᴴ)) ≤ 13 * (f : ℝ) ^ (-(1 / 3) : ℝ) := by
  have he0 : 0 ≤ e := (matHsNorm_nonneg _).trans he
  obtain ⟨x₀⟩ := nonempty_emission hσ hV
  obtain ⟨w⟩ := hσ.nonempty
  let w₀ : Joint (Chain R E (f ^ 18)) := fun i => match i with
    | .inl i => w i
    | .inr _ => x₀
  have hd : ∀ t : Fin (f ^ 18), Disjoint (S.map (mem (f ^ 18))) (slots {t}) := fun t =>
    disjoint_mem_slots S {t}
  have hrun : ∀ s t : Fin (f ^ 18), (Icc s t).biUnion (fun r => (slots {r} : Finset (ι ⊕ Fin (f ^ 18)))) =
      slots (Icc s t) := by
    intro s t
    ext a
    rw [mem_biUnion]
    constructor
    · rintro ⟨r, hr, h⟩
      exact slots_mono (singleton_subset_iff.mpr hr) h
    · intro h
      obtain ⟨r, hr, rfl⟩ := mem_map.mp h
      exact ⟨r, hr, mem_slots.mpr (mem_singleton_self r)⟩
  obtain ⟨t, β, _, M, hM, h⟩ := earlier_emissions_single (A := S.map (mem (f ^ 18)))
    (isDensity_chain (w₀ := w₀) hσ hV (f ^ 18)) (fun r => slots {r}) hd
    (fun r r' hr => disjoint_slots (disjoint_singleton.mpr hr)) hg hf (fun s t => by
      rw [hrun]
      by_cases hst : s ≤ t
      · have h1 : Icc s t = runSlots (f ^ 18) s (t + 1) := by
          ext r
          rw [mem_Icc, mem_runSlots, Fin.le_def, Fin.le_def, Nat.lt_succ_iff]
        rw [h1]
        exact rank_run_le_exp hσ hV hQ (by have := Fin.le_def.mp hst; omega) t.2
      · have h1 : Icc s t = runSlots (f ^ 18) 0 0 := by
          rw [Icc_eq_empty hst]
          ext r
          simp [mem_runSlots]
        rw [h1]
        exact rank_run_le_exp hσ hV hQ le_rfl (Nat.zero_le _))
  -- stop after the emission `t`
  have hP : Before (t : ℕ) ((Iio t).biUnion fun r => (slots {r} : Finset (ι ⊕ Fin (f ^ 18)))) := by
    intro a ha
    obtain ⟨r, hr, ha⟩ := mem_biUnion.mp ha
    obtain ⟨r', hr', rfl⟩ := mem_map.mp ha
    rw [mem_singleton] at hr'
    subst hr'
    exact ⟨r', Fin.lt_def.mp (mem_Iio.mp hr), rfl⟩
  have hYt : Before (t + 1 : ℕ) (slots {t} : Finset (ι ⊕ Fin (f ^ 18))) :=
    before_slots fun r hr => by rw [mem_singleton.mp hr]; exact Nat.lt_succ_self _
  have h1 := sum_defect_transfer (w₀ := w₀) hσ hV hl hV' he (show (t : ℕ) + 1 ≤ f ^ 18 from t.2)
    (hP.mono (Nat.le_succ _)) hYt (hP.disjoint_slot le_rfl) (hd t) hM
  refine ⟨β, inferInstance, fun b => condMem V w₀ σ t (M b), fun b => condMem_posSemidef hσ hV _ _,
    sum_condMem hl (hP.disjoint_mem Q) t hM, ?_⟩
  have h2 : ∀ b, defect (pair (hd t) (place _ (M b) * chain (f ^ 18) V w₀ σ (t + 1) * (place _ (M b))ᴴ)) =
      defect (onPart hS (V * condMem V w₀ σ t (M b) * Vᴴ)) := fun b =>
    defect_chain hS t.2 (disjoint_union_right.mpr ⟨(hP.disjoint_mem Q).symm, hP.disjoint_slot le_rfl⟩) (M b)
  rw [← sum_congr rfl fun b _ => h2 b]
  have h3 : 8 * e * ((f ^ 18 - (t + 1) : ℕ) : ℝ) ≤ 8 * e * ((f ^ 18 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
  linarith [single_error hg hf hef he0]

end Scale

/-! ### Measurements of the copy of the memory -/

section Positive
variable {n : Type} [Fintype n] [DecidableEq n]

/-- A positive part of `M` is supported on the support of `M`. -/
theorem suppOf_mul_of_le {M μ : Matrix n n ℂ} (hM : M.PosSemidef) (hμ : μ.PosSemidef) (h : μ ≤ M) :
    suppOf M * μ = μ ∧ μ * suppOf M = μ := by
  set T := suppOf M with hT
  have h2 : (1 - T)ᴴ = 1 - T := by
    rw [conjTranspose_sub, conjTranspose_one, (suppOf_isHermitian _).eq]
  have h3 : (1 - T)ᴴ * M * (1 - T) = 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, mul_suppOf hM, sub_self, Matrix.mul_zero]
  have h4 : ((1 - T)ᴴ * μ * (1 - T)) = 0 := by
    have h5 : ((1 - T)ᴴ * μ * (1 - T)).PosSemidef := hμ.conjTranspose_mul_mul_same _
    have h6 : ((1 - T)ᴴ * (M - μ) * (1 - T)).PosSemidef :=
      (Matrix.le_iff.mp h).conjTranspose_mul_mul_same _
    rw [Matrix.mul_sub (1 - T)ᴴ M μ, Matrix.sub_mul _ _ (1 - T), h3, zero_sub] at h6
    have h7 := h5.trace_nonneg
    have h8 := h6.trace_nonneg
    rw [trace_neg] at h8
    exact h5.trace_eq_zero_iff.mp (le_antisymm (neg_nonneg.mp h8) h7)
  have h5 : μ * (1 - T) = 0 := by
    obtain ⟨K, hK⟩ := psd_gram hμ
    have h6 : (K * (1 - T))ᴴ * (K * (1 - T)) = 0 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Kᴴ, hK, ← Matrix.mul_assoc]
      exact h4
    have h7 := conjTranspose_mul_self_eq_zero.mp h6
    rw [← hK, Matrix.mul_assoc, h7, Matrix.mul_zero]
  have h6 : μ * T = μ := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h5
    exact h5.symm
  refine ⟨?_, h6⟩
  have h7 := congrArg conjTranspose h6
  rwa [conjTranspose_mul, hμ.1.eq, (suppOf_isHermitian _).eq] at h7

/-- **The effects of Section 10.4.** An ensemble `μ b` with sum `M` comes from a measurement of the copy in
the canonical purification of `M`. The outcome `none` has probability zero. It completes the measurement on
the kernel of `M`. -/
theorem exists_effects {κ : Type} [Fintype κ] {M : Matrix n n ℂ} (hM : M.PosSemidef)
    {μ : κ → Matrix n n ℂ} (hμ : ∀ b, (μ b).PosSemidef) (h1 : ∑ b, μ b = M) :
    ∃ K : Option κ → Matrix n n ℂ, ∑ h, (K h)ᴴ * K h = 1 ∧
      rootOf M * ((K none)ᴴ * K none)ᵀ * rootOf M = 0 ∧
      ∀ b, rootOf M * ((K (some b))ᴴ * K (some b))ᵀ * rootOf M = μ b := by
  set J := invRootOf M with hJ
  set T := suppOf M with hT
  have hle : ∀ b, μ b ≤ M := fun b => by
    classical
    rw [Matrix.le_iff, ← h1, ← sum_erase_eq_sub (mem_univ b)]
    exact posSemidef_sum _ fun c _ => hμ c
  have hE : ∀ b, (J * μ b * J)ᵀ.PosSemidef := fun b => by
    have h2 := (hμ b).mul_mul_conjTranspose_same J
    rw [(invRootOf_isHermitian M).eq] at h2
    exact h2.transpose
  have hE0 : (1 - T)ᵀ.PosSemidef := by
    have h2 : (1 - T)ᴴ * (1 - T) = 1 - T := by
      rw [conjTranspose_sub, conjTranspose_one, (suppOf_isHermitian _).eq, Matrix.mul_sub, Matrix.mul_one,
        Matrix.sub_mul, Matrix.one_mul, hT, suppOf_mul_self, sub_self, sub_zero]
    have h3 := posSemidef_conjTranspose_mul_self (1 - T)
    rw [h2] at h3
    exact h3.transpose
  choose K hK using fun b => psd_gram (hE b)
  obtain ⟨K₀, hK₀⟩ := psd_gram hE0
  refine ⟨fun h => h.elim K₀ K, ?_, ?_, fun b => ?_⟩
  · rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, hK, hK₀]
    rw [← transpose_sum, ← sum_mul, ← mul_sum, h1, hJ, invRootOf_mul_mul hM, ← transpose_add,
      sub_add_cancel, transpose_one]
  · simp only [Option.elim_none]
    rw [hK₀, transpose_transpose, Matrix.mul_sub, Matrix.mul_one, hT, rootOf_mul_suppOf, sub_self,
      Matrix.zero_mul]
  · simp only [Option.elim_some]
    rw [hK, transpose_transpose]
    have h2 : rootOf M * (J * μ b * J) * rootOf M = (rootOf M * J) * μ b * (J * rootOf M) := by
      simp only [Matrix.mul_assoc]
    rw [h2, hJ, invRootOf_mul_rootOf, show rootOf M * invRootOf M = suppOf M from rfl,
      (suppOf_mul_of_le hM (hμ b) (hle b)).1, (suppOf_mul_of_le hM (hμ b) (hle b)).2]

end Positive

section Vector
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {Q S : Finset ι}

/-- The letters of the original registers in `Q`. -/
def origPart (Q : Finset ι) : Part R Q ≃ Part (Doubled R) (orig Q) :=
  mapPart (R := Doubled R) (side false) rfl

/-- The letters of the copies of the registers in `Q`. -/
def copyPart (Q : Finset ι) : Part R Q ≃ Part (Doubled R) (copy Q) :=
  mapPart (R := Doubled R) (side true) rfl

/-- The letters of the registers in `D` and of their copies. -/
def bothPart (D : Finset ι) : Part R D × Part R D ≃ Part (Doubled R) (both D) where
  toFun p i := bif i.1.2 then p.2 ⟨i.1.1, mem_both.mp i.2⟩ else p.1 ⟨i.1.1, mem_both.mp i.2⟩
  invFun w := (fun i => w ⟨(i, false), mem_both.mpr i.2⟩, fun i => w ⟨(i, true), mem_both.mpr i.2⟩)
  left_inv _ := rfl
  right_inv w := by funext ⟨⟨i, b⟩, h⟩; cases b <;> rfl

theorem disjoint_orig_both (Q : Finset ι) : Disjoint (orig Q) (both Qᶜ) := by
  rw [disjoint_left]
  intro p h1 h2
  exact mem_compl.mp (mem_both.mp h2) (mem_orig.mp h1).1

theorem disjoint_rest_copy (Q : Finset ι) : Disjoint (orig Q ∪ both Qᶜ) (copy Q) := by
  rw [disjoint_left]
  intro p h1 h2
  rw [mem_copy] at h2
  rcases mem_union.mp h1 with h | h
  · rw [mem_orig, h2.2] at h
    exact Bool.noConfusion h.2
  · exact mem_compl.mp (mem_both.mp h) h2.1

theorem rest_union_copy (Q : Finset ι) : orig Q ∪ both Qᶜ ∪ copy Q = univ := by
  ext ⟨i, b⟩
  simp only [mem_union, mem_orig, mem_both, mem_compl, mem_copy, mem_univ, iff_true]
  cases b <;> by_cases h : i ∈ Q <;> simp [h]

/-- **A measurement of the copy of the memory in the vector `vec M`.** The state of the memory, the complement
and its copy after the Kraus matrix `K` on the copy of the memory. -/
theorem pair_vecJoint (M : Matrix (Joint R) (Joint R) ℂ) (K : Matrix (Part R Q) (Part R Q) ℂ) :
    (pair (disjoint_orig_both Q) (place (copy Q) (K.submatrix (copyPart Q).symm (copyPart Q).symm) *
        ket (vecJoint M) * (place (copy Q) (K.submatrix (copyPart Q).symm (copyPart Q).symm))ᴴ)).submatrix
      ((origPart Q).prodCongr (bothPart Qᶜ)) ((origPart Q).prodCongr (bothPart Qᶜ)) =
      memoryForm (splitAt Q M) * (Kᴴ * K)ᵀ * (memoryForm (splitAt Q M))ᴴ := by
  set T := memoryForm (splitAt Q M) with hT
  rw [ManyReceivers.pair_conj (disjoint_orig_both Q) (disjoint_rest_copy Q), conjTranspose_submatrix,
    submatrix_mul_equiv]
  set F := Kᴴ * K with hF
  ext ⟨q, d, d'⟩ ⟨p, c, c'⟩
  rw [submatrix_apply, pair_eq, submatrix_apply, ← ManyReceivers.after_pair (disjoint_rest_copy Q),
    ManyReceivers.after_apply, ← (copyPart (R := R) Q).sum_comp]
  -- entries of the state
  have key : ∀ (q x : Part R Q) (d d' : Part R Qᶜ) (i : ι × Bool) (hi : i ∈ orig Q ∪ both Qᶜ ∪ copy Q)
      (hi' : i ∈ (univ : Finset (ι × Bool))),
      join (disjoint_rest_copy Q) rfl (join (disjoint_orig_both Q) rfl (origPart Q q, bothPart Qᶜ (d, d')),
        copyPart Q x) ⟨i, hi⟩ =
        univEquiv.symm (doubled (glue Q (q, d), glue Q (x, d'))) ⟨i, hi'⟩ := by
    rintro q x d d' ⟨i, b⟩ hi hi'
    change _ = doubled (glue Q (q, d), glue Q (x, d')) (i, b)
    by_cases h : i ∈ Q
    · cases b
      · have h1 : (i, false) ∈ orig Q := mem_orig.mpr ⟨h, rfl⟩
        rw [join_apply_left _ _ _ _ (mem_union_left _ h1), join_apply_left _ _ _ _ h1]
        exact (mapPart_apply (R := Doubled R) (side false) rfl q h h1).trans (glue_apply_mem q d h).symm
      · have h1 : (i, true) ∈ copy Q := mem_copy.mpr ⟨h, rfl⟩
        rw [join_apply_right _ _ _ _ h1]
        exact (mapPart_apply (R := Doubled R) (side true) rfl x h h1).trans (glue_apply_mem x d' h).symm
    · have h1 : (i, b) ∈ both Qᶜ := mem_both.mpr (mem_compl.mpr h)
      rw [join_apply_left _ _ _ _ (mem_union_right _ h1), join_apply_right _ _ _ _ h1]
      cases b
      · exact (glue_apply_notMem q d h).symm
      · exact (glue_apply_notMem x d' h).symm
  have entry : ∀ (q x p y : Part R Q) (d d' c c' : Part R Qᶜ),
      pair (disjoint_rest_copy Q) (ket (vecJoint M))
        (join (disjoint_orig_both Q) rfl (origPart Q q, bothPart Qᶜ (d, d')), copyPart Q x)
        (join (disjoint_orig_both Q) rfl (origPart Q p, bothPart Qᶜ (c, c')), copyPart Q y) =
      T (q, (d, d')) x * star (T (p, (c, c')) y) := by
    intro q x p y d d' c c'
    rw [pair_eq, submatrix_apply, marg_congr (rest_union_copy Q) (ket (vecJoint M)) (key q x d d')
      (key p y c c'), marg_univ, submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ket,
      vecMulVec_apply, Pi.star_apply]
    rfl
  have h1 : ∀ x, ∑ j, pair (disjoint_rest_copy Q) (ket (vecJoint M))
      (join (disjoint_orig_both Q) rfl (origPart Q q, bothPart Qᶜ (d, d')), copyPart Q x)
      (join (disjoint_orig_both Q) rfl (origPart Q p, bothPart Qᶜ (c, c')), j) *
        F.submatrix (copyPart Q).symm (copyPart Q).symm j (copyPart Q x) =
      ∑ y, T (q, (d, d')) x * F y x * star (T (p, (c, c')) y) := fun x => by
    rw [← (copyPart (R := R) Q).sum_comp]
    refine sum_congr rfl fun y _ => ?_
    rw [entry, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    ring
  refine (sum_congr rfl fun x _ => h1 x).trans ?_
  rw [sum_comm, mul_apply]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_apply, sum_mul]
  rfl

end Vector

section Zero
variable {A C : Type} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]

theorem defect_zero : defect (0 : Gibbs.Op (A × C)) = 0 := by
  have h := defect_smul (0 : Gibbs.Op (A × C)) (le_refl (0 : ℝ))
  rwa [smul_zero, zero_mul] at h

theorem pptDefect_zero : pptDefect (0 : Gibbs.Op (A × C)) = 0 := by
  have h := ManyReceivers.pptDefect_smul (0 : Gibbs.Op (A × C)) (le_refl (0 : ℝ))
  rwa [smul_zero, zero_mul] at h

end Zero

section Copy
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {Q S : Finset ι} {σ : Matrix (Joint R) (Joint R) ℂ}

theorem orig_mono (h : S ⊆ Q) : orig S ⊆ orig Q := map_subset_map.mpr h

/-- The isometry (204) of the state `σ` with the memory `Q`. -/
abbrev iso (Q : Finset ι) (σ : Matrix (Joint R) (Joint R) ℂ) (w : Part R Qᶜ) :
    Matrix (Part R Q × (Part R Qᶜ × Part R Qᶜ)) (Part R Q) ℂ := emission (splitAt Q σ) w

theorem iso_isometry (hσ : IsDensity σ) (Q : Finset ι) (w : Part R Qᶜ) :
    (iso Q σ w)ᴴ * iso Q σ w = 1 := emission_isometry (hσ.psd.submatrix (glue Q)) w

theorem iso_mul_rootOf (hσ : IsDensity σ) (Q : Finset ι) (w : Part R Qᶜ) :
    iso Q σ w * rootOf (marg Q σ) = memoryForm (splitAt Q (rootOf σ)) := by
  have h := emission_mul_rootOf (hσ.psd.submatrix (glue Q)) w
  rw [← rootOf_splitAt Q hσ.psd]
  exact h

theorem iso_memory (hσ : IsDensity σ) (Q : Finset ι) (w : Part R Qᶜ) :
    matPtrace2 (iso Q σ w * marg Q σ * (iso Q σ w)ᴴ) = marg Q σ :=
  memory_emission (hσ.psd.submatrix (glue Q)) w

/-- The vector error of Section 10.4 in Hilbert-Schmidt norm. -/
theorem hs_error (hσ : IsDensity σ) (w : Part R Qᶜ)
    (T : Matrix (Part R Q × (Part R Qᶜ × Part R Qᶜ)) (Part R Q) ℂ) :
    matHsNorm ((iso Q σ w - T) * rootOf (marg Q σ)) =
      vnorm (vecJoint (rootOf σ) - asVector Q (T * rootOf (marg Q σ))) := by
  rw [← asVector_memoryForm Q (rootOf σ), Matrix.sub_mul, iso_mul_rootOf hσ, ← vnorm_asVector]
  rfl

/-- **From an ensemble of memories to a measurement of the copy.** If `σ_Q` is the sum of the positive
matrices `μ b`, then some measurement of the copy of `Q` in the canonical vector of `σ` has the following
property. The mean defects of the registers in `S ⊆ Q` with the complement and its copy are those of the
isometry (204) applied to the memories `μ b`. -/
theorem exists_copy_measurement (hσ : IsDensity σ) (Q : Finset ι) (w : Part R Qᶜ) {κ : Type} [Fintype κ]
    {μ : κ → Matrix (Part R Q) (Part R Q) ℂ} (hμ : ∀ b, (μ b).PosSemidef) (h1 : ∑ b, μ b = marg Q σ) :
    ∃ (n : ℕ) (M : Fin n → Matrix (Part (Doubled R) (copy Q)) (Part (Doubled R) (copy Q)) ℂ),
      ∑ h, (M h)ᴴ * M h = 1 ∧ ∀ (S : Finset ι) (hS : S ⊆ Q),
        ∑ h, defect (pair ((disjoint_orig_both Q).mono_left (orig_mono hS))
            (place (copy Q) (M h) * ket (vecJoint (rootOf σ)) * (place (copy Q) (M h))ᴴ)) =
          ∑ b, defect (onPart hS (iso Q σ w * μ b * (iso Q σ w)ᴴ)) ∧
        ∑ h, pptDefect (pair ((disjoint_orig_both Q).mono_left (orig_mono hS))
            (place (copy Q) (M h) * ket (vecJoint (rootOf σ)) * (place (copy Q) (M h))ᴴ)) =
          ∑ b, pptDefect (onPart hS (iso Q σ w * μ b * (iso Q σ w)ᴴ)) := by
  obtain ⟨K, hK, hK0, hKs⟩ := exists_effects (hσ.marg Q).psd hμ h1
  let e := (Fintype.equivFin (Option κ)).symm
  let μ' : Option κ → Matrix (Part R Q) (Part R Q) ℂ := fun h => h.elim 0 μ
  have hμ' : ∀ h, rootOf (marg Q σ) * ((K h)ᴴ * K h)ᵀ * rootOf (marg Q σ) = μ' h := fun h => by
    cases h with
    | none => exact hK0
    | some b => exact hKs b
  have key : ∀ (S : Finset ι) (hS : S ⊆ Q) (h : Option κ),
      (pair ((disjoint_orig_both Q).mono_left (orig_mono hS))
        (place (copy Q) ((K h).submatrix (copyPart Q).symm (copyPart Q).symm) * ket (vecJoint (rootOf σ)) *
          (place (copy Q) ((K h).submatrix (copyPart Q).symm (copyPart Q).symm))ᴴ)).submatrix
        ((origPart S).prodCongr (bothPart Qᶜ)) ((origPart S).prodCongr (bothPart Qᶜ)) =
      onPart hS (iso Q σ w * μ' h * (iso Q σ w)ᴴ) := by
    intro S hS h
    refine (pair_onPart (R := Doubled R) (side false) hS (disjoint_orig_both Q) (bothPart Qᶜ) _).trans ?_
    refine congrArg (onPart hS) ((pair_vecJoint (rootOf σ) (K h)).trans ?_)
    rw [← iso_mul_rootOf hσ Q w, conjTranspose_mul, (rootOf_isHermitian _).eq, ← hμ' h]
    simp only [Matrix.mul_assoc]
  refine ⟨_, fun h => (K (e h)).submatrix (copyPart Q).symm (copyPart Q).symm, ?_, fun S hS => ⟨?_, ?_⟩⟩
  · have h2 : ∀ h, ((K (e h)).submatrix (copyPart Q).symm (copyPart Q).symm)ᴴ *
        (K (e h)).submatrix (copyPart Q).symm (copyPart Q).symm =
        ((K (e h))ᴴ * K (e h)).submatrix (copyPart Q).symm (copyPart Q).symm := fun h => by
      rw [conjTranspose_submatrix, submatrix_mul_equiv]
    rw [sum_congr rfl fun h _ => h2 h, e.sum_comp fun h =>
      ((K h)ᴴ * K h).submatrix (copyPart Q).symm (copyPart Q).symm,
      ← submatrix_one_equiv (copyPart (R := R) Q).symm, ← hK]
    ext x y
    simp only [Matrix.sum_apply, submatrix_apply]
  · have h2 : ∀ h, defect (pair ((disjoint_orig_both Q).mono_left (orig_mono hS))
        (place (copy Q) ((K h).submatrix (copyPart Q).symm (copyPart Q).symm) * ket (vecJoint (rootOf σ)) *
          (place (copy Q) ((K h).submatrix (copyPart Q).symm (copyPart Q).symm))ᴴ)) =
        defect (onPart hS (iso Q σ w * μ' h * (iso Q σ w)ᴴ)) := fun h => by
      rw [← key S hS h, defect_relabel]
    rw [sum_congr rfl fun h _ => h2 (e h), e.sum_comp fun h =>
      defect (onPart hS (iso Q σ w * μ' h * (iso Q σ w)ᴴ)), Fintype.sum_option]
    have h3 : onPart hS (iso Q σ w * μ' none * (iso Q σ w)ᴴ) = 0 := by
      ext p q
      simp [μ', onPart]
    rw [h3, defect_zero, zero_add]
    rfl
  · have h2 : ∀ h, pptDefect (pair ((disjoint_orig_both Q).mono_left (orig_mono hS))
        (place (copy Q) ((K h).submatrix (copyPart Q).symm (copyPart Q).symm) * ket (vecJoint (rootOf σ)) *
          (place (copy Q) ((K h).submatrix (copyPart Q).symm (copyPart Q).symm))ᴴ)) =
        pptDefect (onPart hS (iso Q σ w * μ' h * (iso Q σ w)ᴴ)) := fun h => by
      rw [← key S hS h, pptDefect_relabel]
    rw [sum_congr rfl fun h _ => h2 (e h), e.sum_comp fun h =>
      pptDefect (onPart hS (iso Q σ w * μ' h * (iso Q σ w)ᴴ)), Fintype.sum_option]
    have h3 : onPart hS (iso Q σ w * μ' none * (iso Q σ w)ᴴ) = 0 := by
      ext p q
      simp [μ', onPart]
    rw [h3, pptDefect_zero, zero_add]
    rfl

theorem log_card_part_le (hσ : IsDensity σ) (Q : Finset ι) :
    Real.log (Fintype.card (Part R Q)) ≤ ∑ i, Real.log (Fintype.card (R i)) := by
  rw [log_card_part hσ]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ Q) fun i _ _ => log_card_nonneg i

end Copy

/-- The two bounds of Eq. (207) from the mean trace defect of the unnormalized states. -/
theorem outcome_bounds {ι κ : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (R i)] [Fintype κ] {A C D : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ}
    (hρ : IsDensity ρ) {M : κ → Matrix (Part R D) (Part R D) ℂ} (hM : ∑ a, (M a)ᴴ * M a = 1)
    (hd : Disjoint A C) {u L : ℝ} (hL : ∑ i ∈ A, Real.log (Fintype.card (R i)) ≤ L)
    (hu : ∑ a, defect (pair hd (place D (M a) * ρ * (place D (M a))ᴴ)) ≤ u) :
    ∑ a, outcomeProb D M a ρ * traceDefect (outcomeState D M a ρ) A C ≤ u ∧
      ∑ a, outcomeProb D M a ρ * mi (outcomeState D M a ρ) A C ≤ 2 * (1 + L) * √(u / 2) := by
  constructor
  · rwa [← sum_congr rfl fun a _ => defect_outcome hρ M hd a]
  · refine (sum_outcome_mi_le hρ hM hd hu).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    linarith

end CopyMeasurement

/-! ### One scale -/

section OneScale
open Reg PairedInformation EarlierEmissions CopyMeasurement
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {Q R₁ : Finset ι} {σ : Matrix (Joint R) (Joint R) ℂ}

/-- One scale for the isometry (204), in terms of the ensemble of memories. -/
theorem CopyMeasurement.single_iso (hσ : IsDensity σ) (hR : R₁ ⊆ Q) (w : Part R Qᶜ) {f : ℕ}
    (hf : 4 * (1 + ∑ i, Real.log (Fintype.card (R i))) ≤ (f : ℝ) ^ (1 / 10 : ℝ))
    {V' : Matrix (Part R (Q \ R₁) × (Part R Qᶜ × Part R Qᶜ)) (Part R (Q \ R₁)) ℂ} (hV' : V'ᴴ * V' = 1)
    (he : vnorm (vecJoint (rootOf σ) - asVector Q (idOn sdiff_subset V' * rootOf (marg Q σ))) ≤
      (f : ℝ) ^ (-100 : ℝ)) :
    ∃ (κ : Type) (_ : Fintype κ) (μ : κ → Matrix (Part R Q) (Part R Q) ℂ), (∀ b, (μ b).PosSemidef) ∧
      ∑ b, μ b = marg Q σ ∧
      ∑ b, defect (onPart hR (iso Q σ w * μ b * (iso Q σ w)ᴴ)) ≤ 13 * (f : ℝ) ^ (-(1 / 3) : ℝ) := by
  have h0 : 0 ≤ ∑ i, Real.log (Fintype.card (R i)) := sum_log_card_nonneg univ
  have h1 := iso_isometry hσ Q w
  have h2 := iso_memory hσ Q w
  have h3 := hs_error hσ w (idOn sdiff_subset V')
  have h4 := log_card_part_le hσ Q
  rw [← h3] at he
  exact single_ensemble hσ h1 h2 hR hV' he (by linarith) (h4.trans (by linarith)) hf le_rfl

/-- **Proposition 7 with one scale, Eq. (207).** Let `σ` be a density with the memory `Q`, and `R₁ ⊆ Q`.
Suppose that an isometry `V'` that acts identically on `R₁` sends the canonical purification of `σ_Q` to a
vector within `f^{-100}` of the canonical vector of `σ`, and that `4 (1 + L) ≤ f^{1/10}`, where `L` is the
logarithm of the dimension of all registers. Then some finite measurement `M` of the copy of `Q` in the
canonical vector has the following bounds between `R₁` and the paired complement `both Qᶜ`, in the mean over
its outcomes: the trace defect is at most `13 f^{-1/3}`, and the mutual information at most
`6 (1 + L) f^{-1/6}`. -/
theorem copy_measurement (hσ : IsDensity σ) (hR : R₁ ⊆ Q) {f : ℕ}
    (hf : 4 * (1 + ∑ i, Real.log (Fintype.card (R i))) ≤ (f : ℝ) ^ (1 / 10 : ℝ))
    {V' : Matrix (Part R (Q \ R₁) × (Part R Qᶜ × Part R Qᶜ)) (Part R (Q \ R₁)) ℂ} (hV' : V'ᴴ * V' = 1)
    (he : vnorm (vecJoint (rootOf σ) - asVector Q (idOn sdiff_subset V' * rootOf (marg Q σ))) ≤
      (f : ℝ) ^ (-100 : ℝ)) :
    ∃ (n : ℕ) (M : Fin n → Matrix (Part (Doubled R) (copy Q)) (Part (Doubled R) (copy Q)) ℂ),
      ∑ h, (M h)ᴴ * M h = 1 ∧
      ∑ h, outcomeProb (copy Q) M h (ket (vecJoint (rootOf σ))) *
          traceDefect (outcomeState (copy Q) M h (ket (vecJoint (rootOf σ)))) (orig R₁) (both Qᶜ) ≤
        13 * (f : ℝ) ^ (-(1 / 3) : ℝ) ∧
      ∑ h, outcomeProb (copy Q) M h (ket (vecJoint (rootOf σ))) *
          mi (outcomeState (copy Q) M h (ket (vecJoint (rootOf σ)))) (orig R₁) (both Qᶜ) ≤
        6 * (1 + ∑ i, Real.log (Fintype.card (R i))) * (f : ℝ) ^ (-(1 / 6) : ℝ) := by
  obtain ⟨w₀⟩ := hσ.nonempty
  set w : Part R Qᶜ := Qᶜ.restrict w₀
  set L := ∑ i, Real.log (Fintype.card (R i)) with hL
  have hL0 : 0 ≤ L := sum_log_card_nonneg univ
  obtain ⟨κ, _, μ, hμ, h1, h2⟩ := single_iso hσ hR w hf hV' he
  obtain ⟨n, M, hM, h3⟩ := exists_copy_measurement hσ Q w hμ h1
  have hΦ := isDensity_canonical hσ
  have hd : Disjoint (orig R₁) (both Qᶜ) := (disjoint_orig_both Q).mono_left (orig_mono hR)
  have h6 : ∑ p ∈ orig R₁, Real.log (Fintype.card (Doubled R p)) ≤ L := by
    rw [orig, sum_map]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ R₁) fun i _ _ => log_card_nonneg i
  have h8 := @outcome_bounds (ι × Bool) (Fin n) _ _ (Doubled R) _ _ _ (orig R₁) (both Qᶜ) (copy Q) _ hΦ M hM
  obtain ⟨h4, h5⟩ := h8 hd h6 ((h3 R₁ hR).1.trans_le h2)
  refine ⟨n, M, hM, h4, h5.trans ?_⟩
  have h7 := root_error f (c := 13) (c' := 3) (by norm_num) (by norm_num)
  calc 2 * (1 + L) * √(13 * (f : ℝ) ^ (-(1 / 3) : ℝ) / 2) ≤
      2 * (1 + L) * (3 * (f : ℝ) ^ (-(1 / 6) : ℝ)) := mul_le_mul_of_nonneg_left h7 (by linarith)
    _ = _ := by ring

end OneScale

/-! ### Records -/

section Records
open Reg PairedInformation EarlierEmissions CopyMeasurement
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K] {R : ι → Type}
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] {L : K → Type} [∀ k, Fintype (L k)]
  [∀ k, DecidableEq (L k)] {Q R₁ : Finset ι} {σ : Matrix (Joint R) (Joint R) ℂ} {n : ℕ}

/-- The registers and their copies, with further registers `L k` for the records of measurements. -/
abbrev WithRecords (R : ι → Type) (L : K → Type) : (ι × Bool) ⊕ K → Type := Sum.elim (Doubled R) L

/-- A region of the registers and their copies, in the family with records. -/
def inRecords (K : Type) (A : Finset (ι × Bool)) : Finset ((ι × Bool) ⊕ K) := A.map Function.Embedding.inl

/-- A measurement of the copy of the memory `Q`, with its outcome written into the register `k`. -/
def copyRecord (M : Fin n → Matrix (Part (Doubled R) (copy Q)) (Part (Doubled R) (copy Q)) ℂ)
    (hM : ∑ h, (M h)ᴴ * M h = 1) (k : K) (r : Fin n → L k) : Measurement (WithRecords R L) :=
  liftMeasurement (R := WithRecords R L) Function.Embedding.inl (copy Q) M hM (Sum.inr k) r

@[simp] theorem copyRecord_site (M : Fin n → Matrix (Part (Doubled R) (copy Q)) (Part (Doubled R) (copy Q)) ℂ)
    (hM : ∑ h, (M h)ᴴ * M h = 1) (k : K) (r : Fin n → L k) : (copyRecord M hM k r).site = Sum.inr k := rfl

@[simp] theorem copyRecord_dom (M : Fin n → Matrix (Part (Doubled R) (copy Q)) (Part (Doubled R) (copy Q)) ℂ)
    (hM : ∑ h, (M h)ᴴ * M h = 1) (k : K) (r : Fin n → L k) :
    (copyRecord M hM k r).dom = inRecords K (copy Q) := rfl

@[simp] theorem inr_notMem_inRecords (k : K) (A : Finset (ι × Bool)) : Sum.inr k ∉ inRecords K A :=
  notMem_map (by simp) A

theorem inRecords_mono {A B : Finset (ι × Bool)} (h : A ⊆ B) : inRecords K A ⊆ inRecords K B :=
  map_subset_map.mpr h

theorem disjoint_inRecords {A B : Finset (ι × Bool)} (h : Disjoint A B) :
    Disjoint (inRecords K A) (inRecords K B) := (disjoint_map _).mpr h

/-- Measurements of disjoint memories with different records act on disjoint registers. -/
theorem disjoint_supp_copyRecord {Q' : Finset ι} {n' : ℕ} (h : Disjoint Q Q')
    {M : Fin n → Matrix (Part (Doubled R) (copy Q)) (Part (Doubled R) (copy Q)) ℂ}
    {M' : Fin n' → Matrix (Part (Doubled R) (copy Q')) (Part (Doubled R) (copy Q')) ℂ}
    (hM : ∑ h, (M h)ᴴ * M h = 1) (hM' : ∑ h, (M' h)ᴴ * M' h = 1) {k k' : K} (hk : k ≠ k')
    (r : Fin n → L k) (r' : Fin n' → L k') :
    Disjoint (copyRecord M hM k r).supp (copyRecord M' hM' k' r').supp := by
  rw [Measurement.supp, Measurement.supp, copyRecord_site, copyRecord_site, copyRecord_dom, copyRecord_dom,
    disjoint_insert_left, disjoint_insert_right, mem_insert, not_or]
  exact ⟨⟨fun h => hk (Sum.inr_injective h), inr_notMem_inRecords _ _⟩, inr_notMem_inRecords _ _,
    disjoint_inRecords ((disjoint_map _).mpr h)⟩

/-- The copy of a memory lies in the paired complement of every disjoint memory. -/
theorem copy_subset_both_compl {Q' : Finset ι} (h : Disjoint Q Q') : copy Q' ⊆ both Qᶜ := fun _ hq =>
  mem_both.mpr (mem_compl.mpr fun h1 => disjoint_left.mp h h1 (mem_copy.mp hq).1)

/-- The conditional information given the record is the mean over the outcomes of the measurement. The state
`ρ` of the larger family has the state `Φ` on the registers and their copies. -/
theorem cmi_copyRecord {M : Fin n → Matrix (Part (Doubled R) (copy Q)) (Part (Doubled R) (copy Q)) ℂ}
    (hM : ∑ h, (M h)ᴴ * M h = 1) (k : K) {r : Fin n → L k} (hr : r.Injective)
    {ρ : Matrix (Joint (WithRecords R L)) (Joint (WithRecords R L)) ℂ} (hρ : IsDensity ρ)
    {Φ : Matrix (Joint (Doubled R)) (Joint (Doubled R)) ℂ}
    (hΦ : Reg.pull (R := WithRecords R L) Function.Embedding.inl ρ = Φ) (A C : Finset (ι × Bool)) :
    cmi ((copyRecord M hM k r).run ρ) (inRecords K A) (inRecords K C) {Sum.inr k} =
      ∑ h, outcomeProb (copy Q) M h Φ * mi (outcomeState (copy Q) M h Φ) A C := by
  subst hΦ
  exact cmi_liftMeasurement (R := WithRecords R L) hρ hM hr (by simp) A C

/-- The mean trace defect given the record. -/
theorem sum_traceDefect_copyRecord
    {M : Fin n → Matrix (Part (Doubled R) (copy Q)) (Part (Doubled R) (copy Q)) ℂ}
    (hM : ∑ h, (M h)ᴴ * M h = 1) (k : K) {r : Fin n → L k} (hr : r.Injective)
    {ρ : Matrix (Joint (WithRecords R L)) (Joint (WithRecords R L)) ℂ} (hρ : IsDensity ρ)
    {Φ : Matrix (Joint (Doubled R)) (Joint (Doubled R)) ℂ}
    (hΦ : Reg.pull (R := WithRecords R L) Function.Embedding.inl ρ = Φ) {A C : Finset (ι × Bool)}
    (hd : Disjoint A C) :
    ∑ c, probAt (Sum.inr k) c ((copyRecord M hM k r).run ρ) *
        traceDefect (condAt (Sum.inr k) c ((copyRecord M hM k r).run ρ)) (inRecords K A) (inRecords K C) =
      ∑ h, outcomeProb (copy Q) M h Φ * traceDefect (outcomeState (copy Q) M h Φ) A C := by
  subst hΦ
  exact sum_traceDefect_record_liftOp (R := WithRecords R L) hρ hM hr (by simp) hd

/-- **Several measurements.** The measurement of the copy of `Q` is part of a list `l` of measurements on
disjoint registers, for example of the copies of other memories. The other ones measure registers of `C` and
write their records outside `A`. Then the bound for the mean information between `A` and `C` still holds after
all measurements, given the record in the register `k`. The other records join `C`, and any part of `C` and of
the other records may be moved into the conditioner `B`. -/
theorem cmi_runAll_copyRecord_le
    {M : Fin n → Matrix (Part (Doubled R) (copy Q)) (Part (Doubled R) (copy Q)) ℂ}
    (hM : ∑ h, (M h)ᴴ * M h = 1) (k : K) {r : Fin n → L k} (hr : r.Injective)
    {ρ : Matrix (Joint (WithRecords R L)) (Joint (WithRecords R L)) ℂ} (hρ : IsDensity ρ)
    {Φ : Matrix (Joint (Doubled R)) (Joint (Doubled R)) ℂ}
    (hΦ : Reg.pull (R := WithRecords R L) Function.Embedding.inl ρ = Φ)
    {l l' : List (Measurement (WithRecords R L))} (hp : l.Perm (copyRecord M hM k r :: l'))
    (hl : l.Pairwise fun m m' => Disjoint m.supp m'.supp) {A C : Finset (ι × Bool)} (hAC : Disjoint A C)
    (hC : ∀ m ∈ l', m.dom ⊆ inRecords K C) (hA : ∀ m ∈ l', m.site ∉ inRecords K A)
    {X B : Finset ((ι × Bool) ⊕ K)} (hX : X ⊆ inRecords K C ∪ sites l') (hkB : Sum.inr k ∈ B)
    (hB : B ⊆ insert (Sum.inr k) (inRecords K C ∪ sites l')) :
    cmi (runAll l ρ) (inRecords K A) X B ≤
      ∑ h, outcomeProb (copy Q) M h Φ * mi (outcomeState (copy Q) M h Φ) A C := by
  have h1 := (List.pairwise_cons.mp ((hp.pairwise_iff fun h => h.symm).mp hl)).1
  have h2 : Disjoint (inRecords K C) ({Sum.inr k} : Finset ((ι × Bool) ⊕ K)) := by
    rw [disjoint_singleton_right]
    exact notMem_map (by simp) C
  rw [runAll_perm hp hl, runAll_cons, ← cmi_copyRecord hM k hr hρ hΦ, cmi_comm _ (inRecords K A),
    cmi_comm _ (inRecords K A)]
  refine cmi_runAll_le_of_subset ((copyRecord M hM k r).isDensity_run hρ) hC (fun m hm h3 => ?_) hA h2
    ((disjoint_map _).mpr hAC.symm) hX (singleton_subset_iff.mpr hkB) hB
  have h4 : Sum.inr k ∈ (copyRecord (L := L) M hM k r).supp := mem_insert_self _ _
  exact disjoint_left.mp (h1 m hm) h4 (mem_singleton.mp h3 ▸ mem_insert_self _ _)

/-- **Proposition 7 with one scale, for the outcome in a classical register.** The measurement does not
depend on the family of records. In every family `WithRecords R L` and for every state `ρ` that restricts to
the canonical vector `Φ`, for example `extend Function.Embedding.inl w₀ Φ`, the outcome may be written into
any register `k` with enough letters. -/
theorem copy_measurement_record (hσ : IsDensity σ) (hR : R₁ ⊆ Q) {f : ℕ}
    (hf : 4 * (1 + ∑ i, Real.log (Fintype.card (R i))) ≤ (f : ℝ) ^ (1 / 10 : ℝ))
    {V' : Matrix (Part R (Q \ R₁) × (Part R Qᶜ × Part R Qᶜ)) (Part R (Q \ R₁)) ℂ} (hV' : V'ᴴ * V' = 1)
    (he : vnorm (vecJoint (rootOf σ) - asVector Q (idOn sdiff_subset V' * rootOf (marg Q σ))) ≤
      (f : ℝ) ^ (-100 : ℝ)) :
    ∃ (n : ℕ) (M : Fin n → Matrix (Part (Doubled R) (copy Q)) (Part (Doubled R) (copy Q)) ℂ)
      (hM : ∑ h, (M h)ᴴ * M h = 1), ∀ {K : Type} [Fintype K] [DecidableEq K] {L : K → Type}
      [∀ k, Fintype (L k)] [∀ k, DecidableEq (L k)] (k : K) {r : Fin n → L k} (_ : r.Injective)
      {ρ : Matrix (Joint (WithRecords R L)) (Joint (WithRecords R L)) ℂ} (_ : IsDensity ρ)
      (_ : Reg.pull (R := WithRecords R L) Function.Embedding.inl ρ = ket (vecJoint (rootOf σ))),
      cmi ((copyRecord M hM k r).run ρ) (inRecords K (orig R₁)) (inRecords K (both Qᶜ)) {Sum.inr k} ≤
        6 * (1 + ∑ i, Real.log (Fintype.card (R i))) * (f : ℝ) ^ (-(1 / 6) : ℝ) := by
  obtain ⟨n, M, hM, -, h⟩ := copy_measurement hσ hR hf hV' he
  refine ⟨n, M, hM, ?_⟩
  intro K _ _ L _ _ k r hr ρ hρ hΦ
  rw [cmi_copyRecord hM k hr hρ hΦ]
  exact h

end Records

namespace CopyMeasurement
open Reg PairedInformation EarlierEmissions Registers

/-! ### Eq. (201) for a family of unnormalized states -/

section Family
open ManyReceivers
variable {ι χ β κ : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] [Fintype χ] [Fintype β] [Fintype κ] {A D P : Finset ι}
  {W : χ → Matrix (Joint R) (Joint R) ℂ} {n : ℕ}

/-- The states `W x` after a measurement of `P` that depends on `x`. -/
def branches (P : Finset ι) (W : χ → Matrix (Joint R) (Joint R) ℂ)
    (M : χ → β → Matrix (Part R P) (Part R P) ℂ) (q : χ × β) : Matrix (Joint R) (Joint R) ℂ :=
  place P (M q.1 q.2) * W q.1 * (place P (M q.1 q.2))ᴴ

theorem branches_psd (hW : ∀ x, (W x).PosSemidef) (M : χ → β → Matrix (Part R P) (Part R P) ℂ)
    (q : χ × β) : (branches P W M q).PosSemidef := conj_psd (hW q.1) _

theorem sum_wt_branches (h1 : ∑ x, wt (W x) = 1) {M : χ → β → Matrix (Part R P) (Part R P) ℂ}
    (hM : ∀ x, ∑ b, (M x b)ᴴ * M x b = 1) : ∑ q, wt (branches P W M q) = 1 := by
  rw [Fintype.sum_prod_type, ← h1]
  refine sum_congr rfl fun x _ => ?_
  have h := trace_chan (hM x) (W x)
  rw [chan_apply, trace_sum] at h
  have h2 := congrArg Complex.re h
  rw [Complex.re_sum] at h2
  exact h2

/-- One stage of the adaptive measurement, as in `ManyReceivers.stage_step`. -/
theorem family_step {ρ : Matrix (Joint R) (Joint R) ℂ} (hρ : IsDensity ρ) (hW : ∀ x, (W x).PosSemidef)
    (h1 : ∑ x, wt (W x) = 1) {L L' P' : Finset ι} (hAL : Disjoint A L) (hD : D ⊆ L) (hL : L' ⊆ L)
    (hP' : D ∪ P = P') {M : χ → β → Matrix (Part R P) (Part R P) ℂ}
    (hM : ∀ x, ∑ b, (M x b)ᴴ * M x b = 1) :
    ∃ (β' : Type) (_ : Fintype β') (M' : χ → β' → Matrix (Part R P') (Part R P') ℂ),
      (∀ x, ∑ b, (M' x b)ᴴ * M' x b = 1) ∧
      ∑ q, info A L' (branches P' W M' q) + (∑ q, wt (branches P W M q) *
        steer (pair (hAL.mono_right hD) (nrm (branches P W M q)))) ^ 2 / 8 ≤
      ∑ q, info A L (branches P W M q) := by
  classical
  have k1 : D ⊆ P' := hP' ▸ subset_union_left
  have k2 : P ⊆ P' := hP' ▸ subset_union_right
  have hAD := hAL.mono_right hD
  set U := branches P W M
  have hU : ∀ q, (U q).PosSemidef := branches_psd hW M
  obtain ⟨N, K, hK⟩ := near_optimal_family hρ hAD hU
  let M' : χ → β × Fin N → Matrix (Part R P') (Part R P') ℂ := fun x bc =>
    placeSub k1 (K (x, bc.1) bc.2) * placeSub k2 (M x bc.1)
  have hU' : ∀ x b c, branches P' W M' (x, (b, c)) =
      place D (K (x, b) c) * U (x, b) * (place D (K (x, b) c))ᴴ := fun x b c => by
    simp only [branches, M', U, map_mul, place_placeSub, conjTranspose_mul, Matrix.mul_assoc]
  refine ⟨β × Fin N, inferInstance, M', fun x => ?_, ?_⟩
  · have h3 : ∀ b c, (M' x (b, c))ᴴ * M' x (b, c) =
        (placeSub k2 (M x b))ᴴ * placeSub k1 ((K (x, b) c)ᴴ * K (x, b) c) * placeSub k2 (M x b) :=
      fun b c => by
        simp only [M', conjTranspose_mul, map_mul, placeSub_conjTranspose, Matrix.mul_assoc]
    rw [Fintype.sum_prod_type]
    simp only [h3, ← sum_mul, ← mul_sum, ← map_sum, (hK _).1, map_one, Matrix.mul_one]
    simp only [← placeSub_conjTranspose, ← map_mul, ← map_sum, hM, map_one]
  · set m : χ × β → ℝ := fun q => moved (pair hAD (nrm (U q))) fun c => (K q c)ᴴ * K q c
    have h4 : ∑ q, info A L' (branches P' W M' q) + ∑ q, wt (U q) * m q ^ 2 / 2 ≤
        ∑ q, info A L (U q) := by
      have h5 : ∑ q, info A L' (branches P' W M' q) ≤
          ∑ q, ∑ c, info A L (place D (K q c) * U q * (place D (K q c))ᴴ) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine sum_le_sum fun x _ => ?_
        rw [Fintype.sum_prod_type]
        refine sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
        rw [hU']
        exact info_mono ((hU _).mul_mul_conjTranspose_same _) hAL hL
      refine (add_le_add_left h5 _).trans ?_
      rw [← sum_add_distrib]
      exact sum_le_sum fun q _ => info_step (hU q) hAL hD (hK q).1
    have h6 : (∑ q, wt (U q) * steer (pair hAD (nrm (U q)))) ^ 2 / 8 ≤
        ∑ q, wt (U q) * m q ^ 2 / 2 := by
      have h7 : ∑ q, wt (U q) * steer (pair hAD (nrm (U q))) ≤ 2 * ∑ q, wt (U q) * m q := by
        rw [mul_sum]
        exact sum_le_sum fun q _ => (hK q).2
      have h8 : 0 ≤ ∑ q, wt (U q) * steer (pair hAD (nrm (U q))) :=
        sum_nonneg fun q _ => mul_nonneg (wt_nonneg (hU q)) (steer_nonneg _)
      have h9 : (∑ q, wt (U q) * m q) ^ 2 ≤ ∑ q, wt (U q) * m q ^ 2 :=
        Real.pow_arith_mean_le_arith_mean_pow univ _ _ (fun q _ => wt_nonneg (hU q))
          (sum_wt_branches h1 hM) (fun q _ => moved_nonneg _ _) 2
      rw [← sum_div]
      nlinarith [pow_le_pow_left₀ h8 h7 2]
    linarith

/-- Some batch has a small mean score `J` after a measurement of the earlier batches, as in
`ManyReceivers.exists_good_batch`. -/
theorem family_batch {ρ : Matrix (Joint R) (Joint R) ℂ} (hρ : IsDensity ρ) (hW : ∀ x, (W x).PosSemidef)
    (h1 : ∑ x, wt (W x) = 1) (hn : 0 < n) (G : Fin n → Finset ι) (hAG : ∀ j, Disjoint A (G j)) {k : ℝ}
    (hk : ∑ x, info A (univ.biUnion G) (W x) ≤ k) :
    ∃ (j : Fin n) (β : Type) (_ : Fintype β)
      (M : χ → β → Matrix (Part R (firstBatches G j)) (Part R (firstBatches G j)) ℂ),
      (∀ x, ∑ b, (M x b)ᴴ * M x b = 1) ∧
      ∑ q, info A (G j) (branches (firstBatches G j) W M q) ≤ k ∧
      ∑ q, wt (branches (firstBatches G j) W M q) *
        steer (pair (hAG j) (nrm (branches (firstBatches G j) W M q))) ≤ √(8 * (k / n)) := by
  by_contra! hcon
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hAL : ∀ j, Disjoint A (lastBatches G j) := fun j =>
    (disjoint_biUnion_right _ _ _).mpr fun i _ => hAG i
  have hk0 : 0 ≤ k := (sum_nonneg fun x _ => info_nonneg (hW x) A _).trans hk
  let Stage : ℕ → ℝ → Prop := fun j c => ∃ (β : Type) (_ : Fintype β)
    (M : χ → β → Matrix (Part R (firstBatches G j)) (Part R (firstBatches G j)) ℂ),
    (∀ x, ∑ b, (M x b)ᴴ * M x b = 1) ∧
      ∑ q, info A (lastBatches G j) (branches (firstBatches G j) W M q) = c
  have hstep : ∀ j < n, ∀ c, Stage j c → c ≤ k → ∃ c', Stage (j + 1) c' ∧ c' + k / n < c := by
    rintro j hj c ⟨β, _, M, hM, rfl⟩ hc
    have h2 := hcon ⟨j, hj⟩ β inferInstance M hM ((sum_le_sum fun q _ =>
      info_mono (branches_psd hW M q) (hAL j) (batch_subset G ⟨j, hj⟩)).trans hc)
    obtain ⟨β', _, M', hM', hle⟩ := family_step hρ hW h1 (hAL j) (batch_subset G ⟨j, hj⟩)
      (lastBatches_anti G j) (batch_union G ⟨j, hj⟩) hM
    refine ⟨_, ⟨β', inferInstance, M', hM', rfl⟩, ?_⟩
    have h3 := pow_lt_pow_left₀ h2 (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (by positivity)] at h3
    linarith
  have h0 : Stage 0 (∑ x, info A (univ.biUnion G) (W x)) := by
    refine ⟨Unit, inferInstance, fun _ _ => 1, fun x => by simp, ?_⟩
    have hL : lastBatches G 0 = univ.biUnion G := by simp [lastBatches]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    have hb : branches (firstBatches G 0) W (fun _ (_ : Unit) => 1) (x, ()) = W x := by
      simp [branches]
    rw [Fintype.sum_unique]
    change info A _ (branches (firstBatches G 0) W (fun _ (_ : Unit) => 1) (x, ())) = _
    rw [hb, hL]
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
  have h2 : 0 ≤ ∑ q, info A (lastBatches G (l + 1)) (branches (firstBatches G (l + 1)) W M q) :=
    sum_nonneg fun q _ => info_nonneg (branches_psd hW M q) _ _
  have h3 : (l : ℝ) * (k / (l + 1 : ℕ)) + k / (l + 1 : ℕ) = k := by
    push_cast
    field_simp
  linarith

/-- The mean score of disjoint receivers, from the mean of `J` and the information, as in
`ManyReceivers.mean_score_le`. -/
theorem family_score [DecidableEq κ] [Nonempty κ] {U : β → Matrix (Joint R) (Joint R) ℂ}
    (hU : ∀ q, (U q).PosSemidef) (h1 : ∑ q, wt (U q) = 1) {G : Finset ι} (hAG : Disjoint A G)
    {F : κ → Finset ι} (hF : ∀ i, F i ⊆ G) (hd : Pairwise fun i i' => Disjoint (F i) (F i')) {k c : ℝ}
    (h2 : ∑ q, info A G (U q) ≤ k) (h3 : ∑ q, wt (U q) * steer (pair hAG (nrm (U q))) ≤ c) :
    (∑ i, ∑ q, pptDefect (pair (hAG.mono_right (hF i)) (U q))) / Fintype.card κ ≤
      c + 8 * √(k / Fintype.card κ) := by
  have hm : (0:ℝ) < Fintype.card κ := by exact_mod_cast (Fintype.card_pos (α := κ))
  have h4 : (∑ i, ∑ q, pptDefect (pair (hAG.mono_right (hF i)) (U q))) / Fintype.card κ =
      ∑ q, wt (U q) * ((∑ i, pptDefect (pair (hAG.mono_right (hF i)) (nrm (U q)))) /
        Fintype.card κ) := by
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun q _ => ?_
    rw [← mul_div_assoc, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => pair_smul_defect (hU q) _
  have h5 : ∀ q, wt (U q) * ((∑ i, pptDefect (pair (hAG.mono_right (hF i)) (nrm (U q)))) /
      Fintype.card κ) ≤ wt (U q) * steer (pair hAG (nrm (U q))) +
        8 * (wt (U q) * √(mi (nrm (U q)) A G / Fintype.card κ)) := fun q => by
    by_cases h0 : wt (U q) = 0
    · rw [h0]; simp
    · have h6 := mul_le_mul_of_nonneg_left (many_regions (isDensity_nrm (hU q) h0) hAG hF hd)
        (wt_nonneg (hU q))
      linarith
  rw [h4]
  refine (sum_le_sum fun q _ => h5 q).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  refine add_le_add h3 (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (sum_mul_sqrt_le (fun q => wt_nonneg (hU q)) h1 fun q h0 =>
    div_nonneg (mi_nonneg (isDensity_nrm (hU q) h0) A G) hm.le).trans ?_
  refine Real.sqrt_le_sqrt ?_
  have h7 : ∑ q, wt (U q) * (mi (nrm (U q)) A G / Fintype.card κ) =
      (∑ q, info A G (U q)) / Fintype.card κ := by
    rw [sum_div]
    exact sum_congr rfl fun q _ => (mul_div_assoc _ _ _).symm
  rw [h7]
  gcongr

/-- **Eq. (201) for a family of unnormalized states.** Let `W x` be positive matrices of total trace one, and
let the list be divided into `n` batches `G j` with `n` disjoint receivers `F j i` in each of them. If the
mean information of `A` with the whole list is at most `k`, then there are a batch and a measurement of the
earlier batches, which may depend on `x`, such that the mean score of the receivers in this batch is at most
`11 √(k/n)`. -/
theorem family_receivers {ρ : Matrix (Joint R) (Joint R) ℂ} (hρ : IsDensity ρ)
    (hW : ∀ x, (W x).PosSemidef) (h1 : ∑ x, wt (W x) = 1) (hn : 0 < n) (G : Fin n → Finset ι)
    (hAG : ∀ j, Disjoint A (G j)) (F : Fin n → Fin n → Finset ι) (hF : ∀ j i, F j i ⊆ G j)
    (hd : ∀ j, Pairwise fun i i' => Disjoint (F j i) (F j i')) {k : ℝ}
    (hk : ∑ x, info A (univ.biUnion G) (W x) ≤ k) :
    ∃ (j i : Fin n) (β : Type) (_ : Fintype β)
      (M : χ → β → Matrix (Part R (firstBatches G j)) (Part R (firstBatches G j)) ℂ),
      (∀ x, ∑ b, (M x b)ᴴ * M x b = 1) ∧
      ∑ x, ∑ b, pptDefect (pair ((hAG j).mono_right (hF j i))
        (place _ (M x b) * W x * (place _ (M x b))ᴴ)) ≤ 11 * √(k / n) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j, β, _, M, hM, h2, h3⟩ := family_batch hρ hW h1 hn G hAG hk
  have h4 : √(8 * (k / n)) ≤ 3 * √(k / n) := by
    rw [Real.sqrt_mul (by norm_num)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h5 := family_score (branches_psd hW M) (sum_wt_branches h1 hM) (hAG j) (hF j) (hd j) h2 (h3.trans h4)
  rw [Fintype.card_fin] at h5
  obtain ⟨i, hi⟩ : ∃ i : Fin n, ∑ q, pptDefect (pair ((hAG j).mono_right (hF j i))
      (branches (firstBatches G j) W M q)) ≤ 11 * √(k / n) := by
    by_contra! hcon
    have h6 := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin n))) univ_nonempty fun i _ => hcon i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn)] at h5
    linarith
  refine ⟨j, i, β, inferInstance, M, hM, ?_⟩
  rw [Fintype.sum_prod_type] at hi
  exact hi

end Family

/-! ### The numbers for two scales -/

/-- Facts on the two sample counts. -/
theorem scale_facts {f p : ℕ} {g : ℝ} (hg : 1 ≤ g) (hf : 4 * g ≤ (f : ℝ) ^ (1 / 10 : ℝ))
    (hpf : (p : ℝ) ≤ (f : ℝ) ^ (1 / 10 : ℝ)) {e : ℝ} (he0 : 0 ≤ e) (hef : e ≤ (f : ℝ) ^ (-100 : ℝ)) :
    8 * e * ((f ^ 18 * (p * p) : ℕ) : ℝ) ≤ (f : ℝ) ^ (-(1 / 3) : ℝ) ∧
      2 * g * √(13 * (f : ℝ) ^ (-(1 / 3) : ℝ) / 2) ≤ 2 := by
  set L : ℝ := (f : ℝ) with hL
  have hL0 : 0 ≤ L := Nat.cast_nonneg f
  have h4 : 4 ≤ L ^ (1 / 10 : ℝ) := by linarith
  have hroot : (L ^ (1 / 10 : ℝ)) ^ 10 = L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num
  have hbig : (4 : ℝ) ^ 10 ≤ L := by
    rw [← hroot]; exact pow_le_pow_left₀ (by norm_num) h4 10
  have hL1 : 1 ≤ L := le_trans (by norm_num) hbig
  have hLp : 0 < L := by linarith
  have hr : L ^ (1 / 10 : ℝ) ≤ L := by
    conv_rhs => rw [← Real.rpow_one L]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hp : (p : ℝ) ≤ L := hpf.trans hr
  constructor
  · have h1 : ((f ^ 18 * (p * p) : ℕ) : ℝ) ≤ L ^ (20 : ℝ) := by
      push_cast
      rw [show (20 : ℝ) = (20 : ℕ) by norm_num, Real.rpow_natCast]
      calc L ^ 18 * ((p : ℝ) * p) ≤ L ^ 18 * (L * L) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hp hp (Nat.cast_nonneg p) hL0) (by positivity)
        _ = L ^ 20 := by ring
    calc 8 * e * ((f ^ 18 * (p * p) : ℕ) : ℝ) ≤ L * L ^ (-100 : ℝ) * L ^ (20 : ℝ) :=
          mul_le_mul (mul_le_mul (le_trans (by norm_num) hbig) hef he0 hL0) h1 (Nat.cast_nonneg _)
            (mul_nonneg hL0 (Real.rpow_nonneg hL0 _))
      _ = L ^ (-79 : ℝ) := by
          rw [show L * L ^ (-100 : ℝ) = L ^ (1 : ℝ) * L ^ (-100 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hLp, ← Real.rpow_add hLp]
          norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  · have h1 := root_error f (c := 13) (c' := 3) (by norm_num) (by norm_num)
    have h2 : g * L ^ (-(1 / 6) : ℝ) ≤ 1 / 4 := by
      have h3 : g ≤ L ^ (1 / 10 : ℝ) / 4 := by linarith
      calc g * L ^ (-(1 / 6) : ℝ) ≤ L ^ (1 / 10 : ℝ) / 4 * L ^ (-(1 / 6) : ℝ) :=
            mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hL0 _)
        _ = L ^ (1 / 10 + -(1 / 6) : ℝ) / 4 := by rw [Real.rpow_add hLp]; ring
        _ ≤ 1 / 4 := by
            have := Real.rpow_le_one_of_one_le_of_nonpos hL1 (show (1 / 10 + -(1 / 6) : ℝ) ≤ 0 by norm_num)
            linarith
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * g by linarith)
    linarith

theorem score_facts {p : ℕ} (hp : 2 ≤ p) {l e : ℝ} (he : e ≤ (p : ℝ) ^ (-100 : ℝ)) :
    11 * √((2 + 2 * l) / p) + 8 * e * ((p * p : ℕ) : ℝ) ≤
      16 * √((1 + l) / p) + 8 * (p : ℝ) ^ (-90 : ℝ) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hpp : (0 : ℝ) < p := by linarith
  have h1 : 11 * √((2 + 2 * l) / p) ≤ 16 * √((1 + l) / p) := by
    have e1 : (2 + 2 * l) / p = 2 * ((1 + l) / p) := by ring
    rw [e1, Real.sqrt_mul (by norm_num), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have h2 : √(2 : ℝ) ≤ 16 / 11 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have h2 : e * ((p * p : ℕ) : ℝ) ≤ (p : ℝ) ^ (-90 : ℝ) := by
    have e2 : ((p * p : ℕ) : ℝ) = (p : ℝ) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; push_cast; ring
    rw [e2]
    calc e * (p : ℝ) ^ (2 : ℝ) ≤ (p : ℝ) ^ (-100 : ℝ) * (p : ℝ) ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hpp.le _)
      _ = (p : ℝ) ^ (-98 : ℝ) := by rw [← Real.rpow_add hpp]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
  linarith

section FirstStage
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {E β γ : Type} [Fintype E] [DecidableEq E] [Fintype β] [Fintype γ] {N : ℕ}
  {Q S A : Finset ι} {V : Matrix (Part R Q × E) (Part R Q) ℂ} {w₀ : Joint (Chain R E N)}
  {σ : Matrix (Joint R) (Joint R) ℂ}

/-- The chain rule in the first line of Eq. (208), for a family of unnormalized states. -/
theorem sum_info_union_le {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (R i)] {W : β → Matrix (Joint R) (Joint R) ℂ} (hW : ∀ q, (W q).PosSemidef)
    (h1 : ∑ q, ManyReceivers.wt (W q) = 1) {S A C : Finset ι} (hA : A ⊆ S) :
    ∑ q, ManyReceivers.info S C (W q) ≤
      ∑ q, ManyReceivers.info A C (W q) + 2 * ∑ i ∈ S \ A, Real.log (Fintype.card (R i)) := by
  set l := ∑ i ∈ S \ A, Real.log (Fintype.card (R i))
  have h2 : ∀ q, ManyReceivers.info S C (W q) ≤
      ManyReceivers.info A C (W q) + ManyReceivers.wt (W q) * (2 * l) := fun q => by
    by_cases h : ManyReceivers.wt (W q) = 0
    · rw [ManyReceivers.info, ManyReceivers.info, h]; simp
    · have hd := ManyReceivers.isDensity_nrm (hW q) h
      have h3 := mi_chain_left (ManyReceivers.nrm (W q)) A (S \ A) C
      rw [union_sdiff_of_subset hA] at h3
      rw [ManyReceivers.info, ManyReceivers.info, h3, mul_add]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (cmi_le hd _ _ _)
        (ManyReceivers.wt_nonneg (hW q))) _
  refine (sum_le_sum fun q _ => h2 q).trans ?_
  rw [sum_add_distrib, ← sum_mul, h1, one_mul]

/-- One measurement after another, on disjoint regions. -/
theorem place_combine {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (R i)] {P P' : Finset ι} (M : Matrix (Part R P) (Part R P) ℂ)
    (M' : Matrix (Part R P') (Part R P') ℂ) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    place (P ∪ P') (placeSub subset_union_right M' * placeSub subset_union_left M) * ρ *
        (place (P ∪ P') (placeSub subset_union_right M' * placeSub subset_union_left M))ᴴ =
      place P' M' * (place P M * ρ * (place P M)ᴴ) * (place P' M')ᴴ := by
  rw [map_mul, place_placeSub, place_placeSub, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem sum_combine {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (R i)] {P P' : Finset ι} {M : β → Matrix (Part R P) (Part R P) ℂ}
    {M' : β → γ → Matrix (Part R P') (Part R P') ℂ} (hM : ∑ b, (M b)ᴴ * M b = 1)
    (hM' : ∀ b, ∑ c, (M' b c)ᴴ * M' b c = 1) :
    ∑ q : β × γ, (placeSub (subset_union_right : P' ⊆ P ∪ P') (M' q.1 q.2) *
        placeSub (subset_union_left : P ⊆ P ∪ P') (M q.1))ᴴ *
      (placeSub subset_union_right (M' q.1 q.2) * placeSub subset_union_left (M q.1)) = 1 := by
  have h : ∀ b c, (placeSub (subset_union_right : P' ⊆ P ∪ P') (M' b c) *
      placeSub (subset_union_left : P ⊆ P ∪ P') (M b))ᴴ *
      (placeSub subset_union_right (M' b c) * placeSub subset_union_left (M b)) =
      (placeSub subset_union_left (M b))ᴴ * placeSub subset_union_right ((M' b c)ᴴ * M' b c) *
        placeSub subset_union_left (M b) := fun b c => by
    simp only [conjTranspose_mul, map_mul, placeSub_conjTranspose, Matrix.mul_assoc]
  rw [Fintype.sum_prod_type]
  simp only [h, ← sum_mul, ← mul_sum, ← map_sum, hM', map_one, Matrix.mul_one]
  simp only [← placeSub_conjTranspose, ← map_mul, ← map_sum, hM, map_one]

theorem runSlots_union {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c) :
    runSlots N a b ∪ runSlots N b c = runSlots N a c := by
  ext r
  simp only [mem_union, mem_runSlots]
  omega

theorem disjoint_runSlots {a b c d : ℕ} (h : b ≤ c) : Disjoint (runSlots N a b) (runSlots N c d) := by
  rw [disjoint_left]
  intro r h1 h2
  rw [mem_runSlots] at h1 h2
  omega

/-- The first stage: a group of `q` consecutive emissions, and a measurement of the earlier groups. The state
is stopped after the group. -/
theorem group_stage (hσ : IsDensity σ) (hV : Vᴴ * V = 1)
    (hl : matPtrace2 (V * marg Q σ * Vᴴ) = marg Q σ)
    {V₂ : Matrix (Part R (Q \ A) × E) (Part R (Q \ A)) ℂ} (hV₂ : V₂ᴴ * V₂ = 1) {e₂ : ℝ}
    (he₂ : matHsNorm ((V - idOn sdiff_subset V₂) * rootOf (marg Q σ)) ≤ e₂) {f q : ℕ}
    (hN : N = f ^ 18 * q) {g : ℝ} (hg : 1 ≤ g)
    (hQ : Real.log (Fintype.card (Part R Q)) ≤ g) (hf : 4 * g ≤ (f : ℝ) ^ (1 / 10 : ℝ))
    (hef : 8 * e₂ * (N : ℝ) ≤ (f : ℝ) ^ (-(1 / 3) : ℝ)) :
    ∃ (T₀ : ℕ) (_ : T₀ + q ≤ N) (P : Finset (ι ⊕ Fin N)) (_ : Before T₀ P) (β : Type) (_ : Fintype β)
      (M : β → Matrix (Part (Chain R E N) P) (Part (Chain R E N) P) ℂ), ∑ b, (M b)ᴴ * M b = 1 ∧
      ∑ b, defect (pair (disjoint_mem_slots A (runSlots N T₀ (T₀ + q)))
        (place P (M b) * chain N V w₀ σ (T₀ + q) * (place P (M b))ᴴ)) ≤ 13 * (f : ℝ) ^ (-(1 / 3) : ℝ) := by
  have he0 : 0 ≤ e₂ := (matHsNorm_nonneg _).trans he₂
  let Y : Fin (f ^ 18) → Finset (ι ⊕ Fin N) := fun k => slots (runSlots N (k * q) (k * q + q))
  have hd : ∀ k, Disjoint (A.map (mem N)) (Y k) := fun k => disjoint_mem_slots A _
  have hstep : ∀ {j k : ℕ}, j < k → j * q + q ≤ k * q := fun {j k} h => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right q h
  have hle : ∀ k : Fin (f ^ 18), (k : ℕ) * q + q ≤ N := fun k => by rw [hN]; exact hstep k.2
  have hYd : Pairwise fun s t => Disjoint (Y s) (Y t) := by
    have key : ∀ s t : Fin (f ^ 18), s < t → Disjoint (Y s) (Y t) := fun s t h =>
      disjoint_slots (disjoint_runSlots (hstep (Fin.lt_def.mp h)))
    intro s t h
    rcases lt_or_gt_of_ne h with h | h
    · exact key s t h
    · exact (key t s h).symm
  have hrank : ∀ s t : Fin (f ^ 18), ((marg ((Icc s t).biUnion Y) (chain N V w₀ σ N)).rank : ℝ) ≤
      Real.exp (2 * g) := by
    intro s t
    by_cases hst : s ≤ t
    · have h1 : (Icc s t).biUnion Y = slots (runSlots N (s * q) (t * q + q)) := by
        ext a
        rw [mem_biUnion]
        constructor
        · rintro ⟨k, hk, ha⟩
          rw [mem_Icc, Fin.le_def, Fin.le_def] at hk
          refine slots_mono (fun r hr => ?_) ha
          rw [mem_runSlots] at hr ⊢
          have h2 := Nat.mul_le_mul_right q hk.1
          have h3 := Nat.mul_le_mul_right q hk.2
          omega
        · intro ha
          obtain ⟨r, hr, rfl⟩ := mem_map.mp ha
          rw [mem_runSlots] at hr
          have hq : 0 < q := by
            rcases Nat.eq_zero_or_pos q with h | h
            · subst h; omega
            · exact h
          have h2 : (s : ℕ) ≤ r / q := (Nat.le_div_iff_mul_le hq).mpr hr.1
          have h3 : (r : ℕ) / q < t + 1 := by
            rw [Nat.div_lt_iff_lt_mul hq, Nat.succ_mul]; exact hr.2
          refine ⟨⟨r / q, lt_of_lt_of_le h3 t.2⟩, ?_, ?_⟩
          · rw [mem_Icc, Fin.le_def, Fin.le_def]
            exact ⟨h2, Nat.lt_succ_iff.mp h3⟩
          · refine mem_slots.mpr (mem_runSlots.mpr ?_)
            have h4 := Nat.div_add_mod' (r : ℕ) q
            have h5 := Nat.mod_lt (r : ℕ) hq
            exact ⟨by simp only; omega, by simp only; omega⟩
      rw [h1]
      refine rank_run_le_exp hσ hV hQ ?_ (hle t)
      have := Nat.mul_le_mul_right q (Fin.le_def.mp hst)
      omega
    · have h1 : (Icc s t).biUnion Y = slots (runSlots N 0 0) := by
        rw [Icc_eq_empty hst, biUnion_empty]
        have h2 : runSlots N 0 0 = ∅ := by ext r; simp [mem_runSlots]
        rw [h2, slots, map_empty]
      rw [h1]
      exact rank_run_le_exp hσ hV hQ le_rfl (Nat.zero_le _)
  obtain ⟨t, β, _, M, hM, h⟩ := earlier_emissions_single (A := A.map (mem N))
    (isDensity_chain (w₀ := w₀) hσ hV N) Y hd hYd hg hf hrank
  have hP : Before (t * q : ℕ) ((Iio t).biUnion Y) := by
    intro a ha
    obtain ⟨k, hk, ha⟩ := mem_biUnion.mp ha
    obtain ⟨r, hr, rfl⟩ := mem_map.mp ha
    rw [mem_runSlots] at hr
    have := hstep (Fin.lt_def.mp (mem_Iio.mp hk))
    exact ⟨r, by omega, rfl⟩
  have hYt : Before (t * q + q : ℕ) (Y t) := before_slots fun r hr => (mem_runSlots.mp hr).2
  have hPY : Disjoint ((Iio t).biUnion Y) (Y t) := by
    rw [disjoint_biUnion_left]
    exact fun k hk => hYd (mem_Iio.mp hk).ne
  have h1 := sum_defect_transfer (w₀ := w₀) hσ hV hl hV₂ he₂ (hle t) (hP.mono (Nat.le_add_right _ _))
    hYt hPY (hd t) hM
  refine ⟨t * q, hle t, _, hP, β, inferInstance, M, hM, h1.trans ?_⟩
  have h3 : 8 * e₂ * ((N - (t * q + q) : ℕ) : ℝ) ≤ 8 * e₂ * (N : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
  linarith

end FirstStage

section SecondStage
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {E : Type} [Fintype E] [DecidableEq E] {N : ℕ}
  {Q S A : Finset ι} {V : Matrix (Part R Q × E) (Part R Q) ℂ} {w₀ : Joint (Chain R E N)}
  {σ : Matrix (Joint R) (Joint R) ℂ}

theorem sum_log_mem (A : Finset ι) : ∑ i ∈ A.map (mem N), Real.log (Fintype.card (Chain R E N i)) =
    ∑ i ∈ A, Real.log (Fintype.card (R i)) := by
  rw [sum_map]
  rfl

/-- The second stage: a position in the selected group of `p²` emissions. -/
theorem batch_stage {β : Type} [Fintype β] {ρ : Matrix (Joint (Chain R E N)) (Joint (Chain R E N)) ℂ}
    (hρ : IsDensity ρ) {W : β → Matrix (Joint (Chain R E N)) (Joint (Chain R E N)) ℂ}
    (hW : ∀ b, (W b).PosSemidef) (h1 : ∑ b, ManyReceivers.wt (W b) = 1) {T₀ p : ℕ} (hp : 0 < p)
    (hT : T₀ + p * p ≤ N) {u k : ℝ}
    (hu : ∑ b, defect (pair (disjoint_mem_slots A (runSlots N T₀ (T₀ + p * p))) (W b)) ≤ u)
    (hk : ∑ b, ManyReceivers.info (S.map (mem N)) (slots (runSlots N T₀ (T₀ + p * p))) (W b) ≤ k) :
    ∃ (t : ℕ) (ht : t < N) (_ : T₀ ≤ t) (_ : t < T₀ + p * p) (P : Finset (ι ⊕ Fin N)) (_ : Before t P)
      (γ : Type) (_ : Fintype γ) (M : β → γ → Matrix (Part (Chain R E N) P) (Part (Chain R E N) P) ℂ),
      (∀ b, ∑ c, (M b c)ᴴ * M b c = 1) ∧
      ∑ b, ∑ c, pptDefect (pair (disjoint_mem_slots S {⟨t, ht⟩})
        (place P (M b c) * W b * (place P (M b c))ᴴ)) ≤ 11 * √(k / p) ∧
      ∑ b, ∑ c, defect (pair (disjoint_mem_slots A {⟨t, ht⟩})
        (place P (M b c) * W b * (place P (M b c))ᴴ)) ≤ 4 * u := by
  have hstep : ∀ {j k : ℕ}, j < k → j * p + p ≤ k * p := fun {j k} h => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right p h
  let G : Fin p → Finset (ι ⊕ Fin N) := fun j => slots (runSlots N (T₀ + j * p) (T₀ + j * p + p))
  have hAG : ∀ j, Disjoint (S.map (mem N)) (G j) := fun j => disjoint_mem_slots S _
  have hlt : ∀ (j i : Fin p), T₀ + j * p + i < T₀ + p * p := fun j i => by
    have := hstep j.2
    have := i.2
    omega
  let F : Fin p → Fin p → Finset (ι ⊕ Fin N) := fun j i => slots {⟨T₀ + j * p + i, (hlt j i).trans_le hT⟩}
  have hF : ∀ j i, F j i ⊆ G j := fun j i => slots_mono (singleton_subset_iff.mpr (mem_runSlots.mpr
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.2 _⟩))
  have hd : ∀ j, Pairwise fun i i' => Disjoint (F j i) (F j i') := fun j i i' h => by
    refine disjoint_slots (disjoint_singleton.mpr fun h1 => h (Fin.ext ?_))
    have := congrArg Fin.val h1
    simp only at this
    omega
  have hGsub : ∀ j, G j ⊆ slots (runSlots N T₀ (T₀ + p * p)) := fun j => slots_mono fun r hr => by
    rw [mem_runSlots] at hr ⊢
    have := hstep j.2
    omega
  have huniv : univ.biUnion G = slots (runSlots N T₀ (T₀ + p * p)) := by
    ext a
    rw [mem_biUnion]
    constructor
    · rintro ⟨j, -, ha⟩
      exact hGsub j ha
    · intro ha
      obtain ⟨r, hr, rfl⟩ := mem_map.mp ha
      rw [mem_runSlots] at hr
      have h3 : ((r : ℕ) - T₀) / p < p := by
        rw [Nat.div_lt_iff_lt_mul hp]; omega
      refine ⟨⟨((r : ℕ) - T₀) / p, h3⟩, mem_univ _, mem_slots.mpr (mem_runSlots.mpr ?_)⟩
      have h4 := Nat.div_add_mod' ((r : ℕ) - T₀) p
      have h5 := Nat.mod_lt ((r : ℕ) - T₀) hp
      exact ⟨by simp only; omega, by simp only; omega⟩
  obtain ⟨j, i, γ, _, M, hM, h⟩ := family_receivers hρ hW h1 hp G hAG F hF hd (k := k) (by rwa [huniv])
  have hP : Before (T₀ + j * p) (ManyReceivers.firstBatches G j) := by
    intro a ha
    obtain ⟨l, hl, ha⟩ := mem_biUnion.mp ha
    rw [mem_filter] at hl
    obtain ⟨r, hr, rfl⟩ := mem_map.mp ha
    rw [mem_runSlots] at hr
    have := hstep hl.2
    exact ⟨r, by omega, rfl⟩
  have hPsub : ManyReceivers.firstBatches G j ⊆ slots (runSlots N T₀ (T₀ + p * p)) := by
    intro a ha
    obtain ⟨l, -, ha⟩ := mem_biUnion.mp ha
    exact hGsub l ha
  refine ⟨T₀ + j * p + i, (hlt j i).trans_le hT, by omega, hlt j i, ManyReceivers.firstBatches G j,
    hP.mono (Nat.le_add_right _ _), γ, inferInstance, M, hM, h, ?_⟩
  have h2 : ∀ b, ∑ c, defect (pair (disjoint_mem_slots A {⟨T₀ + j * p + i, (hlt j i).trans_le hT⟩})
      (place _ (M b c) * W b * (place _ (M b c))ᴴ)) ≤
        4 * defect (pair (disjoint_mem_slots A (runSlots N T₀ (T₀ + p * p))) (W b)) := fun b =>
    sum_defect_conj_le (hW b) (disjoint_mem_slots A (runSlots N T₀ (T₀ + p * p))) hPsub
      ((hF j i).trans (hGsub j)) (hP.disjoint_slot (Nat.le_add_right _ _)).symm (hM b)
  refine (sum_le_sum fun b _ => h2 b).trans ?_
  rw [← mul_sum]
  linarith

/-- **Two scales, for an ensemble of memories.** -/
theorem two_ensemble (hσ : IsDensity σ) (hV : Vᴴ * V = 1)
    (hl : matPtrace2 (V * marg Q σ * Vᴴ) = marg Q σ) (hS : S ⊆ Q) (hA : A ⊆ S)
    {V₁ : Matrix (Part R (Q \ S) × E) (Part R (Q \ S)) ℂ} (hV₁ : V₁ᴴ * V₁ = 1) {e₁ : ℝ}
    (he₁ : matHsNorm ((V - idOn sdiff_subset V₁) * rootOf (marg Q σ)) ≤ e₁)
    {V₂ : Matrix (Part R (Q \ A) × E) (Part R (Q \ A)) ℂ} (hV₂ : V₂ᴴ * V₂ = 1) {e₂ : ℝ}
    (he₂ : matHsNorm ((V - idOn sdiff_subset V₂) * rootOf (marg Q σ)) ≤ e₂) {f p : ℕ} (hp : 2 ≤ p)
    (hpf : (p : ℝ) ≤ (f : ℝ) ^ (1 / 10 : ℝ)) {g : ℝ} (hg : 1 + ∑ i ∈ A, Real.log (Fintype.card (R i)) ≤ g)
    (hQ : Real.log (Fintype.card (Part R Q)) ≤ g) (hf : 4 * g ≤ (f : ℝ) ^ (1 / 10 : ℝ))
    (hef₁ : e₁ ≤ (p : ℝ) ^ (-100 : ℝ)) (hef₂ : e₂ ≤ (f : ℝ) ^ (-100 : ℝ)) :
    ∃ (κ : Type) (_ : Fintype κ) (μ : κ → Matrix (Part R Q) (Part R Q) ℂ), (∀ b, (μ b).PosSemidef) ∧
      ∑ b, μ b = marg Q σ ∧
      ∑ b, pptDefect (onPart hS (V * μ b * Vᴴ)) ≤
        16 * √((1 + ∑ i ∈ S \ A, Real.log (Fintype.card (R i))) / p) + 8 * (p : ℝ) ^ (-90 : ℝ) ∧
      ∑ b, defect (onPart (hA.trans hS) (V * μ b * Vᴴ)) ≤ 53 * (f : ℝ) ^ (-(1 / 3) : ℝ) := by
  have he10 : 0 ≤ e₁ := (matHsNorm_nonneg _).trans he₁
  have he20 : 0 ≤ e₂ := (matHsNorm_nonneg _).trans he₂
  have hlA : 0 ≤ ∑ i ∈ A, Real.log (Fintype.card (R i)) := sum_log_card_nonneg A
  have hg1 : 1 ≤ g := by linarith
  obtain ⟨num1, num2⟩ := scale_facts hg1 hf hpf he20 hef₂
  obtain ⟨x₀⟩ := nonempty_emission hσ hV
  obtain ⟨w⟩ := hσ.nonempty
  obtain ⟨N, hN⟩ : ∃ N, N = f ^ 18 * (p * p) := ⟨_, rfl⟩
  let w₀ : Joint (Chain R E N) := fun i => match i with
    | .inl i => w i
    | .inr _ => x₀
  rw [← hN] at num1
  obtain ⟨T₀, hT₀, P, hP, β, _, M, hM, h⟩ := group_stage (w₀ := w₀) hσ hV hl hV₂ he₂ hN hg1
    hQ hf num1
  -- the states of the outcomes of the first measurement
  have hΓ := isDensity_chain (w₀ := w₀) hσ hV (T₀ + p * p)
  let W : β → Matrix (Joint (Chain R E N)) (Joint (Chain R E N)) ℂ := fun b =>
    place P (M b) * chain N V w₀ σ (T₀ + p * p) * (place P (M b))ᴴ
  have hW : ∀ b, (W b).PosSemidef := fun b => conj_psd hΓ.psd (M b)
  have hW1 : ∑ b, ManyReceivers.wt (W b) = 1 := sum_outcomeProb hΓ hM
  have hk1 := sum_info_le hW hW1 (disjoint_mem_slots A _) h
  rw [sum_log_mem] at hk1
  have hk2 : ∑ b, ManyReceivers.info (A.map (mem N)) (slots (runSlots N T₀ (T₀ + p * p))) (W b) ≤ 2 := by
    refine hk1.trans (le_trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) num2)
    linarith
  have hk3 := sum_info_union_le hW hW1 (C := slots (runSlots N T₀ (T₀ + p * p)))
    (show A.map (mem N) ⊆ S.map (mem N) from map_subset_map.mpr hA)
  rw [← map_sdiff, sum_log_mem] at hk3
  set l := ∑ i ∈ S \ A, Real.log (Fintype.card (R i))
  have hl0 : 0 ≤ l := sum_log_card_nonneg _
  obtain ⟨t, ht, ht1, ht2, P₂, hP₂, γ, _, M₂, hM₂, k1, k2⟩ := batch_stage hΓ hW hW1 (by omega) hT₀ h
    (hk3.trans (add_le_add_left hk2 _))
  -- one measurement
  have hPt : Before t (P ∪ P₂) := by
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · exact hP.mono ht1 a ha
    · exact hP₂ a ha
  let O : β × γ → Matrix (Part (Chain R E N) (P ∪ P₂)) (Part (Chain R E N) (P ∪ P₂)) ℂ := fun q =>
    placeSub subset_union_right (M₂ q.1 q.2) * placeSub subset_union_left (M q.1)
  have hO : ∑ q, (O q)ᴴ * O q = 1 := sum_combine hM hM₂
  have hOW : ∀ q : β × γ, place (P ∪ P₂) (O q) * chain N V w₀ σ (T₀ + p * p) * (place (P ∪ P₂) (O q))ᴴ =
      place P₂ (M₂ q.1 q.2) * W q.1 * (place P₂ (M₂ q.1 q.2))ᴴ := fun q => place_combine _ _ _
  have hYt : Before (t + 1) (slots {⟨t, ht⟩} : Finset (ι ⊕ Fin N)) := before_slots fun r hr => by
    rw [mem_singleton.mp hr]; exact Nat.lt_succ_self t
  have m1 := sum_pptDefect_transfer (w₀ := w₀) hσ hV hl hV₁ he₁ (show t + 1 ≤ T₀ + p * p from ht2)
    (hPt.mono (Nat.le_succ t)) hYt (hPt.disjoint_slot le_rfl) (disjoint_mem_slots S {⟨t, ht⟩}) hO
  have m2 := sum_defect_transfer (w₀ := w₀) hσ hV hl hV₂ he₂ (show t + 1 ≤ T₀ + p * p from ht2)
    (hPt.mono (Nat.le_succ t)) hYt (hPt.disjoint_slot le_rfl) (disjoint_mem_slots A {⟨t, ht⟩}) hO
  simp only [hOW] at m1 m2
  rw [Fintype.sum_prod_type (f := fun q : β × γ => pptDefect (pair (disjoint_mem_slots S {⟨t, ht⟩})
    (place P₂ (M₂ q.1 q.2) * W q.1 * (place P₂ (M₂ q.1 q.2))ᴴ)))] at m1
  rw [Fintype.sum_prod_type (f := fun q : β × γ => defect (pair (disjoint_mem_slots A {⟨t, ht⟩})
    (place P₂ (M₂ q.1 q.2) * W q.1 * (place P₂ (M₂ q.1 q.2))ᴴ)))] at m2
  have hdis : Disjoint (P ∪ P₂) (Q.map (mem N) ∪ slots {⟨t, ht⟩}) :=
    disjoint_union_right.mpr ⟨(hPt.disjoint_mem Q).symm, hPt.disjoint_slot le_rfl⟩
  have c1 : (((T₀ + p * p - (t + 1) : ℕ)) : ℝ) ≤ ((p * p : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  have c2 : (((T₀ + p * p - (t + 1) : ℕ)) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
  refine ⟨β × γ, inferInstance, fun q => condMem V w₀ σ t (O q), fun q => condMem_posSemidef hσ hV _ _,
    sum_condMem hl (hPt.disjoint_mem Q) t hO, ?_, ?_⟩
  · rw [← sum_congr rfl fun q _ => pptDefect_chain hS ht hdis (O q)]
    have m3 : 8 * e₁ * ((T₀ + p * p - (t + 1) : ℕ) : ℝ) ≤ 8 * e₁ * ((p * p : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left c1 (by positivity)
    have m4 := score_facts (l := l) hp hef₁
    linarith
  · rw [← sum_congr rfl fun q _ => defect_chain (hA.trans hS) ht hdis (O q)]
    have m3 : 8 * e₂ * ((T₀ + p * p - (t + 1) : ℕ) : ℝ) ≤ 8 * e₂ * (N : ℝ) :=
      mul_le_mul_of_nonneg_left c2 (by positivity)
    linarith

end SecondStage

/-! ### Recovering the exterior: Eqs. (210) and (211) -/

section Recover
open StripBounds TestsToTrace Filter
open scoped Topology
variable {R₀ R₁ A B C κ : Type} [Fintype R₀] [Fintype R₁] [Fintype A] [Fintype B] [Fintype C]
  [Fintype κ] [DecidableEq R₀] [DecidableEq R₁] [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- The recovery bound for faithful states. The channel recovers `C` from the conditioner `A`, before the
measurement of `R₁`, and it sends conditional products to products. -/
theorem recover_faithful {ω : State ((R₀ × R₁) × A × B × C)} (hp : ω.Faithful) {E : κ → Gibbs.Op R₁}
    (hE : IsPOVM E) :
    ∑ z, defect (partRC (recorded ω.mat (E z))) ≤ ∑ z, defect (partRA (recorded ω.mat (E z))) +
      28 * √(conditional (ω.relabel (Equiv.prodAssoc (R₀ × R₁) A (B × C)))) := by
  letI : Nonempty R₀ := (nonempty_state ω).map fun i => i.1.1
  letI : Nonempty A := (nonempty_state ω).map fun i => i.2.1
  letI : Nonempty C := (nonempty_state ω).map fun i => i.2.2.2
  obtain ⟨t, -, h1, -⟩ := strip_good_time_one (turned ω)
  rw [conditional_turned] at h1
  set c := conditional (ω.relabel (Equiv.prodAssoc (R₀ × R₁) A (B × C)))
  have hΩ : (core ω).Faithful := faithful_relabel (faithful_right hp) _
  set J := recoverChoi (core ω) t
  have hJ : J.PosSemidef := recoverChoi_psd _ _
  have hJ1 : matPtrace2 J = 1 := recoverChoi_trace hΩ t
  have h2 : trNorm (partRC ω.mat - link (partRA ω.mat) J) ≤ 14 * √c := by
    refine (recovery_error ω t).trans ?_
    linarith
  have hrec : ∀ z, (recorded ω.mat (E z)).PosSemidef := fun z => recorded_psd ω.psd (hE.1 z)
  have h3 : ∀ z, defect (partRC (recorded ω.mat (E z))) ≤
      2 * trNorm (partRC (recorded ω.mat (E z)) - link (partRA (recorded ω.mat (E z))) J) +
        defect (partRA (recorded ω.mat (E z))) := fun z => by
    have hX := partRA_psd (hrec z)
    refine (defect_le hX (partRC_psd (hrec z)) (part_marginal _) hJ).trans (add_le_add_right ?_ _)
    exact link_contract (channels_sub hJ hJ1) hX.1 (prodMarg_psd hX).1
  have hh : (partRC ω.mat - link (partRA ω.mat) J).IsHermitian :=
    (partRC_psd ω.psd).1.sub (link_pos (partRA_psd ω.psd) hJ).1
  have h4 : ∑ z, trNorm (partRC (recorded ω.mat (E z)) - link (partRA (recorded ω.mat (E z))) J) ≤
      14 * √c := by
    refine le_trans (le_of_eq ?_) ((recorded_contract hE hh).trans h2)
    refine sum_congr rfl fun z _ => ?_
    rw [recorded_partRC, recorded_partRA, recorded_link, recorded_sub]
  refine (sum_le_sum fun z _ => h3 z).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  linarith

/-- The recovery bound for every state, as a limit of faithful ones. -/
theorem recover_all (ω : State ((R₀ × R₁) × A × B × C)) {E : κ → Gibbs.Op R₁} (hE : IsPOVM E) :
    ∑ z, defect (partRC (recorded ω.mat (E z))) ≤ ∑ z, defect (partRA (recorded ω.mat (E z))) +
      28 * √(conditional (ω.relabel (Equiv.prodAssoc (R₀ × R₁) A (B × C)))) := by
  letI : Nonempty R₀ := (nonempty_state ω).map fun i => i.1.1
  letI : Nonempty R₁ := (nonempty_state ω).map fun i => i.1.2
  letI : Nonempty A := (nonempty_state ω).map fun i => i.2.1
  letI : Nonempty B := (nonempty_state ω).map fun i => i.2.2.1
  letI : Nonempty C := (nonempty_state ω).map fun i => i.2.2.2
  have hc : Tendsto (fun n => conditional ((regular ω n).relabel (Equiv.prodAssoc (R₀ × R₁) A (B × C)))) atTop
      (𝓝 (conditional (ω.relabel (Equiv.prodAssoc (R₀ × R₁) A (B × C))))) := by
    refine (regular_conditional _).congr fun n => ?_
    exact (conditional_eq_of_mat (regular_rename ω _ n)).symm
  have hlim : ∀ z, Tendsto (fun n => defect (partRC (recorded (regular ω n).mat (E z)))) atTop
      (𝓝 (defect (partRC (recorded ω.mat (E z))))) := fun z =>
    (defect_tendsto (((recorded_cont (E z)).2.tendsto _).comp (regular_matrix ω))
      (fun n => partRC_psd (recorded_psd (regular ω n).psd (hE.1 z)))
      (partRC_psd (recorded_psd ω.psd (hE.1 z)))).1
  have hlim' : ∀ z, Tendsto (fun n => defect (partRA (recorded (regular ω n).mat (E z)))) atTop
      (𝓝 (defect (partRA (recorded ω.mat (E z))))) := fun z =>
    (defect_tendsto (((recorded_cont (E z)).1.tendsto _).comp (regular_matrix ω))
      (fun n => partRA_psd (recorded_psd (regular ω n).psd (hE.1 z)))
      (partRA_psd (recorded_psd ω.psd (hE.1 z)))).1
  exact le_of_tendsto_of_tendsto' (tendsto_finset_sum _ fun z _ => hlim z)
    ((tendsto_finset_sum _ fun z _ => hlim' z).add (hc.sqrt.const_mul 28))
    fun n => recover_faithful (regular_faithful ω n) hE

end Recover

section Regions
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] [Fintype κ] {A P Y Z a C : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ}

/-- **The recovery principle of Section 10.5.** The reference consists of `A` and `P`, and `P` is measured. If
`I(A P : Z | Y)` is small, then the mean trace defect of `A` with `Z` is almost bounded by the one with the
conditioner `Y`. -/
theorem recovery_regions (hρ : IsDensity ρ) (hAP : Disjoint A P) (hAY : Disjoint A Y) (hAZ : Disjoint A Z)
    (hPY : Disjoint P Y) (hPZ : Disjoint P Z) (hYZ : Disjoint Y Z)
    {E : κ → Matrix (Part R P) (Part R P) ℂ} (hE : IsPOVM E) {v : ℝ} (h : cmi ρ (A ∪ P) Z Y ≤ v) :
    ∑ z, defect (pair hAZ (ρ * place P (E z))) ≤ ∑ z, defect (pair hAY (ρ * place P (E z))) +
      28 * √v := by
  obtain ⟨ω, k1, -, -, k6⟩ := exists_regions_state (G := ∅) hρ hAP hAY (disjoint_empty_right A) hAZ hPY
    (disjoint_empty_right P) hPZ (disjoint_empty_right Y) hYZ (disjoint_empty_left Z)
  have key := recover_all ω hE
  rw [k1, empty_union] at key
  simp only [(k6 _).1, (k6 _).2] at key
  exact key.trans (add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num)) _)

/-- In a state with a small trace defect between `a ∪ A` and `C` the information `I(a : C | A)` is small. Only
the dimension of `a` enters. -/
theorem cmi_le_of_traceDefect (hρ : IsDensity ρ) (haA : Disjoint a A) (hd : Disjoint (a ∪ A) C) {u : ℝ}
    (hu : traceDefect ρ (a ∪ A) C / 2 ≤ u) :
    cmi ρ a C A ≤ 2 * (1 + ∑ i ∈ a, Real.log (Fintype.card (R i))) * √u := by
  have hAC : Disjoint A C := hd.mono_left subset_union_right
  let e : Part R a × (Part R A × Part R C) ≃ Part R (a ∪ A) × Part R C :=
    (Equiv.prodAssoc _ _ _).symm.trans ((join haA rfl).prodCongr (Equiv.refl _))
  have h1 := (hρ.pair hd).submatrix e
  have h2 := ((hρ.marg (a ∪ A)).kronecker (hρ.marg C)).submatrix e
  have h := condEnt_continuity h1 h2 (u := u) (by
    have h3 : (pair hd ρ).submatrix e e - (marg (a ∪ A) ρ ⊗ₖ marg C ρ).submatrix e e =
        (pair hd ρ - marg (a ∪ A) ρ ⊗ₖ marg C ρ).submatrix e e := rfl
    rwa [h3, Reg.trNorm_submatrix, ← traceDefect_eq hd])
  have e1 : matPtrace1 ((pair hd ρ).submatrix e e) = pair hAC ρ := by
    ext ⟨x, y⟩ ⟨x', y'⟩
    have hZ : Disjoint A (a ∪ C) := disjoint_union_right.mpr ⟨haA.symm, hAC⟩
    have hd1 : Disjoint a (A ∪ C) :=
      disjoint_union_right.mpr ⟨haA, hd.mono_left subset_union_left⟩
    have h3 := congrFun (congrFun (matPtrace1_marg hd1 rfl ρ) (join hAC rfl (x, y))) (join hAC rfl (x', y'))
    refine Eq.trans ?_ h3
    refine sum_congr rfl fun s _ => ?_
    have k : ∀ (x : Part R A) (y : Part R C) (i : ι) (hi : i ∈ a ∪ A ∪ C) (hi' : i ∈ a ∪ (A ∪ C)),
        join hd rfl (join haA rfl (s, x), y) ⟨i, hi⟩ = join hd1 rfl (s, join hAC rfl (x, y)) ⟨i, hi'⟩ := by
      intro x y i hi hi'
      rcases mem_union.mp hi with h | h
      · rw [join_apply_left _ _ _ _ h]
        rcases mem_union.mp h with h' | h'
        · rw [join_apply_left _ _ _ _ h', join_apply_left _ _ _ _ h']
        · rw [join_apply_right _ _ _ _ h', join_apply_right _ _ _ _ (mem_union_left _ h'),
            join_apply_left _ _ _ _ h']
      · rw [join_apply_right _ _ _ _ h, join_apply_right _ _ _ _ (mem_union_right _ h),
          join_apply_right _ _ _ _ h]
    exact marg_congr (union_assoc a A C) ρ (k x y) (k x' y')
  have e2 : matPtrace1 ((marg (a ∪ A) ρ ⊗ₖ marg C ρ).submatrix e e) = marg A ρ ⊗ₖ marg C ρ := by
    ext ⟨x, y⟩ ⟨x', y'⟩
    have h3 := congrFun (congrFun (matPtrace1_marg haA rfl ρ) x) x'
    rw [kroneckerMap_apply, ← h3]
    simp only [matPtrace1, sum_mul]
    rfl
  rw [e1, e2, ent_submatrix, ent_submatrix, ent_pair, ent_pair, ent_kronecker (hρ.marg _) (hρ.marg C),
    ent_kronecker (hρ.marg A) (hρ.marg C), log_card_part hρ] at h
  have h4 := (abs_le.mp h).1
  rw [cmi]
  change -_ ≤ H ρ (a ∪ A ∪ C) - H ρ (A ∪ C) - (H ρ (a ∪ A) + H ρ C - (H ρ A + H ρ C)) at h4
  linarith

/-- The chain rule at the end of Section 10.5, for the mean over the outcomes of a measurement: the
information of `a ∪ A` with `C` is that of `A`, plus an error that contains the dimension of `a` only. -/
theorem sum_outcome_union_le {D : Finset ι} (hρ : IsDensity ρ) {M : κ → Matrix (Part R D) (Part R D) ℂ}
    (hM : ∑ q, (M q)ᴴ * M q = 1) (haA : Disjoint a A) (hd : Disjoint (a ∪ A) C) {u : ℝ}
    (hu : ∑ q, defect (pair hd (place D (M q) * ρ * (place D (M q))ᴴ)) ≤ u) :
    ∑ q, outcomeProb D M q ρ * mi (outcomeState D M q ρ) (a ∪ A) C ≤
      ∑ q, outcomeProb D M q ρ * mi (outcomeState D M q ρ) A C +
        2 * (1 + ∑ i ∈ a, Real.log (Fintype.card (R i))) * √(u / 2) := by
  set l := ∑ i ∈ a, Real.log (Fintype.card (R i))
  have hl : 0 ≤ l := sum_log_card_nonneg a
  have h1 : ∀ q, outcomeProb D M q ρ * mi (outcomeState D M q ρ) (a ∪ A) C ≤
      outcomeProb D M q ρ * mi (outcomeState D M q ρ) A C +
        2 * (1 + l) * (outcomeProb D M q ρ * √(traceDefect (outcomeState D M q ρ) (a ∪ A) C / 2)) := by
    intro q
    by_cases h : outcomeProb D M q ρ = 0
    · rw [h]; simp
    · have h2 := isDensity_outcomeState hρ h
      have h3 := cmi_le_of_traceDefect h2 haA hd le_rfl
      have h4 := mul_le_mul_of_nonneg_left h3 (outcomeProb_nonneg hρ M q)
      rw [union_comm a A, mi_chain_left, mul_add, ← union_comm a A]
      linarith
  refine (sum_le_sum fun q _ => h1 q).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
  refine (ManyReceivers.sum_mul_sqrt_le (outcomeProb_nonneg hρ M) (sum_outcomeProb hρ hM) fun q _ =>
    div_nonneg (traceDefect_nonneg _ _ _) zero_le_two).trans (Real.sqrt_le_sqrt ?_)
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hu zero_le_two)
  rw [sum_div]
  exact sum_congr rfl fun q _ => by rw [defect_outcome hρ M hd, mul_div_assoc]

end Regions

/-- The errors of Lemma 11 and of the recovery step in Eq. (212). -/
theorem belt_error {v L : ℝ} (hv : 0 < v) (hv1 : v ≤ 1 / 4) (hL : 0 ≤ L) :
    17000 * ((2 * v) ^ (1 / 4 : ℝ) * √(1 + Real.log ((1 + L) / (2 * v)))) + 28 * √v ≤
      20300 * (v ^ (1 / 4 : ℝ) * √(1 + Real.log ((1 + L) / v))) := by
  have hx : 1 ≤ (1 + L) / v := by rw [le_div_iff₀ hv]; linarith
  have h1 : 1 ≤ √(1 + Real.log ((1 + L) / v)) := by
    rw [Real.one_le_sqrt]; linarith [Real.log_nonneg hx]
  have h2 : √(1 + Real.log ((1 + L) / (2 * v))) ≤ √(1 + Real.log ((1 + L) / v)) := by
    refine Real.sqrt_le_sqrt (add_le_add_right (Real.log_le_log (by positivity) ?_) _)
    exact div_le_div_of_nonneg_left (by positivity) hv (by linarith)
  have h3 : (2 * v) ^ (1 / 4 : ℝ) ≤ 1.19 * v ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hv.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hv.le _)
    have h4 : (2 : ℝ) ≤ 1.19 ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (1.19 ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) h4 (by norm_num)
      _ = 1.19 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  have h5 : √v ≤ v ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hv (by linarith) (by norm_num)
  have h0 : 0 ≤ v ^ (1 / 4 : ℝ) := Real.rpow_nonneg hv.le _
  set s := √(1 + Real.log ((1 + L) / v))
  have h6 : (2 * v) ^ (1 / 4 : ℝ) * √(1 + Real.log ((1 + L) / (2 * v))) ≤ 1.19 * v ^ (1 / 4 : ℝ) * s :=
    mul_le_mul h3 h2 (Real.sqrt_nonneg _) (by positivity)
  have h7 : √v ≤ v ^ (1 / 4 : ℝ) * s := h5.trans (le_mul_of_one_le_right h0 h1)
  have h8 : 0 ≤ v ^ (1 / 4 : ℝ) * s := by positivity
  linarith

section Belts
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] [Fintype κ] {A P B₁ B₂ B₃ Z : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ}

/-- **Eq. (212) for an arbitrary measurement.** The reference is `A`, and `P` is measured. The regions `B₁`,
`B₂`, `B₃` are successive conditioners before the exterior `Z`. The mean trace defect of `A` with `Z` is at
most the mean score of the bounded tests for `A` and `B₁`, plus an error from the three conditional
informations of Eq. (209). -/
theorem belts (hρ : IsDensity ρ) (hAP : Disjoint A P) (hA₁ : Disjoint A B₁) (hA₂ : Disjoint A B₂)
    (hA₃ : Disjoint A B₃) (hAZ : Disjoint A Z) (hP₁ : Disjoint P B₁) (hP₂ : Disjoint P B₂)
    (hP₃ : Disjoint P B₃) (hPZ : Disjoint P Z) (h₁₂ : Disjoint B₁ B₂) (h₁₃ : Disjoint B₁ B₃)
    (h₂₃ : Disjoint B₂ B₃) (h₃Z : Disjoint B₃ Z) {M : κ → Matrix (Part R P) (Part R P) ℂ}
    (hM : ∑ h, (M h)ᴴ * M h = 1) {v L : ℝ} (hv : 0 < v) (hv1 : v ≤ 1 / 4)
    (hL : ∑ i ∈ B₂, Real.log (Fintype.card (R i)) ≤ L) (h1 : cmi ρ (A ∪ P) (B₂ ∪ B₃) B₁ ≤ v)
    (h2 : cmi ρ B₁ B₃ B₂ ≤ v) (h3 : cmi ρ (A ∪ P) Z B₃ ≤ v) :
    ∑ h, defect (pair hAZ (place P (M h) * ρ * (place P (M h))ᴴ)) ≤
      ∑ h, pptDefect (pair hA₁ (place P (M h) * ρ * (place P (M h))ᴴ)) +
        20300 * (v ^ (1 / 4 : ℝ) * √(1 + Real.log ((1 + L) / v))) := by
  have hE := ManyReceivers.isPOVM_kraus hM
  have hr : Real.log (marg B₂ ρ).rank ≤ L := by
    refine le_trans ?_ hL
    rw [← log_card_part hρ]
    rcases Nat.eq_zero_or_pos (marg B₂ ρ).rank with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (Nat.cast_pos.mpr h) (Nat.cast_le.mpr (Matrix.rank_le_card_width _))
  have k1 := tests_to_trace_regions hρ hAP hA₁ hA₂ hA₃ hP₁ hP₂ hP₃ h₁₂ h₁₃ h₂₃ hE (v := 2 * v) (L := L)
    (by linarith) (by linarith) (by linarith) hr
  have k2 := recovery_regions hρ hAP hA₃ hAZ hP₃ hPZ h₃Z hE h3
  have c1 : ∀ h, pair hAZ (place P (M h) * ρ * (place P (M h))ᴴ) = pair hAZ (ρ * place P ((M h)ᴴ * M h)) :=
    fun h => ManyReceivers.pair_conj hAZ (disjoint_union_left.mpr ⟨hAP, hPZ.symm⟩) ρ (M h)
  have c2 : ∀ h, pair hA₁ (place P (M h) * ρ * (place P (M h))ᴴ) = pair hA₁ (ρ * place P ((M h)ᴴ * M h)) :=
    fun h => ManyReceivers.pair_conj hA₁ (disjoint_union_left.mpr ⟨hAP, hP₁.symm⟩) ρ (M h)
  have hL0 : 0 ≤ L := (sum_log_card_nonneg B₂).trans hL
  simp only [c1, c2]
  linarith [belt_error hv hv1 hL0]

end Belts

/-- The score of the bounded tests, for the normalized states of the outcomes. -/
theorem pptDefect_outcome {ι κ : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (R i)] {A C D : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ} (hρ : IsDensity ρ)
    (M : κ → Matrix (Part R D) (Part R D) ℂ) (hd : Disjoint A C) (a : κ) :
    pptDefect (pair hd (place D (M a) * ρ * (place D (M a))ᴴ)) =
      outcomeProb D M a ρ * pptDefect (pair hd (outcomeState D M a ρ)) :=
  ManyReceivers.pair_smul_defect (conj_psd hρ.psd (M a)) hd

section Exterior
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] [Fintype κ] {A a S P B₁ B₂ B₃ C Z : Finset ι}
  {ρ : Matrix (Joint R) (Joint R) ℂ}

/-- **Section 10.5 for an arbitrary measurement.** The reference is `S = a ∪ A`, and `P` is measured. The
measurement has a small mean score `s` for `S` and the first belt, and `A` has mean information at most `i`
with the exterior `C`. -/
theorem exterior_bounds (hρ : IsDensity ρ) (haA : Disjoint a A) (hS : a ∪ A = S) (hSP : Disjoint S P)
    (hSC : Disjoint S C) (hPC : Disjoint P C) (h₁C : B₁ ⊆ C) (h₂C : B₂ ⊆ C) (h₃C : B₃ ⊆ C) (hZC : Z ⊆ C)
    (h₁₂ : Disjoint B₁ B₂) (h₁₃ : Disjoint B₁ B₃) (h₂₃ : Disjoint B₂ B₃) (h₃Z : Disjoint B₃ Z)
    {M : κ → Matrix (Part R P) (Part R P) ℂ} (hM : ∑ h, (M h)ᴴ * M h = 1) {v L s i : ℝ} (hv : 0 < v)
    (hv1 : v ≤ 1 / 4) (hL : ∑ j ∈ B₂, Real.log (Fintype.card (R j)) ≤ L)
    (h1 : cmi ρ (S ∪ P) (B₂ ∪ B₃) B₁ ≤ v) (h2 : cmi ρ B₁ B₃ B₂ ≤ v) (h3 : cmi ρ (S ∪ P) Z B₃ ≤ v)
    (hs : ∑ h, pptDefect (pair hSC (place P (M h) * ρ * (place P (M h))ᴴ)) ≤ s)
    (hi : ∑ h, outcomeProb P M h ρ * mi (outcomeState P M h ρ) A C ≤ i) :
    ∑ h, outcomeProb P M h ρ * traceDefect (outcomeState P M h ρ) S Z ≤
        s + 20300 * (v ^ (1 / 4 : ℝ) * √(1 + Real.log ((1 + L) / v))) ∧
      ∑ h, outcomeProb P M h ρ * mi (outcomeState P M h ρ) S Z ≤
        i + 2 * (1 + ∑ j ∈ a, Real.log (Fintype.card (R j))) *
          √((s + 20300 * (v ^ (1 / 4 : ℝ) * √(1 + Real.log ((1 + L) / v)))) / 2) ∧
      ∑ h, outcomeProb P M h ρ * mi (outcomeState P M h ρ) A Z ≤ i := by
  subst hS
  have hAC : Disjoint A C := hSC.mono_left subset_union_right
  have k1 := belts hρ hSP (hSC.mono_right h₁C) (hSC.mono_right h₂C) (hSC.mono_right h₃C)
    (hSC.mono_right hZC) (hPC.mono_right h₁C) (hPC.mono_right h₂C) (hPC.mono_right h₃C)
    (hPC.mono_right hZC) h₁₂ h₁₃ h₂₃ h₃Z hM hv hv1 hL h1 h2 h3
  have k2 : ∑ h, pptDefect (pair (hSC.mono_right h₁C) (place P (M h) * ρ * (place P (M h))ᴴ)) ≤ s :=
    (sum_le_sum fun h _ => pptDefect_mono hSC (Subset.refl _) h₁C _).trans hs
  have k3 := k1.trans (add_le_add_left k2 _)
  have k4 : ∑ h, outcomeProb P M h ρ * mi (outcomeState P M h ρ) A Z ≤ i := by
    refine le_trans (sum_le_sum fun h _ => ?_) hi
    by_cases h0 : outcomeProb P M h ρ = 0
    · rw [h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (mi_mono (isDensity_outcomeState hρ h0) hAC (Subset.refl _) hZC)
        (outcomeProb_nonneg hρ M h)
  refine ⟨?_, ?_, k4⟩
  · refine le_trans (le_of_eq (sum_congr rfl fun h _ => ?_)) k3
    exact (defect_outcome hρ M (hSC.mono_right hZC) h).symm
  · have k5 := sum_outcome_union_le hρ hM haA (hSC.mono_right hZC) k3
    linarith

end Exterior

/-- The numbers in Eq. (213). -/
theorem exterior_error {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    √((16 * x + 8 * y + 20300 * t) / 2) ≤ 101 * √(x + y + t) := by
  rw [show (101 : ℝ) = √(101 ^ 2) by rw [Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by linarith)

end CopyMeasurement

/-! ### Two scales -/

section TwoScales
open Reg PairedInformation EarlierEmissions CopyMeasurement
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {Q R₁ A : Finset ι} {σ : Matrix (Joint R) (Joint R) ℂ}

/-- Two scales for the canonical vector, with sums over the unnormalized states. -/
theorem CopyMeasurement.two_scales (hσ : IsDensity σ) (hR : R₁ ⊆ Q) (hA : A ⊆ R₁) {f p : ℕ} (hp : 2 ≤ p)
    (hpf : (p : ℝ) ≤ (f : ℝ) ^ (1 / 10 : ℝ))
    (hf : 4 * (1 + ∑ i, Real.log (Fintype.card (R i))) ≤ (f : ℝ) ^ (1 / 10 : ℝ))
    {V₁ : Matrix (Part R (Q \ R₁) × (Part R Qᶜ × Part R Qᶜ)) (Part R (Q \ R₁)) ℂ} (hV₁ : V₁ᴴ * V₁ = 1)
    (he₁ : vnorm (vecJoint (rootOf σ) - asVector Q (idOn sdiff_subset V₁ * rootOf (marg Q σ))) ≤
      (p : ℝ) ^ (-100 : ℝ))
    {V₂ : Matrix (Part R (Q \ A) × (Part R Qᶜ × Part R Qᶜ)) (Part R (Q \ A)) ℂ} (hV₂ : V₂ᴴ * V₂ = 1)
    (he₂ : vnorm (vecJoint (rootOf σ) - asVector Q (idOn sdiff_subset V₂ * rootOf (marg Q σ))) ≤
      (f : ℝ) ^ (-100 : ℝ)) :
    ∃ (n : ℕ) (M : Fin n → Matrix (Part (Doubled R) (copy Q)) (Part (Doubled R) (copy Q)) ℂ),
      ∑ h, (M h)ᴴ * M h = 1 ∧
      ∑ h, pptDefect (pair ((disjoint_orig_both Q).mono_left (orig_mono hR))
          (place (copy Q) (M h) * ket (vecJoint (rootOf σ)) * (place (copy Q) (M h))ᴴ)) ≤
        16 * √((1 + ∑ i ∈ R₁ \ A, Real.log (Fintype.card (R i))) / p) + 8 * (p : ℝ) ^ (-90 : ℝ) ∧
      ∑ h, defect (pair ((disjoint_orig_both Q).mono_left (orig_mono (hA.trans hR)))
          (place (copy Q) (M h) * ket (vecJoint (rootOf σ)) * (place (copy Q) (M h))ᴴ)) ≤
        53 * (f : ℝ) ^ (-(1 / 3) : ℝ) := by
  obtain ⟨w₀⟩ := hσ.nonempty
  have hlA : ∑ i ∈ A, Real.log (Fintype.card (R i)) ≤ ∑ i, Real.log (Fintype.card (R i)) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ => log_card_nonneg i
  have hl := log_card_part_le hσ Q
  have h1 := iso_isometry hσ Q (Qᶜ.restrict w₀)
  have h2 := iso_memory hσ Q (Qᶜ.restrict w₀)
  rw [← hs_error hσ (Qᶜ.restrict w₀)] at he₁ he₂
  obtain ⟨κ, _, μ, hμ, h3, h4, h5⟩ := two_ensemble hσ h1 h2 hR hA hV₁ he₁ hV₂ he₂ hp hpf
    (g := 1 + ∑ i, Real.log (Fintype.card (R i))) (by linarith) (by linarith) hf le_rfl le_rfl
  obtain ⟨n, M, hM, h6⟩ := exists_copy_measurement hσ Q (Qᶜ.restrict w₀) hμ h3
  exact ⟨n, M, hM, (h6 R₁ hR).2.trans_le h4, (h6 A (hA.trans hR)).1.trans_le h5⟩

theorem CopyMeasurement.sum_log_orig_le (A : Finset ι) :
    ∑ q ∈ orig A, Real.log (Fintype.card (Doubled R q)) ≤ ∑ i, Real.log (Fintype.card (R i)) := by
  rw [orig, sum_map]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ => log_card_nonneg i

/-- **Proposition 7 with two scales, Eq. (206).** Let `A ⊆ R₁ ⊆ Q`, and let the sample counts `p`, `f` and
the vector errors satisfy Eq. (205): `2 ≤ p ≤ f^{1/10}`, `4 (1 + L) ≤ f^{1/10}`, `e_{R₁} ≤ p^{-100}` and
`e_A ≤ f^{-100}`. Then one finite measurement `M` of the copy of `Q` satisfies three bounds in the mean over
its outcomes. The score of the bounded tests for `R₁` and any region `B` of the paired complement, for
example `orig B₁`, is at most `16 √((1 + log dim (R₁ \ A)) / p) + 8 p^{-90}`. The trace defect of `A` with
the paired complement is at most `53 f^{-1/3}`, and the mutual information at most `11 (1 + L) f^{-1/6}`. -/
theorem copy_measurement_two_scales (hσ : IsDensity σ) (hR : R₁ ⊆ Q) (hA : A ⊆ R₁) {f p : ℕ} (hp : 2 ≤ p)
    (hpf : (p : ℝ) ≤ (f : ℝ) ^ (1 / 10 : ℝ))
    (hf : 4 * (1 + ∑ i, Real.log (Fintype.card (R i))) ≤ (f : ℝ) ^ (1 / 10 : ℝ))
    {V₁ : Matrix (Part R (Q \ R₁) × (Part R Qᶜ × Part R Qᶜ)) (Part R (Q \ R₁)) ℂ} (hV₁ : V₁ᴴ * V₁ = 1)
    (he₁ : vnorm (vecJoint (rootOf σ) - asVector Q (idOn sdiff_subset V₁ * rootOf (marg Q σ))) ≤
      (p : ℝ) ^ (-100 : ℝ))
    {V₂ : Matrix (Part R (Q \ A) × (Part R Qᶜ × Part R Qᶜ)) (Part R (Q \ A)) ℂ} (hV₂ : V₂ᴴ * V₂ = 1)
    (he₂ : vnorm (vecJoint (rootOf σ) - asVector Q (idOn sdiff_subset V₂ * rootOf (marg Q σ))) ≤
      (f : ℝ) ^ (-100 : ℝ)) :
    ∃ (n : ℕ) (M : Fin n → Matrix (Part (Doubled R) (copy Q)) (Part (Doubled R) (copy Q)) ℂ),
      ∑ h, (M h)ᴴ * M h = 1 ∧
      (∀ (B : Finset (ι × Bool)) (_ : B ⊆ both Qᶜ) (hd : Disjoint (orig R₁) B),
        ∑ h, outcomeProb (copy Q) M h (ket (vecJoint (rootOf σ))) *
            pptDefect (pair hd (outcomeState (copy Q) M h (ket (vecJoint (rootOf σ))))) ≤
          16 * √((1 + ∑ i ∈ R₁ \ A, Real.log (Fintype.card (R i))) / p) + 8 * (p : ℝ) ^ (-90 : ℝ)) ∧
      ∑ h, outcomeProb (copy Q) M h (ket (vecJoint (rootOf σ))) *
          traceDefect (outcomeState (copy Q) M h (ket (vecJoint (rootOf σ)))) (orig A) (both Qᶜ) ≤
        53 * (f : ℝ) ^ (-(1 / 3) : ℝ) ∧
      ∑ h, outcomeProb (copy Q) M h (ket (vecJoint (rootOf σ))) *
          mi (outcomeState (copy Q) M h (ket (vecJoint (rootOf σ)))) (orig A) (both Qᶜ) ≤
        11 * (1 + ∑ i, Real.log (Fintype.card (R i))) * (f : ℝ) ^ (-(1 / 6) : ℝ) := by
  obtain ⟨n, M, hM, h1, h2⟩ := two_scales hσ hR hA hp hpf hf hV₁ he₁ hV₂ he₂
  have hΦ := isDensity_canonical hσ
  have hdR : Disjoint (orig R₁) (both Qᶜ) := (disjoint_orig_both Q).mono_left (orig_mono hR)
  have hdA : Disjoint (orig A) (both Qᶜ) := (disjoint_orig_both Q).mono_left (orig_mono (hA.trans hR))
  have hL0 : 0 ≤ ∑ i, Real.log (Fintype.card (R i)) := sum_log_card_nonneg univ
  have k1 := @outcome_bounds (ι × Bool) (Fin n) _ _ (Doubled R) _ _ _ (orig A) (both Qᶜ) (copy Q) _ hΦ M hM
  obtain ⟨k2, k3⟩ := k1 hdA (sum_log_orig_le A) h2
  refine ⟨n, M, hM, fun B hB hd => ?_, k2, k3.trans ?_⟩
  · have k4 := @pptDefect_mono (ι × Bool) _ _ (Doubled R) _ _ (orig R₁) (orig R₁) (both Qᶜ) B hdR
      (Subset.refl _) hB
    have k5 := @pptDefect_outcome (ι × Bool) (Fin n) _ _ (Doubled R) _ _ (orig R₁) B (copy Q) _ hΦ M hd
    rw [← sum_congr rfl fun h _ => k5 h]
    exact (sum_le_sum fun h _ => k4 _).trans h1
  · have k6 := root_error f (c := 53) (c' := 5.5) (by norm_num) (by norm_num)
    calc 2 * (1 + ∑ i, Real.log (Fintype.card (R i))) * √(53 * (f : ℝ) ^ (-(1 / 3) : ℝ) / 2) ≤
        2 * (1 + ∑ i, Real.log (Fintype.card (R i))) * (5.5 * (f : ℝ) ^ (-(1 / 6) : ℝ)) :=
          mul_le_mul_of_nonneg_left k6 (by linarith)
      _ = _ := by ring

end TwoScales

/-! ### A simultaneous estimate at two distances -/

section Exterior
open Reg PairedInformation EarlierEmissions CopyMeasurement
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {Q R₁ A B₁ B₂ B₃ Z : Finset ι} {σ : Matrix (Joint R) (Joint R) ℂ}

/-- The error `δ'` of Eq. (212) without its constant. The arguments `l` and `L` are the logarithms of the
dimensions of `a` and of all registers. -/
def exteriorError (p : ℕ) (l L v : ℝ) : ℝ :=
  √((1 + l) / p) + (p : ℝ) ^ (-90 : ℝ) + v ^ (1 / 4 : ℝ) * √(1 + Real.log ((1 + L) / v))

theorem CopyMeasurement.disjoint_orig {A B : Finset ι} (h : Disjoint A B) : Disjoint (orig A) (orig B) :=
  (disjoint_map _).mpr h

/-- **Section 10.5 for a given measurement of the copy of the memory.** Suppose that the mean score of the
bounded tests for `R₁` and the paired complement is at most `s`, and that the mean information of `A ⊆ R₁`
with the paired complement is at most `i`, as in Eq. (206). If the belts `B₁`, `B₂`, `B₃` satisfy Eq. (209),
then the three bounds of Eqs. (212) and (213) hold for this measurement. -/
theorem exterior_information_of (hσ : IsDensity σ) (hA : A ⊆ R₁) {κ : Type} [Fintype κ]
    {M : κ → Matrix (Part (Doubled R) (copy Q)) (Part (Doubled R) (copy Q)) ℂ} (hM : ∑ h, (M h)ᴴ * M h = 1)
    (hd : Disjoint (orig R₁) (both Qᶜ)) {s i : ℝ}
    (hs : ∑ h, outcomeProb (copy Q) M h (ket (vecJoint (rootOf σ))) *
      pptDefect (pair hd (outcomeState (copy Q) M h (ket (vecJoint (rootOf σ))))) ≤ s)
    (hi : ∑ h, outcomeProb (copy Q) M h (ket (vecJoint (rootOf σ))) *
      mi (outcomeState (copy Q) M h (ket (vecJoint (rootOf σ)))) (orig A) (both Qᶜ) ≤ i)
    (h₁ : B₁ ⊆ Qᶜ) (h₂ : B₂ ⊆ Qᶜ) (h₃ : B₃ ⊆ Qᶜ) (hZ : Z ⊆ Qᶜ) (h₁₂ : Disjoint B₁ B₂)
    (h₁₃ : Disjoint B₁ B₃) (h₂₃ : Disjoint B₂ B₃) (h₁Z : Disjoint B₁ Z) (h₃Z : Disjoint B₃ Z) {v : ℝ}
    (hv : 0 < v) (hv1 : v ≤ 1 / 4)
    (hv₁ : cmi (ket (vecJoint (rootOf σ))) (orig R₁ ∪ copy Q) (orig (B₂ ∪ B₃ ∪ Z)) (orig B₁) ≤ v)
    (hv₂ : cmi (ket (vecJoint (rootOf σ))) (orig B₁) (orig (B₃ ∪ Z)) (orig B₂) ≤ v)
    (hv₃ : cmi (ket (vecJoint (rootOf σ))) (orig R₁ ∪ copy Q) (both Z) (orig B₃) ≤ v) :
    ∑ h, outcomeProb (copy Q) M h (ket (vecJoint (rootOf σ))) *
        traceDefect (outcomeState (copy Q) M h (ket (vecJoint (rootOf σ)))) (orig R₁) (both Z) ≤
      s + 20300 * (v ^ (1 / 4 : ℝ) * √(1 + Real.log ((1 + ∑ i, Real.log (Fintype.card (R i))) / v))) ∧
    ∑ h, outcomeProb (copy Q) M h (ket (vecJoint (rootOf σ))) *
        mi (outcomeState (copy Q) M h (ket (vecJoint (rootOf σ)))) (orig R₁) (both Z) ≤
      i + 2 * (1 + ∑ i ∈ R₁ \ A, Real.log (Fintype.card (R i))) *
        √((s + 20300 * (v ^ (1 / 4 : ℝ) *
          √(1 + Real.log ((1 + ∑ i, Real.log (Fintype.card (R i))) / v)))) / 2) ∧
    ∑ h, outcomeProb (copy Q) M h (ket (vecJoint (rootOf σ))) *
        mi (outcomeState (copy Q) M h (ket (vecJoint (rootOf σ)))) (orig A) (both Z) ≤ i := by
  have hob : ∀ B : Finset ι, orig B ⊆ both B := fun B q hq => mem_both.mpr (mem_orig.mp hq).1
  have hbb : ∀ {B B' : Finset ι}, B ⊆ B' → both B ⊆ both B' := fun h q hq =>
    mem_both.mpr (h (mem_both.mp hq))
  have hΦ := isDensity_canonical hσ
  have k0 := @pptDefect_outcome (ι × Bool) κ _ _ (Doubled R) _ _ (orig R₁) (both Qᶜ) (copy Q) _ hΦ M hd
  rw [← sum_congr rfl fun h _ => k0 h] at hs
  -- disjointness
  have d1 : Disjoint (orig R₁) (copy Q) := by
    rw [disjoint_left]
    intro q hq hq'
    rw [mem_orig] at hq
    rw [mem_copy, hq.2] at hq'
    exact Bool.noConfusion hq'.2
  have d2 : Disjoint (copy Q) (both Qᶜ) := by
    rw [disjoint_left]
    intro q hq hq'
    exact mem_compl.mp (mem_both.mp hq') (mem_copy.mp hq).1
  have hRA : orig (R₁ \ A) ∪ orig A = orig R₁ := by
    rw [orig, orig, orig, ← map_union, sdiff_union_of_subset hA]
  have d3 : Disjoint (orig R₁ ∪ copy Q) (orig (B₂ ∪ B₃ ∪ Z)) := by
    refine Disjoint.mono_right ((hob _).trans (hbb (union_subset (union_subset h₂ h₃) hZ))) ?_
    exact disjoint_union_left.mpr ⟨hd, d2⟩
  have d4 : Disjoint (orig B₁) (orig (B₃ ∪ Z)) := disjoint_orig (disjoint_union_right.mpr ⟨h₁₃, h₁Z⟩)
  have d5 : Disjoint (orig B₃) (both Z) := by
    rw [disjoint_left]
    intro q hq hq'
    exact disjoint_left.mp h₃Z (mem_orig.mp hq).1 (mem_both.mp hq')
  have e1 : orig B₂ ∪ orig B₃ = orig (B₂ ∪ B₃) := (map_union B₂ B₃).symm
  have hv₁' : cmi (ket (vecJoint (rootOf σ))) (orig R₁ ∪ copy Q) (orig B₂ ∪ orig B₃) (orig B₁) ≤ v := by
    rw [e1]
    exact (cmi_mono_right hΦ d3 (orig_mono subset_union_left) _).trans hv₁
  have hv₂' : cmi (ket (vecJoint (rootOf σ))) (orig B₁) (orig B₃) (orig B₂) ≤ v :=
    (cmi_mono_right hΦ d4 (orig_mono subset_union_left) _).trans hv₂
  have k1 := @exterior_bounds (ι × Bool) κ _ _ (Doubled R) _ _ _ (orig A) (orig (R₁ \ A)) (orig R₁)
    (copy Q) (orig B₁) (orig B₂) (orig B₃) (both Qᶜ) (both Z) _ hΦ (disjoint_orig sdiff_disjoint) hRA d1 hd d2
    ((hob _).trans (hbb h₁)) ((hob _).trans (hbb h₂)) ((hob _).trans (hbb h₃)) (hbb hZ) (disjoint_orig h₁₂)
    (disjoint_orig h₁₃) (disjoint_orig h₂₃) d5 M hM
  have k2 := k1 hv hv1 (sum_log_orig_le B₂) hv₁' hv₂' hv₃ hs hi
  have hl : ∑ q ∈ orig (R₁ \ A), Real.log (Fintype.card (Doubled R q)) =
      ∑ i ∈ R₁ \ A, Real.log (Fintype.card (R i)) := by
    rw [orig, sum_map]
    rfl
  rwa [hl] at k2

/-- **The simultaneous estimate at two distances, Eq. (213).** Let `R₁ ⊆ Q` be the disjoint union of
`R₁ \ A` and `A`, with the sample counts and vector errors of Eq. (205). Let `B₁`, `B₂`, `B₃` be successive
belts between the memory and an exterior `Z`, and let each of the three conditional informations in
Eq. (209) be at most `v ≤ 1/4`. Then one finite measurement of the copy of the memory satisfies the following
bounds in the mean over the outcomes, where `L = log dim` of all registers and `δ' = exteriorError`.

* The trace defect of `R₁` with the paired exterior `both Z` is at most `20300 δ'`, Eq. (212).
* Its mutual information is at most `202 (1 + log dim (R₁ \ A)) √δ' + 11 (1 + L) f^{-1/6}`.
* The mutual information of `A` with `both Z` is at most `11 (1 + L) f^{-1/6}`. -/
theorem exterior_information (hσ : IsDensity σ) (hR : R₁ ⊆ Q) (hA : A ⊆ R₁) {f p : ℕ} (hp : 2 ≤ p)
    (hpf : (p : ℝ) ≤ (f : ℝ) ^ (1 / 10 : ℝ))
    (hf : 4 * (1 + ∑ i, Real.log (Fintype.card (R i))) ≤ (f : ℝ) ^ (1 / 10 : ℝ))
    {V₁ : Matrix (Part R (Q \ R₁) × (Part R Qᶜ × Part R Qᶜ)) (Part R (Q \ R₁)) ℂ} (hV₁ : V₁ᴴ * V₁ = 1)
    (he₁ : vnorm (vecJoint (rootOf σ) - asVector Q (idOn sdiff_subset V₁ * rootOf (marg Q σ))) ≤
      (p : ℝ) ^ (-100 : ℝ))
    {V₂ : Matrix (Part R (Q \ A) × (Part R Qᶜ × Part R Qᶜ)) (Part R (Q \ A)) ℂ} (hV₂ : V₂ᴴ * V₂ = 1)
    (he₂ : vnorm (vecJoint (rootOf σ) - asVector Q (idOn sdiff_subset V₂ * rootOf (marg Q σ))) ≤
      (f : ℝ) ^ (-100 : ℝ))
    (h₁ : B₁ ⊆ Qᶜ) (h₂ : B₂ ⊆ Qᶜ) (h₃ : B₃ ⊆ Qᶜ) (hZ : Z ⊆ Qᶜ) (h₁₂ : Disjoint B₁ B₂)
    (h₁₃ : Disjoint B₁ B₃) (h₂₃ : Disjoint B₂ B₃) (h₁Z : Disjoint B₁ Z) (h₃Z : Disjoint B₃ Z) {v : ℝ}
    (hv : 0 < v) (hv1 : v ≤ 1 / 4)
    (hv₁ : cmi (ket (vecJoint (rootOf σ))) (orig R₁ ∪ copy Q) (orig (B₂ ∪ B₃ ∪ Z)) (orig B₁) ≤ v)
    (hv₂ : cmi (ket (vecJoint (rootOf σ))) (orig B₁) (orig (B₃ ∪ Z)) (orig B₂) ≤ v)
    (hv₃ : cmi (ket (vecJoint (rootOf σ))) (orig R₁ ∪ copy Q) (both Z) (orig B₃) ≤ v) :
    ∃ (n : ℕ) (M : Fin n → Matrix (Part (Doubled R) (copy Q)) (Part (Doubled R) (copy Q)) ℂ),
      ∑ h, (M h)ᴴ * M h = 1 ∧
      ∑ h, outcomeProb (copy Q) M h (ket (vecJoint (rootOf σ))) *
          traceDefect (outcomeState (copy Q) M h (ket (vecJoint (rootOf σ)))) (orig R₁) (both Z) ≤
        20300 * exteriorError p (∑ i ∈ R₁ \ A, Real.log (Fintype.card (R i)))
          (∑ i, Real.log (Fintype.card (R i))) v ∧
      ∑ h, outcomeProb (copy Q) M h (ket (vecJoint (rootOf σ))) *
          mi (outcomeState (copy Q) M h (ket (vecJoint (rootOf σ)))) (orig R₁) (both Z) ≤
        202 * (1 + ∑ i ∈ R₁ \ A, Real.log (Fintype.card (R i))) *
            √(exteriorError p (∑ i ∈ R₁ \ A, Real.log (Fintype.card (R i)))
              (∑ i, Real.log (Fintype.card (R i))) v) +
          11 * (1 + ∑ i, Real.log (Fintype.card (R i))) * (f : ℝ) ^ (-(1 / 6) : ℝ) ∧
      ∑ h, outcomeProb (copy Q) M h (ket (vecJoint (rootOf σ))) *
          mi (outcomeState (copy Q) M h (ket (vecJoint (rootOf σ)))) (orig A) (both Z) ≤
        11 * (1 + ∑ i, Real.log (Fintype.card (R i))) * (f : ℝ) ^ (-(1 / 6) : ℝ) := by
  have hd : Disjoint (orig R₁) (both Qᶜ) := (disjoint_orig_both Q).mono_left (orig_mono hR)
  obtain ⟨n, M, hM, h4, -, h5⟩ := copy_measurement_two_scales hσ hR hA hp hpf hf hV₁ he₁ hV₂ he₂
  obtain ⟨k2, k3, k4⟩ := exterior_information_of hσ hA hM hd (h4 _ (Subset.refl _) hd) h5 h₁ h₂ h₃ hZ h₁₂
    h₁₃ h₂₃ h₁Z h₃Z hv hv1 hv₁ hv₂ hv₃
  have hl0 : 0 ≤ ∑ i ∈ R₁ \ A, Real.log (Fintype.card (R i)) := sum_log_card_nonneg _
  have hx : 0 ≤ √((1 + ∑ i ∈ R₁ \ A, Real.log (Fintype.card (R i))) / p) := Real.sqrt_nonneg _
  have hy : 0 ≤ (p : ℝ) ^ (-90 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have ht : 0 ≤ v ^ (1 / 4 : ℝ) * √(1 + Real.log ((1 + ∑ i, Real.log (Fintype.card (R i))) / v)) :=
    mul_nonneg (Real.rpow_nonneg hv.le _) (Real.sqrt_nonneg _)
  refine ⟨n, M, hM, k2.trans ?_, k3.trans ?_, k4⟩
  · rw [exteriorError]
    linarith
  · have h6 := mul_le_mul_of_nonneg_left (exterior_error hx hy ht)
      (show 0 ≤ 2 * (1 + ∑ i ∈ R₁ \ A, Real.log (Fintype.card (R i))) by linarith)
    rw [exteriorError]
    linarith

end Exterior

end GibbsDepth
