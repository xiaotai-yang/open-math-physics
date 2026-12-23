import GibbsDepth.FieldsToPressure
import GibbsDepth.PairedInformation
import GibbsDepth.SweepStep

/-!
# The separation theorem with one scale (Sections 14.4-14.6, 15.4 and 16.4)

The comparison of two pressures is known for the replacements in which the inside is removed and every
sector of the overlap carries a separate field. This file shows that it holds for the full Hamiltonians as
well. The argument is used three times in the paper: for the first ring, for the second ring, and for a
corridor. It needs a level function and a sector index, and no geometry.

## The set-up

* `Sectors W 𝒥` has a level function `lev : W → ℝ`, which is `v / H` in the table of Section 14.3, and a
  sector index `sec : W → 𝒥` on the finite set `W` of sites. The local basis of the site `x` is `S x`.
* `g.A = {lev ≤ 1}` and `g.C = {-1 ≤ lev}` are the registers of `K_A` and `K_C`, and `g.V = {1 < lev}`. Hence
  `U = g.Cᶜ` and `J = g.C \ g.V`. In the sector `i` the set `g.block i α β` has the levels in `[α, β]`, and
  `g.rim i α β` those in `(α, β]`.
* `g.fieldRegs i` are the registers `Bᵢ Fᵢ` of the separate field `Pᵢ`, sites and copies, and
  `g.replaced K P` is `K_A - ∑ᵢ Pᵢ` of Eq. (320). `g.gibbs Km Kc` is the state `σ`.
* `SweepLevels n` are the levels of a sweep with `n` steps. They are arbitrary up to their order.
  `SweepLevels.uniform` has `n` equal steps, and `SweepLevels.twoGroups` the two groups of Section 14.6.
* `bufferInfo σ N N' = I(N : N'ᶜ | N' \ N)` is the information for an inside `N` with the belts `N' \ N`.
* `Shielded σ Q E X ε` is the conclusion of Proposition 7: some measurement of the copies of `Q` leaves at
  most the mean information `ε` between `X` and the sites in `E` with their copies. `Shielded₂` has two sets
  `X`, `X'` for the same measurement, as in Eq. (213). These are the forms in which `copy_measurement` and
  `exterior_information` in `GibbsDepth.CopyMeasurement` state their bounds.
* `Sectors.Comparison` are the assumptions on the Hamiltonians, with the two pressure comparisons (311) and
  (320), and `Sectors.Separated` adds the Markov bounds and the measurements for one scale.

## Main results

* `pressure_le_of_separated`: the comparison of the pressures with the error
  `448 Λ⁴ (ε₀^{1/6} + ε₁^{1/6} + 2⁻ⁿ + H₀^{-1/6})`, for arbitrary levels. `pressure_le_of_separated'` has the
  explicit errors, and `pressure_le_of_separation` is the case of `n` equal steps.
* `Separation.exists_state`: the state after all measurements satisfies the assumptions of Proposition 11,
  with a bound for the information cost (324) and for the privacy of the overlap. The steps of the sweep come
  in two groups, and the sites in a set `Ex k` near the ends may be left out in the step `k`. This is also
  the main part of the proof with two scales in `GibbsDepth.SeparationTwoScale`.
* `Separation.cmi_canonical_buffer_le'`: the paired information (153) with near and far registers. The
  number of registers does not enter, only their log dimension.

## The registers and the proof

All measurements are chosen for the canonical vector of `σ`, before any outcome is known. Hence the letters
of all records are known in advance, and there is one family of registers. `Regs W 𝒥 n` consists of the sites
`(x, false)`, the copies `(x, true)`, one record `hᵢ` for every sector, and one record `y_{i,k}` for every
sector and step. The hypotheses are about the sites and the copies only. Operators and pressures are carried
over with `lift`.

* `Tests` are the measurements in the large family. They act on disjoint registers, so their order is
  irrelevant. `run m T ρ` performs the measurements in the finite set `T`.
* `Tests.rest_succ_le` is one step of the sweep (Lemma 21) with hypotheses on the state before all
  measurements, and `Tests.rest_le` is Eq. (357) for two groups of steps.
* `Tests.cost_le` is Eq. (324). The records of the overlap are removed by data processing, the copies `Dᵢ`
  are treated with the paired Markov bound, and the sites `Tᵢ` with the sweep.
* `Tests.privacy_le` is the bound for the trace defects of Eq. (322): all other measurements act on the
  paired complement of the region that is measured for the sector `i`.
* `fieldComparison` checks the assumptions of `pressure_le_of_fields`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace GibbsDepth

namespace Separation
open Reg Registers

/-! ### Subfamilies of registers -/

section Lift
variable {ι ι' : Type*} {R : ι → Type*} (φ : ι' ↪ ι) {A B C : Finset ι'} {S T U : Finset ι}

/-- An operator on the registers `A` of a subfamily, as an operator on their image `S`. -/
def lift (hS : A.map φ = S) (M : Matrix (Part (fun j => R (φ j)) A) (Part (fun j => R (φ j)) A) ℂ) :
    Matrix (Part R S) (Part R S) ℂ := M.submatrix (mapPart φ hS).symm (mapPart φ hS).symm

/-- The inverse of `lift`. -/
def unlift (hS : A.map φ = S) (M : Matrix (Part R S) (Part R S) ℂ) :
    Matrix (Part (fun j => R (φ j)) A) (Part (fun j => R (φ j)) A) ℂ :=
  M.submatrix (mapPart φ hS) (mapPart φ hS)

@[simp] theorem lift_unlift (hS : A.map φ = S) (M : Matrix (Part R S) (Part R S) ℂ) :
    lift φ hS (unlift φ hS M) = M := by ext; simp [lift, unlift]

@[simp] theorem unlift_lift (hS : A.map φ = S)
    (M : Matrix (Part (fun j => R (φ j)) A) (Part (fun j => R (φ j)) A) ℂ) :
    unlift (R := R) φ hS (lift φ hS M) = M := by ext; simp [lift, unlift]

theorem lift_injective (hS : A.map φ = S) : (lift (R := R) φ hS).Injective :=
  Function.LeftInverse.injective (g := unlift φ hS) (unlift_lift φ hS)

theorem lift_sub (hS : A.map φ = S) (M N : Matrix (Part (fun j => R (φ j)) A) (Part (fun j => R (φ j)) A) ℂ) :
    lift (R := R) φ hS (M - N) = lift φ hS M - lift φ hS N := rfl

theorem lift_add (hS : A.map φ = S) (M N : Matrix (Part (fun j => R (φ j)) A) (Part (fun j => R (φ j)) A) ℂ) :
    lift (R := R) φ hS (M + N) = lift φ hS M + lift φ hS N := rfl

theorem lift_smul (hS : A.map φ = S) (c : ℂ)
    (M : Matrix (Part (fun j => R (φ j)) A) (Part (fun j => R (φ j)) A) ℂ) :
    lift (R := R) φ hS (c • M) = c • lift φ hS M := rfl

theorem lift_sum {κ : Type*} (s : Finset κ) (hS : A.map φ = S)
    (M : κ → Matrix (Part (fun j => R (φ j)) A) (Part (fun j => R (φ j)) A) ℂ) :
    lift (R := R) φ hS (∑ a ∈ s, M a) = ∑ a ∈ s, lift φ hS (M a) := by
  ext x y
  simp only [lift, submatrix_apply, Matrix.sum_apply]

theorem lift_conjTranspose (hS : A.map φ = S)
    (M : Matrix (Part (fun j => R (φ j)) A) (Part (fun j => R (φ j)) A) ℂ) :
    lift (R := R) φ hS Mᴴ = (lift φ hS M)ᴴ := rfl

theorem lift_isHermitian (hS : A.map φ = S)
    {M : Matrix (Part (fun j => R (φ j)) A) (Part (fun j => R (φ j)) A) ℂ} (h : M.IsHermitian) :
    (lift (R := R) φ hS M).IsHermitian := h.submatrix _

theorem unlift_isHermitian (hS : A.map φ = S) {M : Matrix (Part R S) (Part R S) ℂ} (h : M.IsHermitian) :
    (unlift φ hS M).IsHermitian := h.submatrix _

theorem mapPart_symm_apply (hS : A.map φ = S) (u : Part R S) {j : ι'} (hj : j ∈ A) (h : φ j ∈ S) :
    (mapPart φ hS).symm u ⟨j, hj⟩ = u ⟨φ j, h⟩ := by
  obtain ⟨w, rfl⟩ := (mapPart (R := R) φ hS).surjective u
  rw [Equiv.symm_apply_apply, mapPart_apply φ hS w hj]

theorem restrict_mapPart (hS : A.map φ = S) (hT : B.map φ = T) (h : A ⊆ B) (h' : S ⊆ T)
    (w : Part (fun j => R (φ j)) B) :
    restrict₂ h' (mapPart (R := R) φ hT w) = mapPart φ hS (restrict₂ (π := fun j => R (φ j)) h w) := by
  funext ⟨i, hi⟩
  obtain ⟨j, hj, rfl⟩ := mem_map.mp (hS.symm ▸ hi)
  rw [mapPart_apply φ hS _ hj]
  exact mapPart_apply φ hT w (h hj) _

variable [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] [DecidableEq ι] [DecidableEq ι']

omit [∀ i, DecidableEq (R i)] in
theorem lift_mul (hS : A.map φ = S) (M N : Matrix (Part (fun j => R (φ j)) A) (Part (fun j => R (φ j)) A) ℂ) :
    lift (R := R) φ hS (M * N) = lift φ hS M * lift φ hS N := (submatrix_mul_equiv M N _ _ _).symm

omit [∀ i, Fintype (R i)] [DecidableEq ι] [DecidableEq ι'] in
theorem lift_one (hS : A.map φ = S) : lift (R := R) φ hS 1 = 1 := submatrix_one_equiv _

omit [∀ i, DecidableEq (R i)] in
theorem trace_lift (hS : A.map φ = S) (M : Matrix (Part (fun j => R (φ j)) A) (Part (fun j => R (φ j)) A) ℂ) :
    (lift (R := R) φ hS M).trace = M.trace := by
  rw [trace, trace, ← (mapPart (R := R) φ hS).sum_comp]
  simp [lift]

theorem norm_lift (hS : A.map φ = S) (M : Matrix (Part (fun j => R (φ j)) A) (Part (fun j => R (φ j)) A) ℂ) :
    ‖lift (R := R) φ hS M‖ = ‖M‖ := by
  refine le_antisymm (norm_submatrix_le M (Equiv.injective _) (Equiv.injective _)) ?_
  conv_lhs => rw [← unlift_lift (R := R) φ hS M]
  exact norm_submatrix_le _ (Equiv.injective _) (Equiv.injective _)

theorem norm_unlift (hS : A.map φ = S) (M : Matrix (Part R S) (Part R S) ℂ) :
    ‖unlift φ hS M‖ = ‖M‖ := by rw [← norm_lift (R := R) φ hS, lift_unlift]

omit [∀ i, DecidableEq (R i)] in
theorem isDensity_lift (hS : A.map φ = S)
    {M : Matrix (Part (fun j => R (φ j)) A) (Part (fun j => R (φ j)) A) ℂ} (h : IsDensity M) :
    IsDensity (lift (R := R) φ hS M) := h.submatrix _

omit [∀ i, DecidableEq (R i)] in
theorem isDensity_unlift (hS : A.map φ = S) {M : Matrix (Part R S) (Part R S) ℂ} (h : IsDensity M) :
    IsDensity (unlift φ hS M) := h.submatrix _

theorem ent_lift (hS : A.map φ = S) (M : Matrix (Part (fun j => R (φ j)) A) (Part (fun j => R (φ j)) A) ℂ) :
    ent (lift (R := R) φ hS M) = ent M := ent_submatrix _ _

omit [DecidableEq ι] [DecidableEq ι'] in
theorem exp_submatrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (K : Matrix n n ℂ) :
    NormedSpace.exp (K.submatrix e e) = (NormedSpace.exp K).submatrix e e := by
  letI : NormedAlgebra ℚ (Matrix m m ℂ) := .restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  exact (NormedSpace.map_exp (Gibbs.renameOp e)
    (LinearMap.continuous_of_finiteDimensional (Gibbs.renameOp e).toAlgHom.toLinearMap) K).symm

theorem exp_lift (hS : A.map φ = S) (K : Matrix (Part (fun j => R (φ j)) A) (Part (fun j => R (φ j)) A) ℂ) :
    NormedSpace.exp (lift (R := R) φ hS K) = lift φ hS (NormedSpace.exp K) := exp_submatrix _ K

theorem pressure_submatrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (K : Matrix n n ℂ) : pressure (K.submatrix e e) = pressure K := by
  rw [pressure, pressure, show -(K.submatrix e e) = (-K).submatrix e e from rfl, exp_submatrix]
  congr 2
  exact e.sum_comp fun i => (NormedSpace.exp (-K)) i i

theorem gibbsState_submatrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (K : Matrix n n ℂ) : gibbsState (K.submatrix e e) = (gibbsState K).submatrix e e := by
  rw [gibbsState, gibbsState, show -(K.submatrix e e) = (-K).submatrix e e from rfl, exp_submatrix]
  have h : ((NormedSpace.exp (-K)).submatrix e e).trace = (NormedSpace.exp (-K)).trace :=
    e.sum_comp fun i => (NormedSpace.exp (-K)) i i
  rw [h]
  rfl

theorem pressure_lift (hS : A.map φ = S)
    (K : Matrix (Part (fun j => R (φ j)) A) (Part (fun j => R (φ j)) A) ℂ) :
    pressure (lift (R := R) φ hS K) = pressure K := pressure_submatrix _ K

theorem gibbsState_lift (hS : A.map φ = S)
    (K : Matrix (Part (fun j => R (φ j)) A) (Part (fun j => R (φ j)) A) ℂ) :
    gibbsState (lift (R := R) φ hS K) = lift φ hS (gibbsState K) := gibbsState_submatrix _ K

theorem freeEnt_lift (hS : A.map φ = S)
    (K X : Matrix (Part (fun j => R (φ j)) A) (Part (fun j => R (φ j)) A) ℂ) :
    freeEnt (lift (R := R) φ hS K) (lift φ hS X) = freeEnt K X := by
  rw [freeEnt, freeEnt, ent_lift, ← lift_mul, trace_lift]

/-- Placing an operator in a larger region commutes with the passage to the larger family. -/
theorem lift_placeSub (hS : A.map φ = S) (hT : B.map φ = T) (h : A ⊆ B) (h' : S ⊆ T)
    (X : Matrix (Part (fun j => R (φ j)) A) (Part (fun j => R (φ j)) A) ℂ) :
    lift (R := R) φ hT (placeSub h X) = placeSub h' (lift φ hS X) := by
  ext w w'
  obtain ⟨u, rfl⟩ := (mapPart (R := R) φ hT).surjective w
  obtain ⟨u', rfl⟩ := (mapPart (R := R) φ hT).surjective w'
  rw [lift, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    FieldsToPressure.placeSub_apply, FieldsToPressure.placeSub_apply, restrict_mapPart φ hS hT h h',
    restrict_mapPart φ hS hT h h', lift, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine if_congr ⟨fun h1 i hi => ?_, fun h1 j hj => ?_⟩ rfl rfl
  · obtain ⟨i, hi'⟩ := i
    obtain ⟨j, hj, rfl⟩ := mem_map.mp (hT.symm ▸ hi')
    rw [mapPart_apply φ hT u hj, mapPart_apply φ hT u' hj]
    exact h1 ⟨j, hj⟩ fun h2 => hi (hS ▸ mem_map_of_mem φ h2)
  · obtain ⟨j, hj'⟩ := j
    have h2 := h1 ⟨φ j, hT ▸ mem_map_of_mem φ hj'⟩ fun h2 => hj ((mem_map' φ).mp (hS.symm ▸ h2))
    rwa [mapPart_apply φ hT u hj', mapPart_apply φ hT u' hj'] at h2

/-- Reductions commute with the passage to the larger family. -/
theorem lift_margSub (hS : A.map φ = S) (hT : B.map φ = T) (h : A ⊆ B) (h' : S ⊆ T)
    (X : Matrix (Part (fun j => R (φ j)) B) (Part (fun j => R (φ j)) B) ℂ) :
    lift (R := R) φ hS (margSub h X) = margSub h' (lift φ hT X) := by
  rw [ext_iff_trace_mul_right]
  intro Y
  rw [← lift_unlift φ hS Y, ← lift_mul, trace_lift, FieldsToPressure.trace_margSub_mul,
    FieldsToPressure.trace_margSub_mul, ← lift_placeSub φ hS hT h h', ← lift_mul, trace_lift]

theorem lift_totalHam {S T : Finset ι} (hS : A.map φ = S) (hT : C.map φ = T)
    (K : Matrix (Part (fun j => R (φ j)) A) (Part (fun j => R (φ j)) A) ℂ)
    (Kc : Matrix (Part (fun j => R (φ j)) C) (Part (fun j => R (φ j)) C) ℂ) :
    totalHam (lift (R := R) φ hS K) (lift φ hT Kc) =
      lift φ (show (A ∪ C).map φ = S ∪ T by rw [map_union, hS, hT]) (totalHam K Kc) := by
  rw [totalHam, totalHam, lift_add, lift_placeSub φ hS _ subset_union_left subset_union_left,
    lift_placeSub φ hT _ subset_union_right subset_union_right]

/-- Eq. (311) for a subfamily of registers gives the same bound in the larger family. -/
theorem compatiblePressure_lift {S T : Finset ι} (hS : A.map φ = S) (hT : C.map φ = T)
    {K : Matrix (Part (fun j => R (φ j)) A) (Part (fun j => R (φ j)) A) ℂ}
    {Kc : Matrix (Part (fun j => R (φ j)) C) (Part (fun j => R (φ j)) C) ℂ} {η : ℝ}
    (h : CompatiblePressure K Kc η) :
    CompatiblePressure (lift (R := R) φ hS K) (lift φ hT Kc) η := by
  intro X Z hX hZ hXZ
  have hST : (A ∩ C).map φ = S ∩ T := by rw [map_inter, hS, hT]
  rw [← lift_unlift φ hS X, ← lift_unlift φ hT Z] at hXZ ⊢
  rw [← lift_margSub φ hST hS inter_subset_left, ← lift_margSub φ hST hT inter_subset_right] at hXZ
  rw [← lift_margSub φ hST hS inter_subset_left, freeEnt_lift, freeEnt_lift, ent_lift, lift_totalHam,
    pressure_lift]
  exact h _ _ (isDensity_unlift φ hS hX) (isDensity_unlift φ hT hZ) (lift_injective φ hST hXZ)

end Lift

/-! ### Measurements of a subfamily in the larger family -/

section Pull
variable {ι ι' κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {R : ι → Type*}
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] [Fintype κ] (φ : ι' ↪ ι) {A C D : Finset ι'} {S : Finset ι}
  {s : ι} {ρ : Matrix (Joint R) (Joint R) ℂ}

omit [∀ i, DecidableEq (R i)] in
/-- The reductions of a state to registers of a subfamily. -/
theorem marg_eq_lift (hS : A.map φ = S) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    marg S ρ = lift φ hS (marg A (pull φ ρ)) := by
  subst hS
  rw [marg_pull]
  exact (lift_unlift φ rfl _).symm

/-- Operators on the image of a region can be applied before or after the restriction to the subfamily. -/
theorem pull_conj_lift (hS : D.map φ = S)
    (M : Matrix (Part (fun j => R (φ j)) D) (Part (fun j => R (φ j)) D) ℂ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    pull φ (place S (lift φ hS M) * ρ * (place S (lift φ hS M))ᴴ) =
      place D M * pull φ ρ * (place D M)ᴴ := by
  subst hS
  have h : D.map φ ⊆ univ.map φ := map_subset_map.mpr (subset_univ D)
  set ψ := univEquiv.symm.trans (mapPart (R := R) φ (rfl : univ.map φ = univ.map φ)) with hψ
  have hψa : ∀ (w : Joint fun j => R (φ j)) (j : ι') (hj : φ j ∈ univ.map φ), ψ w ⟨φ j, hj⟩ = w j :=
    fun w j hj => mapPart_apply φ rfl (univEquiv.symm w) (mem_univ j) hj
  have h1 : (placeSub h (lift φ rfl M)).submatrix ψ ψ = place D M := by
    ext w w'
    have k1 : ∀ w : Joint fun j => R (φ j), (mapPart φ rfl).symm (restrict₂ h (ψ w)) = D.restrict w :=
      fun w => funext fun ⟨j, hj⟩ =>
        (mapPart_symm_apply φ rfl (restrict₂ h (ψ w)) hj (mem_map_of_mem φ hj)).trans (hψa w j _)
    rw [submatrix_apply, FieldsToPressure.placeSub_apply, place_apply, lift, submatrix_apply, k1, k1]
    refine if_congr ⟨fun h2 j hj => ?_, fun h2 i hi => ?_⟩ rfl rfl
    · have h3 := h2 ⟨φ j, mem_map_of_mem φ (mem_univ j)⟩ fun h4 => hj ((mem_map' φ).mp h4)
      rwa [hψa, hψa] at h3
    · obtain ⟨i, hi'⟩ := i
      obtain ⟨j, -, rfl⟩ := mem_map.mp hi'
      rw [hψa, hψa]
      exact h2 j fun h4 => hi (mem_map_of_mem φ h4)
  rw [pull, marg_place_conj h, ← hψ, ← submatrix_mul_equiv _ _ _ ψ, ← submatrix_mul_equiv _ _ _ ψ,
    ← conjTranspose_submatrix, h1]
  rfl

omit [Fintype κ] in
theorem outcomeProb_lift (hS : D.map φ = S)
    (M : κ → Matrix (Part (fun j => R (φ j)) D) (Part (fun j => R (φ j)) D) ℂ) (a : κ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    outcomeProb S (fun a => lift φ hS (M a)) a ρ = outcomeProb D M a (pull φ ρ) := by
  rw [outcomeProb, ← trace_pull φ, pull_conj_lift, outcomeProb]

omit [Fintype κ] in
theorem pull_outcomeState (hS : D.map φ = S)
    (M : κ → Matrix (Part (fun j => R (φ j)) D) (Part (fun j => R (φ j)) D) ℂ) (a : κ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    pull φ (outcomeState S (fun a => lift φ hS (M a)) a ρ) = outcomeState D M a (pull φ ρ) := by
  have h : ∀ (c : ℂ) (ρ : Matrix (Joint R) (Joint R) ℂ), pull φ (c • ρ) = c • pull φ ρ := fun c ρ => by
    rw [pull, map_smul]
    rfl
  rw [outcomeState, h, pull_conj_lift, outcomeProb_lift, outcomeState]

theorem mi_pull (ρ : Matrix (Joint R) (Joint R) ℂ) (A C : Finset ι') :
    mi (pull φ ρ) A C = mi ρ (A.map φ) (C.map φ) := by
  rw [mi, mi, H_pull, H_pull, H_pull, map_union]

theorem cmi_pull (ρ : Matrix (Joint R) (Joint R) ℂ) (A C B : Finset ι') :
    cmi (pull φ ρ) A C B = cmi ρ (A.map φ) (C.map φ) (B.map φ) := by
  simp only [cmi, H_pull, map_union]

omit [Fintype ι] [Fintype ι'] in
theorem sum_lift_gram (hS : D.map φ = S)
    {M : κ → Matrix (Part (fun j => R (φ j)) D) (Part (fun j => R (φ j)) D) ℂ}
    (hM : ∑ a, (M a)ᴴ * M a = 1) :
    ∑ a, (lift (R := R) φ hS (M a))ᴴ * lift φ hS (M a) = 1 := by
  simp only [← lift_conjTranspose, ← lift_mul]
  rw [← lift_sum, hM, lift_one]

end Pull

end Separation

namespace Reg

/-- The mean information between the registers `A` and `C` that is left after the measurement of the registers
`D` with the Kraus matrices `M`, when the outcome is known. -/
def infoAfter {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (R i)] {κ : Type*} [Fintype κ] (D : Finset ι)
    (M : κ → Matrix (Part R D) (Part R D) ℂ) (ρ : Matrix (Joint R) (Joint R) ℂ) (A C : Finset ι) : ℝ :=
  ∑ a, outcomeProb D M a ρ * mi (outcomeState D M a ρ) A C

end Reg

namespace Separation
open Reg Registers

section InfoAfter
variable {ι ι' κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {R : ι → Type*}
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] [Fintype κ] (φ : ι' ↪ ι)

theorem infoAfter_mono {A A' C C' D : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ} (hρ : IsDensity ρ)
    (M : κ → Matrix (Part R D) (Part R D) ℂ) (hd : Disjoint A C) (hA : A' ⊆ A) (hC : C' ⊆ C) :
    infoAfter D M ρ A' C' ≤ infoAfter D M ρ A C := by
  refine sum_le_sum fun a _ => ?_
  by_cases h : outcomeProb D M a ρ = 0
  · rw [h, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (mi_mono (isDensity_outcomeState hρ h) hd hA hC)
      (outcomeProb_nonneg hρ M a)

theorem infoAfter_nonneg {A C D : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ} (hρ : IsDensity ρ)
    (M : κ → Matrix (Part R D) (Part R D) ℂ) : 0 ≤ infoAfter D M ρ A C := by
  refine sum_nonneg fun a _ => ?_
  by_cases h : outcomeProb D M a ρ = 0
  · rw [h, zero_mul]
  · exact mul_nonneg (outcomeProb_nonneg hρ M a) (mi_nonneg (isDensity_outcomeState hρ h) _ _)

/-- A measurement of `D` is a measurement of every larger region. -/
theorem infoAfter_placeSub {D D' : Finset ι} (h : D ⊆ D') (M : κ → Matrix (Part R D) (Part R D) ℂ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) (A C : Finset ι) :
    infoAfter D' (fun a => placeSub h (M a)) ρ A C = infoAfter D M ρ A C := by
  have h1 : ∀ a, outcomeProb D' (fun a => placeSub h (M a)) a ρ = outcomeProb D M a ρ := fun a => by
    rw [outcomeProb, outcomeProb, place_placeSub]
  have h2 : ∀ a, outcomeState D' (fun a => placeSub h (M a)) a ρ = outcomeState D M a ρ := fun a => by
    rw [outcomeState, outcomeState, place_placeSub, h1]
  simp only [infoAfter, h1, h2]

omit [Fintype ι] in
theorem sum_placeSub_gram {D D' : Finset ι} (h : D ⊆ D') {M : κ → Matrix (Part R D) (Part R D) ℂ}
    (hM : ∑ a, (M a)ᴴ * M a = 1) : ∑ a, (placeSub h (M a))ᴴ * placeSub h (M a) = 1 := by
  simp only [← placeSub_conjTranspose, ← map_mul, ← map_sum, hM, map_one]

/-- **The information given the record** of a measurement of a subfamily. -/
theorem cmi_record_lift {A C D : Finset ι'} {S : Finset ι} {s : ι} {ρ : Matrix (Joint R) (Joint R) ℂ}
    (hρ : IsDensity ρ) (hS : D.map φ = S)
    {M : κ → Matrix (Part (fun j => R (φ j)) D) (Part (fun j => R (φ j)) D) ℂ}
    (hM : ∑ a, (M a)ᴴ * M a = 1) {r : κ → R s} (hr : r.Injective) (hs : s ∉ Set.range φ) :
    cmi (record s r S (fun a => lift φ hS (M a)) ρ) (A.map φ) (C.map φ) {s} =
      infoAfter D M (pull φ ρ) A C := by
  have hs' : ∀ T : Finset ι', s ∉ T.map φ := fun T h => by
    obtain ⟨j, -, h⟩ := mem_map.mp h
    exact hs ⟨j, h⟩
  have h := cmi_record_eq_sum (B := ∅) hρ (sum_lift_gram φ hS hM) hr
    (show s ∉ A.map φ ∪ ∅ ∪ C.map φ by simp [hs' A, hs' C])
  rw [show insert s (∅ : Finset ι) = {s} from rfl] at h
  rw [h]
  refine sum_congr rfl fun a _ => ?_
  rw [outcomeProb_lift, ← pull_outcomeState φ hS, mi_pull]
  by_cases h0 : outcomeProb D M a (pull φ ρ) = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [mi_eq_cmi (isDensity_outcomeState hρ (by rwa [outcomeProb_lift]))]

end InfoAfter

/-! ### Performing a finite set of measurements -/

section Runs
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq K] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A B B' C X X₀ : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ}
  {m : K → Measurement R} {T T' : Finset K}

omit [DecidableEq K] in
/-- Perform the measurements `m r` with `r ∈ T`. The order is irrelevant if they act on disjoint registers. -/
def run (m : K → Measurement R) (T : Finset K) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    Matrix (Joint R) (Joint R) ℂ := runAll (T.toList.map m) ρ

omit [DecidableEq K] in
theorem isDensity_run (T : Finset K) (hρ : IsDensity ρ) : IsDensity (run m T ρ) := isDensity_runAll _ hρ

omit [Fintype ι] [DecidableEq K] in
theorem forall_mem_map {P : Measurement R → Prop} (h : ∀ r ∈ T, P (m r)) :
    ∀ m' ∈ T.toList.map m, P m' := fun m' hm => by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
  exact h r (mem_toList.mp hr)

omit [Fintype ι] [DecidableEq K] in
theorem mem_sites_map {i : ι} : i ∈ sites (T.toList.map m) ↔ ∃ r ∈ T, (m r).site = i := by
  simp

theorem run_union (hd : ∀ r r', r ≠ r' → Disjoint (m r).supp (m r').supp) (hT : Disjoint T T')
    (ρ : Matrix (Joint R) (Joint R) ℂ) : run m (T ∪ T') ρ = run m T' (run m T ρ) := by
  rw [run, run, run, ← runAll_append, ← List.map_append]
  refine runAll_perm (List.Perm.map m ?_) ?_ ρ
  · refine List.perm_of_nodup_nodup_toFinset_eq (nodup_toList _) ?_ ?_
    · refine List.nodup_append.mpr ⟨nodup_toList _, nodup_toList _, ?_⟩
      intro a ha b hb hab
      exact disjoint_left.mp hT (mem_toList.mp ha) (hab ▸ mem_toList.mp hb)
    · rw [List.toFinset_append, toList_toFinset, toList_toFinset, toList_toFinset]
  · rw [List.pairwise_map]
    exact (nodup_toList _).pairwise_of_forall_ne fun a _ b _ hab => hd a b hab

omit [DecidableEq K] in
@[simp] theorem run_singleton (a : K) (ρ : Matrix (Joint R) (Joint R) ℂ) : run m {a} ρ = (m a).run ρ := by
  simp [run]

theorem run_insert (hd : ∀ r r', r ≠ r' → Disjoint (m r).supp (m r').supp) {a : K} (ha : a ∉ T)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : run m (insert a T) ρ = (m a).run (run m T ρ) := by
  rw [insert_eq, union_comm, run_union hd (disjoint_singleton_right.mpr ha), run_singleton]

omit [DecidableEq K] in
/-- Registers that are neither measured nor used for records keep their joint state. -/
theorem marg_run (h : ∀ r ∈ T, Disjoint A (m r).supp) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    marg A (run m T ρ) = marg A ρ := marg_runAll (forall_mem_map h) ρ

omit [DecidableEq K] in
theorem cmi_run (h : ∀ r ∈ T, Disjoint (A ∪ B ∪ C) (m r).supp) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    cmi (run m T ρ) A C B = cmi ρ A C B := cmi_runAll (forall_mem_map h) ρ

omit [DecidableEq K] in
/-- Data processing at one end. The records join this end. -/
theorem cmi_run_le (hρ : IsDensity ρ) (hA : ∀ r ∈ T, (m r).dom ⊆ A) (hB : ∀ r ∈ T, Disjoint (m r).supp B)
    (hC : ∀ r ∈ T, Disjoint (m r).supp C) :
    cmi (run m T ρ) (A ∪ T.image fun r => (m r).site) C B ≤ cmi ρ A C B := by
  have h := cmi_runAll_le hρ (forall_mem_map hA) (forall_mem_map hB) (forall_mem_map hC)
  have e : sites (T.toList.map m) = T.image fun r => (m r).site := by
    ext i
    rw [mem_sites_map, mem_image]
  rwa [e] at h

omit [DecidableEq K] in
/-- `cmi_runAll_le_of_subset` for a finite set of measurements. -/
theorem cmi_run_le_of_subset (hρ : IsDensity ρ) (hl : ∀ r ∈ T, (m r).dom ⊆ X₀) (hlB : ∀ r ∈ T, (m r).site ∉ B)
    (hlC : ∀ r ∈ T, (m r).site ∉ C) (hXB : Disjoint X₀ B) (hXC : Disjoint X₀ C)
    (hX : ∀ i ∈ X, i ∈ X₀ ∨ ∃ r ∈ T, (m r).site = i) (hB : B ⊆ B')
    (hB' : ∀ i ∈ B', i ∈ B ∨ i ∈ X₀ ∨ ∃ r ∈ T, (m r).site = i) :
    cmi (run m T ρ) X C B' ≤ cmi ρ X₀ C B :=
  cmi_runAll_le_of_subset hρ (forall_mem_map hl) (forall_mem_map hlB) (forall_mem_map hlC) hXB hXC
    (fun i hi => mem_union.mpr ((hX i hi).imp_right mem_sites_map.mpr)) hB
    fun i hi => mem_union.mpr ((hB' i hi).imp_right fun h => mem_union.mpr (h.imp_right mem_sites_map.mpr))

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (R i)] [DecidableEq K] in
/-- Conditioning on one more register. -/
theorem blockOn_insert [DecidableEq ι] {S : Finset ι} {i : ι} (r : Part R (insert i S))
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    blockOn (insert i S) r ρ = blockOn S (restrict₂ (subset_insert i S) r)
      (blockOn {i} (letter i (r ⟨i, mem_insert_self i S⟩)) ρ) := by
  ext x y
  have h : ∀ x : Joint R, (insert i S).restrict x = r ↔
      S.restrict x = restrict₂ (subset_insert i S) r ∧
        ({i} : Finset ι).restrict x = letter i (r ⟨i, mem_insert_self i S⟩) := fun x => by
    rw [restrict_singleton_eq_letter]
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      funext ⟨j, hj⟩
      rcases mem_insert.mp hj with rfl | hj'
      · exact h2
      · exact congrFun h1 ⟨j, hj'⟩
  rw [blockOn_apply, blockOn_apply, blockOn_apply, ← ite_and]
  refine if_congr ?_ rfl rfl
  rw [h, h]
  tauto

omit [DecidableEq K] in
/-- After one more measurement with a single Kraus matrix for each outcome the conditional states are still
pure. -/
theorem pure_step {S W : Finset ι} (m : Measurement R) (hinj : m.letter.Injective) (hsS : m.site ∉ S)
    (hsW : m.site ∉ W) (hSW : Disjoint S W) (hdom : m.dom ⊆ W)
    (h : ∀ r : Part R S, ∃ v, marg W (blockOn S r ρ) = ket v) (r : Part R (insert m.site S)) :
    ∃ v, marg W (blockOn (insert m.site S) r (m.run ρ)) = ket v := by
  rw [blockOn_insert]
  set l := r ⟨m.site, mem_insert_self m.site S⟩
  set r' : Part R S := restrict₂ (subset_insert m.site S) r
  by_cases hl : ∃ a, m.letter a = l
  · obtain ⟨a, ha⟩ := hl
    obtain ⟨v, hv⟩ := h r'
    refine ⟨placeSub hdom (m.kraus a) *ᵥ v, ?_⟩
    have e : place m.dom (m.kraus a) * ρ * (place m.dom (m.kraus a))ᴴ =
        chan m.dom (fun _ : Unit => m.kraus a) ρ := by simp [chan_apply]
    rw [Measurement.run, ← ha, blockOn_record hinj, reset, blockOn_chan (disjoint_singleton_right.mpr hsS),
      marg_chan_of_disjoint (sum_ketBra_conjTranspose_mul _) (disjoint_singleton_right.mpr hsW), e,
      blockOn_chan (hSW.mono_right hdom), chan_apply, Fintype.sum_unique, marg_place_conj hdom, hv,
      mul_ket_mul]
  · refine ⟨0, ?_⟩
    have e : blockOn {m.site} (letter m.site l) (m.run ρ) = 0 := by
      rw [Measurement.run, record_apply, map_sum]
      exact sum_eq_zero fun a _ => blockOn_reset_of_ne (fun h' => hl ⟨a, h'.symm⟩) _
    rw [e, map_zero, map_zero]
    ext x y
    simp [ket, vecMulVec_apply]

/-- **Purity given all records.** -/
theorem pure_run {W : Finset ι} (hd : ∀ r r', r ≠ r' → Disjoint (m r).supp (m r').supp)
    (hinj : ∀ r, (m r).letter.Injective) (hsW : ∀ r, (m r).site ∉ W) (hdom : ∀ r, (m r).dom ⊆ W)
    (h : ∃ v, marg W ρ = ket v) (T : Finset K) {S : Finset ι} (hS : (T.image fun r => (m r).site) = S)
    (r : Part R S) : ∃ v, marg W (blockOn S r (run m T ρ)) = ket v := by
  induction T using Finset.induction_on generalizing S with
  | empty =>
    rw [image_empty] at hS
    subst hS
    have e : ∀ ρ : Matrix (Joint R) (Joint R) ℂ, blockOn ∅ r ρ = ρ := fun ρ => by
      ext x y
      rw [blockOn_apply, if_pos ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩]
    rw [e]
    simpa [run] using h
  | insert a T ha ih =>
    rw [image_insert] at hS
    subst hS
    rw [run_insert hd ha]
    refine pure_step (m a) (hinj a) ?_ (hsW a) ?_ (hdom a) (ih rfl) r
    · rw [mem_image]
      rintro ⟨b, hb, h1⟩
      have hab : b ≠ a := fun h => ha (h ▸ hb)
      refine disjoint_left.mp (hd b a hab) (mem_insert_self _ _) ?_
      rw [h1]
      exact mem_insert_self _ _
    · rw [disjoint_left]
      intro i hi hW
      obtain ⟨b, -, rfl⟩ := mem_image.mp hi
      exact hsW b hW

/-- The registers of the records are classical. -/
theorem classical_run (hd : ∀ r r', r ≠ r' → Disjoint (m r).supp (m r').supp) {T : Finset K} {a : K}
    (ha : a ∈ T) (ρ : Matrix (Joint R) (Joint R) ℂ) : Classical (m a).site (run m T ρ) := by
  rw [← insert_erase ha, ← union_singleton, union_comm, run_union hd
    (disjoint_singleton_left.mpr (notMem_erase a T)), run_singleton]
  have key : ∀ (l : List K) (σ : Matrix (Joint R) (Joint R) ℂ), (∀ b ∈ l, b ≠ a) → Classical (m a).site σ →
      Classical (m a).site (runAll (l.map m) σ) := by
    intro l
    induction l with
    | nil => exact fun σ _ h => h
    | cons b l ih =>
      intro σ hl h
      refine ih _ (fun c hc => hl c (List.mem_cons_of_mem _ hc)) (h.record ?_ _ _)
      exact disjoint_right.mp (hd b a (hl b List.mem_cons_self)) (mem_insert_self _ _)
  refine key _ _ (fun b hb => ?_) (classical_record _ _ _)
  exact (mem_erase.mp (mem_toList.mp hb)).1

end Runs

end Separation

namespace Reg

/-- The information `I(N : N'ᶜ | N' \ N)` between the registers in `N` and the outside of a larger region
`N'`, given the registers in between. -/
def bufferInfo {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (R i)] (σ : Matrix (Joint R) (Joint R) ℂ) (N N' : Finset ι) : ℝ :=
  cmi σ N N'ᶜ (N' \ N)

/-- The canonical vector of a state, as a state of the registers and their copies. -/
abbrev canonical {ι : Type*} {R : ι → Type*} [∀ i, Fintype (R i)] [Fintype (Joint R)]
    [DecidableEq (Joint R)] (σ : Matrix (Joint R) (Joint R) ℂ) :
    Matrix (Joint (Doubled R)) (Joint (Doubled R)) ℂ := ket (vecJoint (rootOf σ))

end Reg

namespace Separation
open Reg Registers

/-! ### Paired information with near and far registers -/

section Trivial
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {ρ : Matrix (Joint R) (Joint R) ℂ} {N N' E : Finset ι}

theorem bufferInfo_nonneg (hρ : IsDensity ρ) (h : N ⊆ N') : 0 ≤ bufferInfo ρ N N' :=
  cmi_nonneg hρ (disjoint_compl_right.mono_left h) _

/-- The buffered information grows with the inner region. -/
theorem bufferInfo_mono (hρ : IsDensity ρ) (h : E ⊆ N) (h' : N ⊆ N') :
    bufferInfo ρ E N' ≤ bufferInfo ρ N N' := by
  have h1 := cmi_union_cond_le hρ (A := N'ᶜ) (C := N \ E)
    (disjoint_compl_left.mono_right (sdiff_subset.trans h')) E (N' \ N)
  have e1 : N' \ N ∪ N \ E = N' \ E := by
    ext i
    have := @h i
    have := @h' i
    simp only [mem_union, mem_sdiff]
    tauto
  rw [e1, sdiff_union_of_subset h] at h1
  rw [bufferInfo, bufferInfo, cmi_comm, cmi_comm ρ N]
  exact h1

/-- Registers with a one-point basis can be added to a region or taken out of it. -/
theorem H_congr_trivial (hρ : IsDensity ρ) {S S' : Finset ι}
    (h : ∀ i, 2 ≤ Fintype.card (R i) → (i ∈ S ↔ i ∈ S')) : H ρ S = H ρ S' := by
  have key : ∀ {S S' : Finset ι}, (∀ i, 2 ≤ Fintype.card (R i) → (i ∈ S ↔ i ∈ S')) →
      H ρ (S ∪ S') = H ρ S' := by
    intro S S' h
    refine H_union_of_H_eq_zero hρ (le_antisymm ((H_le_sum_log_card hρ _).trans_eq ?_) (H_nonneg hρ _))
    refine sum_eq_zero fun i hi => ?_
    have h1 := mem_sdiff.mp hi
    have h2 : ¬ 2 ≤ Fintype.card (R i) := fun h3 => h1.2 ((h i h3).mp h1.1)
    have h3 : Fintype.card (R i) = 0 ∨ Fintype.card (R i) = 1 := by omega
    rcases h3 with h3 | h3 <;> simp [h3]
  rw [← key h, union_comm, key fun i hi => (h i hi).symm]

theorem cmi_congr_trivial (hρ : IsDensity ρ) {A A' B B' C : Finset ι}
    (h1 : ∀ i, 2 ≤ Fintype.card (R i) → (i ∈ A ↔ i ∈ A'))
    (h2 : ∀ i, 2 ≤ Fintype.card (R i) → (i ∈ B ↔ i ∈ B')) : cmi ρ A C B = cmi ρ A' C B' := by
  have e1 : H ρ (A ∪ B) = H ρ (A' ∪ B') := H_congr_trivial hρ fun i hi => by
    rw [mem_union, mem_union, h1 i hi, h2 i hi]
  have e2 : H ρ (B ∪ C) = H ρ (B' ∪ C) := H_congr_trivial hρ fun i hi => by
    rw [mem_union, mem_union, h2 i hi]
  have e3 : H ρ B = H ρ B' := H_congr_trivial hρ h2
  have e4 : H ρ (A ∪ B ∪ C) = H ρ (A' ∪ B' ∪ C) := H_congr_trivial hρ fun i hi => by
    rw [mem_union, mem_union, mem_union, mem_union, h1 i hi, h2 i hi]
  rw [cmi, cmi, e1, e2, e3, e4]

omit [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (R i)] in
/-- The number of registers with at least two letters is at most twice their log dimension. -/
theorem card_le_two_mul (s : Finset ι) (hs : ∀ i ∈ s, 2 ≤ Fintype.card (R i)) :
    (s.card : ℝ) ≤ 2 * ∑ i ∈ s, Real.log (Fintype.card (R i)) := by
  have h : ∀ i ∈ s, (1 : ℝ) / 2 ≤ Real.log (Fintype.card (R i)) := fun i hi => by
    have h1 : (2 : ℝ) ≤ Fintype.card (R i) := by exact_mod_cast hs i hi
    have h2 := Real.log_le_log two_pos h1
    linarith [Real.log_two_gt_d9]
  have h1 := card_nsmul_le_sum s _ _ h
  rw [nsmul_eq_mul] at h1
  linarith

end Trivial

section Paired
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {σ : Matrix (Joint R) (Joint R) ℂ} {N N' Nr : Finset ι}

/-- **Eq. (153) with near and far registers.** The information between the paired ends in the canonical
vector, if the registers in `Nr` see errors up to `ε` and the others only errors up to `ε'`. -/
theorem cmi_canonical_buffer_le (hσ : IsDensity σ) (hN : N ⊆ N') {D L L₀ ε ε' : ℝ}
    (hD : ∀ i, 1 + Real.log (Fintype.card (R i)) ≤ D) (hD0 : 0 ≤ D)
    (hL : ∑ i, Real.log (Fintype.card (R i)) ≤ L) (hL₀ : ∑ i ∈ Nr, Real.log (Fintype.card (R i)) ≤ L₀)
    (hε : bufferInfo σ N N' ≤ ε) (hε' : bufferInfo σ (N \ Nr) N' ≤ ε') :
    cmi (canonical σ) (both N) (both N'ᶜ) (orig (N' \ N)) ≤
      14 * D * (2 * L₀ * √(D * (2 * L₀ * ε ^ (1 / 3 : ℝ) + 2 * L * ε' ^ (1 / 3 : ℝ))) +
        2 * L * √(D * (2 * L * ε' ^ (1 / 3 : ℝ)))) := by
  have hε0 : 0 ≤ ε := (bufferInfo_nonneg hσ hN).trans hε
  have hε0' : 0 ≤ ε' := (bufferInfo_nonneg hσ (sdiff_subset.trans hN)).trans hε'
  set P := {i ∈ N ∩ Nr | 2 ≤ Fintype.card (R i)} with hP
  set Q := {i ∈ N \ Nr | 2 ≤ Fintype.card (R i)} with hQ
  set l := P.toList ++ Q.toList with hl
  set A := P ∪ Q with hA
  have hAN : A ⊆ N := by
    intro i hi
    simp only [hA, hP, hQ, mem_union, mem_filter, mem_inter, mem_sdiff] at hi
    tauto
  have hlA : l.toFinset = A := by
    rw [hl, List.toFinset_append, toList_toFinset, toList_toFinset]
  have hnd : l.Nodup := by
    refine List.nodup_append.mpr ⟨nodup_toList _, nodup_toList _, ?_⟩
    intro a ha b hb hab
    subst hab
    have h1 := mem_toList.mp ha
    have h2 := mem_toList.mp hb
    simp only [hP, hQ, mem_filter, mem_inter, mem_sdiff] at h1 h2
    tauto
  have hAB : Disjoint A (N' \ A) := disjoint_sdiff
  have hAC : Disjoint A N'ᶜ := disjoint_compl_right.mono_left (hAN.trans hN)
  have hBC : Disjoint (N' \ A) N'ᶜ := disjoint_compl_right.mono_left sdiff_subset
  have hU : A ∪ N' \ A ∪ N'ᶜ = univ := by rw [union_sdiff_of_subset (hAN.trans hN), union_compl]
  have hbuf : ∀ j, bufferAt (N' \ A) l j = N' \ endAt l j := by
    intro j
    have h1 := endAt_union_bufferAt l (N' \ A) j
    rw [hlA, union_sdiff_of_subset (hAN.trans hN)] at h1
    refine Eq.symm (Eq.trans (congrArg (· \ endAt l j) h1.symm) ?_)
    exact union_sdiff_cancel_left (disjoint_endAt_bufferAt hnd (hlA ▸ hAB) j)
  have hend : ∀ j, endAt l j ⊆ N := fun j => (endAt_subset l j).trans (hlA ▸ hAN)
  have hfar : ∀ j, P.card ≤ j → endAt l j ⊆ N \ Nr := by
    intro j hj i hi
    rw [endAt, hl, List.drop_append, List.drop_eq_nil_of_le (by rwa [length_toList]), List.nil_append,
      List.mem_toFinset] at hi
    have h1 := mem_toList.mp (List.mem_of_mem_drop hi)
    exact (mem_filter.mp h1).1
  have k := cmi_canonical_both_le_two hσ hnd hlA hAB hAC hBC hU hD0 (fun i _ => hD i) (p := P.card)
    hε0 hε0' (fun j _ => by
      rw [hbuf]
      exact (bufferInfo_mono hσ (hend j) hN).trans hε)
    (fun j _ hj => by
      rw [hbuf]
      exact (bufferInfo_mono hσ (hfar j hj) (sdiff_subset.trans hN)).trans hε')
  -- the registers with one letter
  have e : cmi (canonical σ) (both N) (both N'ᶜ) (orig (N' \ N)) =
      cmi (canonical σ) (both A) (both N'ᶜ) (orig (N' \ A)) := by
    have hNA : ∀ i, 2 ≤ Fintype.card (R i) → (i ∈ N ↔ i ∈ A) := fun i hi => by
      simp only [hA, hP, hQ, mem_union, mem_filter, mem_inter, mem_sdiff, hi, and_true]
      tauto
    refine cmi_congr_trivial (isDensity_canonical hσ) (fun p hp => ?_) fun p hp => ?_
    · rw [mem_both, mem_both, hNA p.1 hp]
    · rw [mem_orig, mem_orig, mem_sdiff, mem_sdiff, hNA p.1 hp]
  rw [e]
  refine k.trans ?_
  -- the number of registers
  have hsub : ∀ {s t : Finset ι}, s ⊆ t → ∑ i ∈ s, Real.log (Fintype.card (R i)) ≤
      ∑ i ∈ t, Real.log (Fintype.card (R i)) := fun h =>
    sum_le_sum_of_subset_of_nonneg h fun i _ _ => log_card_nonneg i
  have hp : (P.card : ℝ) ≤ 2 * L₀ := by
    refine (card_le_two_mul (R := R) P fun i hi => (mem_filter.mp hi).2).trans ?_
    have := hsub ((filter_subset _ _).trans inter_subset_right : P ⊆ Nr)
    linarith
  have hq : (l.length : ℝ) ≤ 2 * L := by
    have h1 : (l.length : ℝ) = (A.card : ℝ) := by
      rw [← hlA, List.toFinset_card_of_nodup hnd]
    rw [h1]
    refine (card_le_two_mul (R := R) A fun i hi => ?_).trans ?_
    · rcases mem_union.mp hi with h | h <;> exact (mem_filter.mp h).2
    · have := hsub (subset_univ A)
      linarith
  have hp0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have hL₀0 : 0 ≤ L₀ := by linarith
  have hL0 : 0 ≤ L := by linarith
  have r1 : 0 ≤ ε ^ (1 / 3 : ℝ) := Real.rpow_nonneg hε0 _
  have r2 : 0 ≤ ε' ^ (1 / 3 : ℝ) := Real.rpow_nonneg hε0' _
  gcongr

theorem sqrt_rpow_third {x : ℝ} (hx : 0 ≤ x) : √(x ^ (1 / 3 : ℝ)) = x ^ (1 / 6 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

/-- The bound of `cmi_canonical_buffer_le` with one power for all sizes. -/
theorem cmi_canonical_buffer_le' (hσ : IsDensity σ) (hN : N ⊆ N') {Λ Λ₀ ε ε' : ℝ} (h1 : 1 ≤ Λ₀)
    (h01 : Λ₀ ≤ Λ) (hD : ∀ i, Real.log (Fintype.card (R i)) ≤ Λ₀)
    (hL : ∑ i, Real.log (Fintype.card (R i)) ≤ Λ) (hL₀ : ∑ i ∈ Nr, Real.log (Fintype.card (R i)) ≤ Λ₀)
    (hε : bufferInfo σ N N' ≤ ε) (hε' : bufferInfo σ (N \ Nr) N' ≤ ε') :
    cmi (canonical σ) (both N) (both N'ᶜ) (orig (N' \ N)) ≤
      112 * Λ₀ ^ 3 * ε ^ (1 / 6 : ℝ) + 224 * Λ ^ 3 * ε' ^ (1 / 6 : ℝ) := by
  have hε0 : 0 ≤ ε := (bufferInfo_nonneg hσ hN).trans hε
  have hε0' : 0 ≤ ε' := (bufferInfo_nonneg hσ (sdiff_subset.trans hN)).trans hε'
  have hΛ : 0 ≤ Λ := by linarith
  have hΛ₀ : 0 ≤ Λ₀ := by linarith
  refine (cmi_canonical_buffer_le hσ hN (D := 2 * Λ₀) (fun i => by linarith [hD i]) (by linarith) hL hL₀
    hε hε').trans ?_
  set x := ε ^ (1 / 6 : ℝ) with hx
  set y := ε' ^ (1 / 6 : ℝ) with hy
  have hx0 : 0 ≤ x := Real.rpow_nonneg hε0 _
  have hy0 : 0 ≤ y := Real.rpow_nonneg hε0' _
  have ex : ε ^ (1 / 3 : ℝ) = x ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hε0]; norm_num
  have ey : ε' ^ (1 / 3 : ℝ) = y ^ 2 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hε0']; norm_num
  rw [ex, ey]
  have s1 : √(2 * Λ₀ * (2 * Λ₀ * x ^ 2 + 2 * Λ * y ^ 2)) ≤ 2 * Λ₀ * x + 2 * Λ * y := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h2 : 0 ≤ (Λ - Λ₀) * Λ * y ^ 2 := by
      have : 0 ≤ Λ - Λ₀ := by linarith
      positivity
    have h3 : 0 ≤ Λ₀ * x * (Λ * y) := by positivity
    nlinarith
  have s2 : √(2 * Λ₀ * (2 * Λ * y ^ 2)) ≤ 2 * Λ * y := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h2 : 0 ≤ (Λ - Λ₀) * Λ * y ^ 2 := by
      have : 0 ≤ Λ - Λ₀ := by linarith
      positivity
    nlinarith
  calc 14 * (2 * Λ₀) * (2 * Λ₀ * √(2 * Λ₀ * (2 * Λ₀ * x ^ 2 + 2 * Λ * y ^ 2)) +
        2 * Λ * √(2 * Λ₀ * (2 * Λ * y ^ 2)))
      ≤ 14 * (2 * Λ₀) * (2 * Λ₀ * (2 * Λ₀ * x + 2 * Λ * y) + 2 * Λ * (2 * Λ * y)) := by gcongr
    _ = 112 * Λ₀ ^ 3 * x + (112 * (Λ₀ ^ 2 * Λ) + 112 * (Λ₀ * Λ ^ 2)) * y := by ring
    _ ≤ 112 * Λ₀ ^ 3 * x + (112 * (Λ ^ 2 * Λ) + 112 * (Λ * Λ ^ 2)) * y := by gcongr
    _ = _ := by ring

end Paired

end Separation

/-! ### Levels and sectors -/

/-- A level function (the coordinate `v / H` of Section 14.3) and a sector index on a set of sites. -/
structure Sectors (W 𝒥 : Type*) where
  /-- The level `v / H`. -/
  lev : W → ℝ
  /-- The sector. -/
  sec : W → 𝒥

namespace Sectors
variable {W 𝒥 : Type*} [Fintype W] [DecidableEq 𝒥] (g : Sectors W 𝒥)

omit [DecidableEq 𝒥] in
/-- The registers of `K_A`: the outside up to the overlap. -/
def A : Finset W := {x | g.lev x ≤ 1}

omit [DecidableEq 𝒥] in
/-- The registers of `K_C`: the overlap and the inside. -/
def C : Finset W := {x | -1 ≤ g.lev x}

omit [DecidableEq 𝒥] in
/-- The inside without the overlap. -/
def V : Finset W := {x | 1 < g.lev x}

/-- The sites of the sector `i` with levels in `[α, β]`. -/
def block (i : 𝒥) (α β : ℝ) : Finset W := {x | g.sec x = i ∧ α ≤ g.lev x ∧ g.lev x ≤ β}

/-- The sites of the sector `i` with levels in `(α, β]`. -/
def rim (i : 𝒥) (α β : ℝ) : Finset W := {x | g.sec x = i ∧ α < g.lev x ∧ g.lev x ≤ β}

variable {g} {i : 𝒥} {α β : ℝ} {x : W}

omit [DecidableEq 𝒥] in
@[simp] theorem mem_A : x ∈ g.A ↔ g.lev x ≤ 1 := by simp [A]

omit [DecidableEq 𝒥] in
@[simp] theorem mem_C : x ∈ g.C ↔ -1 ≤ g.lev x := by simp [C]

omit [DecidableEq 𝒥] in
@[simp] theorem mem_V : x ∈ g.V ↔ 1 < g.lev x := by simp [V]

@[simp] theorem mem_block : x ∈ g.block i α β ↔ g.sec x = i ∧ α ≤ g.lev x ∧ g.lev x ≤ β := by simp [block]

@[simp] theorem mem_rim : x ∈ g.rim i α β ↔ g.sec x = i ∧ α < g.lev x ∧ g.lev x ≤ β := by simp [rim]

end Sectors

/-- **The levels of a sweep with `n` steps**, Section 14.5. In step `k` the left edge of the paired interval
moves from `a k` to `a (k + 1)` and the right edge from `b k` to `b (k + 1)`. The set `P_L` has the levels in
`[p₀ k, p₁ k)`, and the set `P_R` the levels in `(q₀ k, q₁ k]`. -/
structure SweepLevels (n : ℕ) where
  /-- The left edges. -/
  a : ℕ → ℝ
  /-- The left end of `P_L`. -/
  p₀ : ℕ → ℝ
  /-- The right end of `P_L`. -/
  p₁ : ℕ → ℝ
  /-- The right edges. -/
  b : ℕ → ℝ
  /-- The left end of `P_R`. -/
  q₀ : ℕ → ℝ
  /-- The right end of `P_R`. -/
  q₁ : ℕ → ℝ
  a_zero : a 0 = -10
  a_last : a n ≤ 1
  b_last : 10 ≤ b n
  left_le : ∀ k < n, a k ≤ p₀ k ∧ p₀ k ≤ p₁ k ∧ p₁ k ≤ a (k + 1)
  right_le : ∀ k < n, b (k + 1) ≤ q₀ k ∧ q₀ k ≤ q₁ k ∧ q₁ k ≤ b k

namespace SweepLevels
variable {n : ℕ} (v : SweepLevels n)

theorem a_mono {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) : v.a j ≤ v.a k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih =>
    have h := v.left_le k hk
    linarith [ih (Nat.le_of_succ_le hk)]

theorem b_anti {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) : v.b k ≤ v.b j := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih =>
    have h := v.right_le k hk
    linarith [ih (Nat.le_of_succ_le hk)]

theorem neg_ten_le {k : ℕ} (hk : k ≤ n) : -10 ≤ v.a k := v.a_zero ▸ v.a_mono (Nat.zero_le k) hk

theorem a_le_one {k : ℕ} (hk : k ≤ n) : v.a k ≤ 1 := (v.a_mono hk le_rfl).trans v.a_last

theorem ten_le {k : ℕ} (hk : k ≤ n) : 10 ≤ v.b k := v.b_last.trans (v.b_anti hk le_rfl)

end SweepLevels

namespace Separation
open Reg Registers

/-! ### The registers -/

/-- The registers: the sites `(x, false)` and their copies `(x, true)`, one record for every sector, and one
record for every sector and every step of the sweep. -/
abbrev Regs (W 𝒥 : Type*) (n : ℕ) := (W × Bool) ⊕ (𝒥 ⊕ 𝒥 × Fin n)

section Sets
variable {W 𝒥 : Type*} {n : ℕ}

/-- Sites and copies as registers of the large family. -/
def up (s : Finset (W × Bool)) : Finset (Regs W 𝒥 n) := s.map Function.Embedding.inl

@[simp] theorem inl_mem_up {s : Finset (W × Bool)} {p : W × Bool} :
    (Sum.inl p : Regs W 𝒥 n) ∈ up s ↔ p ∈ s := by
  rw [up, mem_map]
  constructor
  · rintro ⟨q, hq, h⟩
    exact Sum.inl_injective h ▸ hq
  · exact fun h => ⟨p, h, rfl⟩

@[simp] theorem inr_notMem_up {s : Finset (W × Bool)} {r : 𝒥 ⊕ 𝒥 × Fin n} :
    (Sum.inr r : Regs W 𝒥 n) ∉ up s := by
  rw [up, mem_map]
  rintro ⟨q, -, h⟩
  exact Sum.inl_ne_inr h

variable [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] (g : Sectors W 𝒥)

/-- The data of Section 13.3 for the sectors, with the table of Section 14.3: `Jᵢ = {|v/H| ≤ 1}`,
`Bᵢ = {-10 ≤ v/H ≤ 1}` and `Fᵢ = {1 < v/H ≤ 10} ∪ copies of {|v/H| ≤ 6}`. -/
def overlap (n : ℕ) : Overlap (Regs W 𝒥 n) 𝒥 where
  A := up (orig g.A)
  C := up (orig g.C)
  W := up univ
  B i := up (orig (g.block i (-10) 1))
  F i := up (orig (g.rim i 1 10) ∪ copy (g.block i (-6) 6))
  Y := univ.map (Function.Embedding.inr.trans Function.Embedding.inr)
  h i := Sum.inr (Sum.inl i)
  A_sub := map_subset_map.mpr (subset_univ _)
  C_sub := map_subset_map.mpr (subset_univ _)
  B_sub i := map_subset_map.mpr fun p hp => by simp at hp ⊢; tauto
  F_sub i := map_subset_map.mpr (subset_univ _)
  B_disj i j hij := (disjoint_map _).mpr (disjoint_left.mpr fun p h1 h2 => by
    simp at h1 h2; exact hij (h1.1.1.symm.trans h2.1.1))
  F_disj i j hij := (disjoint_map _).mpr (disjoint_left.mpr fun p h1 h2 => by
    simp at h1 h2; grind)
  F_disj_A i := (disjoint_map _).mpr (disjoint_left.mpr fun p h1 h2 => by
    simp at h1 h2; grind)
  cover z h1 h2 := by
    rcases z with ⟨x, b⟩ | r
    · simp at h1 h2 ⊢
      grind
    · simp at h1
  Y_disj := disjoint_left.mpr fun z h1 h2 => by
    obtain ⟨p, -, rfl⟩ := mem_map.mp h1
    simp at h2
  h_notMem_W i := inr_notMem_up
  h_notMem_Y i h := by
    obtain ⟨p, -, h⟩ := mem_map.mp h
    simp at h
  h_inj i j h := by simpa using h

end Sets

section Data
variable {W 𝒥 : Type*} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {n : ℕ}
  {R : Regs W 𝒥 n → Type*} [∀ z, Fintype (R z)] [∀ z, DecidableEq (R z)]

/-- The sites of the sector `i` with levels in `[α, β)`. -/
def lrim (g : Sectors W 𝒥) (i : 𝒥) (α β : ℝ) : Finset W := {x | g.sec x = i ∧ α ≤ g.lev x ∧ g.lev x < β}

omit [DecidableEq W] [Fintype 𝒥] in
@[simp] theorem mem_lrim {g : Sectors W 𝒥} {i : 𝒥} {α β : ℝ} {x : W} :
    x ∈ lrim g i α β ↔ g.sec x = i ∧ α ≤ g.lev x ∧ g.lev x < β := by simp [lrim]

/-- All measurements of Sections 14.4 and 14.5, as measurements in one family of registers. The record of
`h i` protects the overlap `Jᵢ`, and `st i k` is the step `k` of the sweep on the sector `i`. The sites in
`Ex k` near the ends of a sector are not tested in the step `k`. -/
structure Tests (g : Sectors W 𝒥) (v : SweepLevels n) (Ex : ℕ → Finset W) (R : Regs W 𝒥 n → Type*)
    [∀ z, Fintype (R z)] [∀ z, DecidableEq (R z)] where
  /-- The measurements that protect the overlap. -/
  h : 𝒥 → Measurement R
  /-- The steps of the sweeps. -/
  st : 𝒥 → Fin n → ArcStep R
  h_site : ∀ i, (h i).site = Sum.inr (Sum.inl i)
  h_dom : ∀ i, (h i).dom = up (copy (g.block i (-6) 6))
  h_inj : ∀ i, (h i).letter.Injective
  st_site : ∀ i k, (st i k).site = Sum.inr (Sum.inr (i, k))
  st_dom : ∀ i (k : Fin n), (st i k).dom = up (copy (g.rim i (v.b (k + 1)) (v.b k)))
  st_outer : ∀ i (k : Fin n), (st i k).outer = up (orig (lrim g i (v.a k) (v.p₀ k)))
  st_left : ∀ i (k : Fin n), (st i k).left = up (orig (lrim g i (v.p₀ k) (v.p₁ k)))
  st_inner : ∀ i (k : Fin n), (st i k).inner = up (orig (lrim g i (v.p₁ k) (v.a (k + 1))))
  st_right : ∀ i (k : Fin n), (st i k).right = up (orig (g.rim i (v.q₀ k) (v.q₁ k) \ Ex k))

namespace Tests
variable {g : Sectors W 𝒥} {v : SweepLevels n} {Ex : ℕ → Finset W} (D : Tests g v Ex R)

/-- The measurements that are performed, indexed by their records. -/
def m : 𝒥 ⊕ 𝒥 × Fin n → Measurement R := Sum.elim D.h fun p => (D.st p.1 p.2).tossed

theorem m_site (r : 𝒥 ⊕ 𝒥 × Fin n) : (D.m r).site = Sum.inr r := by
  rcases r with i | ⟨i, k⟩
  · exact D.h_site i
  · exact D.st_site i k

theorem mem_dom_inl {i : 𝒥} {z : Regs W 𝒥 n} : z ∈ (D.m (Sum.inl i)).dom ↔
    ∃ x, z = Sum.inl (x, true) ∧ g.sec x = i ∧ -6 ≤ g.lev x ∧ g.lev x ≤ 6 := by
  rw [show (D.m (Sum.inl i)).dom = (D.h i).dom from rfl, D.h_dom]
  rcases z with ⟨x, b⟩ | r
  · simp only [inl_mem_up, mem_copy, Sectors.mem_block, Sum.inl.injEq, Prod.mk.injEq]
    exact ⟨fun h => ⟨x, ⟨rfl, h.2⟩, h.1⟩, fun ⟨y, ⟨h1, h2⟩, h3⟩ => ⟨h1 ▸ h3, h2⟩⟩
  · simp

theorem mem_dom_inr {i : 𝒥} {k : Fin n} {z : Regs W 𝒥 n} : z ∈ (D.m (Sum.inr (i, k))).dom ↔
    ∃ x, z = Sum.inl (x, true) ∧ g.sec x = i ∧ v.b (k + 1) < g.lev x ∧ g.lev x ≤ v.b k := by
  rw [show (D.m (Sum.inr (i, k))).dom = (D.st i k).dom from rfl, D.st_dom]
  rcases z with ⟨x, b⟩ | r
  · simp only [inl_mem_up, mem_copy, Sectors.mem_rim, Sum.inl.injEq, Prod.mk.injEq]
    exact ⟨fun h => ⟨x, ⟨rfl, h.2⟩, h.1⟩, fun ⟨y, ⟨h1, h2⟩, h3⟩ => ⟨h1 ▸ h3, h2⟩⟩
  · simp

theorem dom_sub (r : 𝒥 ⊕ 𝒥 × Fin n) : (D.m r).dom ⊆ up univ := by
  intro z hz
  rcases r with i | ⟨i, k⟩
  · obtain ⟨x, rfl, -⟩ := D.mem_dom_inl.mp hz
    simp
  · obtain ⟨x, rfl, -⟩ := D.mem_dom_inr.mp hz
    simp

theorem dom_disj {r r' : 𝒥 ⊕ 𝒥 × Fin n} (h : r ≠ r') : Disjoint (D.m r).dom (D.m r').dom := by
  rw [disjoint_left]
  intro z h1 h2
  rcases r with i | ⟨i, k⟩ <;> rcases r' with j | ⟨j, l⟩
  · obtain ⟨x, rfl, h3, -⟩ := D.mem_dom_inl.mp h1
    obtain ⟨y, h4, h5, -⟩ := D.mem_dom_inl.mp h2
    simp only [Sum.inl.injEq, Prod.mk.injEq, and_true] at h4
    subst h4
    exact h (congrArg _ (h3.symm.trans h5))
  · obtain ⟨x, rfl, h3, h6, h7⟩ := D.mem_dom_inl.mp h1
    obtain ⟨y, h4, h5, h8, -⟩ := D.mem_dom_inr.mp h2
    simp only [Sum.inl.injEq, Prod.mk.injEq, and_true] at h4
    subst h4
    linarith [v.ten_le (Nat.succ_le_of_lt l.2)]
  · obtain ⟨x, rfl, h3, h6, h7⟩ := D.mem_dom_inr.mp h1
    obtain ⟨y, h4, h5, h8, h9⟩ := D.mem_dom_inl.mp h2
    simp only [Sum.inl.injEq, Prod.mk.injEq, and_true] at h4
    subst h4
    linarith [v.ten_le (Nat.succ_le_of_lt k.2)]
  · obtain ⟨x, rfl, h3, h6, h7⟩ := D.mem_dom_inr.mp h1
    obtain ⟨y, h4, h5, h8, h9⟩ := D.mem_dom_inr.mp h2
    simp only [Sum.inl.injEq, Prod.mk.injEq, and_true] at h4
    subst h4
    obtain rfl := h3.symm.trans h5
    rcases lt_trichotomy (k : ℕ) l with hkl | hkl | hkl
    · linarith [v.b_anti (Nat.succ_le_of_lt hkl) l.2.le]
    · exact h (by rw [Fin.ext hkl])
    · linarith [v.b_anti (Nat.succ_le_of_lt hkl) k.2.le]

theorem supp_disj {r r' : 𝒥 ⊕ 𝒥 × Fin n} (h : r ≠ r') : Disjoint (D.m r).supp (D.m r').supp := by
  have h1 : ∀ r r', (D.m r).site ∉ (D.m r').dom := fun r r' h2 => by
    have := D.dom_sub r' h2
    rw [D.m_site] at this
    simp at this
  rw [Measurement.supp, Measurement.supp, disjoint_insert_left, disjoint_insert_right]
  refine ⟨?_, h1 r' r, D.dom_disj h⟩
  rw [mem_insert, not_or]
  exact ⟨fun h2 => h (by simpa [D.m_site] using h2), h1 r r'⟩

/-! #### One step of the sweep on one sector -/

/-- The steps before the step `k` on the sector `i`, together with all steps on the other sectors. -/
def before (i : 𝒥) (k : ℕ) : Finset (𝒥 ⊕ 𝒥 × Fin n) :=
  ({p | p.1 ≠ i ∨ (p.2 : ℕ) < k} : Finset (𝒥 × Fin n)).map Function.Embedding.inr

omit [Fintype W] [DecidableEq W] in
@[simp] theorem inl_notMem_before {i j : 𝒥} {k : ℕ} : (Sum.inl j : 𝒥 ⊕ 𝒥 × Fin n) ∉ before i k := by
  simp [before]

omit [Fintype W] [DecidableEq W] in
@[simp] theorem inr_mem_before {i j : 𝒥} {k : ℕ} {l : Fin n} :
    (Sum.inr (j, l) : 𝒥 ⊕ 𝒥 × Fin n) ∈ before i k ↔ j ≠ i ∨ (l : ℕ) < k := by
  simp [before]

/-- The registers of the other sectors and the outside, Eq. (356). -/
def ref (g : Sectors W 𝒥) (n : ℕ) (i : 𝒥) : Finset (Regs W 𝒥 n) :=
  (overlap g n).A \ (overlap g n).B i ∪ (overlap g n).E \ (overlap g n).F i

/-- The paired interval before step `k`. -/
def interval (g : Sectors W 𝒥) (v : SweepLevels n) (i : 𝒥) (k : ℕ) : Finset (Regs W 𝒥 n) :=
  up (both (g.block i (v.a k) (v.b k)))

/-- The conditioner before step `k`: the sites swept on the left, and the records. -/
def cond (g : Sectors W 𝒥) (v : SweepLevels n) (i : 𝒥) (k : ℕ) : Finset (Regs W 𝒥 n) :=
  up (orig (lrim g i (-10) (v.a k))) ∪ (before i k).map Function.Embedding.inr

theorem mem_ref {i : 𝒥} {z : Regs W 𝒥 n} (h : z ∈ ref g n i) :
    ∃ x b, z = Sum.inl (x, b) ∧ (g.sec x = i → g.lev x < -10) := by
  rcases z with ⟨x, b⟩ | r
  · refine ⟨x, b, rfl, ?_⟩
    simp [ref, overlap, Overlap.E] at h
    grind
  · simp [ref, overlap, Overlap.E] at h

/-- The information between the reference and the paired interval before the step `k`. -/
def rest (D : Tests g v Ex R) (ρ : Matrix (Joint R) (Joint R) ℂ) (i : 𝒥) (k : ℕ) : ℝ :=
  cmi (run D.m (before i k) ρ) (ref g n i) (interval g v i k) (cond g v i k)

omit [DecidableEq W] in
theorem before_succ (i : 𝒥) (k : Fin n) :
    before i ((k : ℕ) + 1) = insert (Sum.inr (i, k) : 𝒥 ⊕ 𝒥 × Fin n) (before i k) := by
  ext r
  rcases r with j | ⟨j, l⟩
  · simp
  · simp only [inr_mem_before, mem_insert, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
    grind

/-- **One step of the sweep** with hypotheses on the state before all measurements. -/
theorem rest_succ_le {ρ : Matrix (Joint R) (Joint R) ℂ} (hρ : IsDensity ρ) (i : 𝒥) (k : Fin n) {e e' : ℝ}
    (h1 : cmi ρ (up (both (g.block i (v.p₀ k) (v.q₁ k))ᶜ)) ((D.st i k).inner ∪ interval g v i (k + 1))
      ((D.st i k).left ∪ (D.st i k).right) ≤ e)
    (h2 : cmi ((D.st i k).plain.run ρ) (up (both (g.rim i (v.b (k + 1)) (v.b k))ᶜ)) (D.st i k).right
      {Sum.inr (Sum.inr (i, k))} ≤ e') :
    D.rest ρ i (k + 1) ≤ D.rest ρ i k / 2 + (e + e') := by
  have hk1 : (k : ℕ) + 1 ≤ n := k.2
  have va := v.left_le k k.2
  have vb := v.right_le k k.2
  have va0 := v.neg_ten_le k.2.le
  have va1 := v.a_le_one hk1
  have vb1 := v.ten_le hk1
  have hin := D.st_inner i k
  have hle := D.st_left i k
  have hri := D.st_right i k
  have hou := D.st_outer i k
  have hdo := D.st_dom i k
  have hsi := D.st_site i k
  have hsub : ∀ r ∈ before i k, ∀ z ∈ (D.m r).dom, ∃ x, z = Sum.inl (x, true) ∧
      (g.sec x = i → v.b k < g.lev x) := by
    intro r hr z hz
    rcases r with j | ⟨j, l⟩
    · simp at hr
    · obtain ⟨x, rfl, h3, h4, h5⟩ := D.mem_dom_inr.mp hz
      refine ⟨x, rfl, fun h6 => ?_⟩
      rcases inr_mem_before.mp hr with h7 | h7
      · exact absurd (h3.symm.trans h6) h7
      · linarith [v.b_anti (Nat.succ_le_of_lt h7) k.2.le]
  have hstrip : ∀ z, z ∈ (D.st i k).strip ↔
      ∃ x, z = Sum.inl (x, false) ∧ g.sec x = i ∧ v.a k ≤ g.lev x ∧ g.lev x < v.a (k + 1) := by
    intro z
    rw [ArcStep.strip, hin, hle, hou]
    rcases z with ⟨x, b⟩ | r
    · simp only [mem_union, inl_mem_up, mem_orig, mem_lrim, Sum.inl.injEq, Prod.mk.injEq]
      constructor
      · rintro ((h | h) | h) <;> exact ⟨x, ⟨rfl, h.2⟩, by grind⟩
      · rintro ⟨y, ⟨rfl, rfl⟩, h⟩
        grind
    · simp
  have G : SweepGeometry (fun _ => D.st i k) (fun j => interval g v i (k + j)) (ref g n i)
      (cond g v i k) 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [disjoint_left]
      intro z hz hI
      obtain ⟨x, b, rfl, h⟩ := mem_ref hz
      simp [interval] at hI
      grind
    · rw [disjoint_left]
      intro z hz hI
      rcases z with ⟨x, b⟩ | r
      · simp [interval, cond] at hz hI
        grind
      · simp [interval] at hI
    · intro j hj z hz
      obtain rfl : j = 0 := by omega
      simp only [mem_union, hstrip] at hz
      rcases z with ⟨x, b⟩ | r
      · simp [interval, hri, hdo] at hz ⊢
        grind
      · simp [interval, hri, hdo] at hz
    · intro j hj
      obtain rfl : j = 0 := by omega
      rw [disjoint_left]
      intro z hz hI
      obtain ⟨x, rfl, h⟩ := (hstrip z).mp hz
      simp [interval] at hI
      grind
    · intro j hj
      obtain rfl : j = 0 := by omega
      rw [disjoint_left]
      intro z hz hI
      rcases z with ⟨x, b⟩ | r
      · simp [interval, hdo] at hz hI
        grind
      · simp [interval] at hI
    · intro j hj
      rw [disjoint_left]
      intro z hz hI
      obtain ⟨x, rfl, h⟩ := (hstrip z).mp hI
      simp [hdo] at hz
    · intro j hj
      rw [disjoint_left]
      intro z hz hI
      rcases z with ⟨x, b⟩ | r
      · simp [hdo, hri] at hz hI
        grind
      · simp [hri] at hI
    · intro j hj
      rw [hsi]
      simp only [mem_union, not_or]
      refine ⟨⟨fun h => ?_, ?_⟩, ?_⟩
      · obtain ⟨x, b, h, -⟩ := mem_ref h
        simp at h
      · simp [cond]
      · simp [interval]
    · intro j j' h h'
      omega
  have hsites : ∀ r ∈ before i k, (Sum.inr r : Regs W 𝒥 n) ∈ sites ((before i k).toList.map D.m) :=
    fun r hr => mem_sites_map.mpr ⟨r, hr, D.m_site r⟩
  have hO : ref g n i ∪ cond g v i k ∪ (D.st i k).outer ⊆
      up (both (g.block i (v.p₀ k) (v.q₁ k))ᶜ) ∪ sites ((before i k).toList.map D.m) := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · rcases mem_union.mp hz with hz | hz
      · obtain ⟨x, b, rfl, h⟩ := mem_ref hz
        refine mem_union_left _ ?_
        simp
        grind
      · rcases mem_union.mp hz with hz | hz
        · rcases z with ⟨x, b⟩ | r
          · refine mem_union_left _ ?_
            simp at hz ⊢
            grind
          · simp at hz
        · obtain ⟨r, hr, rfl⟩ := mem_map.mp hz
          exact mem_union_right _ (hsites r hr)
    · rcases z with ⟨x, b⟩ | r
      · refine mem_union_left _ ?_
        simp [hou] at hz ⊢
        grind
      · simp [hou] at hz
  have hO' : ref g n i ∪ cond g v i k ∪ (D.st i k).outer ∪ (D.st i k).left ⊆
      up (both (g.rim i (v.b (k + 1)) (v.b k))ᶜ) ∪ sites ((before i k).toList.map D.m) := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · rcases mem_union.mp (hO hz) with h | h
      · rcases mem_union.mp hz with hz | hz
        · rcases mem_union.mp hz with hz | hz
          · obtain ⟨x, b, rfl, h⟩ := mem_ref hz
            refine mem_union_left _ ?_
            simp
            grind
          · rcases mem_union.mp hz with hz | hz
            · rcases z with ⟨x, b⟩ | r
              · refine mem_union_left _ ?_
                simp at hz ⊢
                grind
              · simp at hz
            · obtain ⟨r, hr, rfl⟩ := mem_map.mp hz
              exact mem_union_right _ (hsites r hr)
        · rcases z with ⟨x, b⟩ | r
          · refine mem_union_left _ ?_
            simp [hou] at hz ⊢
            grind
          · simp [hou] at hz
      · exact mem_union_right _ h
    · rcases z with ⟨x, b⟩ | r
      · refine mem_union_left _ ?_
        simp [hle] at hz ⊢
        grind
      · simp [hle] at hz
  have hOl : ∀ r ∈ before i k, (D.m r).dom ⊆ up (both (g.block i (v.p₀ k) (v.q₁ k))ᶜ) := by
    intro r hr z hz
    obtain ⟨x, rfl, h⟩ := hsub r hr z hz
    simp
    grind
  have hOl' : ∀ r ∈ before i k, (D.m r).dom ⊆ up (both (g.rim i (v.b (k + 1)) (v.b k))ᶜ) := by
    intro r hr z hz
    obtain ⟨x, rfl, h⟩ := hsub r hr z hz
    simp
    grind
  have hOd : Disjoint (up (both (g.block i (v.p₀ k) (v.q₁ k))ᶜ) : Finset (Regs W 𝒥 n))
      ((D.st i k).inner ∪ interval g v i (k + 1) ∪ ((D.st i k).left ∪ (D.st i k).right)) := by
    rw [disjoint_left]
    intro z hz hI
    rcases z with ⟨x, b⟩ | r
    · simp [interval, hin, hle, hri] at hz hI
      grind
    · simp at hz
  have hOd' : Disjoint (up (both (g.rim i (v.b (k + 1)) (v.b k))ᶜ) : Finset (Regs W 𝒥 n))
      (insert (D.st i k).site ((D.st i k).right ∪ (D.st i k).dom)) := by
    rw [disjoint_left]
    intro z hz hI
    rcases z with ⟨x, b⟩ | r
    · simp [hdo, hri, hsi] at hz hI
      grind
    · simp at hz
  have key := G.cmi_sweepState_le_of_original hρ (l := (before i k).toList.map D.m)
    (O := fun _ => up (both (g.block i (v.p₀ k) (v.q₁ k))ᶜ))
    (O' := fun _ => up (both (g.rim i (v.b (k + 1)) (v.b k))ᶜ))
    (e := fun _ => e) (e' := fun _ => e') (c := e + e')
    (forall_mem_map fun r hr => by rw [D.m_site]; exact inr_notMem_up)
    (forall_mem_map fun r hr j hj => by
      rw [D.m_site, hsi]
      intro h
      obtain rfl := Sum.inr_injective h
      simp at hr)
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      simpa using hO)
    (fun j hj => forall_mem_map hOl)
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      exact hOd)
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      simpa using hO')
    (fun j hj => forall_mem_map hOl')
    (fun j hj => hOd')
    (add_nonneg ((cmi_nonneg hρ (hOd.mono_right subset_union_left) _).trans h1)
      ((cmi_nonneg ((D.st i k).plain.isDensity_run hρ)
        (hOd'.mono_right (subset_union_left.trans (subset_insert _ _))) _).trans h2))
    (fun _ _ => le_rfl)
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      exact h1)
    (fun j hj => by rw [hsi]; exact h2)
  have e1 : sweepState (fun _ => D.st i k) (runAll ((before i k).toList.map D.m) ρ) 1 =
      run D.m (before i (k + 1)) ρ := by
    rw [before_succ, run_insert (fun r r' h => D.supp_disj h) (by simp), sweepState_succ, sweepState_zero]
    rfl
  have e2 : sweepCond (fun _ => D.st i k) (cond g v i k) 1 = cond g v i (k + 1) := by
    rw [sweepCond_succ, sweepCond_zero]
    ext z
    rw [mem_insert, mem_union, hstrip, hsi, cond, cond, before_succ, map_insert, union_insert, mem_insert]
    rcases z with ⟨x, b⟩ | r
    · simp
      grind
    · simp
  rw [e1, e2, pow_one] at key
  exact key

end Tests

end Data

namespace Tests
variable {W 𝒥 : Type*} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {n : ℕ}
  {R : Regs W 𝒥 n → Type*} [∀ z, Fintype (R z)] [∀ z, DecidableEq (R z)]
  {g : Sectors W 𝒥} {v : SweepLevels n} {Ex : ℕ → Finset W} (D : Tests g v Ex R)
  {ρ : Matrix (Joint R) (Joint R) ℂ}

/-! #### The information left after the sweep -/

/-- The initial information is at most four times the log dimension of all sites. -/
theorem rest_zero_le (hρ : IsDensity ρ) {Λ : ℝ}
    (hdim : ∑ p : W × Bool, Real.log (Fintype.card (R (Sum.inl p))) ≤ 2 * Λ) (i : 𝒥) :
    D.rest ρ i 0 ≤ 4 * Λ := by
  rw [rest, cmi_comm]
  refine (cmi_le (isDensity_run _ hρ) _ _ _).trans ?_
  have h : ∑ z ∈ interval g v i 0, Real.log (Fintype.card (R z)) ≤
      ∑ p : W × Bool, Real.log (Fintype.card (R (Sum.inl p))) := by
    rw [interval, up, sum_map]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => log_card_nonneg (R := R) _
  linarith

/-- **Eq. (357) for two groups of steps.** The errors are at most `c₁` in the first `n₁` steps and at most
`c₂` afterwards. -/
theorem rest_le (hρ : IsDensity ρ) {Λ : ℝ}
    (hdim : ∑ p : W × Bool, Real.log (Fintype.card (R (Sum.inl p))) ≤ 2 * Λ) (i : 𝒥) {n₁ : ℕ} (hn : n₁ ≤ n)
    {e e' : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (h1 : ∀ k < n₁, e k + e' k ≤ c₁)
    (h2 : ∀ k < n, n₁ ≤ k → e k + e' k ≤ c₂)
    (h3 : ∀ k : Fin n, cmi ρ (up (both (g.block i (v.p₀ k) (v.q₁ k))ᶜ))
      ((D.st i k).inner ∪ interval g v i (k + 1)) ((D.st i k).left ∪ (D.st i k).right) ≤ e k)
    (h4 : ∀ k : Fin n, cmi ((D.st i k).plain.run ρ) (up (both (g.rim i (v.b (k + 1)) (v.b k))ᶜ))
      (D.st i k).right {Sum.inr (Sum.inr (i, k))} ≤ e' k) :
    D.rest ρ i n ≤ 4 * Λ / 2 ^ n + 2 * c₁ / 2 ^ (n - n₁) + 2 * c₂ := by
  have hs : ∀ k < n, D.rest ρ i (k + 1) ≤ D.rest ρ i k / 2 + (e k + e' k) := fun k hk =>
    D.rest_succ_le hρ i ⟨k, hk⟩ (h3 ⟨k, hk⟩) (h4 ⟨k, hk⟩)
  have k1 := halving_two_mul (q := fun k => D.rest ρ i k) (ε := fun k => e k + e' k) (n := n₁) hc₁ h1
    fun k hk => hs k (hk.trans_le hn)
  have k2 := halving_two_mul (q := fun k => D.rest ρ i (n₁ + k)) (ε := fun k => e (n₁ + k) + e' (n₁ + k))
    (n := n - n₁) hc₂ (fun k hk => h2 _ (by omega) (by omega)) fun k hk => hs (n₁ + k) (by omega)
  simp only [add_zero] at k2
  rw [Nat.add_sub_cancel' hn] at k2
  have k3 := D.rest_zero_le hρ hdim i
  have hp : (0 : ℝ) < 2 ^ (n - n₁) := by positivity
  have k4 : D.rest ρ i n₁ / 2 ^ (n - n₁) ≤ (4 * Λ / 2 ^ n₁ + 2 * c₁) / 2 ^ (n - n₁) := by
    refine div_le_div_of_nonneg_right (k1.trans ?_) hp.le
    have : D.rest ρ i 0 / 2 ^ n₁ ≤ 4 * Λ / 2 ^ n₁ := div_le_div_of_nonneg_right k3 (by positivity)
    linarith
  have k5 : (4 * Λ / 2 ^ n₁ + 2 * c₁) / 2 ^ (n - n₁) = 4 * Λ / 2 ^ n + 2 * c₁ / 2 ^ (n - n₁) := by
    rw [add_div, div_div, ← pow_add, Nat.add_sub_cancel' hn]
  linarith

/-! #### The cost of the records, Eq. (324) -/

/-- The steps of all sweeps. -/
def steps (𝒥 : Type*) [Fintype 𝒥] (n : ℕ) : Finset (𝒥 ⊕ 𝒥 × Fin n) := univ.map Function.Embedding.inr

omit [Fintype W] [DecidableEq W] in
theorem before_last (i : 𝒥) : before i n = steps 𝒥 n := by
  ext r
  rcases r with j | ⟨j, l⟩
  · simp [steps]
  · simp [steps]

theorem mem_ref_iff {i : 𝒥} {x : W} {b : Bool} : (Sum.inl (x, b) : Regs W 𝒥 n) ∈ ref g n i ↔
    (b = false ∧ g.lev x ≤ 1 ∨ b = false ∧ 1 < g.lev x ∧ g.lev x ≤ 10 ∧ g.sec x ≠ i ∨
      b = true ∧ -6 ≤ g.lev x ∧ g.lev x ≤ 6 ∧ g.sec x ≠ i) ∧
    ¬ (b = false ∧ g.sec x = i ∧ -10 ≤ g.lev x ∧ g.lev x ≤ 1) := by
  simp [ref, overlap, Overlap.E]
  grind

/-- The first term of Eq. (324): all measurements of the sweeps are on copies of sites inside. -/
theorem cost_first_le (hρ : IsDensity ρ) :
    cmi (run D.m univ ρ) ((overlap g n).A \ (overlap g n).C) (overlap g n).Y
      ((overlap g n).A ∩ (overlap g n).C) ≤
    cmi ρ (up (both g.V)) (up (both g.Cᶜ)) (up (orig (g.C \ g.V))) := by
  have hU : (univ : Finset (𝒥 ⊕ 𝒥 × Fin n)) = steps 𝒥 n ∪ univ.map Function.Embedding.inl := by
    ext r
    rcases r with j | p <;> simp [steps]
  have hd : Disjoint (steps 𝒥 n) (univ.map Function.Embedding.inl : Finset (𝒥 ⊕ 𝒥 × Fin n)) := by
    rw [disjoint_left]
    intro r h1 h2
    rcases r with j | p <;> simp [steps] at h1 h2
  have e1 : (overlap g n).A ∩ (overlap g n).C = up (orig (g.C \ g.V)) := by
    ext z
    rcases z with ⟨x, b⟩ | r
    · simp [overlap]
      grind
    · simp [overlap]
  have e2 : (overlap g n).A \ (overlap g n).C ⊆ up (both g.Cᶜ) := by
    intro z hz
    rcases z with ⟨x, b⟩ | r
    · simp [overlap] at hz ⊢
      grind
    · simp [overlap] at hz
  have hsub : ∀ r ∈ steps 𝒥 n, (D.m r).dom ⊆ up (both g.V) := by
    intro r hr z hz
    rcases r with j | ⟨j, l⟩
    · simp [steps] at hr
    · obtain ⟨x, rfl, h3, h4, h5⟩ := D.mem_dom_inr.mp hz
      have := v.ten_le (Nat.succ_le_of_lt l.2)
      simp
      linarith
  rw [hU, run_union (fun r r' h => D.supp_disj h) hd, cmi_run, cmi_comm, e1]
  · refine (cmi_run_le_of_subset (X₀ := up (both g.V)) (B := up (orig (g.C \ g.V))) hρ hsub ?_ ?_ ?_ ?_ ?_
      Subset.rfl fun z hz => Or.inl hz).trans (cmi_mono_right hρ ?_ e2 _)
    · intro r _
      rw [D.m_site]
      exact inr_notMem_up
    · intro r _
      rw [D.m_site]
      simp [overlap]
    · rw [disjoint_left]
      intro z h1 h2
      rcases z with ⟨x, b⟩ | r
      · simp at h1 h2
        grind
      · simp at h1
    · rw [disjoint_left]
      intro z h1 h2
      rcases z with ⟨x, b⟩ | r
      · simp [overlap] at h1 h2
        grind
      · simp at h1
    · intro z hz
      obtain ⟨p, -, rfl⟩ := mem_map.mp hz
      exact Or.inr ⟨Sum.inr p, by simp [steps], D.m_site _⟩
    · rw [disjoint_left]
      intro z h1 h2
      rcases z with ⟨x, b⟩ | r
      · simp at h1 h2
        grind
      · simp at h1
  · intro r hr
    obtain ⟨i, -, rfl⟩ := mem_map.mp hr
    rw [disjoint_left]
    intro z h1 h2
    rcases mem_insert.mp h2 with h3 | h3
    · rw [D.m_site] at h3
      subst h3
      simp [overlap] at h1
    · obtain ⟨x, rfl, -⟩ := D.mem_dom_inl.mp h3
      simp [overlap] at h1

/-- The `i`-th term of the sum in Eq. (324): remove the records of the overlap by data processing, use the
paired information for the copies, and the sweep for the sites. -/
theorem cost_term_le (hρ : IsDensity ρ) (i : 𝒥) :
    cmi (run D.m univ ρ) ((overlap g n).A \ (overlap g n).B i ∪ (overlap g n).E \ (overlap g n).F i ∪
        (univ.erase i).image (overlap g n).h) (insert ((overlap g n).h i) ((overlap g n).F i))
        ((overlap g n).B i ∪ (overlap g n).Y) ≤
      cmi ρ (up (both (g.block i (-10) 10)ᶜ)) (up (both (g.block i (-6) 6)))
        (up (orig (g.block i (-10) 10 \ g.block i (-6) 6))) + D.rest ρ i n := by
  have hdj := fun r r' h => D.supp_disj (r := r) (r' := r') h
  set others : Finset (𝒥 ⊕ 𝒥 × Fin n) := (univ.erase i).map Function.Embedding.inl with hoth
  have hU : (univ : Finset (𝒥 ⊕ 𝒥 × Fin n)) = insert (Sum.inl i) (steps 𝒥 n) ∪ others := by
    ext r
    rcases r with j | p
    · simp [steps, hoth, eq_comm, em]
    · simp [steps, hoth]
  have hd1 : Disjoint (insert (Sum.inl i) (steps 𝒥 n)) others := by
    rw [disjoint_left]
    intro r h1 h2
    rcases r with j | p <;> simp [steps, hoth] at h1 h2
    exact h2 h1
  have hn : (Sum.inl i : 𝒥 ⊕ 𝒥 × Fin n) ∉ steps 𝒥 n := by simp [steps]
  set σ := run D.m (steps 𝒥 n) ρ with hσ
  have hσd : IsDensity σ := isDensity_run _ hρ
  -- the records of the other pieces of the overlap
  have s1 : cmi (run D.m univ ρ) (ref g n i ∪ (univ.erase i).image (overlap g n).h)
      (insert ((overlap g n).h i) ((overlap g n).F i)) ((overlap g n).B i ∪ (overlap g n).Y) ≤
      cmi ((D.m (Sum.inl i)).run σ) (ref g n i) (insert ((overlap g n).h i) ((overlap g n).F i))
        ((overlap g n).B i ∪ (overlap g n).Y) := by
    rw [hU, run_union hdj hd1, run_insert hdj hn]
    have h := cmi_run_le (m := D.m) (T := others) (A := ref g n i)
      (B := (overlap g n).B i ∪ (overlap g n).Y) (C := insert ((overlap g n).h i) ((overlap g n).F i))
      ((D.m (Sum.inl i)).isDensity_run hσd) ?_ ?_ ?_
    · have e : (others.image fun r => (D.m r).site) = (univ.erase i).image (overlap g n).h := by
        ext z
        simp only [mem_image, hoth, mem_map, mem_erase, mem_univ, and_true, D.m_site]
        constructor
        · rintro ⟨r, ⟨j, hj, rfl⟩, rfl⟩
          exact ⟨j, hj, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      rwa [e] at h
    · intro r hr z hz
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hr
      obtain ⟨x, rfl, h3, h4, h5⟩ := D.mem_dom_inl.mp hz
      rw [mem_ref_iff]
      have := (mem_erase.mp hj).1
      grind
    · intro r hr
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hr
      rw [Measurement.supp, disjoint_insert_left, D.m_site]
      refine ⟨by simp [overlap], disjoint_left.mpr fun z hz h2 => ?_⟩
      obtain ⟨x, rfl, -⟩ := D.mem_dom_inl.mp hz
      simp [overlap] at h2
    · intro r hr
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hr
      have hji := (mem_erase.mp hj).1
      rw [Measurement.supp, disjoint_insert_left, D.m_site]
      refine ⟨by simp [overlap, hji], disjoint_left.mpr fun z hz h2 => ?_⟩
      obtain ⟨x, rfl, h3, -⟩ := D.mem_dom_inl.mp hz
      simp [overlap] at h2
      exact hji (h3.symm.trans h2.1)
  -- the record of this piece
  have s2 : cmi ((D.m (Sum.inl i)).run σ) (ref g n i) (insert ((overlap g n).h i) ((overlap g n).F i))
      ((overlap g n).B i ∪ (overlap g n).Y) ≤
      cmi σ (ref g n i) ((overlap g n).F i) ((overlap g n).B i ∪ (overlap g n).Y) := by
    have h := (D.m (Sum.inl i)).cmi_run_le (A := (overlap g n).F i)
      (B := (overlap g n).B i ∪ (overlap g n).Y) (C := ref g n i) hσd ?_ ?_ ?_
    · rw [D.m_site] at h
      rw [cmi_comm, cmi_comm σ]
      exact h
    · intro z hz
      obtain ⟨x, rfl, h3⟩ := D.mem_dom_inl.mp hz
      simp [overlap, h3]
    · rw [Measurement.supp, disjoint_insert_left, D.m_site]
      refine ⟨by simp [overlap], disjoint_left.mpr fun z hz h2 => ?_⟩
      obtain ⟨x, rfl, -⟩ := D.mem_dom_inl.mp hz
      simp [overlap] at h2
    · rw [Measurement.supp, disjoint_insert_left, D.m_site]
      refine ⟨fun h => ?_, disjoint_left.mpr fun z hz h2 => ?_⟩
      · obtain ⟨x, b, h, -⟩ := mem_ref h
        simp at h
      · obtain ⟨x, rfl, h3, h4, -⟩ := D.mem_dom_inl.mp hz
        have := (mem_ref_iff.mp h2)
        grind
  -- the copies and the sites
  set Ds : Finset (Regs W 𝒥 n) := up (copy (g.block i (-6) 6)) with hDs
  set Ts : Finset (Regs W 𝒥 n) := up (orig (g.rim i 1 10)) with hTs
  have s3 : cmi σ (ref g n i) ((overlap g n).F i) ((overlap g n).B i ∪ (overlap g n).Y) =
      cmi σ (ref g n i) Ts ((overlap g n).B i ∪ (overlap g n).Y) +
        cmi σ (ref g n i) Ds ((overlap g n).B i ∪ (overlap g n).Y ∪ Ts) := by
    rw [← cmi_chain]
    congr 1
    exact map_union _ _
  have hstep : ∀ r ∈ steps 𝒥 n, ∀ z ∈ (D.m r).dom, ∃ x, z = Sum.inl (x, true) ∧ 10 < g.lev x := by
    intro r hr z hz
    rcases r with j | ⟨j, l⟩
    · simp [steps] at hr
    · obtain ⟨x, rfl, h3, h4, h5⟩ := D.mem_dom_inr.mp hz
      exact ⟨x, rfl, (v.ten_le (Nat.succ_le_of_lt l.2)).trans_lt h4⟩
  have s4 : cmi σ (ref g n i) Ds ((overlap g n).B i ∪ (overlap g n).Y ∪ Ts) ≤
      cmi ρ (up (both (g.block i (-10) 10)ᶜ)) (up (both (g.block i (-6) 6)))
        (up (orig (g.block i (-10) 10 \ g.block i (-6) 6))) := by
    have e1 : (overlap g n).B i ∪ (overlap g n).Y ∪ Ts =
        (overlap g n).Y ∪ up (orig (g.block i (-10) 10 \ g.block i (-6) 6)) ∪
          up (orig (g.block i (-6) 6)) := by
      ext z
      rcases z with ⟨x, b⟩ | r
      · simp [overlap, hTs]
        grind
      · simp [overlap, hTs]
    have e2 : up (orig (g.block i (-6) 6)) ∪ Ds = up (both (g.block i (-6) 6)) := by
      ext z
      rcases z with ⟨x, b⟩ | r
      · simp [hDs]
        cases b <;> simp
      · simp [hDs]
    rw [e1]
    refine (cmi_union_cond_le hσd ?_ _ _).trans ?_
    · rw [disjoint_left]
      intro z h1 h2
      obtain ⟨x, b, rfl, h⟩ := mem_ref h1
      simp at h2
      grind
    rw [e2]
    refine cmi_run_le_of_subset hρ ?_ ?_ ?_ ?_ ?_ ?_ subset_union_right ?_
    · intro r hr z hz
      obtain ⟨x, rfl, h3⟩ := hstep r hr z hz
      simp
      grind
    · intro r _
      rw [D.m_site]
      exact inr_notMem_up
    · intro r _
      rw [D.m_site]
      exact inr_notMem_up
    · rw [disjoint_left]
      intro z h1 h2
      rcases z with ⟨x, b⟩ | r
      · simp at h1 h2
        grind
      · simp at h1
    · rw [disjoint_left]
      intro z h1 h2
      rcases z with ⟨x, b⟩ | r
      · simp at h1 h2
        grind
      · simp at h1
    · intro z hz
      obtain ⟨x, b, rfl, h⟩ := mem_ref hz
      left
      simp
      grind
    · intro z hz
      rcases mem_union.mp hz with h | h
      · obtain ⟨p, -, rfl⟩ := mem_map.mp h
        exact Or.inr (Or.inr ⟨Sum.inr p, by simp [steps], D.m_site _⟩)
      · exact Or.inl h
  have s5 : cmi σ (ref g n i) Ts ((overlap g n).B i ∪ (overlap g n).Y) ≤ D.rest ρ i n := by
    have va := v.neg_ten_le le_rfl
    have va1 := v.a_last
    have vb := v.b_last
    have e1 : (overlap g n).B i ∪ (overlap g n).Y = cond g v i n ∪ up (orig (g.block i (v.a n) 1)) := by
      ext z
      rcases z with ⟨x, b⟩ | r
      · simp [overlap, cond]
        grind
      · rcases r with j | ⟨j, l⟩ <;> simp [overlap, cond]
    have hd2 : Disjoint (ref g n i) (interval g v i n) := by
      rw [disjoint_left]
      intro z h1 h2
      obtain ⟨x, b, rfl, h⟩ := mem_ref h1
      simp [interval] at h2
      grind
    have h3 : up (orig (g.block i (v.a n) 1)) ∪ Ts ⊆ interval g v i n := by
      intro z hz
      rcases z with ⟨x, b⟩ | r
      · simp [hTs, interval] at hz ⊢
        grind
      · simp [hTs] at hz
    rw [e1, rest, before_last, ← hσ]
    exact (cmi_union_cond_le hσd (hd2.mono_right (subset_union_left.trans h3)) _ _).trans
      (cmi_mono_right hσd hd2 h3 _)
  change cmi (run D.m univ ρ) (ref g n i ∪ _) _ _ ≤ _
  linarith

/-- The information cost of Eq. (324). -/
theorem cost_le (hρ : IsDensity ρ) {cA cB cC : ℝ}
    (hA : cmi ρ (up (both g.V)) (up (both g.Cᶜ)) (up (orig (g.C \ g.V))) ≤ cA)
    (hB : ∀ i, cmi ρ (up (both (g.block i (-10) 10)ᶜ)) (up (both (g.block i (-6) 6)))
      (up (orig (g.block i (-10) 10 \ g.block i (-6) 6))) ≤ cB)
    (hC : ∀ i, D.rest ρ i n ≤ cC) :
    (overlap g n).cost (run D.m univ ρ) ≤ cA + Fintype.card 𝒥 * (cB + cC) := by
  rw [Overlap.cost]
  refine add_le_add ((D.cost_first_le hρ).trans hA) ?_
  refine (sum_le_sum fun i _ => (D.cost_term_le hρ i).trans (add_le_add (hB i) (hC i))).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

/-! #### The privacy of the overlap, Section 14.4 -/

/-- After all measurements the information between a part of the overlap and the system that purifies its
neighborhood is at most the one after the measurement on the sector `i` alone. -/
theorem privacy_le (hρ : IsDensity ρ) (i : 𝒥) {S : Finset W} (hS : S ⊆ g.block i (-6) 6) :
    cmi (run D.m univ ρ) (up (orig S)) ((overlap g n).N i) (overlap g n).Rec ≤
      cmi ((D.h i).run ρ) (up (orig S)) (up (both (g.block i (-6) 6)ᶜ)) {Sum.inr (Sum.inl i)} := by
  have hU : (univ : Finset (𝒥 ⊕ 𝒥 × Fin n)) = {Sum.inl i} ∪ univ.erase (Sum.inl i) := by
    rw [← insert_eq, insert_erase (mem_univ _)]
  rw [hU, run_union (fun r r' h => D.supp_disj h) (disjoint_singleton_left.mpr (notMem_erase _ _)),
    run_singleton, cmi_comm, cmi_comm _ (up (orig S))]
  refine cmi_run_le_of_subset ((D.h i).isDensity_run hρ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro r hr z hz
    have hr := (mem_erase.mp hr).1
    rcases r with j | ⟨j, l⟩
    · obtain ⟨x, rfl, h3, h4⟩ := D.mem_dom_inl.mp hz
      have : j ≠ i := fun h => hr (h ▸ rfl)
      simp
      grind
    · obtain ⟨x, rfl, h3, h4, h5⟩ := D.mem_dom_inr.mp hz
      have := v.ten_le (Nat.succ_le_of_lt l.2)
      simp
      grind
  · intro r hr
    rw [D.m_site, mem_singleton]
    exact fun h => (mem_erase.mp hr).1 (Sum.inr_injective h)
  · intro r _
    rw [D.m_site]
    exact inr_notMem_up
  · rw [disjoint_singleton_right]
    exact inr_notMem_up
  · rw [disjoint_left]
    intro z h1 h2
    rcases z with ⟨x, b⟩ | r
    · simp at h1 h2
      have := hS h2.1
      simp at this
      grind
    · simp at h1
  · intro z hz
    left
    rcases z with ⟨x, b⟩ | r
    · simp [Overlap.N, Overlap.G, overlap] at hz ⊢
      grind
    · simp [Overlap.N, overlap] at hz
  · intro z hz
    rw [mem_singleton] at hz
    subst hz
    exact mem_union_right _ (mem_image.mpr ⟨i, mem_univ i, rfl⟩)
  · intro z hz
    rcases mem_union.mp hz with h | h
    · obtain ⟨p, -, rfl⟩ := mem_map.mp h
      exact Or.inr (Or.inr ⟨Sum.inr p, by simp, D.m_site _⟩)
    · obtain ⟨j, -, rfl⟩ := mem_image.mp h
      by_cases hj : j = i
      · subst hj
        exact Or.inl (mem_singleton_self _)
      · exact Or.inr (Or.inr ⟨Sum.inl j, by simp [hj], D.m_site _⟩)

end Tests

/-! ### The Gibbs state of the sites -/

section Gibbs
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A C : Finset ι}

theorem totalHam_submatrix (K : Matrix (Part R A) (Part R A) ℂ) (Kc : Matrix (Part R C) (Part R C) ℂ)
    {B : Finset ι} (hB : B = univ) (hA : A ⊆ B) (hC : C ⊆ B) :
    ∃ e : Part R B ≃ Joint R, placeSub hA K + placeSub hC Kc = (place A K + place C Kc).submatrix e e ∧
      ∀ ρ : Matrix (Joint R) (Joint R) ℂ, marg B ρ = ρ.submatrix e e := by
  subst hB
  refine ⟨univEquiv, ?_, fun ρ => marg_univ ρ⟩
  rw [← PairedInformation.place_univ_submatrix, ← PairedInformation.place_univ_submatrix]
  rfl

/-- The pressure of `K_A + K_C` on `A ∪ C`, as the one on all registers. -/
theorem pressure_totalHam (h : A ∪ C = univ) (K : Matrix (Part R A) (Part R A) ℂ)
    (Kc : Matrix (Part R C) (Part R C) ℂ) :
    pressure (totalHam K Kc) = pressure (place A K + place C Kc) := by
  obtain ⟨e, h1, -⟩ := totalHam_submatrix K Kc h subset_union_left subset_union_right
  rw [totalHam, h1, pressure_submatrix]

/-- The reduction of the Gibbs state to `A ∪ C`, where this region contains all registers. -/
theorem marg_gibbsState (h : A ∪ C = univ) (K : Matrix (Part R A) (Part R A) ℂ)
    (Kc : Matrix (Part R C) (Part R C) ℂ) :
    marg (A ∪ C) (gibbsState (place A K + place C Kc)) = gibbsState (totalHam K Kc) := by
  obtain ⟨e, h1, h2⟩ := totalHam_submatrix K Kc h subset_union_left subset_union_right
  rw [totalHam, h1, gibbsState_submatrix, h2]

theorem isHermitian_place {K : Matrix (Part R A) (Part R A) ℂ} (hK : K.IsHermitian) :
    (place A K).IsHermitian := by rw [IsHermitian, ← place_conjTranspose, hK.eq]

end Gibbs

/-! ### The large family of registers -/

section Family
variable {W 𝒥 : Type} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {n : ℕ}
  (S : W → Type) [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
  (κ : 𝒥 → Type) [∀ i, Fintype (κ i)] (κ' : 𝒥 × Fin n → Type) [∀ p, Fintype (κ' p)]

/-- The sites and their copies, and records with the letters of all outcomes. The records of the sweeps have
one more letter for the case that the measurement is skipped. -/
def Fam : Regs W 𝒥 n → Type := Sum.elim (Doubled S) (Sum.elim κ fun p => Option (κ' p))

instance instFintypeFam : ∀ z, Fintype (Fam S κ κ' z)
  | Sum.inl p => inferInstanceAs (Fintype (S p.1))
  | Sum.inr (Sum.inl i) => inferInstanceAs (Fintype (κ i))
  | Sum.inr (Sum.inr p) => inferInstanceAs (Fintype (Option (κ' p)))

instance instDecidableEqFam : ∀ z, DecidableEq (Fam S κ κ' z)
  | Sum.inl p => inferInstanceAs (DecidableEq (S p.1))
  | Sum.inr (Sum.inl i) => Classical.decEq (κ i)
  | Sum.inr (Sum.inr p) => Classical.decEq (Option (κ' p))

variable {S κ κ'} {g : Sectors W 𝒥} (v : SweepLevels n) (Ex : ℕ → Finset W)

/-- The measurements of a set of copies as measurements in the large family. -/
def tests {M : ∀ i, κ i → Matrix (Part (Doubled S) (copy (g.block i (-6) 6)))
      (Part (Doubled S) (copy (g.block i (-6) 6))) ℂ} (hM : ∀ i, ∑ a, (M i a)ᴴ * M i a = 1)
    {N : ∀ p : 𝒥 × Fin n, κ' p → Matrix (Part (Doubled S) (copy (g.rim p.1 (v.b (p.2 + 1)) (v.b p.2))))
      (Part (Doubled S) (copy (g.rim p.1 (v.b (p.2 + 1)) (v.b p.2)))) ℂ}
    (hN : ∀ p, ∑ a, (N p a)ᴴ * N p a = 1) : Tests g v Ex (Fam S κ κ') where
  h i :=
    { Out := κ i
      dom := up (copy (g.block i (-6) 6))
      kraus := fun a => lift (R := Fam S κ κ') Function.Embedding.inl rfl (M i a)
      sum_kraus := sum_lift_gram (R := Fam S κ κ') Function.Embedding.inl rfl (hM i)
      site := Sum.inr (Sum.inl i)
      letter := fun a => a }
  st i k :=
    { outer := up (orig (lrim g i (v.a k) (v.p₀ k)))
      left := up (orig (lrim g i (v.p₀ k) (v.p₁ k)))
      inner := up (orig (lrim g i (v.p₁ k) (v.a (k + 1))))
      right := up (orig (g.rim i (v.q₀ k) (v.q₁ k) \ Ex k))
      Out := κ' (i, k)
      dom := up (copy (g.rim i (v.b (k + 1)) (v.b k)))
      kraus := fun a => lift (R := Fam S κ κ') Function.Embedding.inl rfl (N (i, k) a)
      sum_kraus := sum_lift_gram (R := Fam S κ κ') Function.Embedding.inl rfl (hN (i, k))
      site := Sum.inr (Sum.inr (i, k))
      letter := fun a => a
      letter_injective := fun _ _ h => h }
  h_site _ := rfl
  h_dom _ := rfl
  h_inj _ _ _ h := h
  st_site _ _ := rfl
  st_dom _ _ := rfl
  st_outer _ _ := rfl
  st_left _ _ := rfl
  st_inner _ _ := rfl
  st_right _ _ := rfl

end Family

end Separation

/-! ### The replacements with separate fields -/

namespace Sectors
open Reg
variable {W 𝒥 : Type*} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] (g : Sectors W 𝒥)

/-- The registers of the separate field on the sector `i`: the sites of `Bᵢ` and `Tᵢ`, with
`-10 ≤ v / H ≤ 10`, and the copies `Dᵢ` of the sites with `|v / H| ≤ 6`. -/
def fieldRegs (i : 𝒥) : Finset (W × Bool) := orig (g.block i (-10) 10) ∪ copy (g.block i (-6) 6)

/-- The registers of the replacements in Eq. (320): the sites with `v / H ≤ 10` and the copies of the sites
with `|v / H| ≤ 6`. -/
def replRegs : Finset (W × Bool) :=
  orig ({x | g.lev x ≤ 10} : Finset W) ∪ copy ({x | -6 ≤ g.lev x ∧ g.lev x ≤ 6} : Finset W)

theorem fieldRegs_subset (i : 𝒥) : g.fieldRegs i ⊆ g.replRegs := fun p hp => by
  simp [fieldRegs, replRegs] at hp ⊢
  tauto

theorem orig_A_subset : orig g.A ⊆ g.replRegs := fun p hp => by
  simp [replRegs] at hp ⊢
  exact Or.inl ⟨by linarith, hp.2⟩

variable {S : W → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

/-- An operator on some sites, as an operator on these registers of the doubled family. -/
def _root_.GibbsDepth.Reg.onOrig {A : Finset W} (K : Matrix (Part S A) (Part S A) ℂ) :
    Matrix (Part (Doubled S) (orig A)) (Part (Doubled S) (orig A)) ℂ :=
  K.submatrix (mapPart (R := Doubled S) (side false) rfl).symm
    (mapPart (R := Doubled S) (side false) rfl).symm

/-- **The replacement `K_A - ∑ᵢ Pᵢ` of Eq. (320)**, with a separate field `Pᵢ` on every sector. -/
def replaced (K : Matrix (Part S g.A) (Part S g.A) ℂ)
    (P : ∀ i, Matrix (Part (Doubled S) (g.fieldRegs i)) (Part (Doubled S) (g.fieldRegs i)) ℂ) :
    Matrix (Part (Doubled S) g.replRegs) (Part (Doubled S) g.replRegs) ℂ :=
  placeSub g.orig_A_subset (onOrig K) - ∑ i, placeSub (g.fieldRegs_subset i) (P i)

end Sectors

namespace Separation
open Reg Registers

section Assembly
variable {W 𝒥 : Type} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {n : ℕ}
  {S : W → Type} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
  {κ : 𝒥 → Type} [∀ i, Fintype (κ i)] {κ' : 𝒥 × Fin n → Type} [∀ p, Fintype (κ' p)]
  {g : Sectors W 𝒥} {v : SweepLevels n} {Ex : ℕ → Finset W}
  {M : ∀ i, κ i → Matrix (Part (Doubled S) (copy (g.block i (-6) 6)))
    (Part (Doubled S) (copy (g.block i (-6) 6))) ℂ} (hM : ∀ i, ∑ a, (M i a)ᴴ * M i a = 1)
  {N : ∀ p : 𝒥 × Fin n, κ' p → Matrix (Part (Doubled S) (copy (g.rim p.1 (v.b (p.2 + 1)) (v.b p.2))))
    (Part (Doubled S) (copy (g.rim p.1 (v.b (p.2 + 1)) (v.b p.2)))) ℂ}
  (hN : ∀ p, ∑ a, (N p a)ᴴ * N p a = 1)
  {ρ : Matrix (Joint (Fam S κ κ')) (Joint (Fam S κ κ')) ℂ}
  {Φ : Matrix (Joint (Doubled S)) (Joint (Doubled S)) ℂ}

theorem inr_notMem_range (r : 𝒥 ⊕ 𝒥 × Fin n) :
    (Sum.inr r : Regs W 𝒥 n) ∉ Set.range (Function.Embedding.inl : W × Bool ↪ Regs W 𝒥 n) := by
  rintro ⟨p, h⟩
  exact Sum.inl_ne_inr h

/-- The matrices of a measurement, read in the large family. -/
theorem gram_fam {κ₀ : Type} [Fintype κ₀] {D : Finset (W × Bool)}
    {M₀ : κ₀ → Matrix (Reg.Part (Doubled S) D) (Reg.Part (Doubled S) D) ℂ} (h : ∑ a, (M₀ a)ᴴ * M₀ a = 1) :
    ∑ a, (M₀ a)ᴴ * M₀ a =
      (1 : Matrix (Reg.Part (fun p => Fam S κ κ' (Function.Embedding.inl p)) D)
        (Reg.Part (fun p => Fam S κ κ' (Function.Embedding.inl p)) D) ℂ) := h

/-- The information after the measurement on one sector. -/
theorem cmi_h_run (hρ : IsDensity ρ) (hΦ : pull (R := Fam S κ κ') Function.Embedding.inl ρ = Φ) (i : 𝒥)
    (X E : Finset W) :
    cmi (((tests v Ex hM hN).h i).run ρ) (up (orig X)) (up (both E)) {Sum.inr (Sum.inl i)} =
      infoAfter (copy (g.block i (-6) 6)) (M i) Φ (orig X) (both E) := by
  subst hΦ
  have hr : (fun a => a : κ i → Fam S κ κ' (Sum.inr (Sum.inl i))).Injective := fun _ _ h => h
  have h0 := gram_fam (κ := κ) (κ' := κ') (hM i)
  exact cmi_record_lift (R := Fam S κ κ') (A := orig X) (C := both E) (D := copy (g.block i (-6) 6))
    (s := Sum.inr (Sum.inl i)) (S := up (copy (g.block i (-6) 6))) (κ := κ i)
    Function.Embedding.inl hρ rfl (M := M i) h0 (r := fun a => a) hr (inr_notMem_range _)

/-- The information after the measurement of one step without the coin. -/
theorem cmi_plain_run (hρ : IsDensity ρ) (hΦ : pull (R := Fam S κ κ') Function.Embedding.inl ρ = Φ)
    (i : 𝒥) (k : Fin n) (X E : Finset W) :
    cmi (((tests v Ex hM hN).st i k).plain.run ρ) (up (both E)) (up (orig X)) {Sum.inr (Sum.inr (i, k))} =
      infoAfter (copy (g.rim i (v.b (k + 1)) (v.b k))) (N (i, k)) Φ (orig X) (both E) := by
  subst hΦ
  have hr : (fun a => some a : κ' (i, k) → Fam S κ κ' (Sum.inr (Sum.inr (i, k)))).Injective :=
    fun _ _ h => Option.some_injective _ h
  have h0 := gram_fam (κ := κ) (κ' := κ') (hN (i, k))
  rw [cmi_comm]
  exact cmi_record_lift (R := Fam S κ κ') (A := orig X) (C := both E)
    (D := copy (g.rim i (v.b (k + 1)) (v.b k))) (s := Sum.inr (Sum.inr (i, k)))
    (S := up (copy (g.rim i (v.b (k + 1)) (v.b k)))) (κ := κ' (i, k))
    Function.Embedding.inl hρ rfl (M := N (i, k)) h0 (r := fun a => some a) hr (inr_notMem_range _)

/-- Information of the sites and copies in the large family. -/
theorem cmi_up (hΦ : pull (R := Fam S κ κ') Function.Embedding.inl ρ = Φ) (X Y Z : Finset (W × Bool)) :
    cmi ρ (up X) (up Y) (up Z) = cmi Φ X Y Z := by
  subst hΦ
  exact (cmi_pull (R := Fam S κ κ') Function.Embedding.inl ρ X Y Z).symm

/-- A state of the large family for a state of the sites and the copies. -/
theorem exists_base [∀ x, Nonempty (S x)] (hκ : ∀ i, Nonempty (κ i)) (hΦ : IsDensity Φ) :
    ∃ ρ : Matrix (Joint (Fam S κ κ')) (Joint (Fam S κ κ')) ℂ, IsDensity ρ ∧
      pull (R := Fam S κ κ') Function.Embedding.inl ρ = Φ := by
  have h : ∀ z, Nonempty (Fam S κ κ' z) := by
    rintro (p | i | p)
    · exact inferInstanceAs (Nonempty (S p.1))
    · exact hκ i
    · exact inferInstanceAs (Nonempty (Option (κ' p)))
  let w₀ : Joint (Fam S κ κ') := fun z => (h z).some
  exact ⟨extend (R := Fam S κ κ') Function.Embedding.inl w₀ Φ,
    isDensity_extend (R := Fam S κ κ') (φ := Function.Embedding.inl) hΦ w₀,
    pull_extend (R := Fam S κ κ') Function.Embedding.inl w₀ Φ⟩

theorem nonempty_of_gram {X κ : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype κ]
    {M : κ → Matrix X X ℂ} (hM : ∑ a, (M a)ᴴ * M a = 1) : Nonempty κ := by
  by_contra h
  rw [not_nonempty_iff] at h
  rw [univ_eq_empty, sum_empty] at hM
  obtain ⟨x⟩ := ‹Nonempty X›
  have := congrFun (congrFun hM x) x
  simp at this

/-! #### The assumptions of Proposition 11 -/

/-- A Hamiltonian on some sites as an operator of the large family. -/
def big {A : Finset W} (K : Matrix (Part S A) (Part S A) ℂ) :
    Matrix (Part (Fam S κ κ') (up (orig A))) (Part (Fam S κ κ') (up (orig A))) ℂ :=
  lift (R := Fam S κ κ') Function.Embedding.inl rfl (onOrig K)

theorem onOrig_eq {A : Finset W} (K : Matrix (Part S A) (Part S A) ℂ) :
    onOrig K = lift (R := Doubled S) (side false) rfl K := rfl

theorem norm_big {A : Finset W} (K : Matrix (Part S A) (Part S A) ℂ) :
    ‖(big K : Matrix (Part (Fam S κ κ') _) _ ℂ)‖ = ‖K‖ :=
  (norm_lift (R := Fam S κ κ') _ _ _).trans (norm_lift (R := Doubled S) _ _ _)

theorem big_isHermitian {A : Finset W} {K : Matrix (Part S A) (Part S A) ℂ} (hK : K.IsHermitian) :
    (big K : Matrix (Part (Fam S κ κ') _) _ ℂ).IsHermitian := (hK.submatrix _).submatrix _

theorem overlap_union : (orig g.A ∪ orig g.C).map (Function.Embedding.inl : W × Bool ↪ Regs W 𝒥 n) =
    (overlap g n).A ∪ (overlap g n).C := map_union _ _

theorem A_union_C : g.A ∪ g.C = univ := by
  ext x
  simp
  exact (le_total (g.lev x) 1).imp id fun h => by linarith

/-- The total Hamiltonian in the large family. -/
theorem totalHam_big (K : Matrix (Part S g.A) (Part S g.A) ℂ) (Kc : Matrix (Part S g.C) (Part S g.C) ℂ) :
    totalHam (big K : Matrix (Part (Fam S κ κ') (overlap g n).A) _ ℂ)
        (big Kc : Matrix (Part (Fam S κ κ') (overlap g n).C) _ ℂ) =
      lift (R := Fam S κ κ') Function.Embedding.inl overlap_union
        (lift (R := Doubled S) (side false) (map_union _ _) (totalHam K Kc)) := by
  have h1 := lift_totalHam (R := Fam S κ κ') Function.Embedding.inl (A := orig g.A) (C := orig g.C) rfl rfl
    (onOrig K) (onOrig Kc)
  have h2 := lift_totalHam (R := Doubled S) (side false) (A := g.A) (C := g.C) rfl rfl K Kc
  exact h1.trans (congrArg _ h2)

theorem pressure_big (K : Matrix (Part S g.A) (Part S g.A) ℂ) (Kc : Matrix (Part S g.C) (Part S g.C) ℂ) :
    pressure (totalHam (big K : Matrix (Part (Fam S κ κ') (overlap g n).A) _ ℂ)
        (big Kc : Matrix (Part (Fam S κ κ') (overlap g n).C) _ ℂ)) =
      pressure (place g.A K + place g.C Kc) := by
  rw [totalHam_big]
  refine (pressure_lift (R := Fam S κ κ') _ _ _).trans ?_
  refine (pressure_lift (R := Doubled S) _ _ _).trans ?_
  exact pressure_totalHam A_union_C K Kc

/-- The reductions of the Gibbs state in the large family. -/
theorem margSub_gibbs_big (K : Matrix (Part S g.A) (Part S g.A) ℂ) (Kc : Matrix (Part S g.C) (Part S g.C) ℂ)
    {X : Finset W} (hX : up (orig X) ⊆ (overlap g n).A ∪ (overlap g n).C) :
    margSub hX (gibbsState (totalHam (big K : Matrix (Part (Fam S κ κ') (overlap g n).A) _ ℂ)
        (big Kc : Matrix (Part (Fam S κ κ') (overlap g n).C) _ ℂ))) =
      big (marg X (gibbsState (place g.A K + place g.C Kc))) := by
  have hX' : X ⊆ g.A ∪ g.C := by rw [A_union_C]; exact subset_univ _
  have hX2 : orig X ⊆ orig g.A ∪ orig g.C := by
    rw [orig, orig, orig, ← map_union]
    exact map_subset_map.mpr hX'
  have h1 := congrArg (margSub (R := Fam S κ κ') hX)
    (congrArg gibbsState (totalHam_big (κ := κ) (κ' := κ') K Kc))
  have h2 := gibbsState_lift (R := Fam S κ κ') Function.Embedding.inl overlap_union
    (lift (R := Doubled S) (side false) (map_union _ _) (totalHam K Kc))
  have h3 := gibbsState_lift (R := Doubled S) (side false) (map_union _ _) (totalHam K Kc)
  have h4 := lift_margSub (R := Fam S κ κ') Function.Embedding.inl (A := orig X) rfl overlap_union hX2 hX
    (lift (R := Doubled S) (side false) (map_union _ _) (gibbsState (totalHam K Kc)))
  have h5 := lift_margSub (R := Doubled S) (side false) (A := X) rfl (map_union _ _) hX' hX2
    (gibbsState (totalHam K Kc))
  have h6 : margSub hX' (gibbsState (totalHam K Kc)) =
      marg X (gibbsState (place g.A K + place g.C Kc)) := by
    rw [← marg_gibbsState A_union_C, margSub_marg]
  refine h1.trans ?_
  refine (congrArg (margSub (R := Fam S κ κ') hX) (h2.trans (congrArg _ h3))).trans ?_
  refine h4.symm.trans ?_
  exact congrArg (lift (R := Fam S κ κ') Function.Embedding.inl rfl) (h5.symm.trans (congrArg _ h6))

end Assembly

end Separation

namespace Sectors
open Reg
variable {W 𝒥 : Type} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {S : W → Type}
  [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

/-- **The Hamiltonians and the two pressure comparisons.** The operators `Kp`, `Km` act on the sites with
`v / H ≤ 1`, and `Kc` on those with `v / H ≥ -1`. The number `Λ` bounds all sizes. -/
structure Comparison (g : Sectors W 𝒥) (Kp Km : Matrix (Reg.Part S g.A) (Reg.Part S g.A) ℂ)
    (Kc : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ) (η η₀ H₀ Λ : ℝ) : Prop where
  Kp_herm : Kp.IsHermitian
  Km_herm : Km.IsHermitian
  Kc_herm : Kc.IsHermitian
  /-- Eq. (311) for the plus sign. -/
  joint : CompatiblePressure Kp Kc η
  /-- Eq. (320), the comparison for all separate fields of norm at most `H₀`. -/
  fields : ∀ P : ∀ i, Matrix (Reg.Part (Doubled S) (g.fieldRegs i)) (Reg.Part (Doubled S) (g.fieldRegs i)) ℂ,
    (∀ i, (P i).IsHermitian ∧ ‖P i‖ ≤ H₀) → pressure (g.replaced Km P) - η₀ ≤ pressure (g.replaced Kp P)
  field_pos : 0 < H₀
  one_le : 1 ≤ Λ
  /-- The log dimension of all sites. -/
  dim_le : ∑ x, Real.log (Fintype.card (S x)) ≤ Λ
  /-- The number of sectors. -/
  card_le : (Fintype.card 𝒥 : ℝ) ≤ Λ
  Kp_le : ‖Kp‖ ≤ Λ
  Km_le : ‖Km‖ ≤ Λ
  Kc_le : ‖Kc‖ ≤ Λ

end Sectors

namespace Separation
open Reg Registers

section Assumptions
variable {W 𝒥 : Type} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {n : ℕ}
  {S : W → Type} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
  {κ : 𝒥 → Type} [∀ i, Fintype (κ i)] {κ' : 𝒥 × Fin n → Type} [∀ p, Fintype (κ' p)]
  {g : Sectors W 𝒥} {v : SweepLevels n} {Ex : ℕ → Finset W} (D : Tests g v Ex (Fam S κ κ'))
  {ρ : Matrix (Joint (Fam S κ κ')) (Joint (Fam S κ κ')) ℂ}
  {Φ : Matrix (Joint (Doubled S)) (Joint (Doubled S)) ℂ} {σ : Matrix (Joint S) (Joint S) ℂ}
  {Kp Km : Matrix (Reg.Part S g.A) (Reg.Part S g.A) ℂ} {Kc : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ}
  {η η₀ H₀ Λ : ℝ}

/-- The measurements do not change the state of the sites. -/
theorem marg_sites (hΦ : pull (R := Fam S κ κ') Function.Embedding.inl ρ = Φ)
    (hσ : pull (R := Doubled S) (side false) Φ = σ) (X : Finset W) :
    marg (up (orig X)) (run D.m univ ρ) = big (marg X σ) := by
  rw [marg_run fun r _ => ?_]
  · have h1 := marg_eq_lift (R := Fam S κ κ') Function.Embedding.inl (A := orig X) rfl ρ
    have h2 := marg_eq_lift (R := Doubled S) (side false) (A := X) rfl Φ
    subst hΦ hσ
    exact h1.trans (congrArg (lift (R := Fam S κ κ') Function.Embedding.inl rfl) h2)
  · rw [Measurement.supp, disjoint_insert_right, D.m_site]
    refine ⟨inr_notMem_up, disjoint_left.mpr fun z h1 h2 => ?_⟩
    rcases r with i | ⟨i, k⟩
    · obtain ⟨x, rfl, -⟩ := D.mem_dom_inl.mp h2
      simp at h1
    · obtain ⟨x, rfl, -⟩ := D.mem_dom_inr.mp h2
      simp at h1

theorem fieldRegs_map (i : 𝒥) :
    (g.fieldRegs i).map (Function.Embedding.inl : W × Bool ↪ Regs W 𝒥 n) = (overlap g n).G i := by
  ext z
  change z ∈ up (g.fieldRegs i) ↔ _
  rcases z with ⟨x, b⟩ | r
  · simp [Sectors.fieldRegs, Overlap.G, overlap]
    grind
  · simp [Overlap.G, overlap]

theorem replRegs_map :
    g.replRegs.map (Function.Embedding.inl : W × Bool ↪ Regs W 𝒥 n) = (overlap g n).S := by
  ext z
  change z ∈ up g.replRegs ↔ _
  rcases z with ⟨x, b⟩ | r
  · simp [Sectors.replRegs, Overlap.S, Overlap.E, overlap]
    grind
  · simp [Overlap.S, Overlap.E, overlap]

/-- The replacements of Eq. (320) in the large family. -/
theorem replaced_big (K : Matrix (Reg.Part S g.A) (Reg.Part S g.A) ℂ)
    (P : ∀ i, Matrix (Reg.Part (Fam S κ κ') ((overlap g n).G i))
      (Reg.Part (Fam S κ κ') ((overlap g n).G i)) ℂ) :
    (overlap g n).replaced (big K) P = lift (R := Fam S κ κ') Function.Embedding.inl replRegs_map
      (g.replaced K fun i => unlift (R := Fam S κ κ') Function.Embedding.inl (fieldRegs_map i) (P i)) := by
  have h1 := lift_placeSub (R := Fam S κ κ') Function.Embedding.inl (A := orig g.A) rfl replRegs_map
    g.orig_A_subset (overlap g n).A_sub_S (onOrig K)
  have h2 : ∀ i, placeSub ((overlap g n).G_sub_S i) (P i) =
      lift (R := Fam S κ κ') Function.Embedding.inl replRegs_map (placeSub (g.fieldRegs_subset i)
        (unlift (R := Fam S κ κ') Function.Embedding.inl (fieldRegs_map i) (P i))) := fun i => by
    rw [lift_placeSub (R := Fam S κ κ') Function.Embedding.inl (fieldRegs_map i) replRegs_map
      (g.fieldRegs_subset i) ((overlap g n).G_sub_S i), lift_unlift]
  have h3 := lift_sum (R := Fam S κ κ') Function.Embedding.inl univ replRegs_map fun i =>
    placeSub (g.fieldRegs_subset i) (unlift (R := Fam S κ κ') Function.Embedding.inl (fieldRegs_map i) (P i))
  rw [Overlap.replaced, sum_congr rfl fun i _ => h2 i]
  refine (congrArg₂ (· - ·) h1.symm h3.symm).trans ?_
  exact (lift_sub (R := Fam S κ κ') Function.Embedding.inl replRegs_map _ _).symm

/-- **The assumptions of Proposition 11** for the state after all measurements. -/
theorem fieldComparison (h : g.Comparison Kp Km Kc η η₀ H₀ Λ) (hinj : ∀ i, (D.h i).letter.Injective)
    (hρ : IsDensity ρ) (hΦ : pull (R := Fam S κ κ') Function.Embedding.inl ρ = Φ) (hv : ∃ w, Φ = ket w)
    (hσ : pull (R := Doubled S) (side false) Φ = gibbsState (place g.A Km + place g.C Kc)) :
    FieldComparison (overlap g n) (big Kp) (big Km) (big Kc) (run D.m univ ρ) η η₀ H₀ (2 * Λ) := by
  have hsupp := fun r r' h => D.supp_disj (r := r) (r' := r') h
  have hRec : (univ.image fun r => (D.m r).site) = (overlap g n).Rec := by
    ext z
    simp only [mem_image, mem_univ, true_and, D.m_site, Overlap.Rec, mem_union, overlap, mem_map,
      Function.Embedding.trans_apply]
    constructor
    · rintro ⟨i | p, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
      · exact Or.inl ⟨p, rfl⟩
    · rintro (⟨p, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Sum.inr p, rfl⟩
      · exact ⟨Sum.inl i, rfl⟩
  have hω : IsDensity (run D.m univ ρ) := isDensity_run _ hρ
  have hW : ∀ r, (D.m r).site ∉ (overlap g n).W := fun r => by
    rw [D.m_site]
    exact inr_notMem_up
  have hΛ := h.one_le
  refine
    { Kp_herm := big_isHermitian h.Kp_herm
      Km_herm := big_isHermitian h.Km_herm
      Kc_herm := big_isHermitian h.Kc_herm
      dens := hω
      classical := fun z hz => ?_
      pure := fun r _ => ?_
      marg_A := ?_
      joint := ?_
      fields := fun P hP => ?_
      field_pos := h.field_pos
      one_le := by linarith
      dim_le := ?_
      card_le := h.card_le.trans (by linarith)
      Kp_le := (norm_big Kp).le.trans (h.Kp_le.trans (by linarith))
      Km_le := (norm_big Km).le.trans (h.Km_le.trans (by linarith))
      Kc_le := (norm_big Kc).le.trans (h.Kc_le.trans (by linarith)) }
  · rw [← hRec] at hz
    obtain ⟨r, -, rfl⟩ := mem_image.mp hz
    exact classical_run hsupp (mem_univ r) ρ
  · refine exists_ket_condOn (pure_run hsupp (fun r => ?_) hW (fun r => D.dom_sub r) ?_ univ hRec r) hω
    · rcases r with i | ⟨i, k⟩
      · exact hinj i
      · exact (D.st i k).letter_injective
    · obtain ⟨w, hw⟩ := hv
      have h1 := marg_eq_lift (R := Fam S κ κ') Function.Embedding.inl (A := univ) rfl ρ
      have h2 : marg univ (pull (R := Fam S κ κ') Function.Embedding.inl ρ) =
          (ket w).submatrix univEquiv univEquiv := by
        rw [marg_univ, hΦ, hw]
        rfl
      rw [h2] at h1
      exact ⟨_, h1⟩
  · exact (marg_sites D hΦ hσ g.A).trans (margSub_gibbs_big Km Kc _).symm
  · exact compatiblePressure_lift (R := Fam S κ κ') Function.Embedding.inl (A := orig g.A) (C := orig g.C)
      rfl rfl (compatiblePressure_lift (R := Doubled S) (side false) (A := g.A) (C := g.C) rfl rfl h.joint)
  · rw [replaced_big, replaced_big]
    have h1 := h.fields (fun i => unlift (R := Fam S κ κ') Function.Embedding.inl (fieldRegs_map i) (P i))
      fun i => ⟨unlift_isHermitian (R := Fam S κ κ') _ _ (hP i).1,
        (norm_unlift (R := Fam S κ κ') _ _ _).le.trans (hP i).2⟩
    have h2 := fun K => pressure_lift (R := Fam S κ κ') Function.Embedding.inl replRegs_map
      (g.replaced K fun i => unlift (R := Fam S κ κ') Function.Embedding.inl (fieldRegs_map i) (P i))
    exact (sub_le_sub_right (h2 Km).le η₀).trans (h1.trans (h2 Kp).ge)
  · have h1 : ∑ z ∈ (overlap g n).W, Real.log (Fintype.card (Fam S κ κ' z)) =
        ∑ p : W × Bool, Real.log (Fintype.card (S p.1)) := sum_map _ _ _
    have h2 : ∀ x : W, ∑ b : Bool, Real.log (Fintype.card (S (x, b).1)) =
        2 * Real.log (Fintype.card (S x)) := fun x => by rw [Fintype.sum_bool, two_mul]
    rw [h1, Fintype.sum_prod_type, sum_congr rfl fun x _ => h2 x, ← mul_sum]
    linarith [h.dim_le]

end Assumptions

end Separation

/-! ### Measurements that shield a region -/

namespace Reg

section Shielded
variable {W : Type} [Fintype W] [DecidableEq W] {S : W → Type} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

/-- **The conclusion of Proposition 7 and of Eq. (213), in the form that is used here.** Some finite
measurement of the copies of the sites in `Q`, in the canonical vector of `σ`, leaves at most the information
`ε` between the sites in `X` and the sites in `E` with their copies, on average over the outcomes. The same
measurement leaves at most the information `ε'` for the sites in `X'`. -/
def Shielded₂ (σ : Matrix (Joint S) (Joint S) ℂ) (Q E X X' : Finset W) (ε ε' : ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (M : κ → Matrix (Part (Doubled S) (copy Q)) (Part (Doubled S) (copy Q)) ℂ),
    ∑ a, (M a)ᴴ * M a = 1 ∧ infoAfter (copy Q) M (canonical σ) (orig X) (both E) ≤ ε ∧
      infoAfter (copy Q) M (canonical σ) (orig X') (both E) ≤ ε'

/-- The version of `Shielded₂` with one region. -/
def Shielded (σ : Matrix (Joint S) (Joint S) ℂ) (Q E X : Finset W) (ε : ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (M : κ → Matrix (Part (Doubled S) (copy Q)) (Part (Doubled S) (copy Q)) ℂ),
    ∑ a, (M a)ᴴ * M a = 1 ∧ infoAfter (copy Q) M (canonical σ) (orig X) (both E) ≤ ε

end Shielded

end Reg

namespace Separation
open Reg Registers

section Shields
variable {W : Type} [Fintype W] [DecidableEq W] {S : W → Type} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
  {σ : Matrix (Joint S) (Joint S) ℂ} {Q Q' E E' X X' Y Y' : Finset W} {ε ε' : ℝ}

theorem disjoint_orig_both (h : Disjoint X E) : Disjoint (orig X) (both E) := by
  rw [disjoint_left] at h ⊢
  intro p h1 h2
  exact h (mem_orig.mp h1).1 (mem_both.mp h2)

/-- A larger region may be measured, and registers may be discarded. -/
theorem _root_.GibbsDepth.Reg.Shielded₂.mono (hσ : IsDensity σ) (h : Shielded₂ σ Q E X X' ε ε')
    (hQ : Q ⊆ Q') (hE : E' ⊆ E) (hd : Disjoint X E) (hd' : Disjoint X' E) (hY : Y ⊆ X) (hY' : Y' ⊆ X') :
    Shielded₂ σ Q' E' Y Y' ε ε' := by
  obtain ⟨κ, _, M, hM, h1, h2⟩ := h
  have hQc : copy Q ⊆ copy Q' := map_subset_map.mpr hQ
  have hEb : both E' ⊆ both E := fun p hp => by simp at hp ⊢; exact hE hp
  have hΦ : IsDensity (canonical σ) := isDensity_canonical hσ
  refine ⟨κ, _, fun a => placeSub hQc (M a), sum_placeSub_gram hQc hM, ?_, ?_⟩
  · rw [infoAfter_placeSub]
    exact (infoAfter_mono hΦ M (disjoint_orig_both hd) (map_subset_map.mpr hY) hEb).trans h1
  · rw [infoAfter_placeSub]
    exact (infoAfter_mono hΦ M (disjoint_orig_both hd') (map_subset_map.mpr hY') hEb).trans h2

theorem _root_.GibbsDepth.Reg.Shielded.two (hσ : IsDensity σ) (h : Shielded σ Q E X ε) (hd : Disjoint X E)
    (hY : X' ⊆ X) : Shielded₂ σ Q E X X' ε ε := by
  obtain ⟨κ, _, M, hM, h1⟩ := h
  exact ⟨κ, _, M, hM, h1, (infoAfter_mono (isDensity_canonical hσ) M (disjoint_orig_both hd)
    (map_subset_map.mpr hY) Subset.rfl).trans h1⟩

theorem _root_.GibbsDepth.Reg.Shielded₂.one (h : Shielded₂ σ Q E X X' ε ε') : Shielded σ Q E X ε := by
  obtain ⟨κ, _, M, hM, h1, -⟩ := h
  exact ⟨κ, _, M, hM, h1⟩

theorem _root_.GibbsDepth.Reg.Shielded.mono (hσ : IsDensity σ) (h : Shielded σ Q E X ε) (hQ : Q ⊆ Q')
    (hE : E' ⊆ E) (hd : Disjoint X E) (hY : Y ⊆ X) : Shielded σ Q' E' Y ε :=
  ((h.two hσ hd Subset.rfl).mono hσ hQ hE hd hd hY hY).one

end Shields

/-! ### The information costs in terms of the state of the sites -/

namespace Tests

section StepInfo
variable {W 𝒥 : Type*} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {n : ℕ}
  {R : Regs W 𝒥 n → Type*} [∀ z, Fintype (R z)] [∀ z, DecidableEq (R z)]
  {g : Sectors W 𝒥} {v : SweepLevels n} {Ex : ℕ → Finset W} (D : Tests g v Ex R)
  {ρ : Matrix (Joint R) (Joint R) ℂ}

/-- Undoing the extra conditioning on the sites in `Ex k`, as in Section 14.6. With `Ex k = ∅` this is the
estimate for full belts. -/
theorem step_info_le (hρ : IsDensity ρ) (i : 𝒥) (k : Fin n) :
    cmi ρ (up (both (g.block i (v.p₀ k) (v.q₁ k))ᶜ)) ((D.st i k).inner ∪ interval g v i (k + 1))
        ((D.st i k).left ∪ (D.st i k).right) ≤
      cmi ρ (up (both (g.block i (v.p₀ k) (v.q₁ k))ᶜ)) (up (both (g.block i (v.p₁ k) (v.q₀ k) \ Ex k)))
        (up (orig (g.block i (v.p₀ k) (v.q₁ k) \ (g.block i (v.p₁ k) (v.q₀ k) \ Ex k)))) +
      2 * (∑ x ∈ Ex k, Real.log (Fintype.card (R (Sum.inl (x, false)))) +
        ∑ x ∈ Ex k, Real.log (Fintype.card (R (Sum.inl (x, true))))) := by
  have va := v.left_le k k.2
  have vb := v.right_le k k.2
  have va1 := v.a_le_one k.2
  have vb1 := v.ten_le k.2
  have hin := D.st_inner i k
  have hle := D.st_left i k
  have hri := D.st_right i k
  have h := cmi_le_cmi_add_sum_log_card hρ (X := up (both (g.block i (v.p₀ k) (v.q₁ k))ᶜ))
    (C := (D.st i k).inner ∪ interval g v i (k + 1))
    (C₀ := up (both (g.block i (v.p₁ k) (v.q₀ k) \ Ex k))) (B := (D.st i k).left ∪ (D.st i k).right)
    (E₁ := up (orig (g.block i (v.p₀ k) (v.q₁ k) ∩ Ex k)))
    (E₂ := up (copy (g.block i (v.p₁ k) (v.q₀ k) ∩ Ex k))) ?_ ?_
  · have e : (D.st i k).left ∪ (D.st i k).right ∪ up (orig (g.block i (v.p₀ k) (v.q₁ k) ∩ Ex k)) =
        up (orig (g.block i (v.p₀ k) (v.q₁ k) \ (g.block i (v.p₁ k) (v.q₀ k) \ Ex k))) := by
      ext z
      rcases z with ⟨x, b⟩ | r
      · by_cases hx : x ∈ Ex k
        · simp [hle, hri, hx]
          grind
        · simp [hle, hri, hx]
          grind
      · simp [hle, hri]
    rw [e] at h
    refine h.trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le_two) _)
    · rw [up, sum_map, orig, sum_map]
      exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun x _ _ => log_card_nonneg (R := R) _
    · rw [up, sum_map, copy, sum_map]
      exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun x _ _ => log_card_nonneg (R := R) _
  · rw [disjoint_left]
    intro z h1 h2
    rcases z with ⟨x, b⟩ | r
    · simp at h1 h2
      grind
    · simp at h1
  · intro z hz
    rcases z with ⟨x, b⟩ | r
    · by_cases hx : x ∈ Ex k
      · cases b
        · simp [hin, interval, hx] at hz ⊢
          grind
        · simp [hin, interval, hx] at hz ⊢
          grind
      · simp [hin, interval, hx] at hz ⊢
        grind
    · simp [hin, interval] at hz

end StepInfo

end Tests

section Existence
variable {W 𝒥 : Type} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {n : ℕ}
  {S : W → Type} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] [∀ x, Nonempty (S x)]
  {g : Sectors W 𝒥} {v : SweepLevels n} {Ex : ℕ → Finset W}
  {Kp Km : Matrix (Reg.Part S g.A) (Reg.Part S g.A) ℂ} {Kc : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ}
  {η η₀ H₀ Λ : ℝ}

/-- **The state after all measurements.** All measurements are chosen for the canonical vector of `σ`. The
state satisfies the assumptions of Proposition 11, and the information costs are bounded by the ones in the
canonical vector. -/
theorem exists_state (h : g.Comparison Kp Km Kc η η₀ H₀ Λ) {σ : Matrix (Joint S) (Joint S) ℂ}
    (hσ : σ = gibbsState (place g.A Km + place g.C Kc)) {Y Y' : 𝒥 → Finset W} {ε₁ ε₁' cA cB c₁ c₂ : ℝ}
    {e e' l : ℕ → ℝ} {n₁ : ℕ} (hn : n₁ ≤ n) (hY : ∀ i, Y i ⊆ g.block i (-6) 6)
    (hY' : ∀ i, Y' i ⊆ g.block i (-6) 6)
    (hpriv : ∀ i, Shielded₂ σ (g.block i (-6) 6) (g.block i (-6) 6)ᶜ (Y i) (Y' i) ε₁ ε₁')
    (hdet : ∀ i, ∀ k < n, Shielded σ (g.rim i (v.b (k + 1)) (v.b k)) (g.rim i (v.b (k + 1)) (v.b k))ᶜ
      (g.rim i (v.q₀ k) (v.q₁ k) \ Ex k) (e' k))
    (hA : cmi (canonical σ) (both g.V) (both g.Cᶜ) (orig (g.C \ g.V)) ≤ cA)
    (hB : ∀ i, cmi (canonical σ) (both (g.block i (-6) 6)) (both (g.block i (-10) 10)ᶜ)
      (orig (g.block i (-10) 10 \ g.block i (-6) 6)) ≤ cB)
    (hC : ∀ i, ∀ k < n, cmi (canonical σ) (both (g.block i (v.p₁ k) (v.q₀ k) \ Ex k))
      (both (g.block i (v.p₀ k) (v.q₁ k))ᶜ)
      (orig (g.block i (v.p₀ k) (v.q₁ k) \ (g.block i (v.p₁ k) (v.q₀ k) \ Ex k))) ≤ e k)
    (hl : ∀ k < n, ∑ x ∈ Ex k, Real.log (Fintype.card (S x)) ≤ l k) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h1 : ∀ k < n₁, e k + 4 * l k + e' k ≤ c₁) (h2 : ∀ k < n, n₁ ≤ k → e k + 4 * l k + e' k ≤ c₂) :
    ∃ (κ : 𝒥 → Type) (_ : ∀ i, Fintype (κ i)) (κ' : 𝒥 × Fin n → Type) (_ : ∀ p, Fintype (κ' p))
      (ω : Matrix (Joint (Fam S κ κ')) (Joint (Fam S κ κ')) ℂ),
      FieldComparison (overlap g n) (big Kp) (big Km) (big Kc) ω η η₀ H₀ (2 * Λ) ∧
      (overlap g n).cost ω ≤
        cA + Fintype.card 𝒥 * (cB + (4 * Λ / 2 ^ n + 2 * c₁ / 2 ^ (n - n₁) + 2 * c₂)) ∧
      (∀ i, cmi ω (up (orig (Y i))) ((overlap g n).N i) (overlap g n).Rec ≤ ε₁) ∧
      (∀ i, cmi ω (up (orig (Y' i))) ((overlap g n).N i) (overlap g n).Rec ≤ ε₁') ∧
      ∀ X : Finset W, marg (up (orig X)) ω = big (marg X σ) := by
  have hK : (place g.A Km + place g.C Kc).IsHermitian :=
    (isHermitian_place h.Km_herm).add (isHermitian_place h.Kc_herm)
  have hσd : IsDensity σ := hσ ▸ isDensity_gibbsState hK
  have hΦd : IsDensity (canonical σ) := isDensity_canonical hσd
  choose κ fκ M hM hM1 hM2 using hpriv
  have hdet' : ∀ p : 𝒥 × Fin n, Shielded σ (g.rim p.1 (v.b (p.2 + 1)) (v.b p.2))
      (g.rim p.1 (v.b (p.2 + 1)) (v.b p.2))ᶜ (g.rim p.1 (v.q₀ p.2) (v.q₁ p.2) \ Ex p.2) (e' p.2) :=
    fun p => hdet p.1 p.2 p.2.2
  choose κ' fκ' N hN hN1 using hdet'
  have hκ : ∀ i, Nonempty (κ i) := fun i => nonempty_of_gram (hM i)
  obtain ⟨ρ, hρ, hΦ⟩ := exists_base (κ := κ) (κ' := κ') hκ hΦd
  set D := tests v Ex hM hN with hD
  have hdim : ∑ p : W × Bool, Real.log (Fintype.card (Fam S κ κ' (Sum.inl p))) ≤ 2 * Λ := by
    have h1 : ∀ x : W, ∑ b : Bool, Real.log (Fintype.card (Fam S κ κ' (Sum.inl (x, b)))) =
        2 * Real.log (Fintype.card (S x)) := fun x => by
      rw [Fintype.sum_bool, two_mul]
      rfl
    rw [Fintype.sum_prod_type, sum_congr rfl fun x _ => h1 x, ← mul_sum]
    linarith [h.dim_le]
  refine ⟨κ, fκ, κ', fκ', run D.m univ ρ, ?_, ?_, fun i => ?_, fun i => ?_, fun X => ?_⟩
  · refine fieldComparison D h D.h_inj hρ hΦ ⟨_, rfl⟩ ?_
    rw [← hσ]
    exact (pull_vecJoint (rootOf σ)).trans (rootOf_mul_conjTranspose hσd.psd)
  · refine D.cost_le hρ ?_ (fun i => ?_) fun i => ?_
    · exact (cmi_up hΦ _ _ _).le.trans hA
    · rw [cmi_comm]
      exact (cmi_up hΦ _ _ _).le.trans (hB i)
    · refine D.rest_le hρ hdim i hn (e := fun k => e k + 4 * l k) (e' := e') hc₁ hc₂ h1 h2 (fun k => ?_)
        fun k => ?_
      · refine (D.step_info_le hρ i k).trans ?_
        have k1 := (cmi_up hΦ (both (g.block i (v.p₁ k) (v.q₀ k) \ Ex k))
          (both (g.block i (v.p₀ k) (v.q₁ k))ᶜ)
          (orig (g.block i (v.p₀ k) (v.q₁ k) \ (g.block i (v.p₁ k) (v.q₀ k) \ Ex k)))).le.trans (hC i k k.2)
        rw [cmi_comm] at k1
        have k2 : ∑ x ∈ Ex k, Real.log (Fintype.card (Fam S κ κ' (Sum.inl (x, false)))) ≤ l k := hl k k.2
        have k3 : ∑ x ∈ Ex k, Real.log (Fintype.card (Fam S κ κ' (Sum.inl (x, true)))) ≤ l k := hl k k.2
        linarith
      · exact (cmi_plain_run hM hN hρ hΦ i k _ _).le.trans (hN1 (i, k))
  · exact (D.privacy_le hρ i (hY i)).trans ((cmi_h_run hM hN hρ hΦ i _ _).le.trans (hM1 i))
  · exact (D.privacy_le hρ i (hY' i)).trans ((cmi_h_run hM hN hρ hΦ i _ _).le.trans (hM2 i))
  · refine marg_sites D hΦ ?_ X
    exact (pull_vecJoint (rootOf σ)).trans (rootOf_mul_conjTranspose hσd.psd)

end Existence

end Separation

namespace Sectors
open Reg
variable {W 𝒥 : Type} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {S : W → Type}
  [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

/-- The Gibbs state of `K_A + K_C` on all sites. -/
def gibbs (g : Sectors W 𝒥) (K : Matrix (Reg.Part S g.A) (Reg.Part S g.A) ℂ)
    (Kc : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ) : Matrix (Joint S) (Joint S) ℂ :=
  gibbsState (place g.A K + place g.C Kc)

/-- **The hypotheses of the separation theorem with one scale.** All hypotheses on correlations are about the
Gibbs state `σ` of `K_A⁻ + K_C` and its canonical vector. -/
structure Separated {n : ℕ} (g : Sectors W 𝒥) (v : SweepLevels n)
    (Kp Km : Matrix (Reg.Part S g.A) (Reg.Part S g.A) ℂ) (Kc : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ)
    (η η₀ H₀ Λ ε₀ ε₁ : ℝ) : Prop extends g.Comparison Kp Km Kc η η₀ H₀ Λ where
  /-- `I(U : V | J) ≤ ε₀` for the whole overlap. -/
  markov_overlap : bufferInfo (g.gibbs Km Kc) g.V g.C ≤ ε₀
  /-- The Markov bound for the copies: the inside is `|v / H| ≤ 6`, the belts end at `|v / H| = 10`. -/
  markov_copies : ∀ i, bufferInfo (g.gibbs Km Kc) (g.block i (-6) 6) (g.block i (-10) 10) ≤ ε₀
  /-- The Markov bound for the step `k`: the inside is between `P_L` and `P_R`, which are the belts. -/
  markov_step : ∀ i, ∀ k < n, bufferInfo (g.gibbs Km Kc) (g.block i (v.p₁ k) (v.q₀ k))
    (g.block i (v.p₀ k) (v.q₁ k)) ≤ ε₀
  /-- A measurement of the copies of the sites with `|v / H| ≤ 6` protects the overlap `Jᵢ`. -/
  privacy : ∀ i, Shielded (g.gibbs Km Kc) (g.block i (-6) 6) (g.block i (-6) 6)ᶜ (g.block i (-1) 1) ε₁
  /-- A measurement of the copies of the strip that is removed on the right in step `k` protects `P_R`. -/
  detector : ∀ i, ∀ k < n, Shielded (g.gibbs Km Kc) (g.rim i (v.b (k + 1)) (v.b k))
    (g.rim i (v.b (k + 1)) (v.b k))ᶜ (g.rim i (v.q₀ k) (v.q₁ k)) ε₁

end Sectors

namespace Separation
open Reg Registers

section Crude
variable {W 𝒥 : Type} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥]
  {S : W → Type} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] [∀ x, Nonempty (S x)] {g : Sectors W 𝒥}
  {Kp Km : Matrix (Reg.Part S g.A) (Reg.Part S g.A) ℂ} {Kc : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ}
  {η η₀ H₀ Λ : ℝ}

/-- The comparison up to a multiple of the norms holds without further work. -/
theorem crude_le (h : g.Comparison Kp Km Kc η η₀ H₀ Λ) :
    pressure (place g.A Km + place g.C Kc) - η₀ - η - 4 * Λ ≤ pressure (place g.A Kp + place g.C Kc) := by
  have hKK : ‖Km - Kp‖ ≤ 2 * Λ := (norm_sub_le _ _).trans (by linarith [h.Kp_le, h.Km_le])
  have k1 := (abs_le.mp ((FieldsToPressure.abs_pressure_total_sub_le h.Kp_herm h.Km_herm
    h.Kc_herm).trans hKK)).2
  have k2 := FieldsToPressure.joint_loss_nonneg h.Kp_herm h.Kc_herm h.joint
  have k5 := h.fields 0 fun i => ⟨isHermitian_zero, by simpa using h.field_pos.le⟩
  have e : ∀ K : Matrix (Reg.Part S g.A) (Reg.Part S g.A) ℂ,
      g.replaced K 0 = placeSub g.orig_A_subset (onOrig K) := fun K => by
    simp [Sectors.replaced]
  rw [e, e] at k5
  have k7 : ‖onOrig Km - onOrig Kp‖ ≤ 2 * Λ :=
    (norm_lift (R := Doubled S) (side false) rfl (Km - Kp)).le.trans hKK
  have k6 := (abs_le.mp ((abs_pressure_sub_le
    (FieldsToPressure.placeSub_isHermitian g.orig_A_subset (h.Km_herm.submatrix _))
    (FieldsToPressure.placeSub_isHermitian g.orig_A_subset (h.Kp_herm.submatrix _))).trans
      ((map_sub (placeSub (R := Doubled S) g.orig_A_subset) (onOrig Km) (onOrig Kp) ▸
        FieldsToPressure.norm_placeSub_le g.orig_A_subset (onOrig Km - onOrig Kp)).trans k7))).1
  change -(2 * Λ) ≤ pressure (placeSub g.orig_A_subset (onOrig Km)) -
    pressure (placeSub g.orig_A_subset (onOrig Kp)) at k6
  rw [pressure_totalHam A_union_C, pressure_totalHam A_union_C] at k1
  linarith

end Crude

/-- Two powers of a number in the unit interval. -/
theorem rpow_le_rpow_of_le_one {x a b : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (hb : 0 < b) (hab : b ≤ a) :
    x ^ a ≤ x ^ b := by
  rcases h0.eq_or_lt with rfl | h
  · rw [Real.zero_rpow (hb.trans_le hab).ne', Real.zero_rpow hb.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge h h1 hab

end Separation

section Theorem1
open Reg Separation
variable {W 𝒥 : Type} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {n : ℕ}
  {S : W → Type} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] [∀ x, Nonempty (S x)] {g : Sectors W 𝒥}
  {v : SweepLevels n} {Kp Km : Matrix (Reg.Part S g.A) (Reg.Part S g.A) ℂ}
  {Kc : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ} {η η₀ H₀ Λ ε₀ ε₁ : ℝ}

/-- The separation theorem with one scale, with the errors in explicit form. -/
theorem pressure_le_of_separated' (h : g.Separated v Kp Km Kc η η₀ H₀ Λ ε₀ ε₁) (hε₁ : 0 ≤ ε₁) :
    pressure (place g.A Km + place g.C Kc) - η₀ - η -
      (448 * Λ ^ 4 * ε₀ ^ (1 / 6 : ℝ) + 4 * Λ ^ 2 / 2 ^ n + 2 * Λ * ε₁ + 48 * Λ ^ 2 * ε₁ ^ (1 / 4 : ℝ) +
        80 * Λ ^ 2 / √H₀) ≤ pressure (place g.A Kp + place g.C Kc) := by
  have hΛ := h.one_le
  have hΛ0 : 0 ≤ Λ := by linarith
  have hK : (place g.A Km + place g.C Kc).IsHermitian :=
    (isHermitian_place h.Km_herm).add (isHermitian_place h.Kc_herm)
  have hσd : IsDensity (g.gibbs Km Kc) := isDensity_gibbsState hK
  have hD : ∀ x, Real.log (Fintype.card (S x)) ≤ Λ := fun x =>
    (single_le_sum (fun y _ => log_card_nonneg y) (mem_univ x)).trans h.dim_le
  set μ := 112 * Λ ^ 3 * ε₀ ^ (1 / 6 : ℝ) with hμ
  -- the paired information
  have hpair : ∀ {N N' : Finset W}, N ⊆ N' → bufferInfo (g.gibbs Km Kc) N N' ≤ ε₀ →
      cmi (canonical (g.gibbs Km Kc)) (both N) (both N'ᶜ) (orig (N' \ N)) ≤ μ := by
    intro N N' hN h1
    have h2 := cmi_canonical_buffer_le' (Nr := univ) hσd hN (Λ := Λ) (Λ₀ := Λ) (ε' := 0) hΛ le_rfl hD
      h.dim_le h.dim_le h1 (by
        rw [sdiff_eq_empty_iff_subset.mpr (subset_univ N), bufferInfo, cmi_empty_left])
    rwa [Real.zero_rpow (by norm_num), mul_zero, add_zero] at h2
  have hε₀ : 0 ≤ ε₀ := (bufferInfo_nonneg hσd fun x hx => by simp at hx ⊢; linarith).trans h.markov_overlap
  have hμ0 : 0 ≤ μ := by positivity
  have hsub1 : ∀ i, g.block i (-1) 1 ⊆ g.block i (-6) 6 := fun i x hx => by
    simp at hx ⊢
    exact ⟨hx.1, by linarith, by linarith⟩
  obtain ⟨κ, _, κ', _, ω, hF, hcost, hpr, -, -⟩ := exists_state (v := v) (Ex := fun _ => ∅)
    (Y := fun i => g.block i (-1) 1) (Y' := fun i => g.block i (-1) 1) (cA := μ) (cB := μ) (c₁ := 0)
    (c₂ := μ + ε₁) (e := fun _ => μ) (e' := fun _ => ε₁) (l := fun _ => 0) (n₁ := 0) h.toComparison rfl
    (Nat.zero_le n) hsub1 hsub1
    (fun i => (h.privacy i).two hσd (disjoint_compl_right.mono_left (hsub1 i)) Subset.rfl)
    (fun i k hk => by rw [sdiff_empty]; exact h.detector i k hk)
    (hpair (fun x hx => by simp at hx ⊢; linarith) h.markov_overlap)
    (fun i => hpair (fun x hx => by simp at hx ⊢; exact ⟨hx.1, by linarith, by linarith⟩) (h.markov_copies i))
    (fun i k hk => by
      rw [sdiff_empty]
      have va := v.left_le k hk
      have vb := v.right_le k hk
      exact hpair (fun x hx => by simp at hx ⊢; exact ⟨hx.1, by linarith, by linarith⟩)
        (h.markov_step i k hk))
    (fun k _ => by simp) le_rfl (by linarith) (fun k hk => absurd hk (Nat.not_lt_zero k))
    (fun k _ _ => by linarith)
  -- the trace defects
  have hdef : (overlap g n).defect ω (fun i => (overlap g n).B i ∩ (overlap g n).C) ≤ Λ * √(2 * ε₁) := by
    refine (Overlap.defect_le hF.dens hF.classical fun i =>
      inter_subset_left.trans subset_union_left).trans ?_
    have h1 : ∀ i ∈ (univ : Finset 𝒥), √(2 * cmi ω ((overlap g n).B i ∩ (overlap g n).C) ((overlap g n).N i)
        (overlap g n).Rec) ≤ √(2 * ε₁) := by
      intro i _
      have e : (overlap g n).B i ∩ (overlap g n).C = up (orig (g.block i (-1) 1)) := by
        ext z
        rcases z with ⟨x, b⟩ | r
        · simp [overlap]
          grind
        · simp [overlap]
      rw [e]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hpr i) zero_le_two)
    refine (sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul, card_univ]
    exact mul_le_mul_of_nonneg_right h.card_le (Real.sqrt_nonneg _)
  have key : pressure (place g.A Km + place g.C Kc) - η₀ - η - (overlap g n).cost ω -
      20 * (2 * Λ * √(Λ * √(2 * ε₁)) + (2 * Λ) ^ 2 / √H₀) ≤ pressure (place g.A Kp + place g.C Kc) := by
    rw [← pressure_big (κ := κ) (κ' := κ') (n := n) Km Kc, ← pressure_big (κ := κ) (κ' := κ') (n := n) Kp Kc]
    exact pressure_le_of_fields hF hdef
  -- collect the errors
  have hcard : (0 : ℝ) ≤ Fintype.card 𝒥 := Nat.cast_nonneg _
  have hn : 0 ≤ 4 * Λ / 2 ^ n := by positivity
  have k1 : (Fintype.card 𝒥 : ℝ) * (μ + (4 * Λ / 2 ^ n + 2 * 0 / 2 ^ (n - 0) + 2 * (μ + ε₁))) ≤
      Λ * (3 * μ + 4 * Λ / 2 ^ n + 2 * ε₁) := by
    rw [mul_zero, zero_div, add_zero]
    refine (mul_le_mul_of_nonneg_right h.card_le (by linarith)).trans_eq ?_
    ring
  have k2 : μ ≤ Λ * μ := le_mul_of_one_le_left hμ0 hΛ
  have k3 : √(Λ * √(2 * ε₁)) ≤ 6 / 5 * (Λ * ε₁ ^ (1 / 4 : ℝ)) := by
    have e1 : ε₁ ^ (1 / 4 : ℝ) = √√ε₁ := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hε₁]; norm_num
    rw [e1]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have e2 : √(2 * ε₁) = √2 * √ε₁ := Real.sqrt_mul zero_le_two _
    have e3 : √√ε₁ ^ 2 = √ε₁ := Real.sq_sqrt (Real.sqrt_nonneg _)
    have e4 : √2 ≤ 36 / 25 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [mul_pow, mul_pow, e3, e2]
    have h5 : Λ ≤ Λ ^ 2 := by nlinarith
    have h6 := Real.sqrt_nonneg ε₁
    calc Λ * (√2 * √ε₁) ≤ Λ ^ 2 * (36 / 25 * √ε₁) := by gcongr
      _ = _ := by ring
  have k4 : 20 * (2 * Λ * √(Λ * √(2 * ε₁)) + (2 * Λ) ^ 2 / √H₀) ≤
      48 * Λ ^ 2 * ε₁ ^ (1 / 4 : ℝ) + 80 * Λ ^ 2 / √H₀ := by
    have h1 : 2 * Λ * √(Λ * √(2 * ε₁)) ≤ 2 * Λ * (6 / 5 * (Λ * ε₁ ^ (1 / 4 : ℝ))) := by gcongr
    have h2 : (2 * Λ) ^ 2 / √H₀ = 4 * Λ ^ 2 / √H₀ := by ring
    have h3 : 80 * Λ ^ 2 / √H₀ = 20 * (4 * Λ ^ 2 / √H₀) := by ring
    rw [h2, h3]
    nlinarith
  have k5 : Λ * (3 * μ + 4 * Λ / 2 ^ n + 2 * ε₁) + Λ * μ =
      448 * Λ ^ 4 * ε₀ ^ (1 / 6 : ℝ) + 4 * Λ ^ 2 / 2 ^ n + 2 * Λ * ε₁ := by
    rw [hμ]
    ring
  linarith

/-- **The separation theorem with one scale.** Suppose that the comparison holds for all separate fields on
the sectors, up to `η₀`, and that Eq. (311) holds up to `η`. Suppose further that the Gibbs state of
`K_A⁻ + K_C` has the Markov properties up to `ε₀` and the shielding measurements up to `ε₁`, for the levels of
a sweep with `n` steps. Then the pressures of `K_A⁺ + K_C` and `K_A⁻ + K_C` compare in the same way, up to the
errors. -/
theorem pressure_le_of_separated (h : g.Separated v Kp Km Kc η η₀ H₀ Λ ε₀ ε₁) (hε₁ : 0 ≤ ε₁) :
    pressure (place g.A Km + place g.C Kc) - η₀ - η -
      448 * Λ ^ 4 * (ε₀ ^ (1 / 6 : ℝ) + ε₁ ^ (1 / 6 : ℝ) + 1 / 2 ^ n + H₀ ^ (-(1 / 6) : ℝ)) ≤
        pressure (place g.A Kp + place g.C Kc) := by
  have hΛ := h.one_le
  have hK : (place g.A Km + place g.C Kc).IsHermitian :=
    (isHermitian_place h.Km_herm).add (isHermitian_place h.Kc_herm)
  have hσd : IsDensity (g.gibbs Km Kc) := isDensity_gibbsState hK
  have hε₀ : 0 ≤ ε₀ := (bufferInfo_nonneg hσd fun x hx => by simp at hx ⊢; linarith).trans h.markov_overlap
  have a0 : 0 ≤ ε₀ ^ (1 / 6 : ℝ) := Real.rpow_nonneg hε₀ _
  have a1 : 0 ≤ ε₁ ^ (1 / 6 : ℝ) := Real.rpow_nonneg hε₁ _
  have a2 : (0 : ℝ) ≤ 1 / 2 ^ n := by positivity
  have a3 : 0 ≤ H₀ ^ (-(1 / 6) : ℝ) := Real.rpow_nonneg h.field_pos.le _
  have p2 : Λ ≤ Λ ^ 2 := by nlinarith
  have p4 : Λ ^ 2 ≤ Λ ^ 4 := pow_le_pow_right₀ hΛ (by norm_num)
  by_cases hc : ε₁ ≤ 1 ∧ 1 ≤ H₀
  · obtain ⟨h1, h2⟩ := hc
    have key := pressure_le_of_separated' h hε₁
    have b1 : ε₁ ≤ ε₁ ^ (1 / 6 : ℝ) := by
      simpa using rpow_le_rpow_of_le_one hε₁ h1 (b := 1 / 6) (a := 1) (by norm_num) (by norm_num)
    have b2 : ε₁ ^ (1 / 4 : ℝ) ≤ ε₁ ^ (1 / 6 : ℝ) :=
      rpow_le_rpow_of_le_one hε₁ h1 (by norm_num) (by norm_num)
    have b3 : 1 / √H₀ ≤ H₀ ^ (-(1 / 6) : ℝ) := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg h.field_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le h2 (by norm_num)
    have c1 : 2 * Λ * ε₁ ≤ 2 * Λ ^ 4 * ε₁ ^ (1 / 6 : ℝ) := by gcongr; linarith
    have c2 : 48 * Λ ^ 2 * ε₁ ^ (1 / 4 : ℝ) ≤ 48 * Λ ^ 4 * ε₁ ^ (1 / 6 : ℝ) := by gcongr
    have c3 : 80 * Λ ^ 2 / √H₀ ≤ 80 * Λ ^ 4 * H₀ ^ (-(1 / 6) : ℝ) := by
      rw [show 80 * Λ ^ 2 / √H₀ = 80 * Λ ^ 2 * (1 / √H₀) by ring]
      gcongr
    have c4 : 4 * Λ ^ 2 / 2 ^ n ≤ 4 * Λ ^ 4 * (1 / 2 ^ n) := by
      rw [show 4 * Λ ^ 2 / 2 ^ n = 4 * Λ ^ 2 * (1 / 2 ^ n) by ring]
      gcongr
    have q1 : 0 ≤ Λ ^ 4 * ε₁ ^ (1 / 6 : ℝ) := by positivity
    have q2 : 0 ≤ Λ ^ 4 * (1 / 2 ^ n) := by positivity
    have q3 : 0 ≤ Λ ^ 4 * H₀ ^ (-(1 / 6) : ℝ) := by positivity
    nlinarith
  · have key := crude_le h.toComparison
    have b1 : 1 ≤ ε₁ ^ (1 / 6 : ℝ) + H₀ ^ (-(1 / 6) : ℝ) := by
      by_cases h1 : ε₁ ≤ 1
      · have h2 : H₀ < 1 := not_le.mp fun h2 => hc ⟨h1, h2⟩
        have : 1 ≤ H₀ ^ (-(1 / 6) : ℝ) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos h.field_pos h2.le (by norm_num)
        linarith
      · have : 1 ≤ ε₁ ^ (1 / 6 : ℝ) := Real.one_le_rpow (not_le.mp h1).le (by norm_num)
        linarith
    have b2 : 4 * Λ ≤ 448 * Λ ^ 4 * 1 := by nlinarith
    have b3 : 448 * Λ ^ 4 * 1 ≤ 448 * Λ ^ 4 *
        (ε₀ ^ (1 / 6 : ℝ) + ε₁ ^ (1 / 6 : ℝ) + 1 / 2 ^ n + H₀ ^ (-(1 / 6) : ℝ)) := by
      gcongr
      linarith
    linarith

end Theorem1

/-! ### Equal steps -/

namespace SweepLevels

/-- The levels for given edges of the intervals: `P_L` is the middle third of the strip that is removed on the
left, and `P_R` is the middle ninth of the strip that is removed on the right. -/
def ofEdges {n : ℕ} (a b : ℕ → ℝ) (h0 : a 0 = -10) (h1 : a n ≤ 1) (h2 : 10 ≤ b n)
    (ha : ∀ k < n, a k ≤ a (k + 1)) (hb : ∀ k < n, b (k + 1) ≤ b k) : SweepLevels n where
  a := a
  p₀ k := a k + (a (k + 1) - a k) / 3
  p₁ k := a k + 2 * (a (k + 1) - a k) / 3
  b := b
  q₀ k := b (k + 1) + 4 * (b k - b (k + 1)) / 9
  q₁ k := b (k + 1) + 5 * (b k - b (k + 1)) / 9
  a_zero := h0
  a_last := h1
  b_last := h2
  left_le k hk := by
    have := ha k hk
    exact ⟨by linarith, by linarith, by linarith⟩
  right_le k hk := by
    have := hb k hk
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Sections 15.4 and 16.4: `n` equal steps from the interval `(-10, 20)` to `(-8, 12)`. -/
def uniform (n : ℕ) : SweepLevels n :=
  ofEdges (fun k => -10 + 2 * (k / n)) (fun k => 20 - 8 * (k / n)) (by simp)
    (by have := div_self_le_one (n : ℝ); linarith) (by have := div_self_le_one (n : ℝ); linarith)
    (fun k _ => by
      have : (k : ℝ) / n ≤ ((k + 1 : ℕ) : ℝ) / n := by gcongr; linarith
      linarith)
    fun k _ => by
      have : (k : ℝ) / n ≤ ((k + 1 : ℕ) : ℝ) / n := by gcongr; linarith
      linarith

/-- The position in two groups of `n₁` and `n₂` equal steps: it grows from `0` to `1` in the first group, and
from `1` to `2` in the second one. -/
def groupPos (n₁ n₂ k : ℕ) : ℝ := if k ≤ n₁ then (k : ℝ) / n₁ else 1 + ((k - n₁ : ℕ) : ℝ) / n₂

theorem groupPos_mono (n₁ n₂ k : ℕ) : groupPos n₁ n₂ k ≤ groupPos n₁ n₂ (k + 1) := by
  rw [groupPos, groupPos]
  split_ifs with h1 h2 h2
  · gcongr; linarith
  · have h3 : (k : ℝ) / n₁ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast h1) (Nat.cast_nonneg _)
    have h4 : (0 : ℝ) ≤ ((k + 1 - n₁ : ℕ) : ℝ) / n₂ := by positivity
    linarith
  · omega
  · have : ((k - n₁ : ℕ) : ℝ) ≤ ((k + 1 - n₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : k - n₁ ≤ k + 1 - n₁)
    gcongr

theorem groupPos_last (n₁ n₂ : ℕ) : groupPos n₁ n₂ (n₁ + n₂) ≤ 2 := by
  rw [groupPos]
  split_ifs with h
  · have : ((n₁ + n₂ : ℕ) : ℝ) / n₁ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _)
    linarith
  · rw [Nat.add_sub_cancel_left]
    have := div_self_le_one (n₂ : ℝ)
    linarith

/-- **Section 14.6**: first `n₁` equal steps from the interval `(-10, 20)` to `(-9, 16)`, then `n₂` equal
steps to `(-8, 12)`. -/
def twoGroups (n₁ n₂ : ℕ) : SweepLevels (n₁ + n₂) :=
  ofEdges (fun k => -10 + groupPos n₁ n₂ k) (fun k => 20 - 4 * groupPos n₁ n₂ k)
    (by simp [groupPos]) (by have := groupPos_last n₁ n₂; linarith)
    (by have := groupPos_last n₁ n₂; linarith)
    (fun k _ => by have := groupPos_mono n₁ n₂ k; linarith)
    fun k _ => by have := groupPos_mono n₁ n₂ k; linarith

/-- The width of a step of the first group, in units of the total width. -/
theorem groupPos_succ_of_lt {n₁ n₂ k : ℕ} (hk : k < n₁) :
    groupPos n₁ n₂ (k + 1) - groupPos n₁ n₂ k = 1 / n₁ := by
  rw [groupPos, groupPos, if_pos (Nat.succ_le_of_lt hk), if_pos hk.le, Nat.cast_add, Nat.cast_one]
  ring

/-- The width of a step of the second group, in units of the total width. -/
theorem groupPos_succ_of_ge {n₁ n₂ k : ℕ} (h0 : 0 < n₁) (hk : n₁ ≤ k) :
    groupPos n₁ n₂ (k + 1) - groupPos n₁ n₂ k = 1 / n₂ := by
  have h1 : ¬ k + 1 ≤ n₁ := by omega
  have h2 : k + 1 - n₁ = k - n₁ + 1 := by omega
  rw [groupPos, groupPos, if_neg h1, h2, Nat.cast_add, Nat.cast_one]
  split_ifs with h3
  · obtain rfl : k = n₁ := by omega
    have h4 : (k : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    rw [Nat.sub_self, div_self h4, Nat.cast_zero]
    ring
  · ring

/-- The widths of the belts in the first group, and the distances of `P_R` from the edges of its strip. -/
theorem twoGroups_first (n₂ : ℕ) {n₁ k : ℕ} (hk : k < n₁) :
    (twoGroups n₁ n₂).p₁ k - (twoGroups n₁ n₂).p₀ k = 1 / (3 * n₁) ∧
      (twoGroups n₁ n₂).q₁ k - (twoGroups n₁ n₂).q₀ k = 4 / (9 * n₁) ∧
      (twoGroups n₁ n₂).q₀ k - (twoGroups n₁ n₂).b (k + 1) = 16 / (9 * n₁) ∧
      (twoGroups n₁ n₂).b k - (twoGroups n₁ n₂).q₁ k = 16 / (9 * n₁) := by
  have h := groupPos_succ_of_lt (n₂ := n₂) hk
  have e : ∀ c d : ℝ, c / (d * n₁) = c / d * (1 / n₁) := fun c d => by rw [div_mul_div_comm, mul_one]
  simp only [twoGroups, ofEdges, e, ← h]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- The widths of the belts in the second group, and the distances of `P_R` from the edges of its strip. -/
theorem twoGroups_second (n₂ : ℕ) {n₁ k : ℕ} (h0 : 0 < n₁) (hk : n₁ ≤ k) :
    (twoGroups n₁ n₂).p₁ k - (twoGroups n₁ n₂).p₀ k = 1 / (3 * n₂) ∧
      (twoGroups n₁ n₂).q₁ k - (twoGroups n₁ n₂).q₀ k = 4 / (9 * n₂) ∧
      (twoGroups n₁ n₂).q₀ k - (twoGroups n₁ n₂).b (k + 1) = 16 / (9 * n₂) ∧
      (twoGroups n₁ n₂).b k - (twoGroups n₁ n₂).q₁ k = 16 / (9 * n₂) := by
  have h := groupPos_succ_of_ge (n₂ := n₂) h0 hk
  have e : ∀ c d : ℝ, c / (d * n₂) = c / d * (1 / n₂) := fun c d => by rw [div_mul_div_comm, mul_one]
  simp only [twoGroups, ofEdges, e, ← h]
  exact ⟨by ring, by ring, by ring, by ring⟩

end SweepLevels

section Theorem1
open Reg Separation
variable {W 𝒥 : Type} [Fintype W] [DecidableEq W] [Fintype 𝒥] [DecidableEq 𝒥] {n : ℕ}
  {S : W → Type} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] [∀ x, Nonempty (S x)] {g : Sectors W 𝒥}
  {v : SweepLevels n} {Kp Km : Matrix (Reg.Part S g.A) (Reg.Part S g.A) ℂ}
  {Kc : Matrix (Reg.Part S g.C) (Reg.Part S g.C) ℂ} {η η₀ H₀ Λ ε₀ ε₁ : ℝ}

/-- **The separation theorem with one scale and `n` equal steps**, as used in Sections 15.4 and 16.4. The
Markov bound is assumed for all pairs of belts of a width of at least `1 / (100 n)`. The measurements act on
the copies of the memories `|v / H| ≤ 3`, and for the step `k` on the middle third of the strip that is
removed on the right. They protect the overlaps `|v / H| ≤ 1` and the middle ninths of the strips from the
complement of the memory. -/
theorem pressure_le_of_separation (h : g.Comparison Kp Km Kc η η₀ H₀ Λ)
    (hUV : cmi (g.gibbs Km Kc) (g.A \ g.C) (g.C \ g.A) (g.A ∩ g.C) ≤ ε₀)
    (hM : ∀ (i : 𝒥) (α₀ α₁ α₂ α₃ : ℝ), -11 ≤ α₀ → α₀ + 1 / (100 * n) ≤ α₁ → α₁ ≤ α₂ →
      α₂ + 1 / (100 * n) ≤ α₃ → α₃ ≤ 21 →
      cmi (g.gibbs Km Kc) (g.block i α₁ α₂) (g.block i α₀ α₃)ᶜ (g.block i α₀ α₃ \ g.block i α₁ α₂) ≤ ε₀)
    (hJ : ∀ i, Shielded (g.gibbs Km Kc) (g.block i (-3) 3) (g.block i (-3) 3)ᶜ (g.block i (-1) 1) ε₁)
    (hR : ∀ i, ∀ k < n, Shielded (g.gibbs Km Kc)
      (g.rim i (20 - 8 * ((k + 2 / 3) / n)) (20 - 8 * ((k + 1 / 3) / n)))
      (g.rim i (20 - 8 * ((k + 2 / 3) / n)) (20 - 8 * ((k + 1 / 3) / n)))ᶜ
      (g.rim i (20 - 8 * ((k + 5 / 9) / n)) (20 - 8 * ((k + 4 / 9) / n))) ε₁) (hε₁ : 0 ≤ ε₁) :
    pressure (place g.A Km + place g.C Kc) - η₀ - η -
      448 * Λ ^ 4 * (ε₀ ^ (1 / 6 : ℝ) + ε₁ ^ (1 / 6 : ℝ) + 1 / 2 ^ n + H₀ ^ (-(1 / 6) : ℝ)) ≤
        pressure (place g.A Kp + place g.C Kc) := by
  have hσd : IsDensity (g.gibbs Km Kc) :=
    isDensity_gibbsState ((isHermitian_place h.Km_herm).add (isHermitian_place h.Kc_herm))
  refine pressure_le_of_separated (v := SweepLevels.uniform n)
    { h with
      markov_overlap := ?_
      markov_copies := fun i => ?_
      markov_step := fun i k hk => ?_
      privacy := fun i => ?_
      detector := fun i k hk => ?_ } hε₁
  · have e1 : g.A \ g.C = g.Cᶜ := by ext x; simp; intro h; linarith
    have e2 : g.C \ g.A = g.V := by ext x; simp; intro h; linarith
    have e3 : g.A ∩ g.C = g.C \ g.V := by ext x; simp; tauto
    rw [e1, e2, e3, cmi_comm] at hUV
    exact hUV
  · have h1 : (1 : ℝ) / (100 * n) ≤ 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        rw [div_le_one (by positivity)]
        linarith
    exact hM i (-10) (-6) 6 10 (by norm_num) (by linarith) (by norm_num) (by linarith) (by norm_num)
  · have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hk
    have hk1 : ((k : ℝ) + 1) / n ≤ 1 := by
      rw [div_le_one hn]
      exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
    have e : ((k : ℝ) + 1) / n = k / n + 1 / n := add_div _ _ _
    have hn1 : (0 : ℝ) < 1 / n := by positivity
    have e' : (1 : ℝ) / (100 * n) = 1 / n / 100 := by field_simp
    rw [e] at hk1
    refine hM i _ _ _ _ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [SweepLevels.uniform, SweepLevels.ofEdges, Nat.cast_add, Nat.cast_one, e, e'] <;> linarith
  · exact (hJ i).mono hσd (fun x hx => by simp at hx ⊢; exact ⟨hx.1, by linarith, by linarith⟩)
      (fun x hx => by simp at hx ⊢; intro h1 h2; have := hx h1; by_contra h3; linarith [this (by linarith)])
      (disjoint_compl_right.mono_left fun x hx => by simp at hx ⊢; exact ⟨hx.1, by linarith, by linarith⟩)
      Subset.rfl
  · have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hk
    have hn1 : (0 : ℝ) < 1 / n := by positivity
    have e : ∀ c : ℝ, ((k : ℝ) + c) / n = k / n + c * (1 / n) := fun c => by ring
    have e1 : ((k + 1 : ℕ) : ℝ) / n = k / n + 1 / n := by push_cast; ring
    have h1 := hR i k hk
    simp only [e] at h1
    have h2 : g.rim i ((SweepLevels.uniform n).q₀ k) ((SweepLevels.uniform n).q₁ k) =
        g.rim i (20 - 8 * (k / n + 5 / 9 * (1 / n))) (20 - 8 * (k / n + 4 / 9 * (1 / n))) := by
      simp only [SweepLevels.uniform, SweepLevels.ofEdges, e1]
      congr 1 <;> ring
    rw [h2]
    refine h1.mono hσd ?_ ?_ ?_ Subset.rfl
    · intro x hx
      simp only [SweepLevels.uniform, SweepLevels.ofEdges, Sectors.mem_rim, e1] at hx ⊢
      exact ⟨hx.1, by linarith, by linarith⟩
    · refine compl_subset_compl.mpr fun x hx => ?_
      simp only [SweepLevels.uniform, SweepLevels.ofEdges, Sectors.mem_rim, e1] at hx ⊢
      exact ⟨hx.1, by linarith, by linarith⟩
    · refine disjoint_compl_right.mono_left fun x hx => ?_
      simp only [Sectors.mem_rim] at hx ⊢
      exact ⟨hx.1, by linarith, by linarith⟩

end Theorem1

end GibbsDepth
