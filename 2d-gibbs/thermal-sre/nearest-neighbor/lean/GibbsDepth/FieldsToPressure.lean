import Gibbs.Entropy.Kraus
import GibbsDepth.GramMatch
import GibbsDepth.MarginalFix
import Mathlib.Algebra.Order.Chebyshev

/-!
# Sections 13.2 and 13.3: from separate fields to a joint pressure

Two Hamiltonians `K⁺`, `K⁻` on the registers `A` are compared next to a common Hamiltonian `K_C` on `C`. The
overlap is `J = A ∩ C`. The comparison is known for the replacements in which `K_C` is removed and every piece
`Bᵢ` of a neighborhood of the overlap carries an arbitrary field, which may also act on extra registers `Fᵢ`.

**Set-up**
* `totalHam`: the Hamiltonian `K_A + K_C` on `A ∪ C`, and `CompatiblePressure`: Eq. (311).
* `Overlap`: the registers `A`, `C`, `Bᵢ`, `Fᵢ` and the records `y`, `hᵢ`. The derived sets are `E = ⋃ᵢ Fᵢ`,
  `S = A ∪ E`, `G i = Bᵢ ∪ Fᵢ`, the purifying registers `N i`, and `Rec`. The Hamiltonians of Eq. (320) are
  `Overlap.replaced`, the information cost of Eq. (324) is `Overlap.cost`, and the sums of the mean trace
  defects in Eqs. (322) and (323) are `Overlap.defect`.
* `FieldComparison`: the assumptions of Proposition 11 that do not involve the recovery.
* `StripReference`: the reference density and the recovery channel of Section 12.5, Eqs. (285) and (286).

**Main results**
* `partially_matched_strip`: Lemma 20.
* `pressure_le_of_fields`: Proposition 11, Eq. (326), with the error `20 (Λ √d + Λ² / √H₀)`.
* `pressure_le_of_fields_of_reference`: Proposition 11, Eq. (325), with the error
  `24 (Λ₀ d^{1/4} + Λ √e + Λ √ε + Λ² / √H₀)`.

**Steps of the proof**, in the namespace `FieldsToPressure`
* `exists_state_of_fields`: the minimization over the fields, Eqs. (327)-(330).
* `exists_chan_of_pure`: every extension of a state arises from a purification by a channel on the purifying
  registers (Section 5.3), and `traceDefect_le_of_pure` is the consequence for the trace defects.
* `exists_trial`: Eq. (331) and the comparison of the joint reductions to the overlap.
* `free_entropy_le`: the cost of the records, Eqs. (332)-(335). The two losses of Eq. (333) are treated
  together. Adding `Fᵢ` and `hᵢ` in one step costs one conditional mutual information, which is at most the
  `i`-th term of Eq. (324), and no order of the pieces is needed.

The bounds `d ≤ 1` and `e ≤ d` of the paper are not needed.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace GibbsDepth

namespace Reg

/-- The free entropy `F_K(X) = S(X) - Tr K X` of Eq. (310). -/
def freeEnt {n : Type*} [Fintype n] [DecidableEq n] (K X : Matrix n n ℂ) : ℝ := ent X - (K * X).trace.re

section Hamiltonians
variable {ι : Type*} [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
  {A C : Finset ι}

/-- The Hamiltonian `K_A + K_C` of Eq. (310), on the registers in `A ∪ C`. -/
def totalHam (K : Matrix (Part R A) (Part R A) ℂ) (Kc : Matrix (Part R C) (Part R C) ℂ) :
    Matrix (Part R (A ∪ C)) (Part R (A ∪ C)) ℂ :=
  placeSub subset_union_left K + placeSub subset_union_right Kc

/-- Eq. (311): the free entropy of every compatible pair of trials on `A` and on `C` is at most the pressure
of `K_A + K_C`, up to the loss `η`. The overlap is `J = A ∩ C`. -/
def CompatiblePressure (K : Matrix (Part R A) (Part R A) ℂ) (Kc : Matrix (Part R C) (Part R C) ℂ)
    (η : ℝ) : Prop :=
  ∀ X Z, IsDensity X → IsDensity Z →
    margSub (inter_subset_left : A ∩ C ⊆ A) X = margSub (inter_subset_right : A ∩ C ⊆ C) Z →
      freeEnt K X + freeEnt Kc Z - ent (margSub (inter_subset_left : A ∩ C ⊆ A) X) - η ≤
        pressure (totalHam K Kc)

end Hamiltonians

/-! ### The set-up of Section 13.3 -/

/-- **The registers of Section 13.3.** The Hamiltonians to be compared act on `A` and the common one on `C`.
The overlap is `J = A ∩ C`, and `U = A \ C`, `V = C \ A`. The pieces of the overlap are `Jᵢ = Bᵢ ∩ C`. -/
structure Overlap (ι 𝒥 : Type*) [DecidableEq ι] where
  /-- The registers of the two Hamiltonians `K±_A`. -/
  A : Finset ι
  /-- The registers of the common Hamiltonian `K_C`. -/
  C : Finset ι
  /-- All registers except the records: the sites in `A` and `C`, and the copies. -/
  W : Finset ι
  /-- The neighborhoods of the pieces of the overlap in `A`. -/
  B : 𝒥 → Finset ι
  /-- The extra registers of the pieces, sites in `V` or copies. -/
  F : 𝒥 → Finset ι
  /-- The records `y`. -/
  Y : Finset ι
  /-- The record `hᵢ` of each piece. -/
  h : 𝒥 → ι
  A_sub : A ⊆ W
  C_sub : C ⊆ W
  B_sub : ∀ i, B i ⊆ A
  F_sub : ∀ i, F i ⊆ W
  B_disj : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  F_disj : ∀ i j, i ≠ j → Disjoint (F i) (F j)
  F_disj_A : ∀ i, Disjoint (F i) A
  cover : ∀ a ∈ A, a ∈ C → ∃ i, a ∈ B i
  Y_disj : Disjoint Y W
  h_notMem_W : ∀ i, h i ∉ W
  h_notMem_Y : ∀ i, h i ∉ Y
  h_inj : Function.Injective h

namespace Overlap
variable {ι 𝒥 : Type*} [DecidableEq ι] (L : Overlap ι 𝒥)

/-- The registers of the separate field on the piece `i`. -/
def G (i : 𝒥) : Finset ι := L.B i ∪ L.F i

/-- The registers that purify the state of `Bᵢ Fᵢ` when the records are known. -/
def N (i : 𝒥) : Finset ι := L.W \ L.G i

variable [Fintype 𝒥]

/-- All extra registers. This union is called `B` in the paper. -/
def E : Finset ι := univ.biUnion L.F

/-- The registers of the replacement Hamiltonians in Eq. (320). -/
def S : Finset ι := L.A ∪ L.E

/-- The records `y` and `h`. -/
def Rec : Finset ι := L.Y ∪ univ.image L.h

theorem G_sub_S (i : 𝒥) : L.G i ⊆ L.S :=
  union_subset_union (L.B_sub i) (subset_biUnion_of_mem L.F (mem_univ i))

theorem A_sub_S : L.A ⊆ L.S := subset_union_left

theorem S_sub_W : L.S ⊆ L.W := union_subset L.A_sub (biUnion_subset.mpr fun i _ => L.F_sub i)

theorem G_sub_W (i : 𝒥) : L.G i ⊆ L.W := (L.G_sub_S i).trans L.S_sub_W

omit [Fintype 𝒥] in
theorem G_disj {i j : 𝒥} (hij : i ≠ j) : Disjoint (L.G i) (L.G j) := by
  rw [G, G, disjoint_union_left, disjoint_union_right, disjoint_union_right]
  exact ⟨⟨L.B_disj i j hij, ((L.F_disj_A j).mono_right (L.B_sub i)).symm⟩,
    (L.F_disj_A i).mono_right (L.B_sub j), L.F_disj i j hij⟩

theorem G_sub_N {i j : 𝒥} (hij : i ≠ j) : L.G j ⊆ L.N i :=
  subset_sdiff.mpr ⟨L.G_sub_W j, L.G_disj hij.symm⟩

theorem Rec_disj : Disjoint L.Rec L.W := by
  rw [Rec, disjoint_union_left]
  refine ⟨L.Y_disj, disjoint_left.mpr fun a ha hW => ?_⟩
  obtain ⟨i, -, rfl⟩ := mem_image.mp ha
  exact L.h_notMem_W i hW

theorem Y_sub_Rec : L.Y ⊆ L.Rec := subset_union_left

theorem S_disj_Rec : Disjoint L.S L.Rec := (L.Rec_disj.mono_right L.S_sub_W).symm

variable {R : ι → Type*} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]

/-- The Hamiltonian `K_A - ∑ᵢ Pᵢ` of Eq. (320), with a separate field on every piece. -/
def replaced (K : Matrix (Part R L.A) (Part R L.A) ℂ)
    (P : ∀ i, Matrix (Part R (L.G i)) (Part R (L.G i)) ℂ) : Matrix (Part R L.S) (Part R L.S) ℂ :=
  placeSub L.A_sub_S K - ∑ i, placeSub (L.G_sub_S i) (P i)

variable [Fintype ι] [DecidableEq 𝒥]

/-- The cost `I` of removing the extra registers and the records, Eq. (324). -/
def cost (ω : Matrix (Joint R) (Joint R) ℂ) : ℝ :=
  cmi ω (L.A \ L.C) L.Y (L.A ∩ L.C) + ∑ i, cmi ω (L.A \ L.B i ∪ L.E \ L.F i ∪ (univ.erase i).image L.h)
    (insert (L.h i) (L.F i)) (L.B i ∪ L.Y)

/-- The sum in Eqs. (322) and (323): the mean trace defects, given the records, between the registers `X i`
of the piece `i` and the system that purifies the state of this piece. -/
def defect (ω : Matrix (Joint R) (Joint R) ℂ) (X : 𝒥 → Finset ι) : ℝ :=
  ∑ i, ∑ r, probOn L.Rec r ω * traceDefect (condOn L.Rec r ω) (X i) (L.N i)

end Overlap

/-- **The assumptions of Proposition 11** that do not involve the recovery. -/
structure FieldComparison {ι 𝒥 : Type*} [Fintype ι] [DecidableEq ι] [Fintype 𝒥]
    {R : ι → Type*} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] (L : Overlap ι 𝒥)
    (Kp Km : Matrix (Part R L.A) (Part R L.A) ℂ) (Kc : Matrix (Part R L.C) (Part R L.C) ℂ)
    (ω : Matrix (Joint R) (Joint R) ℂ) (η η₀ H₀ Λ : ℝ) : Prop where
  Kp_herm : Kp.IsHermitian
  Km_herm : Km.IsHermitian
  Kc_herm : Kc.IsHermitian
  dens : IsDensity ω
  /-- The records are classical. -/
  classical : ∀ i ∈ L.Rec, Classical i ω
  /-- When the records are known, the state of the other registers is pure. -/
  pure : ∀ r, probOn L.Rec r ω ≠ 0 → ∃ v, marg L.W (condOn L.Rec r ω) = ket v
  /-- The average of `ω` has the marginal of `σ = σ_{K⁻}` on `A`, a part of Eq. (321). -/
  marg_A : marg L.A ω = margSub subset_union_left (gibbsState (totalHam Km Kc))
  /-- Eq. (311) for the plus sign. -/
  joint : CompatiblePressure Kp Kc η
  /-- Eq. (320), the comparison for all separate fields of norm at most `H₀`. -/
  fields : ∀ P : ∀ i, Matrix (Part R (L.G i)) (Part R (L.G i)) ℂ,
    (∀ i, (P i).IsHermitian ∧ ‖P i‖ ≤ H₀) →
      pressure (L.replaced Km P) - η₀ ≤ pressure (L.replaced Kp P)
  field_pos : 0 < H₀
  one_le : 1 ≤ Λ
  /-- The log dimension of all registers except the records. -/
  dim_le : ∑ i ∈ L.W, Real.log (Fintype.card (R i)) ≤ Λ
  /-- The number of pieces. -/
  card_le : (Fintype.card 𝒥 : ℝ) ≤ Λ
  Kp_le : ‖Kp‖ ≤ Λ
  Km_le : ‖Km‖ ≤ Λ
  Kc_le : ‖Kc‖ ≤ Λ

/-! ### The recovery data of Section 12.5 -/

section Reference
variable {ι : Type*} [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
  {A B C M : Finset ι}

/-- The map `E_D` of Eq. (286) for `D = B \ A`: the registers in `D` are replaced by their normalized trace
times the identity. -/
def averageOut (h : A ⊆ B) (X : Matrix (Part R B) (Part R B) ℂ) : Matrix (Part R B) (Part R B) ℂ :=
  placeSub h ((Fintype.card (Part R (B \ A)) : ℂ)⁻¹ • margSub h X)

/-- **The reference of Section 12.5** and the recovery channel, Eqs. (285) and (286), as used in Lemma 20. The
faithful density on `C` is `τ = e^ℓ`, and its reduction to `M` is `τ_M = e^{ℓM}`, so `ℓ = log τ` and
`ℓM = log τ_M`. See `StripReference.of_posDef` for the version with logarithms. -/
structure StripReference {C M : Finset ι} (hMC : M ⊆ C) {J : Finset ι} (hJM : J ⊆ M) (D₀ : Finset ι)
    (Kc ℓ : Matrix (Part R C) (Part R C) ℂ) (ℓM : Matrix (Part R M) (Part R M) ℂ) {κ : Type*} [Fintype κ]
    (T : κ → Matrix (Part R C) (Part R M) ℂ) (ε Λ Λ₀ : ℝ) : Prop where
  herm : ℓ.IsHermitian
  herm_marg : ℓM.IsHermitian
  trace_eq : (NormedSpace.exp ℓ).trace = 1
  exp_marg : NormedSpace.exp ℓM = margSub hMC (NormedSpace.exp ℓ)
  /-- The reference is close to the Gibbs state of `K_C`, as in Eq. (276). -/
  log_le : ‖ℓ + Kc + (pressure Kc : ℂ) • 1‖ ≤ ε
  /-- The matrices `T a` are the Kraus matrices of a channel from `M` to `C`. -/
  kraus : ∑ a, (T a)ᴴ * T a = 1
  /-- The channel takes `τ_M` to `τ`. -/
  recover : ∑ a, T a * NormedSpace.exp ℓM * (T a)ᴴ = NormedSpace.exp ℓ
  /-- The channel nearly preserves the registers in `J`, for every input. -/
  keep : ∀ X, IsDensity X →
    trNorm (margSub (hJM.trans hMC) (∑ a, T a * X * (T a)ᴴ) - margSub hJM X) ≤ ε
  log_marg_le : ‖ℓM‖ ≤ Λ
  /-- The logarithm depends on the few registers in `D₀` only weakly. -/
  log_average_le : ‖ℓM - averageOut (sdiff_subset : M \ D₀ ⊆ M) ℓM‖ ≤ Λ₀
  dim_le : ∑ i ∈ D₀, Real.log (Fintype.card (R i)) ≤ Λ₀

end Reference

end Reg

/-! ### Technical lemmas -/

namespace FieldsToPressure
open Reg Registers MarginalFix

/-! #### The minimization over the fields -/

section Matrices
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The sign of a Hermitian matrix attains its trace norm. -/
theorem exists_sign {D : Matrix n n ℂ} (hD : D.IsHermitian) :
    ∃ Q : Matrix n n ℂ, Q.IsHermitian ∧ ‖Q‖ ≤ 1 ∧ (Q * D).trace.re = trNorm D := by
  refine ⟨hermFn hD fun x => if 0 ≤ x then 1 else -1, hermFn_isHermitian hD _,
    norm_hermFn_le hD zero_le_one fun i => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp
  · have h1 : hermFn hD (fun x => if 0 ≤ x then 1 else -1) * D = matAbs D := by
      have h := hermFn_mul hD (fun x => if 0 ≤ x then 1 else -1) id
      rw [hermFn_eq_spectral hD] at h
      rw [h, matAbs_eq_hermFn hD]
      refine hermFn_congr_eig hD fun i => ?_
      dsimp only [id]
      split_ifs with h0
      · rw [abs_of_nonneg h0, one_mul]
      · rw [abs_of_neg (not_le.mp h0), neg_one_mul]
    rw [h1, ← trNorm_eq_trace_matAbs, Complex.ofReal_re]

theorem continuousOn_pressure : ContinuousOn (pressure (n := n)) {K | K.IsHermitian} := by
  refine LipschitzOnWith.continuousOn (K := 1) (LipschitzOnWith.of_dist_le_mul fun K hK K' hK' => ?_)
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  exact abs_pressure_sub_le hK hK'

theorem continuousAt_gibbsState [Nonempty n] {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    ContinuousAt (gibbsState (n := n)) K := by
  letI : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  have h1 : Continuous fun K : Matrix n n ℂ => NormedSpace.exp (-K) :=
    NormedSpace.exp_continuous.comp continuous_neg
  have h2 : (NormedSpace.exp (-K)).trace ≠ 0 := by
    rw [trace_exp_neg hK, Complex.ofReal_ne_zero]
    exact (sum_pos (fun i _ => Real.exp_pos _) univ_nonempty).ne'
  exact (h1.matrix_trace.continuousAt.inv₀ h2).smul h1.continuousAt

theorem isCompact_hermitian_ball (c : ℝ) :
    IsCompact {X : Matrix n n ℂ | X.IsHermitian ∧ ‖X‖ ≤ c} := by
  haveI : ProperSpace (Matrix n n ℂ) := FiniteDimensional.proper ℂ _
  have h1 : IsClosed {X : Matrix n n ℂ | X.IsHermitian} :=
    isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  have h2 : {X : Matrix n n ℂ | X.IsHermitian ∧ ‖X‖ ≤ c} =
      {X : Matrix n n ℂ | X.IsHermitian} ∩ Metric.closedBall 0 c := by
    ext X; simp
  rw [h2]
  exact (isCompact_closedBall _ _).inter_left h1

/-- **Eqs. (327)-(330), the minimization over the fields.** `pl i` places a field on the system `α i` in the
whole system, and `pt i` is the dual reduction. If the pressures compare for all fields of norm at most `H₀`,
then every trial `ω` for the minus sign has a counterpart `ξ` for the plus sign, nearly with the same
reductions to the systems `α i`. -/
theorem exists_state_of_fields {J : Type*} [Fintype J] {α : J → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (pl : ∀ i, Matrix (α i) (α i) ℂ →ₗ[ℂ] Matrix n n ℂ)
    (pt : ∀ i, Matrix n n ℂ →ₗ[ℂ] Matrix (α i) (α i) ℂ)
    (hpl : ∀ i X, X.IsHermitian → (pl i X).IsHermitian)
    (hpt : ∀ i M, M.IsHermitian → (pt i M).IsHermitian)
    (hadj : ∀ i M X, (pt i M * X).trace = (M * pl i X).trace)
    {Kp Km : Matrix n n ℂ} (hKp : Kp.IsHermitian) (hKm : Km.IsHermitian) {H₀ η₀ : ℝ} (hH : 0 ≤ H₀)
    (hcmp : ∀ P : ∀ i, Matrix (α i) (α i) ℂ, (∀ i, (P i).IsHermitian ∧ ‖P i‖ ≤ H₀) →
      pressure (Km - ∑ i, pl i (P i)) - η₀ ≤ pressure (Kp - ∑ i, pl i (P i)))
    {ω : Matrix n n ℂ} (hω : IsDensity ω) :
    ∃ ξ : Matrix n n ℂ, IsDensity ξ ∧
      freeEnt Km ω - η₀ ≤ freeEnt Kp ξ - H₀ * ∑ i, trNorm (pt i ξ - pt i ω) := by
  haveI := hω.nonempty
  set S : Set (∀ i, Matrix (α i) (α i) ℂ) :=
    Set.univ.pi fun i => {X | X.IsHermitian ∧ ‖X‖ ≤ H₀} with hS
  have memS : ∀ P, P ∈ S ↔ ∀ i, (P i).IsHermitian ∧ ‖P i‖ ≤ H₀ := fun P => by simp [hS]
  have hcomp : IsCompact S := isCompact_univ_pi fun i => isCompact_hermitian_ball H₀
  let E : (∀ i, Matrix (α i) (α i) ℂ) →ₗ[ℂ] Matrix n n ℂ := ∑ i, pl i ∘ₗ LinearMap.proj i
  have hE : ∀ P, E P = ∑ i, pl i (P i) := fun P => by simp [E, LinearMap.sum_apply]
  have cE : Continuous E := E.continuous_of_finiteDimensional
  have herm : ∀ P ∈ S, (Kp - E P).IsHermitian := fun P hP => by
    rw [hE]
    refine hKp.sub ?_
    rw [IsHermitian, conjTranspose_sum]
    exact sum_congr rfl fun i _ => hpl i _ ((memS P).mp hP i).1
  have herm' : ∀ P ∈ S, (Km - E P).IsHermitian := fun P hP => by
    rw [hE]
    refine hKm.sub ?_
    rw [IsHermitian, conjTranspose_sum]
    exact sum_congr rfl fun i _ => hpl i _ ((memS P).mp hP i).1
  -- the objective function
  let Φ : (∀ i, Matrix (α i) (α i) ℂ) → ℝ := fun P => pressure (Kp - E P) - (E P * ω).trace.re
  have cΦ : ContinuousOn Φ S := by
    refine (continuousOn_pressure.comp (continuous_const.sub cE).continuousOn herm).sub ?_
    exact (Complex.continuous_re.comp (cE.matrix_mul continuous_const).matrix_trace).continuousOn
  obtain ⟨P, hP, hmin⟩ := hcomp.exists_isMinOn
    ⟨0, (memS 0).mpr fun i => ⟨isHermitian_zero, by simpa using hH⟩⟩ cΦ
  set ξ := gibbsState (Kp - E P) with hξ
  have hξd : IsDensity ξ := isDensity_gibbsState (herm P hP)
  -- the opposite signs of the differences
  have hD : ∀ i, (pt i ξ - pt i ω).IsHermitian := fun i =>
    (hpt i _ hξd.psd.1).sub (hpt i _ hω.psd.1)
  choose q q1 q2 q3 using fun i => exists_sign (hD i)
  let Q : ∀ i, Matrix (α i) (α i) ℂ := fun i => ((-H₀ : ℝ) : ℂ) • q i
  have hQ : Q ∈ S := (memS Q).mpr fun i => by
    refine ⟨?_, ?_⟩
    · rw [IsHermitian, conjTranspose_smul, (q1 i).eq, Complex.star_def, Complex.conj_ofReal]
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hH]
      exact mul_le_of_le_one_right hH (q2 i)
  have hconv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, P + (t : ℂ) • (Q - P) ∈ S := fun t ht => by
    rw [memS]
    intro i
    have e : (P + (t : ℂ) • (Q - P)) i = ((1 - t : ℝ) : ℂ) • P i + ((t : ℝ) : ℂ) • Q i := by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_sub, Complex.ofReal_sub, sub_smul,
        Complex.ofReal_one, one_smul]
      abel
    have h1 := (memS P).mp hP i
    have h2 := (memS Q).mp hQ i
    have hh : ∀ (c : ℝ) {X : Matrix (α i) (α i) ℂ}, X.IsHermitian → ((c : ℂ) • X).IsHermitian :=
      fun c X hX => by rw [IsHermitian, conjTranspose_smul, hX.eq, Complex.star_def, Complex.conj_ofReal]
    rw [e]
    refine ⟨(hh _ h1.1).add (hh _ h2.1), (norm_add_le _ _).trans ?_⟩
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_pos ht.1]
    have k1 := mul_le_mul_of_nonneg_left h1.2 (sub_nonneg.mpr ht.2)
    have k2 := mul_le_mul_of_nonneg_left h2.2 ht.1.le
    linarith
  -- the first-order condition
  have hfirst : 0 ≤ (E (Q - P) * (ξ - ω)).trace.re := by
    have hstep : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        0 ≤ (E (Q - P) * (gibbsState (Kp - E (P + (t : ℂ) • (Q - P))) - ω)).trace.re := by
      intro t ht
      have h1 : Φ P ≤ Φ (P + (t : ℂ) • (Q - P)) := hmin (hconv t ht)
      have h2 := pressure_ge (herm _ (hconv t ht)) (herm P hP)
      set G := gibbsState (Kp - E (P + (t : ℂ) • (Q - P)))
      have e1 : Kp - E P - (Kp - E (P + (t : ℂ) • (Q - P))) = (t : ℂ) • E (Q - P) := by
        rw [map_add, map_smul]; abel
      have e2 : (E (P + (t : ℂ) • (Q - P)) * ω).trace.re =
          (E P * ω).trace.re + t * (E (Q - P) * ω).trace.re := by
        rw [map_add, map_smul, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul,
          Complex.add_re, Complex.re_ofReal_mul]
      rw [e1, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h2
      simp only [Φ, e2] at h1
      have h3 : 0 ≤ t * ((E (Q - P) * G).trace.re - (E (Q - P) * ω).trace.re) := by linarith
      rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
      exact nonneg_of_mul_nonneg_right h3 ht.1
    have hcont : ContinuousAt (fun t : ℝ =>
        (E (Q - P) * (gibbsState (Kp - E (P + (t : ℂ) • (Q - P))) - ω)).trace.re) 0 := by
      have c1 : ContinuousAt (fun t : ℝ => Kp - E (P + (t : ℂ) • (Q - P))) 0 :=
        (continuous_const.sub (cE.comp (continuous_const.add
          (Complex.continuous_ofReal.smul continuous_const)))).continuousAt
      have c2 : ContinuousAt (fun t : ℝ => gibbsState (Kp - E (P + (t : ℂ) • (Q - P)))) 0 := by
        refine ContinuousAt.comp (g := gibbsState) ?_ c1
        have e0 : Kp - E (P + ((0 : ℝ) : ℂ) • (Q - P)) = Kp - E P := by simp
        rw [e0]
        exact continuousAt_gibbsState (herm P hP)
      have c3 : Continuous fun Z : Matrix n n ℂ => (E (Q - P) * (Z - ω)).trace.re :=
        Complex.continuous_re.comp
          (continuous_const.matrix_mul (continuous_id.sub continuous_const)).matrix_trace
      exact ContinuousAt.comp (g := fun Z : Matrix n n ℂ => (E (Q - P) * (Z - ω)).trace.re)
        c3.continuousAt c2
    have h0 : (E (Q - P) * (ξ - ω)).trace.re =
        (fun t : ℝ => (E (Q - P) * (gibbsState (Kp - E (P + (t : ℂ) • (Q - P))) - ω)).trace.re) 0 := by
      simp [hξ]
    rw [h0]
    refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using hstep t ht
  -- expectations of fields
  have hexp : ∀ P' : ∀ i, Matrix (α i) (α i) ℂ,
      (E P' * (ξ - ω)).trace.re = ∑ i, (P' i * (pt i ξ - pt i ω)).trace.re := fun P' => by
    rw [hE, Matrix.sum_mul, trace_sum, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [trace_mul_comm, ← hadj, map_sub, trace_mul_comm]
  have hQv : (E Q * (ξ - ω)).trace.re = -(H₀ * ∑ i, trNorm (pt i ξ - pt i ω)) := by
    rw [hexp, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Q]
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, q3, neg_mul]
  refine ⟨ξ, hξd, ?_⟩
  have h1 := ent_gibbsState_sub (herm P hP)
  rw [← hξ, Matrix.sub_mul, trace_sub, Complex.sub_re] at h1
  have h2 := hcmp P ((memS P).mp hP)
  rw [← hE] at h2
  have h3 := ent_sub_le_pressure (herm' P hP) hω
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re] at h3
  rw [map_sub, Matrix.sub_mul, trace_sub, Complex.sub_re, hQv] at hfirst
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at hfirst
  rw [freeEnt, freeEnt]
  linarith

/-- The trace norm is multiplicative. -/
theorem trNorm_kronecker {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (M : Matrix X X ℂ) (Z : Matrix Y Y ℂ) : trNorm (M ⊗ₖ Z) = trNorm M * trNorm Z := by
  have h : matAbs (M ⊗ₖ Z) = matAbs M ⊗ₖ matAbs Z := by
    refine posSemidef_sqrt_unique ((matAbs_posSemidef M).kronecker (matAbs_posSemidef Z))
      (matAbs_posSemidef _) ?_
    rw [matAbs_sq, ← mul_kronecker_mul, matAbs_sq, matAbs_sq, conjTranspose_kronecker,
      ← mul_kronecker_mul]
  have h1 := trNorm_eq_trace_matAbs (M ⊗ₖ Z)
  rw [h, trace_kronecker, ← trNorm_eq_trace_matAbs, ← trNorm_eq_trace_matAbs, ← Complex.ofReal_mul,
    Complex.ofReal_inj] at h1
  exact h1

end Matrices

/-! #### Extensions of a purification, and joint reductions -/

section Regions
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A B C D K N S T X : Finset ι} {ρ ξ : Matrix (Joint R) (Joint R) ℂ}

omit [Fintype ι] in
/-- An entry of `placeSub h X` vanishes unless its two configurations agree off `A`. -/
theorem placeSub_apply (h : A ⊆ B) (X : Matrix (Part R A) (Part R A) ℂ) (w w' : Part R B) :
    placeSub h X w w' = if ∀ i : B, (i : ι) ∉ A → w i = w' i then X (restrict₂ h w) (restrict₂ h w')
      else 0 := by
  change (if (fun i : ↥(B \ A) => w ⟨i, _⟩) = (fun i : ↥(B \ A) => w' ⟨i, _⟩) then
    X (restrict₂ h w) (restrict₂ h w') else 0) = _
  refine if_congr ⟨fun h1 i hi => ?_, fun h1 => funext fun i => ?_⟩ rfl rfl
  · exact congrFun h1 ⟨i, mem_sdiff.mpr ⟨i.2, hi⟩⟩
  · exact h1 ⟨i, _⟩ (mem_sdiff.mp i.2).2

omit [Fintype ι] in
/-- A local operator on the second of two disjoint regions, in product coordinates. -/
theorem placeSub_right_submatrix (hd : Disjoint A C) (hD : D ⊆ C) (X : Matrix (Part R D) (Part R D) ℂ) :
    (placeSub (hD.trans subset_union_right : D ⊆ A ∪ C) X).submatrix (join hd rfl) (join hd rfl) =
      (1 : Matrix (Part R A) (Part R A) ℂ) ⊗ₖ placeSub hD X := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  rw [submatrix_apply, placeSub_apply, kroneckerMap_apply, placeSub_apply, one_apply, ite_mul, one_mul,
    zero_mul, ← ite_and]
  have hr : ∀ (x : Part R A) (y : Part R C),
      restrict₂ (hD.trans subset_union_right) (join hd rfl (x, y)) = restrict₂ hD y := fun x y =>
    funext fun i => join_apply_right hd rfl x y (hD i.2) _
  rw [hr, hr]
  refine if_congr ⟨fun h => ⟨funext fun i => ?_, fun i hi => ?_⟩, fun h i hi => ?_⟩ rfl rfl
  · have := h ⟨i, mem_union_left _ i.2⟩ fun h1 => disjoint_left.mp hd i.2 (hD h1)
    rwa [join_apply_left _ _ _ _ i.2, join_apply_left _ _ _ _ i.2] at this
  · have := h ⟨i, mem_union_right _ i.2⟩ hi
    rwa [join_apply_right _ _ _ _ i.2, join_apply_right _ _ _ _ i.2] at this
  · obtain ⟨i, hi'⟩ := i
    by_cases hA : i ∈ A
    · rw [join_apply_left _ _ _ _ hA, join_apply_left _ _ _ _ hA]
      exact congrFun h.1 ⟨i, hA⟩
    · have hC := (mem_union.mp hi').resolve_left hA
      rw [join_apply_right _ _ _ _ hC, join_apply_right _ _ _ _ hC]
      exact h.2 ⟨i, hC⟩ hi

/-- Kraus maps contract the trace norm (matrix level). -/
theorem trNorm_kraus_le {m κ : Type*} [Fintype m] [DecidableEq m] [Fintype κ] {L : κ → Matrix m m ℂ}
    (hL : ∑ a, (L a)ᴴ * L a = 1) (M : Matrix m m ℂ) :
    trNorm (∑ a, L a * M * (L a)ᴴ) ≤ trNorm M := by
  classical
  refine trNorm_le_of_forall_unitary fun U hU => ?_
  have e : (U * ∑ a, L a * M * (L a)ᴴ).trace = ((∑ a, (L a)ᴴ * U * L a) * M).trace := by
    rw [Matrix.mul_sum, Matrix.sum_mul, trace_sum, trace_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e]
  exact (norm_trace_mul_le_opNorm_mul_trNorm _ _).trans
    (mul_le_of_le_one_left (trNorm_nonneg _) (opNorm_sum_conj_le hL hU))

/-- A channel at one end does not increase the trace defect. -/
theorem traceDefect_chan_le {κ : Type*} [Fintype κ] {K : κ → Matrix (Part R D) (Part R D) ℂ}
    (hK : ∑ a, (K a)ᴴ * K a = 1) (hd : Disjoint A C) (hD : D ⊆ C) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    traceDefect (chan D K ρ) A C ≤ traceDefect ρ A C := by
  have hL : ∑ a, ((1 : Matrix (Part R A) (Part R A) ℂ) ⊗ₖ placeSub hD (K a))ᴴ *
      ((1 : Matrix (Part R A) (Part R A) ℂ) ⊗ₖ placeSub hD (K a)) = 1 := by
    have e : ∀ a, ((1 : Matrix (Part R A) (Part R A) ℂ) ⊗ₖ placeSub hD (K a))ᴴ *
        ((1 : Matrix (Part R A) (Part R A) ℂ) ⊗ₖ placeSub hD (K a)) =
        (1 : Matrix (Part R A) (Part R A) ℂ) ⊗ₖ placeSub hD ((K a)ᴴ * K a) := fun a => by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul,
        ← placeSub_conjTranspose, ← map_mul]
    simp only [e]
    ext ⟨x, y⟩ ⟨x', y'⟩
    have h1 := congrFun (congrFun (congrArg (placeSub hD) hK) y) y'
    rw [map_sum, map_one, Matrix.sum_apply] at h1
    rw [Matrix.sum_apply]
    simp only [kroneckerMap_apply, ← mul_sum]
    rw [h1, ← kroneckerMap_apply (fun a b : ℂ => a * b), one_kronecker_one]
  rw [traceDefect_eq hd, traceDefect_eq hd]
  refine le_trans (le_of_eq ?_) (trNorm_kraus_le hL _)
  congr 1
  simp only [Matrix.mul_sub, Matrix.sub_mul, sum_sub_distrib]
  congr 1
  · rw [pair_eq, marg_chan (hD.trans subset_union_right)]
    ext p q
    rw [submatrix_apply, Matrix.sum_apply, Matrix.sum_apply]
    refine sum_congr rfl fun a _ => ?_
    rw [← placeSub_right_submatrix hd hD, conjTranspose_submatrix, pair_eq, submatrix_mul_equiv,
      submatrix_mul_equiv, submatrix_apply]
  · have hA : Disjoint A D := hd.mono_right hD
    rw [marg_chan_of_disjoint hK hA, marg_chan hD]
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one]
    ext p q
    rw [Matrix.sum_apply, kroneckerMap_apply, Matrix.sum_apply, mul_sum]
    exact sum_congr rfl fun a _ => by rw [kroneckerMap_apply]

/-- **Section 5.3, extensions from a purification.** If the reduction of `ρ` to `S ∪ N` is pure, then every
state with the same reduction to `S` arises on `S ∪ N` from `ρ` by a channel on the purifying system `N`. -/
theorem exists_chan_of_pure (hSN : Disjoint S N) {v : Part R (S ∪ N) → ℂ}
    (hv : marg (S ∪ N) ρ = ket v) (hξ : IsDensity ξ) (h : marg S ξ = marg S ρ) :
    ∃ K : Part R (S ∪ N) → Matrix (Part R N) (Part R N) ℂ, ∑ a, (K a)ᴴ * K a = 1 ∧
      marg (S ∪ N) (chan N K ρ) = marg (S ∪ N) ξ := by
  obtain ⟨B, hB⟩ := exists_mul_conjTranspose (hξ.marg (S ∪ N)).psd
  obtain ⟨a₀⟩ := hξ.nonempty_part (S ∪ N)
  let e : Part R S × Part R N ≃ Part R (S ∪ N) := join hSN rfl
  -- the two families of columns
  let X : Matrix (Part R (S ∪ N) × Part R N) (Part R S) ℂ := of fun p x =>
    if p.1 = a₀ then star (v (e (x, p.2))) else 0
  let Y : Matrix (Part R (S ∪ N) × Part R N) (Part R S) ℂ := of fun p x => star (B (e (x, p.2)) p.1)
  have hX : ∀ x x', (Xᴴ * X) x x' = marg S ρ x x' := by
    intro x x'
    rw [← ptr_join hSN rfl, hv, ptr_apply, mul_apply, Fintype.sum_prod_type,
      sum_eq_single a₀ (fun b _ hb => by simp [X, hb]) (by simp)]
    refine sum_congr rfl fun y _ => ?_
    simp [X, ket, vecMulVec_apply, e]
  have hY : ∀ x x', (Yᴴ * Y) x x' = marg S ξ x x' := by
    intro x x'
    rw [← ptr_join hSN rfl, hB, ptr_apply, mul_apply, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_apply]
    exact sum_congr rfl fun a _ => by simp [Y, e]
  obtain ⟨U, hU, hUX⟩ := exists_unitary_of_gram_eq (X := X) (Y := Y)
    (by ext x x'; rw [hX, hY, h])
  refine ⟨fun a => of fun y y' => star (U (a, y) (a₀, y')), ?_, ?_⟩
  · have h1 : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
    ext y y'
    have h2 := congrArg star (congrFun (congrFun h1 (a₀, y)) (a₀, y'))
    rw [mul_apply, Fintype.sum_prod_type, star_sum] at h2
    rw [Matrix.sum_apply]
    refine Eq.trans (sum_congr rfl fun a _ => ?_) (h2.trans ?_)
    · rw [mul_apply, star_sum]
      exact sum_congr rfl fun z _ => by simp
    · simp [one_apply]
  · rw [marg_chan subset_union_right, hv]
    have hK : ∀ a, placeSub (subset_union_right : N ⊆ S ∪ N)
        (of fun y y' => star (U (a, y) (a₀, y'))) *ᵥ v = fun w => B w a := by
      intro a
      funext w
      obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective w
      have h1 := congrArg star (congrFun (congrFun hUX (a, y)) x)
      rw [mul_apply, Fintype.sum_prod_type,
        sum_eq_single a₀ (fun b _ hb => by simp [X, hb]) (by simp), star_sum] at h1
      rw [mulVec, dotProduct, ← e.sum_comp, Fintype.sum_prod_type, sum_eq_single x]
      · refine Eq.trans (sum_congr rfl fun y' _ => ?_) (h1.trans ?_)
        · rw [placeSub_apply, if_pos]
          · have hr : ∀ y : Part R N, restrict₂ subset_union_right (e (x, y)) = y := fun y =>
              funext fun i => join_apply_right hSN rfl x y i.2 _
            rw [hr, hr]
            simp [X]
          · intro i hi
            have hS := (mem_union.mp i.2).resolve_right hi
            exact (join_apply_left hSN rfl x y hS i.2).trans (join_apply_left hSN rfl x y' hS i.2).symm
        · simp [Y]
      · intro x' _ hx
        refine sum_eq_zero fun y' _ => ?_
        rw [placeSub_apply, if_neg, zero_mul]
        refine fun h2 => hx (funext fun i => ?_)
        have := h2 ⟨i, mem_union_left _ i.2⟩ (disjoint_left.mp hSN i.2)
        exact ((join_apply_left hSN rfl x y i.2 _).symm.trans
          (this.trans (join_apply_left hSN rfl x' y' i.2 _))).symm
      · simp
    rw [hB]
    ext w w'
    rw [Matrix.sum_apply, mul_apply]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_ket_mul, hK, ket, vecMulVec_apply, conjTranspose_apply]
    rfl

/-- The defect of an extension is at most the defect of the purifying system. -/
theorem traceDefect_le_of_pure (hSN : Disjoint S N) {v : Part R (S ∪ N) → ℂ}
    (hv : marg (S ∪ N) ρ = ket v) (hξ : IsDensity ξ) (h : marg S ξ = marg S ρ) (hX : X ⊆ S) (hT : T ⊆ N) :
    traceDefect ξ X T ≤ traceDefect ρ X N := by
  obtain ⟨K, hK, hK'⟩ := exists_chan_of_pure hSN hv hξ h
  have hXN : Disjoint X N := hSN.mono_left hX
  have h1 : traceDefect ξ X N = traceDefect (chan N K ρ) X N := by
    have e1 : marg (X ∪ N) ξ = marg (X ∪ N) (chan N K ρ) :=
      marg_eq_of_subset (union_subset_union_left hX) hK'.symm
    rw [traceDefect_eq hXN, traceDefect_eq hXN, pair_eq, pair_eq, e1,
      marg_eq_of_subset subset_union_left e1, marg_eq_of_subset subset_union_right e1]
  exact (traceDefect_mono hXN Subset.rfl hT ξ).trans
    (h1.trans_le (traceDefect_chan_le hK hXN Subset.rfl ρ))

omit [∀ i, DecidableEq (R i)] in
/-- All densities have the same reduction to the empty region. -/
theorem marg_empty_eq (hξ : IsDensity ξ) (hρ : IsDensity ρ) : marg ∅ ξ = marg ∅ ρ := by
  have key : ∀ {τ : Matrix (Joint R) (Joint R) ℂ}, IsDensity τ → ∀ x y, marg ∅ τ x y = 1 := by
    intro τ hτ x y
    have h := (hτ.marg ∅).tr
    rw [trace, Fintype.sum_unique] at h
    rw [Subsingleton.elim x default, Subsingleton.elim y default]
    exact h
  ext x y
  rw [key hξ, key hρ]

/-- Detaching one region: two states with the same reduction to `A` differ on `A ∪ C` by their defects
and their difference on `C`. -/
theorem trNorm_marg_union_sub_le (hd : Disjoint A C) (hρ : IsDensity ρ) (h : marg A ξ = marg A ρ) :
    trNorm (marg (A ∪ C) ξ - marg (A ∪ C) ρ) ≤
      traceDefect ξ A C + traceDefect ρ A C + trNorm (marg C ξ - marg C ρ) := by
  have e1 : trNorm (marg (A ∪ C) ξ - marg (A ∪ C) ρ) = trNorm (pair hd ξ - pair hd ρ) := by
    rw [← trNorm_submatrix (join hd rfl)]; rfl
  have e2 : pair hd ξ - pair hd ρ = (pair hd ξ - marg A ξ ⊗ₖ marg C ξ) +
      (-(1 : ℂ)) • (pair hd ρ - marg A ρ ⊗ₖ marg C ρ) + marg A ρ ⊗ₖ (marg C ξ - marg C ρ) := by
    have e3 : marg A ρ ⊗ₖ (marg C ξ - marg C ρ) = marg A ρ ⊗ₖ marg C ξ - marg A ρ ⊗ₖ marg C ρ := by
      ext p q
      simp only [kroneckerMap_apply, Matrix.sub_apply, mul_sub]
    rw [e3, h, neg_one_smul]; abel
  rw [e1, e2, traceDefect_eq hd, traceDefect_eq hd]
  refine (trNorm_add_le _ _).trans (add_le_add ((trNorm_add_le _ _).trans ?_) ?_)
  · rw [trNorm_smul, norm_neg, norm_one, one_mul]
  · rw [trNorm_kronecker, (hρ.marg A).trNorm_eq, one_mul]

/-- **Section 13.3, matching the joint overlap.** Two states with the same reductions to the regions `X i`
are close on their union, if in both states each region is nearly independent of the others. -/
theorem trNorm_marg_biUnion_sub_le {J : Type*} (s : Finset J) (X N : J → Finset ι)
    (hX : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → X j ⊆ N i) (hN : ∀ i ∈ s, Disjoint (X i) (N i)) (hξ : IsDensity ξ)
    (hρ : IsDensity ρ) (h : ∀ i ∈ s, marg (X i) ξ = marg (X i) ρ) {t : J → ℝ}
    (h1 : ∀ i ∈ s, ∀ T ⊆ N i, traceDefect ξ (X i) T ≤ t i)
    (h2 : ∀ i ∈ s, traceDefect ρ (X i) (N i) ≤ t i) :
    trNorm (marg (s.biUnion X) ξ - marg (s.biUnion X) ρ) ≤ ∑ i ∈ s, 2 * t i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [biUnion_empty, marg_empty_eq hξ hρ, sub_self, (trNorm_eq_zero_iff _).mpr rfl, sum_empty]
  | insert i s hi ih =>
    have ih' := ih (fun j hj k hk => hX j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
      (fun j hj => hN j (mem_insert_of_mem hj)) (fun j hj => h j (mem_insert_of_mem hj))
      (fun j hj => h1 j (mem_insert_of_mem hj)) (fun j hj => h2 j (mem_insert_of_mem hj))
    have hs : s.biUnion X ⊆ N i := biUnion_subset.mpr fun j hj =>
      hX i (mem_insert_self i s) j (mem_insert_of_mem hj) fun h => hi (h ▸ hj)
    have hd := (hN i (mem_insert_self i s)).mono_right hs
    have k1 := trNorm_marg_union_sub_le hd hρ (h i (mem_insert_self i s))
    have k2 := h1 i (mem_insert_self i s) _ hs
    have k3 := (traceDefect_mono (hN i (mem_insert_self i s)) Subset.rfl hs ρ).trans
      (h2 i (mem_insert_self i s))
    rw [biUnion_insert, sum_insert hi]
    linarith

/-- States of the other registers can be combined with a prescribed distribution of the classical
registers in `K`. -/
theorem exists_records (K : Finset ι) {p : Part R K → ℝ} (hp : ∀ r, 0 ≤ p r) (h1 : ∑ r, p r = 1)
    {τ : Part R K → Matrix (Joint R) (Joint R) ℂ} (hτ : ∀ r, p r ≠ 0 → IsDensity (τ r)) :
    ∃ ξ : Matrix (Joint R) (Joint R) ℂ, IsDensity ξ ∧ (∀ i ∈ K, Classical i ξ) ∧
      (∀ r, probOn K r ξ = p r) ∧
      ∀ r, p r ≠ 0 → ∀ S, Disjoint S K → marg S (condOn K r ξ) = marg S (τ r) := by
  -- prepare the reading `r`
  let P : Part R K → Part R K → Matrix (Part R K) (Part R K) ℂ := fun r s => single r s 1
  have hP : ∀ r, ∑ s, (P r s)ᴴ * P r s = 1 := fun r => by
    simp only [P, conjTranspose_single, star_one, single_mul_single_same, mul_one]
    exact sum_single_one
  let σ : Part R K → Matrix (Joint R) (Joint R) ℂ := fun r => chan K (P r) (τ r)
  have hσ : ∀ r, p r ≠ 0 → IsDensity (σ r) := fun r hr => isDensity_chan (hτ r hr) (hP r)
  have hb : ∀ r r', blockOn K r' (σ r) = if r' = r then σ r else 0 := by
    intro r r'
    have e : ∀ s, place K (single r' r' (1 : ℂ)) * place K (P r s) =
        if r' = r then place K (P r s) else 0 := fun s => by
      rw [← map_mul]
      split_ifs with h
      · rw [h]; simp [P]
      · rw [show single r' r' (1 : ℂ) * P r s = 0 from single_mul_single_of_ne _ _ _ _ h _, map_zero]
    have e' : ∀ s, (place K (P r s))ᴴ * place K (single r' r' (1 : ℂ)) =
        if r' = r then (place K (P r s))ᴴ else 0 := fun s => by
      have h := congrArg conjTranspose (e s)
      rw [conjTranspose_mul, ← place_conjTranspose K (single r' r' (1 : ℂ)), conjTranspose_single,
        star_one] at h
      rw [h]; split_ifs <;> simp
    rw [blockOn_eq_place]
    simp only [σ, chan_apply, mul_sum, sum_mul]
    by_cases h : r' = r
    · rw [if_pos h]
      refine sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_assoc (place K (P r s)), ← Matrix.mul_assoc, e, if_pos h, Matrix.mul_assoc,
        Matrix.mul_assoc, e', if_pos h]
    · rw [if_neg h]
      refine sum_eq_zero fun s _ => ?_
      rw [Matrix.mul_assoc (place K (P r s)), ← Matrix.mul_assoc, e, if_neg h, Matrix.zero_mul,
        Matrix.zero_mul]
  let ξ := ∑ r, (p r : ℂ) • σ r
  have hξ : IsDensity ξ := .sum hp h1 hσ
  have hbξ : ∀ r, blockOn K r ξ = (p r : ℂ) • σ r := fun r => by
    simp only [ξ, map_sum, map_smul, hb]
    rw [sum_eq_single r (fun s _ hs => by rw [if_neg hs.symm, smul_zero]) (by simp), if_pos rfl]
  have hpξ : ∀ r, probOn K r ξ = p r := fun r => by
    have h := trace_blockOn' hξ r
    rw [hbξ, trace_smul, smul_eq_mul] at h
    by_cases h0 : p r = 0
    · rw [h0, Complex.ofReal_zero, zero_mul] at h
      rw [h0]; exact_mod_cast h.symm
    · rw [(hσ r h0).tr, mul_one] at h
      exact_mod_cast h.symm
  refine ⟨ξ, hξ, fun i hi x y hxy => ?_, hpξ, fun r hr S hS => ?_⟩
  · have hs : ξ = ∑ r, blockOn K r ξ := sum_congr rfl fun r _ => (hbξ r).symm
    rw [hs, Matrix.sum_apply]
    refine sum_eq_zero fun r _ => ?_
    rw [blockOn_apply, if_neg]
    exact fun h => hxy ((congrFun h.1 ⟨i, hi⟩).trans (congrFun h.2 ⟨i, hi⟩).symm)
  · rw [condOn, hpξ, hbξ, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr, Complex.ofReal_one,
      one_smul]
    exact marg_chan_of_disjoint (hP r) hS _

end Regions

/-! #### Energies, lifts and the correction of all marginals -/

section Energy
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem abs_trace_mul_le {K X : Matrix n n ℂ} (hX : IsDensity X) : |(K * X).trace.re| ≤ ‖K‖ :=
  (Complex.abs_re_le_norm _).trans (hX.norm_trace_mul_le K)

theorem abs_trace_mul_sub_le (K X Z : Matrix n n ℂ) :
    |(K * X).trace.re - (K * Z).trace.re| ≤ ‖K‖ * trNorm (X - Z) := by
  rw [← Complex.sub_re, ← trace_sub, ← Matrix.mul_sub]
  exact (Complex.abs_re_le_norm _).trans (norm_trace_mul_le_opNorm_mul_trNorm K _)

theorem freeEnt_le {K X : Matrix n n ℂ} (hX : IsDensity X) :
    freeEnt K X ≤ Real.log (Fintype.card n) + ‖K‖ := by
  have h1 := ent_le_log_card hX
  have h2 := (abs_le.mp (abs_trace_mul_le (K := K) hX)).1
  rw [freeEnt]; linarith

theorem le_freeEnt {K X : Matrix n n ℂ} (hX : IsDensity X) : -‖K‖ ≤ freeEnt K X := by
  have h1 := ent_nonneg hX
  have h2 := (abs_le.mp (abs_trace_mul_le (K := K) hX)).2
  rw [freeEnt]; linarith

end Energy

section Lift
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A B S : Finset ι} {ρ σ : Matrix (Joint R) (Joint R) ℂ}

/-- A state on a region is the reduction of a state on all registers. -/
theorem exists_lift [Nonempty (Joint R)] (S : Finset ι) {τ : Matrix (Part R S) (Part R S) ℂ}
    (hτ : IsDensity τ) : ∃ ρ : Matrix (Joint R) (Joint R) ℂ, IsDensity ρ ∧ marg S ρ = τ := by
  haveI : Nonempty (Part R Sᶜ) := ‹Nonempty (Joint R)›.map (Sᶜ).restrict
  have hc : (Fintype.card (Part R Sᶜ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : marg S (1 : Matrix (Joint R) (Joint R) ℂ) = (Fintype.card (Part R Sᶜ) : ℂ) • 1 := by
    ext x x'
    rw [marg_apply, Matrix.smul_apply, one_apply]
    by_cases h : x = x'
    · subst h; simp
    · rw [if_neg h, smul_zero]
      refine sum_eq_zero fun z _ => one_apply_ne fun h' => h ?_
      exact (Prod.mk.inj ((glue S).injective h')).1
  have h2 : marg S ((Fintype.card (Part R Sᶜ) : ℂ)⁻¹ • place S τ) = τ := by
    have h3 := marg_mul_place S (1 : Matrix (Joint R) (Joint R) ℂ) τ
    rw [Matrix.one_mul, h1, Matrix.smul_mul, Matrix.one_mul] at h3
    rw [map_smul, h3, smul_smul, inv_mul_cancel₀ hc, one_smul]
  refine ⟨_, ⟨?_, ?_⟩, h2⟩
  · obtain ⟨B, hB⟩ := exists_mul_conjTranspose hτ.psd
    have h3 : (place S τ).PosSemidef := by
      rw [hB, map_mul, place_conjTranspose]
      exact Matrix.posSemidef_self_mul_conjTranspose _
    have h4 := posSemidef_smul_nonneg h3 (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card (Part R Sᶜ))))
    simpa using h4
  · rw [← trace_marg S, h2, hτ.tr]

omit [Fintype ι] in
/-- Duality for the reductions of states of a region. -/
theorem trace_margSub_mul (h : A ⊆ B) (M : Matrix (Part R B) (Part R B) ℂ)
    (X : Matrix (Part R A) (Part R A) ℂ) : (margSub h M * X).trace = (M * placeSub h X).trace :=
  trace_ptr_mul _ M X

theorem trace_placeSub_mul_marg (h : A ⊆ B) (X : Matrix (Part R A) (Part R A) ℂ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    (placeSub h X * marg B ρ).trace = (X * marg A ρ).trace := by
  rw [trace_mul_comm, ← trace_margSub_mul, margSub_marg, trace_mul_comm]

omit [Fintype ι] in
/-- Operators can be placed in stages. -/
theorem placeSub_placeSub {C : Finset ι} (h : A ⊆ B) (h' : B ⊆ C) (X : Matrix (Part R A) (Part R A) ℂ) :
    placeSub h' (placeSub h X) = placeSub (h.trans h') X := by
  ext w w'
  rw [placeSub_apply, placeSub_apply, placeSub_apply, ← ite_and]
  refine if_congr ⟨fun h1 i hi => ?_, fun h1 => ⟨fun i hi => h1 i fun hA => hi (h hA), fun i hi =>
    h1 ⟨i, h' i.2⟩ hi⟩⟩ rfl rfl
  by_cases hB : (i : ι) ∈ B
  · exact h1.2 ⟨i, hB⟩ hi
  · exact h1.1 i hB

omit [Fintype ι] in
/-- Reductions of states of a region can be taken in stages. -/
theorem margSub_margSub {C : Finset ι} (h : A ⊆ B) (h' : B ⊆ C) (M : Matrix (Part R C) (Part R C) ℂ) :
    margSub h (margSub h' M) = margSub (h.trans h') M := by
  rw [ext_iff_trace_mul_right]
  intro X
  rw [trace_margSub_mul, trace_margSub_mul, trace_margSub_mul, placeSub_placeSub]

omit [Fintype ι] in
theorem placeSub_isHermitian (h : A ⊆ B) {X : Matrix (Part R A) (Part R A) ℂ} (hX : X.IsHermitian) :
    (placeSub h X).IsHermitian := by
  rw [IsHermitian, ← placeSub_conjTranspose, hX.eq]

omit [Fintype ι] in
theorem norm_placeSub_le (h : A ⊆ B) (X : Matrix (Part R A) (Part R A) ℂ) : ‖placeSub h X‖ ≤ ‖X‖ :=
  norm_starAlgHom_le _ _

omit [Fintype ι] [∀ i, DecidableEq (R i)] in
theorem margSub_isHermitian (h : A ⊆ B) {X : Matrix (Part R B) (Part R B) ℂ} (hX : X.IsHermitian) :
    (margSub h X).IsHermitian := by
  rw [IsHermitian, margSub, ← ptr_conjTranspose, hX.eq]

omit [Fintype ι] [∀ i, DecidableEq (R i)] in
theorem isDensity_margSub (h : A ⊆ B) {X : Matrix (Part R B) (Part R B) ℂ} (hX : IsDensity X) :
    IsDensity (margSub h X) := ⟨ptr_posSemidef _ hX.psd, by rw [margSub, trace_ptr, hX.tr]⟩

end Lift

/-- The total cost of correcting the marginals of all pieces, when the errors `x i` add up to at most a
multiple of `Λ / H₀`. -/
theorem fix_cost_le {𝒥 : Type*} [Fintype 𝒥] {x : 𝒥 → ℝ} (hx : ∀ i, 0 ≤ x i) {H₀ Λ l : ℝ} (hH : 1 ≤ H₀)
    (hΛ : 1 ≤ Λ) (hc : (Fintype.card 𝒥 : ℝ) ≤ Λ) (hl : l ≤ Λ) (hsum : H₀ * ∑ i, x i ≤ 5 / 2 * Λ) :
    ∑ i, (x i * l + 2 * √(x i)) + Λ * ∑ i, (2 * √(x i) + x i) ≤ 12 * (Λ ^ 2 / √H₀) := by
  have hs : 1 ≤ √H₀ := Real.one_le_sqrt.mpr hH
  have hss : √H₀ * √H₀ = H₀ := Real.mul_self_sqrt (by linarith)
  set D := ∑ i, x i
  set Q := ∑ i, √(x i)
  have hD : 0 ≤ D := sum_nonneg fun i _ => hx i
  have hQ : 0 ≤ Q := sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hQ2 : Q ^ 2 ≤ Λ * D := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => √(x i))
    simp only [Real.sq_sqrt (hx _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by simpa using hc) hD)
  -- both sums in units of `Λ / √H₀`
  have k1 : √H₀ * D ≤ 5 / 2 * Λ := by
    calc √H₀ * D ≤ √H₀ * √H₀ * D :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Real.sqrt_nonneg _) hs) hD
      _ = H₀ * D := by rw [hss]
      _ ≤ 5 / 2 * Λ := hsum
  have k2 : √H₀ * Q ≤ 8 / 5 * Λ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq (√H₀), hss]
    calc H₀ * Q ^ 2 ≤ H₀ * (Λ * D) := mul_le_mul_of_nonneg_left hQ2 (by linarith)
      _ = Λ * (H₀ * D) := by ring
      _ ≤ Λ * (5 / 2 * Λ) := mul_le_mul_of_nonneg_left hsum (by linarith)
      _ ≤ (8 / 5 * Λ) ^ 2 := by nlinarith [sq_nonneg Λ]
  have e : ∑ i, (x i * l + 2 * √(x i)) + Λ * ∑ i, (2 * √(x i) + x i) =
      D * l + 2 * Q + Λ * (2 * Q + D) := by
    simp only [sum_add_distrib, ← sum_mul, ← mul_sum]; rfl
  rw [e, ← mul_div_assoc, le_div_iff₀ (by linarith)]
  have k3 : D * l ≤ D * Λ := mul_le_mul_of_nonneg_left hl hD
  have k4 : (D * l + 2 * Q + Λ * (2 * Q + D)) * √H₀ ≤ (2 * (Λ * D) + 2 * Q + 2 * (Λ * Q)) * √H₀ :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have k5 := mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ Λ)
  have k6 := mul_le_mul_of_nonneg_left k2 (by linarith : 0 ≤ Λ)
  have k7 : √H₀ * Q ≤ 8 / 5 * (Λ * Λ) := k2.trans (by nlinarith)
  nlinarith

/-! #### The joint pressure with a local correction on the overlap -/

section Joint
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A C : Finset ι} {K Kp Km : Matrix (Part R A) (Part R A) ℂ}
  {Kc : Matrix (Part R C) (Part R C) ℂ} {ρ : Matrix (Joint R) (Joint R) ℂ}

omit [Fintype ι] in
theorem totalHam_isHermitian (hK : K.IsHermitian) (hKc : Kc.IsHermitian) : (totalHam K Kc).IsHermitian :=
  (placeSub_isHermitian _ hK).add (placeSub_isHermitian _ hKc)

/-- Strong subadditivity as in Eq. (337): the pressure is at most the free entropy of the two marginals of
the Gibbs state. -/
theorem pressure_le_of_marg (hK : K.IsHermitian) (hKc : Kc.IsHermitian) (hρ : IsDensity ρ)
    (h : marg (A ∪ C) ρ = gibbsState (totalHam K Kc)) :
    pressure (totalHam K Kc) ≤ freeEnt K (marg A ρ) + freeEnt Kc (marg C ρ) - H ρ (A ∩ C) := by
  have h1 := ent_gibbsState_sub (totalHam_isHermitian hK hKc)
  rw [← h, totalHam, Matrix.add_mul, trace_add, Complex.add_re, trace_placeSub_mul_marg,
    trace_placeSub_mul_marg] at h1
  have h2 := H_submod hρ A C
  rw [totalHam, ← h1, freeEnt, freeEnt]
  rw [H, H, H, H] at h2
  rw [H]
  linarith

omit [Fintype ι] in
/-- The two pressures differ by at most the norm of the difference on `A`. -/
theorem abs_pressure_total_sub_le (hKp : Kp.IsHermitian) (hKm : Km.IsHermitian) (hKc : Kc.IsHermitian) :
    |pressure (totalHam Km Kc) - pressure (totalHam Kp Kc)| ≤ ‖Km - Kp‖ := by
  refine (abs_pressure_sub_le (totalHam_isHermitian hKm hKc) (totalHam_isHermitian hKp hKc)).trans ?_
  rw [totalHam, totalHam, add_sub_add_right_eq_sub, ← map_sub]
  exact norm_placeSub_le _ _

/-- The Gibbs state of the full Hamiltonian is the reduction of a state of all registers. -/
theorem exists_gibbs [Nonempty (Joint R)] (hK : K.IsHermitian) (hKc : Kc.IsHermitian) :
    ∃ σ : Matrix (Joint R) (Joint R) ℂ, IsDensity σ ∧ marg (A ∪ C) σ = gibbsState (totalHam K Kc) := by
  haveI : Nonempty (Part R (A ∪ C)) := ‹Nonempty (Joint R)›.map (A ∪ C).restrict
  exact exists_lift (A ∪ C) (isDensity_gibbsState (totalHam_isHermitian hK hKc))

/-- The loss in Eq. (311) is nonnegative. -/
theorem joint_loss_nonneg [Nonempty (Joint R)] {η : ℝ} (hKp : Kp.IsHermitian) (hKc : Kc.IsHermitian)
    (joint : CompatiblePressure Kp Kc η) : 0 ≤ η := by
  obtain ⟨ρ, hρ, h⟩ := exists_gibbs hKp hKc
  have h1 := pressure_le_of_marg hKp hKc hρ h
  have h2 := joint (marg A ρ) (marg C ρ) (hρ.marg A) (hρ.marg C) (by rw [margSub_marg, margSub_marg])
  rw [margSub_marg] at h2
  rw [H] at h1
  linarith

/-- Eq. (311) after a local correction on the overlap. The state `ρ` of the registers in `C` need only have
nearly the reduction of the trial `X` to `A ∩ C`. -/
theorem joint_le {η Λ : ℝ} (hΛ : 1 ≤ Λ) (hKc : ‖Kc‖ ≤ Λ) (hC : ∑ i ∈ C, Real.log (Fintype.card (R i)) ≤ Λ)
    (joint : CompatiblePressure Kp Kc η)
    {X : Matrix (Part R A) (Part R A) ℂ} (hX : IsDensity X) (hρ : IsDensity ρ) {t : ℝ}
    (ht : trNorm (marg (A ∩ C) ρ - margSub (inter_subset_left : A ∩ C ⊆ A) X) / 2 ≤ t) :
    freeEnt Kp X + freeEnt Kc (marg C ρ) - ent (margSub (inter_subset_left : A ∩ C ⊆ A) X) - η -
      6 * (Λ * √t) ≤ pressure (totalHam Kp Kc) := by
  have hXJ := isDensity_margSub (inter_subset_left : A ∩ C ⊆ A) hX
  obtain ⟨T, hT, hT'⟩ := exists_chan_marg_eq (A ∩ C) (hρ.marg (A ∩ C)) hXJ
  obtain ⟨g1, -, g2, g3⟩ := hT' ρ hρ rfl
  set Z := chan (A ∩ C) T ρ
  set x := trNorm (marg (A ∩ C) ρ - margSub (inter_subset_left : A ∩ C ⊆ A) X) / 2 with hx
  have hx0 : 0 ≤ x := div_nonneg (trNorm_nonneg _) zero_le_two
  have hx1 : x ≤ 1 := by
    have := (hρ.marg (A ∩ C)).trNorm_sub_le hXJ
    rw [hx]; linarith
  have hZ : IsDensity Z := isDensity_chan hρ hT
  have k1 := joint X (marg C Z) hX (hZ.marg C) (by rw [margSub_marg, g1])
  have k2 := g3 C inter_subset_right
  have k3 := (abs_le.mp (abs_trace_mul_sub_le Kc (marg C Z) (marg C ρ))).2
  have k4 := mul_le_mul hKc ((trNorm_marg_sub_le C Z ρ).trans g2) (trNorm_nonneg _) (zero_le_one.trans hΛ)
  have hs : x ≤ √x := Real.le_sqrt_of_sq_le (by nlinarith)
  have hst : √x ≤ √t := Real.sqrt_le_sqrt ht
  have hs0 := Real.sqrt_nonneg x
  have k5 := mul_le_mul_of_nonneg_left hC hx0
  have k6 : freeEnt Kc (marg C ρ) - freeEnt Kc (marg C Z) ≤
      x * Λ + 2 * √x + Λ * (2 * √x + x) := by
    rw [freeEnt, freeEnt]
    rw [H, H] at k2
    linarith
  have k7 : x * Λ + 2 * √x + Λ * (2 * √x + x) ≤ 6 * (Λ * √x) := by nlinarith
  have k8 := mul_le_mul_of_nonneg_left hst (zero_le_one.trans hΛ)
  linarith

end Joint

/-! #### The trial with its records -/

section Records
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {K X S A : Finset ι} {ρ ξ : Matrix (Joint R) (Joint R) ℂ}

/-- With the same distribution of the classical registers in `K`, the distance of two states on `K ∪ X`
is the mean distance of their conditional states on `X`. -/
theorem trNorm_marg_records (hξ : IsDensity ξ) (hρ : IsDensity ρ) (h1 : ∀ i ∈ K, Classical i ξ)
    (h2 : ∀ i ∈ K, Classical i ρ) (hp : ∀ r, probOn K r ξ = probOn K r ρ) (hd : Disjoint K X) :
    trNorm (marg (K ∪ X) ξ - marg (K ∪ X) ρ) =
      ∑ r, probOn K r ρ * trNorm (marg X (condOn K r ξ) - marg X (condOn K r ρ)) := by
  rw [← map_sub, trNorm_marg_union_classical (fun i hi x y hxy => ?_) hd]
  · refine sum_congr rfl fun r _ => ?_
    have e : marg X (blockOn K r (ξ - ρ)) =
        (probOn K r ρ : ℂ) • (marg X (condOn K r ξ) - marg X (condOn K r ρ)) := by
      rw [map_sub, ← probOn_smul_condOn hξ, ← probOn_smul_condOn hρ, hp, map_sub, map_smul, map_smul,
        smul_sub]
    rw [e, trNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (probOn_nonneg hρ r)]
  · rw [Matrix.sub_apply, h1 i hi x y hxy, h2 i hi x y hxy, sub_zero]

/-- Expectations of operators off the classical registers are averages. -/
theorem trace_mul_marg_records (hρ : IsDensity ρ) (hd : Disjoint K A) (M : Matrix (Part R A) (Part R A) ℂ) :
    (M * marg A ρ).trace.re = ∑ r, probOn K r ρ * (M * marg A (condOn K r ρ)).trace.re := by
  rw [← sum_probOn_smul_marg_condOn hρ hd, Matrix.mul_sum, trace_sum, Complex.re_sum]
  exact sum_congr rfl fun r _ => by
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

end Records

section Trial
variable {ι 𝒥 : Type*} [Fintype ι] [DecidableEq ι] [Fintype 𝒥] [DecidableEq 𝒥]
  {R : ι → Type*} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] {L : Overlap ι 𝒥}
  {Kp Km : Matrix (Part R L.A) (Part R L.A) ℂ} {Kc : Matrix (Part R L.C) (Part R L.C) ℂ}
  {ω ξ : Matrix (Joint R) (Joint R) ℂ} {η η₀ H₀ Λ : ℝ}

omit [DecidableEq 𝒥] in
theorem sum_log_le (h : FieldComparison L Kp Km Kc ω η η₀ H₀ Λ) {Z : Finset ι} (hZ : Z ⊆ L.W) :
    ∑ i ∈ Z, Real.log (Fintype.card (R i)) ≤ Λ :=
  (sum_le_sum_of_subset_of_nonneg hZ fun i _ _ => log_card_nonneg i).trans h.dim_le

omit [DecidableEq 𝒥] in
/-- **Fixing the separate marginals**, for one reading of the records. The fields are chosen by
`exists_state_of_fields`, and the remaining differences are corrected by `exists_marg_eq`. -/
theorem exists_corrected (h : FieldComparison L Kp Km Kc ω η η₀ H₀ Λ) (h0 : η₀ ≤ 2 * Λ) (h1 : 1 ≤ H₀)
    {r : Part R L.Rec} (hr : probOn L.Rec r ω ≠ 0) :
    ∃ τ : Matrix (Joint R) (Joint R) ℂ, IsDensity τ ∧
      (∀ i, marg (L.G i) τ = marg (L.G i) (condOn L.Rec r ω)) ∧
      H (condOn L.Rec r ω) L.S - (Km * marg L.A (condOn L.Rec r ω)).trace.re - η₀ - 12 * (Λ ^ 2 / √H₀) ≤
        H τ L.S - (Kp * marg L.A τ).trace.re := by
  set ω' := condOn L.Rec r ω
  have hω' : IsDensity ω' := isDensity_condOn h.dens hr
  haveI := hω'.nonempty
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.one_le
  -- the minimization
  obtain ⟨ξ, hξ, hmin⟩ := exists_state_of_fields (n := Part R L.S) (α := fun i => Part R (L.G i))
    (fun i => (placeSub (L.G_sub_S i)).toAlgHom.toLinearMap) (fun i => margSub (L.G_sub_S i))
    (fun i X hX => placeSub_isHermitian (L.G_sub_S i) hX)
    (fun i M hM => margSub_isHermitian (L.G_sub_S i) hM)
    (fun i M X => trace_margSub_mul (L.G_sub_S i) M X) (placeSub_isHermitian L.A_sub_S h.Kp_herm)
    (placeSub_isHermitian L.A_sub_S h.Km_herm) h.field_pos.le h.fields (hω'.marg L.S)
  obtain ⟨τ, hτ, rfl⟩ := exists_lift L.S hξ
  simp only [margSub_marg] at hmin
  have e1 : ∀ (K : Matrix (Part R L.A) (Part R L.A) ℂ) (ρ : Matrix (Joint R) (Joint R) ℂ),
      freeEnt (placeSub L.A_sub_S K) (marg L.S ρ) = H ρ L.S - (K * marg L.A ρ).trace.re := fun K ρ => by
    rw [freeEnt, trace_placeSub_mul_marg, H]
  -- the size of the differences
  set x : 𝒥 → ℝ := fun i => trNorm (marg (L.G i) τ - marg (L.G i) ω') / 2 with hx
  have hx0 : ∀ i, 0 ≤ x i := fun i => div_nonneg (trNorm_nonneg _) zero_le_two
  have hsum : H₀ * ∑ i, x i ≤ 5 / 2 * Λ := by
    have k1 := freeEnt_le (K := placeSub L.A_sub_S Kp) (hτ.marg L.S)
    have k2 := le_freeEnt (K := placeSub L.A_sub_S Km) (hω'.marg L.S)
    rw [log_card_part hτ] at k1
    have k3 := (norm_placeSub_le L.A_sub_S Kp).trans h.Kp_le
    have k4 := (norm_placeSub_le L.A_sub_S Km).trans h.Km_le
    have k5 := sum_log_le h L.S_sub_W
    have k6 : ∑ i, x i = (∑ i, trNorm (marg (L.G i) τ - marg (L.G i) ω')) / 2 := by rw [sum_div]
    rw [k6]
    change freeEnt _ _ - η₀ ≤ freeEnt _ _ - H₀ * ∑ i, trNorm (marg (L.G i) τ - marg (L.G i) ω') at hmin
    linarith
  -- the correction
  obtain ⟨τ', g1, g2, -, g3, g4, -⟩ := exists_marg_eq univ L.G (fun i _ j _ hij => L.G_disj hij)
    (σ := fun i => marg (L.G i) ω') (fun i _ => hω'.marg _) hτ
  refine ⟨τ', g1, fun i => g2 i (mem_univ i), ?_⟩
  have k1 := g4 L.S fun i _ => L.G_sub_S i
  have k2 := abs_trace_mul_sub_le Kp (marg L.A τ') (marg L.A τ)
  have k3 := mul_le_mul h.Kp_le ((trNorm_marg_sub_le L.A τ' τ).trans g3) (trNorm_nonneg _) hΛ
  have k4 := fix_cost_le hx0 h1 h.one_le h.card_le (sum_log_le h L.S_sub_W) hsum
  have k5 := (abs_le.mp k2).2
  rw [e1, e1] at hmin
  have k6 : 0 ≤ H₀ * ∑ i, trNorm (marg (L.G i) τ - marg (L.G i) ω') :=
    mul_nonneg h.field_pos.le (sum_nonneg fun i _ => trNorm_nonneg _)
  change _ - η₀ ≤ _ - H₀ * ∑ i, trNorm (marg (L.G i) τ - marg (L.G i) ω') at hmin
  change H τ L.S ≤ H τ' L.S + ∑ i, (x i * _ + 2 * √(x i)) at k1
  change _ ≤ Λ * ∑ i, (2 * √(x i) + x i) at k3
  linarith

omit [DecidableEq 𝒥] in
/-- **The corrected trial with its records.** The state `ξ` has the records of `ω` and the same reductions
to every `Bᵢ Fᵢ` with the records. The third property is Eq. (331), and the last one is the comparison of the
joint overlaps. -/
theorem exists_trial (h : FieldComparison L Kp Km Kc ω η η₀ H₀ Λ) (h0 : η₀ ≤ 2 * Λ) (h1 : 1 ≤ H₀) :
    ∃ ξ : Matrix (Joint R) (Joint R) ℂ, IsDensity ξ ∧ (∀ T ⊆ L.Rec, H ξ T = H ω T) ∧
      (∀ i, marg (L.Rec ∪ L.G i) ξ = marg (L.Rec ∪ L.G i) ω) ∧
      H ω (L.Rec ∪ L.S) - (Km * marg L.A ω).trace.re - η₀ - 12 * (Λ ^ 2 / √H₀) ≤
        H ξ (L.Rec ∪ L.S) - (Kp * marg L.A ξ).trace.re ∧
      ∀ X : 𝒥 → Finset ι, (∀ i, X i ⊆ L.G i) →
        trNorm (marg (L.Rec ∪ univ.biUnion X) ξ - marg (L.Rec ∪ univ.biUnion X) ω) ≤ 2 * L.defect ω X := by
  have hω := h.dens
  -- the corrected states for all readings
  have hex : ∀ r : Part R L.Rec, ∃ τ : Matrix (Joint R) (Joint R) ℂ, probOn L.Rec r ω ≠ 0 →
      IsDensity τ ∧ (∀ i, marg (L.G i) τ = marg (L.G i) (condOn L.Rec r ω)) ∧
      H (condOn L.Rec r ω) L.S - (Km * marg L.A (condOn L.Rec r ω)).trace.re - η₀ -
        12 * (Λ ^ 2 / √H₀) ≤ H τ L.S - (Kp * marg L.A τ).trace.re := by
    intro r
    by_cases hr : probOn L.Rec r ω = 0
    · exact ⟨0, fun h' => absurd hr h'⟩
    · obtain ⟨τ, hτ⟩ := exists_corrected h h0 h1 hr
      exact ⟨τ, fun _ => hτ⟩
  choose τ hτ using hex
  obtain ⟨ξ, hξ, hξc, hξp, hξm⟩ := exists_records L.Rec (probOn_nonneg hω) (sum_probOn hω L.Rec)
    fun r hr => (hτ r hr).1
  have hGR : ∀ i, Disjoint (L.G i) L.Rec := fun i => L.S_disj_Rec.mono_left (L.G_sub_S i)
  have hAR : Disjoint L.A L.Rec := L.S_disj_Rec.mono_left L.A_sub_S
  have hHR : H ξ L.Rec = H ω L.Rec := by
    rw [H_eq_sum_negMulLog hξ hξc, H_eq_sum_negMulLog hω h.classical]
    exact sum_congr rfl fun r _ => by rw [hξp]
  have hmargR : marg L.Rec ξ = marg L.Rec ω := by
    have h2 := trNorm_marg_records hξ hω hξc h.classical hξp (disjoint_empty_right L.Rec)
    rw [union_empty] at h2
    have h3 : ∀ r, probOn L.Rec r ω * trNorm (marg ∅ (condOn L.Rec r ξ) - marg ∅ (condOn L.Rec r ω)) = 0 := by
      intro r
      by_cases hr : probOn L.Rec r ω = 0
      · rw [hr, zero_mul]
      · rw [marg_empty_eq (isDensity_condOn hξ (by rw [hξp]; exact hr)) (isDensity_condOn hω hr), sub_self,
          (trNorm_eq_zero_iff _).mpr rfl, mul_zero]
    rw [sum_congr rfl fun r _ => h3 r, sum_const_zero, trNorm_eq_zero_iff, sub_eq_zero] at h2
    exact h2
  refine ⟨ξ, hξ, fun T hT => H_eq_of_subset hT hmargR, fun i => ?_, ?_, fun X hX => ?_⟩
  · -- equal reductions to the pieces
    have h2 := trNorm_marg_records hξ hω hξc h.classical hξp (hGR i).symm
    have h3 : ∀ r, probOn L.Rec r ω *
        trNorm (marg (L.G i) (condOn L.Rec r ξ) - marg (L.G i) (condOn L.Rec r ω)) = 0 := by
      intro r
      by_cases hr : probOn L.Rec r ω = 0
      · rw [hr, zero_mul]
      · rw [hξm r hr _ (hGR i), (hτ r hr).2.1 i, sub_self, (trNorm_eq_zero_iff _).mpr rfl, mul_zero]
    rw [sum_congr rfl fun r _ => h3 r, sum_const_zero, trNorm_eq_zero_iff, sub_eq_zero] at h2
    exact h2
  · -- the averaged free entropies
    rw [H_union_classical hω h.classical, H_union_classical hξ hξc, hHR,
      trace_mul_marg_records hω hAR.symm, trace_mul_marg_records hξ hAR.symm]
    have h2 : ∑ r, probOn L.Rec r ω * (H (condOn L.Rec r ω) L.S -
        (Km * marg L.A (condOn L.Rec r ω)).trace.re - η₀ - 12 * (Λ ^ 2 / √H₀)) ≤
        ∑ r, probOn L.Rec r ξ * (H (condOn L.Rec r ξ) L.S -
          (Kp * marg L.A (condOn L.Rec r ξ)).trace.re) := by
      refine sum_le_sum fun r _ => ?_
      rw [hξp]
      by_cases hr : probOn L.Rec r ω = 0
      · rw [hr, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (probOn_nonneg hω r)
        have e : H (condOn L.Rec r ξ) L.S = H (τ r) L.S := by rw [H, H, hξm r hr _ L.S_disj_Rec]
        rw [e, hξm r hr _ hAR]
        exact (hτ r hr).2.2
    have h3 : ∑ r, probOn L.Rec r ω * (H (condOn L.Rec r ω) L.S -
        (Km * marg L.A (condOn L.Rec r ω)).trace.re - η₀ - 12 * (Λ ^ 2 / √H₀)) =
        ∑ r, probOn L.Rec r ω * H (condOn L.Rec r ω) L.S -
        ∑ r, probOn L.Rec r ω * (Km * marg L.A (condOn L.Rec r ω)).trace.re - η₀ -
          12 * (Λ ^ 2 / √H₀) := by
      have h4 := sum_probOn hω L.Rec
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, h4, one_mul]
    rw [h3] at h2
    simp only [mul_sub, sum_sub_distrib] at h2
    linarith
  · -- the joint overlap
    have hXR : Disjoint L.Rec (univ.biUnion X) := by
      rw [disjoint_biUnion_right]
      exact fun i _ => ((hGR i).mono_left (hX i)).symm
    rw [trNorm_marg_records hξ hω hξc h.classical hξp hXR, Overlap.defect, sum_comm, mul_sum]
    refine sum_le_sum fun r _ => ?_
    rw [← mul_sum, mul_left_comm]
    by_cases hr : probOn L.Rec r ω = 0
    · rw [hr, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (probOn_nonneg hω r)
    have hξr := isDensity_condOn hξ (r := r) (by rw [hξp]; exact hr)
    have hωr := isDensity_condOn hω hr
    have hm : ∀ i, marg (L.G i) (condOn L.Rec r ξ) = marg (L.G i) (condOn L.Rec r ω) := fun i => by
      rw [hξm r hr _ (hGR i), (hτ r hr).2.1 i]
    rw [mul_sum]
    refine trNorm_marg_biUnion_sub_le univ X L.N (fun i _ j _ hij => (hX j).trans (L.G_sub_N hij))
      (fun i _ => disjoint_sdiff.mono_left (hX i)) hξr hωr (fun i _ => marg_eq_of_subset (hX i) (hm i))
      (fun i _ T hT => ?_) (fun i _ => le_rfl)
    obtain ⟨v, hv⟩ : ∃ v, marg (L.G i ∪ L.N i) (condOn L.Rec r ω) = ket v := by
      rw [Overlap.N, union_sdiff_of_subset (L.G_sub_W i)]
      exact h.pure r hr
    exact traceDefect_le_of_pure disjoint_sdiff hv hξr (hm i) (hX i) hT

/-! #### The cost of the records -/

/-- The registers of `A`, of the pieces in `s` and of their records. -/
def stage (L : Overlap ι 𝒥) (s : Finset 𝒥) : Finset ι := L.A ∪ s.biUnion L.F ∪ (L.Y ∪ s.image L.h)

omit [Fintype ι] [Fintype 𝒥] [DecidableEq 𝒥] in
theorem new_disj (L : Overlap ι 𝒥) {i : 𝒥} {T : Finset ι} (h1 : L.h i ∉ T) (h2 : Disjoint (L.F i) T) :
    Disjoint (insert (L.h i) (L.F i)) T := disjoint_insert_left.mpr ⟨h1, h2⟩

omit [Fintype ι] [Fintype 𝒥] [DecidableEq 𝒥] in
theorem disj_stage (L : Overlap ι 𝒥) {i : 𝒥} {s : Finset 𝒥} (hi : i ∉ s) :
    Disjoint (insert (L.h i) (L.F i)) (stage L s) := by
  have hFW : ∀ {j a}, a ∈ L.F j → a ∈ L.W := fun ha => L.F_sub _ ha
  refine new_disj L (fun hm => ?_) (disjoint_left.mpr fun a ha hm => ?_)
  · simp only [stage, mem_union, mem_biUnion, mem_image] at hm
    rcases hm with (hm | ⟨j, -, hm⟩) | hm | ⟨j, hj, hm⟩
    · exact L.h_notMem_W i (L.A_sub hm)
    · exact L.h_notMem_W i (hFW hm)
    · exact L.h_notMem_Y i hm
    · exact hi (L.h_inj hm ▸ hj)
  · simp only [stage, mem_union, mem_biUnion, mem_image] at hm
    rcases hm with (hm | ⟨j, hj, hm⟩) | hm | ⟨j, hj, hm⟩
    · exact disjoint_left.mp (L.F_disj_A i) ha hm
    · exact disjoint_left.mp (L.F_disj i j fun h => hi (h ▸ hj)) ha hm
    · exact disjoint_left.mp L.Y_disj hm (hFW ha)
    · exact L.h_notMem_W j (hm ▸ hFW ha)

omit [Fintype ι] in
theorem disj_other (L : Overlap ι 𝒥) (i : 𝒥) : Disjoint (insert (L.h i) (L.F i))
    (L.A \ L.B i ∪ L.E \ L.F i ∪ (univ.erase i).image L.h) := by
  refine new_disj L (fun hm => ?_) (disjoint_left.mpr fun a ha hm => ?_)
  · simp only [Overlap.E, mem_union, mem_sdiff, mem_biUnion, mem_image, mem_erase] at hm
    rcases hm with (hm | ⟨⟨j, -, hm⟩, -⟩) | ⟨j, hj, hm⟩
    · exact L.h_notMem_W i (L.A_sub hm.1)
    · exact L.h_notMem_W i (L.F_sub j hm)
    · exact hj.1 (L.h_inj hm)
  · simp only [mem_union, mem_sdiff, mem_image, mem_erase] at hm
    rcases hm with (hm | hm) | ⟨j, hj, hm⟩
    · exact disjoint_left.mp (L.F_disj_A i) ha hm.1
    · exact hm.2 ha
    · exact L.h_notMem_W j (hm ▸ L.F_sub i ha)

/-- One step of Eqs. (332) and (333): adding the registers `Fᵢ` and the record `hᵢ`. The two losses of the
paper form one conditional mutual information, which is bounded by the `i`-th term of the cost. -/
theorem stage_step (hξ : IsDensity ξ) (hω : IsDensity ω)
    (hm : ∀ i, marg (L.Rec ∪ L.G i) ξ = marg (L.Rec ∪ L.G i) ω) {i : 𝒥} {s : Finset 𝒥} (hi : i ∉ s) :
    H ξ (stage L (insert i s)) - H ω (stage L (insert i s)) ≤ H ξ (stage L s) - H ω (stage L s) +
      cmi ω (L.A \ L.B i ∪ L.E \ L.F i ∪ (univ.erase i).image L.h) (insert (L.h i) (L.F i))
        (L.B i ∪ L.Y) := by
  set T := insert (L.h i) (L.F i) with hT
  set b := L.B i ∪ (L.Y ∪ s.image L.h) with hb
  set c := L.A \ L.B i ∪ s.biUnion L.F with hc
  have e1 : stage L (insert i s) = T ∪ stage L s := by
    ext a
    simp only [stage, hT, biUnion_insert, image_insert, mem_union, mem_insert]
    tauto
  have e2 : b ∪ c = stage L s := by
    ext a
    have := @L.B_sub i a
    simp only [stage, hb, hc, mem_union, mem_sdiff]
    tauto
  have hbs : b ⊆ stage L s := e2 ▸ subset_union_left
  have hTs : Disjoint T (stage L s) := disj_stage L hi
  -- the states agree on `Bᵢ Fᵢ` with the records
  have hin : T ∪ b ⊆ L.Rec ∪ L.G i := by
    intro a ha
    simp only [hT, hb, mem_union, mem_insert, mem_image] at ha
    simp only [Overlap.Rec, Overlap.G, mem_union, mem_image, mem_univ, true_and]
    rcases ha with (rfl | ha) | ha | ha | ⟨j, -, rfl⟩
    · exact .inl (.inr ⟨i, rfl⟩)
    · exact .inr (.inr ha)
    · exact .inr (.inl ha)
    · exact .inl (.inl ha)
    · exact .inl (.inr ⟨j, rfl⟩)
  have k1 := H_sub_anti hξ hbs hTs
  rw [H_eq_of_subset hin (hm i), H_eq_of_subset (subset_union_right.trans hin) (hm i)] at k1
  have k2 := cmi_eq_sub ω T c b
  rw [e2] at k2
  -- monotonicity of the information
  have k3 : cmi ω T c b ≤ cmi ω T (L.A \ L.B i ∪ L.E \ L.F i ∪ (univ.erase i).image L.h)
      (L.B i ∪ L.Y) := by
    have hsub : s.image L.h ∪ c ⊆ L.A \ L.B i ∪ L.E \ L.F i ∪ (univ.erase i).image L.h := by
      intro a ha
      simp only [hc, mem_union, mem_image, mem_sdiff, mem_biUnion] at ha
      simp only [Overlap.E, mem_union, mem_image, mem_sdiff, mem_biUnion, mem_erase, mem_univ, true_and,
        and_true]
      rcases ha with ⟨j, hj, rfl⟩ | ha | ⟨j, hj, ha⟩
      · exact .inr ⟨j, fun h => hi (h ▸ hj), rfl⟩
      · exact .inl (.inl ha)
      · exact .inl (.inr ⟨⟨j, ha⟩, fun h => disjoint_left.mp (L.F_disj j i fun h' => hi (h' ▸ hj)) ha h⟩)
    have hd := disj_other L i
    have k4 := cmi_union_cond_le hω (hd.mono_right (subset_union_left.trans hsub)) c (L.B i ∪ L.Y)
    rw [union_assoc] at k4
    exact k4.trans (cmi_mono_right hω hd hsub _)
  rw [cmi_comm] at k3
  rw [e1, cmi_comm ω _ T]
  rw [cmi_comm] at k3
  linarith

/-- **Eqs. (332)-(333)**, summed over the pieces: the cost of removing the extra registers and `h`. -/
theorem stage_univ_le (hξ : IsDensity ξ) (hω : IsDensity ω)
    (hm : ∀ i, marg (L.Rec ∪ L.G i) ξ = marg (L.Rec ∪ L.G i) ω) :
    H ξ (L.Rec ∪ L.S) - H ω (L.Rec ∪ L.S) ≤ H ξ (L.A ∪ L.Y) - H ω (L.A ∪ L.Y) +
      ∑ i, cmi ω (L.A \ L.B i ∪ L.E \ L.F i ∪ (univ.erase i).image L.h) (insert (L.h i) (L.F i))
        (L.B i ∪ L.Y) := by
  have key : ∀ s : Finset 𝒥, H ξ (stage L s) - H ω (stage L s) ≤ H ξ (L.A ∪ L.Y) - H ω (L.A ∪ L.Y) +
      ∑ i ∈ s, cmi ω (L.A \ L.B i ∪ L.E \ L.F i ∪ (univ.erase i).image L.h) (insert (L.h i) (L.F i))
        (L.B i ∪ L.Y) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [stage]
    | insert i s hi ih =>
      have := stage_step hξ hω hm hi
      rw [sum_insert hi]
      linarith
  have e : stage L univ = L.Rec ∪ L.S := by rw [union_comm]; rfl
  have h := key univ
  rwa [e] at h

/-- **Section 13.3, accounting for the records** up to the comparison of `I(J : y)`, Eqs. (332)-(335). -/
theorem free_entropy_le {δ : ℝ} (hξ : IsDensity ξ)
    (hω : IsDensity ω) (hR : ∀ T ⊆ L.Rec, H ξ T = H ω T)
    (hm : ∀ i, marg (L.Rec ∪ L.G i) ξ = marg (L.Rec ∪ L.G i) ω)
    (hS : H ω (L.Rec ∪ L.S) - (Km * marg L.A ω).trace.re - δ ≤
      H ξ (L.Rec ∪ L.S) - (Kp * marg L.A ξ).trace.re) :
    freeEnt Km (marg L.A ω) - δ - L.cost ω - (mi ω (L.A ∩ L.C) L.Y - mi ξ (L.A ∩ L.C) L.Y) ≤
      freeEnt Kp (marg L.A ξ) := by
  have hAY : Disjoint L.A L.Y := (L.Y_disj.mono_right L.A_sub).symm
  have k1 := stage_univ_le hξ hω hm
  have k2 := hR L.Y L.Y_sub_Rec
  have k3 := mi_mono hξ hAY (inter_subset_left : L.A ∩ L.C ⊆ L.A) (Subset.refl L.Y)
  have k4 := mi_chain_left ω (L.A ∩ L.C) (L.A \ L.C) L.Y
  have e : L.A ∩ L.C ∪ L.A \ L.C = L.A := by rw [union_comm, sdiff_union_inter]
  rw [e] at k4
  have k5 : mi ξ L.A L.Y = H ξ L.A + H ξ L.Y - H ξ (L.A ∪ L.Y) := rfl
  have k6 : mi ω L.A L.Y = H ω L.A + H ω L.Y - H ω (L.A ∪ L.Y) := rfl
  rw [freeEnt, freeEnt, ← H, ← H, Overlap.cost]
  linarith

/-! #### The regime where the comparison is automatic -/

theorem cost_nonneg (hω : IsDensity ω) : 0 ≤ L.cost ω := by
  refine add_nonneg (cmi_nonneg hω ?_ _) (sum_nonneg fun i _ => cmi_nonneg hω (disj_other L i).symm _)
  exact (L.Y_disj.mono_right (sdiff_subset.trans L.A_sub)).symm

omit [DecidableEq 𝒥] in
theorem defect_nonneg (hω : IsDensity ω) (X : 𝒥 → Finset ι) : 0 ≤ L.defect ω X :=
  sum_nonneg fun _ _ => sum_nonneg fun r _ => mul_nonneg (probOn_nonneg hω r) (traceDefect_nonneg _ _ _)

/-- The comparison up to a multiple of the norms holds without further work. -/
theorem crude_bound (h : FieldComparison L Kp Km Kc ω η η₀ H₀ Λ) :
    pressure (totalHam Km Kc) - η₀ - η - L.cost ω - 4 * Λ ≤ pressure (totalHam Kp Kc) ∧
      (2 * Λ < η₀ → pressure (totalHam Km Kc) - η₀ - η - L.cost ω ≤ pressure (totalHam Kp Kc)) := by
  haveI := h.dens.nonempty
  haveI : Nonempty (Part R L.S) := ‹Nonempty (Joint R)›.map L.S.restrict
  have hKK : ‖Km - Kp‖ ≤ 2 * Λ := (norm_sub_le _ _).trans (by linarith [h.Kp_le, h.Km_le])
  have k1 := (abs_le.mp ((abs_pressure_total_sub_le h.Kp_herm h.Km_herm h.Kc_herm).trans hKK)).2
  have k2 := joint_loss_nonneg h.Kp_herm h.Kc_herm h.joint
  have k3 := cost_nonneg (L := L) h.dens
  -- the loss for separate fields is not too negative
  have k5 := h.fields 0 fun i => ⟨isHermitian_zero, by simpa using h.field_pos.le⟩
  have e : ∀ K : Matrix (Part R L.A) (Part R L.A) ℂ, L.replaced K 0 = placeSub L.A_sub_S K := fun K => by
    simp [Overlap.replaced]
  rw [e, e] at k5
  have k6 := (abs_le.mp ((abs_pressure_sub_le (placeSub_isHermitian L.A_sub_S h.Km_herm)
    (placeSub_isHermitian L.A_sub_S h.Kp_herm)).trans
    ((map_sub (placeSub (R := R) L.A_sub_S) Km Kp ▸ norm_placeSub_le L.A_sub_S (Km - Kp)).trans hKK))).1
  exact ⟨by linarith, fun h1 => by linarith⟩

/-- The comparison is automatic if `η₀` is large or the fields are weak. -/
theorem trivial_regime (h : FieldComparison L Kp Km Kc ω η η₀ H₀ Λ) (h0 : ¬ (η₀ ≤ 2 * Λ ∧ 1 ≤ H₀)) :
    pressure (totalHam Km Kc) - η₀ - η - L.cost ω - 12 * (Λ ^ 2 / √H₀) ≤ pressure (totalHam Kp Kc) := by
  have hΛ := h.one_le
  have hq : 0 < √H₀ := Real.sqrt_pos.mpr h.field_pos
  have k4 : 0 ≤ Λ ^ 2 / √H₀ := by positivity
  by_cases h1 : η₀ ≤ 2 * Λ
  · have h2 : H₀ < 1 := not_le.mp fun h2 => h0 ⟨h1, h2⟩
    have k7 : Λ ≤ Λ ^ 2 / √H₀ := by
      rw [le_div_iff₀ hq]
      have : √H₀ ≤ 1 := Real.sqrt_le_one.mpr h2.le
      nlinarith
    linarith [(crude_bound h).1]
  · linarith [(crude_bound h).2 (not_le.mp h1)]

omit [Fintype ι] [DecidableEq 𝒥] in
theorem biUnion_overlap (L : Overlap ι 𝒥) : (univ.biUnion fun i => L.B i ∩ L.C) = L.A ∩ L.C := by
  ext a
  simp only [mem_biUnion, mem_univ, true_and, mem_inter]
  exact ⟨fun ⟨i, h1, h2⟩ => ⟨L.B_sub i h1, h2⟩, fun ⟨h1, h2⟩ => (L.cover a h1 h2).imp fun i h => ⟨h, h2⟩⟩

omit [Fintype ι] [DecidableEq 𝒥] in
/-- The registers `Rᵢ` of Eq. (322) exhaust the accessible part `Q = J T_g` of the strip. -/
theorem biUnion_accessible (L : Overlap ι 𝒥) {Q : Finset ι} (hS : Q ⊆ L.S) (hC : Q ⊆ L.C)
    (D₀ : Finset ι) : (univ.biUnion fun i => (L.G i ∩ Q) \ D₀) = Q \ D₀ := by
  ext a
  simp only [mem_biUnion, mem_univ, true_and, mem_inter, mem_sdiff, Overlap.G, mem_union]
  constructor
  · rintro ⟨i, ⟨-, h2⟩, h3⟩
    exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩
    rcases mem_union.mp (hS h2) with h1 | h1
    · obtain ⟨i, hi⟩ := L.cover a h1 (hC h2)
      exact ⟨i, ⟨.inl hi, h2⟩, h3⟩
    · obtain ⟨i, -, hi⟩ := mem_biUnion.mp h1
      exact ⟨i, ⟨.inr hi, h2⟩, h3⟩

end Trial

/-! #### Relative entropies with respect to the reference -/

section Divergence
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The logarithm of `e^G`. -/
theorem hermFn_log_exp {G S : Matrix n n ℂ} (hG : G.IsHermitian) (hS : S.IsHermitian)
    (h : S = NormedSpace.exp G) : hermFn hS Real.log = G := by
  have e : S = hermFn hG Real.exp := h.trans (hermFn_exp_eq_normedExp hG)
  subst e
  rw [hermFn_comp]
  conv_rhs => rw [← hermFn_eq_spectral hG]
  exact hermFn_congr_eig hG fun i => Real.log_exp _

/-- The relative entropy with respect to the density `e^G`. -/
def divExp (G ρ : Matrix n n ℂ) : ℝ := -ent ρ - (ρ * G).trace.re

theorem posDef_exp {G : Matrix n n ℂ} (hG : G.IsHermitian) : (NormedSpace.exp G).PosDef := by
  rw [hermFn_exp_eq_normedExp hG]
  exact hermFn_posDef_exp hG

theorem state_entropy_eq {G ρ : Matrix n n ℂ} (hG : G.IsHermitian) (htr : (NormedSpace.exp G).trace = 1)
    (hρ : IsDensity ρ) : (Gibbs.State.ofMatrix ρ hρ.psd hρ.tr).entropy
      (Gibbs.State.ofMatrix (NormedSpace.exp G) (posDef_exp hG).posSemidef htr) = divExp G ρ := by
  rw [Gibbs.State.entropy, Gibbs.State.mean, Gibbs.State.ofMatrix_mat]
  change (ρ * (hermFn hρ.psd.1 Real.log - hermFn (posDef_exp hG).posSemidef.1 Real.log)).trace.re = _
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, trace_mul_log hρ.psd, hermFn_log_exp hG _ rfl, divExp]

theorem covered_exp {G : Matrix n n ℂ} (hG : G.IsHermitian) (htr : (NormedSpace.exp G).trace = 1)
    (r : Gibbs.State n) : r.Covered
      (Gibbs.State.ofMatrix (NormedSpace.exp G) (posDef_exp hG).posSemidef htr) :=
  fun _ j _ _ => (posDef_exp hG).eigenvalues_pos j

/-- Relative entropies do not increase under channels. -/
theorem divExp_kraus_le {κ : Type*} [Fintype κ] {T : κ → Matrix n m ℂ} (hT : ∑ a, (T a)ᴴ * T a = 1)
    {G : Matrix n n ℂ} {G' : Matrix m m ℂ} (hG : G.IsHermitian) (hG' : G'.IsHermitian)
    (htr : (NormedSpace.exp G').trace = 1)
    (h : ∑ a, T a * NormedSpace.exp G' * (T a)ᴴ = NormedSpace.exp G) {ρ : Matrix m m ℂ}
    (hρ : IsDensity ρ) : IsDensity (∑ a, T a * ρ * (T a)ᴴ) ∧
      divExp G (∑ a, T a * ρ * (T a)ᴴ) ≤ divExp G' ρ := by
  have hadj : ∀ (M : Matrix m m ℂ) (X : Matrix n n ℂ),
      ((∑ a, T a * M * (T a)ᴴ) * X).trace = (M * Gibbs.Kraus.apply T X).trace := by
    intro M X
    rw [Gibbs.Kraus.apply, Matrix.sum_mul, Matrix.mul_sum, trace_sum, trace_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have htrace : ∀ M : Matrix m m ℂ, (∑ a, T a * M * (T a)ᴴ).trace = M.trace := fun M => by
    have h1 := hadj M 1
    rw [Matrix.mul_one, Gibbs.Kraus.apply] at h1
    simp only [Matrix.mul_one] at h1
    rwa [hT, Matrix.mul_one] at h1
  have hd : IsDensity (∑ a, T a * ρ * (T a)ᴴ) :=
    ⟨posSemidef_sum _ fun a _ => hρ.psd.mul_mul_conjTranspose_same _, by rw [htrace, hρ.tr]⟩
  have htr' : (NormedSpace.exp G).trace = 1 := by rw [← h, htrace, htr]
  refine ⟨hd, ?_⟩
  rw [← state_entropy_eq hG htr' hd, ← state_entropy_eq hG' htr hρ]
  refine (Gibbs.Kraus.entropy T hT (covered_exp hG' htr _) (fun X => ?_) fun X => ?_).2
  · rw [Gibbs.State.mean, Gibbs.State.mean, Gibbs.State.ofMatrix_mat, Gibbs.State.ofMatrix_mat, hadj]
  · rw [Gibbs.State.mean, Gibbs.State.mean, Gibbs.State.ofMatrix_mat, Gibbs.State.ofMatrix_mat, ← h, hadj]

end Divergence

section Average
variable {ι : Type*} [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
  {A B : Finset ι}

/-- Relative entropies do not increase under partial traces. -/
theorem divExp_margSub_le (h : A ⊆ B) {G : Matrix (Part R B) (Part R B) ℂ}
    {G' : Matrix (Part R A) (Part R A) ℂ} (hG : G.IsHermitian) (hG' : G'.IsHermitian)
    (htr : (NormedSpace.exp G).trace = 1) (hm : NormedSpace.exp G' = margSub h (NormedSpace.exp G))
    {ρ : Matrix (Part R B) (Part R B) ℂ} (hρ : IsDensity ρ) :
    divExp G' (margSub h ρ) ≤ divExp G ρ := by
  have htr' : (NormedSpace.exp G').trace = 1 := by rw [hm, margSub, trace_ptr, htr]
  rw [← state_entropy_eq hG' htr' (isDensity_margSub h hρ), ← state_entropy_eq hG htr hρ]
  refine (Gibbs.restrict_entropy (placeSub h) (covered_exp hG htr _) (fun X => ?_) fun X => ?_).2
  · rw [Gibbs.State.mean, Gibbs.State.mean, Gibbs.State.ofMatrix_mat, Gibbs.State.ofMatrix_mat,
      trace_margSub_mul]
  · rw [Gibbs.State.mean, Gibbs.State.mean, Gibbs.State.ofMatrix_mat, Gibbs.State.ofMatrix_mat, hm,
      trace_margSub_mul]

end Average

theorem exp_hermFn_log {n : Type*} [Fintype n] [DecidableEq n] {τ : Matrix n n ℂ} (hτ : τ.PosDef) :
    NormedSpace.exp (hermFn hτ.1 Real.log) = τ := by
  rw [hermFn_exp_eq_normedExp (hermFn_isHermitian hτ.1 _), hermFn_comp]
  conv_rhs => rw [← hermFn_eq_spectral hτ.1]
  exact hermFn_congr_eig hτ.1 fun i => Real.exp_log (hτ.eigenvalues_pos i)

section Average
variable {ι : Type*} [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
  {A B : Finset ι}

/-- The normalized partial trace is a contraction. -/
theorem norm_average_le (h : A ⊆ B) (X : Matrix (Part R B) (Part R B) ℂ) :
    ‖(Fintype.card (Part R (B \ A)) : ℂ)⁻¹ • margSub h X‖ ≤ ‖X‖ := by
  set e := join (R := R) (disjoint_sdiff (s := A) (t := B)) (union_sdiff_of_subset h)
  have h1 : margSub h X = ∑ z, X.submatrix (fun x => e (x, z)) fun x => e (x, z) := by
    ext x x'
    rw [Matrix.sum_apply]
    rfl
  have hinj : ∀ z, Function.Injective fun x => e (x, z) := fun z x x' hx =>
    (Prod.mk.inj (e.injective hx)).1
  rw [norm_smul, h1]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun z _ => norm_submatrix_le X (hinj z) (hinj z))
    (norm_nonneg _)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [norm_inv, Complex.norm_natCast]
  exact inv_mul_le_one

end Average

section Split
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {ρ σ : Matrix (Joint R) (Joint R) ℂ}

/-- Eq. (316): the entropies of two states are compared separately on the few registers in `D₀`, where only
a weak estimate `u` holds, and on the others, where the better estimate `e` holds. -/
theorem abs_H_sub_le_split (hρ : IsDensity ρ) (hσ : IsDensity σ) (Z D₀ : Finset ι) {u e : ℝ}
    (hu : trNorm (marg Z ρ - marg Z σ) / 2 ≤ u)
    (he : trNorm (marg (Z \ D₀) ρ - marg (Z \ D₀) σ) / 2 ≤ e) :
    |H ρ Z - H σ Z| ≤ 2 * (1 + ∑ i ∈ D₀, Real.log (Fintype.card (R i))) * √u +
      2 * (1 + ∑ i ∈ Z, Real.log (Fintype.card (R i))) * √e := by
  have e1 : Z ∩ D₀ ∪ Z \ D₀ = Z := by rw [union_comm, sdiff_union_inter]
  have h1 := H_continuity_of_marg hρ hσ (Z ∩ D₀) (Z \ D₀) (u := u) (by rwa [e1])
  have h2 := H_continuity_single_of_marg hρ hσ (Z \ D₀) he
  rw [e1] at h1
  have h3 : ∑ i ∈ Z ∩ D₀, Real.log (Fintype.card (R i)) ≤ ∑ i ∈ D₀, Real.log (Fintype.card (R i)) :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right fun i _ _ => log_card_nonneg i
  have h4 : ∑ i ∈ Z \ D₀, Real.log (Fintype.card (R i)) ≤ ∑ i ∈ Z, Real.log (Fintype.card (R i)) :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset fun i _ _ => log_card_nonneg i
  have k1 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg u)
  have k2 := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg e)
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The same splitting for the information about `Y`, used in Eq. (334). -/
theorem abs_mi_sub_le_split (hρ : IsDensity ρ) (hσ : IsDensity σ) (Z D₀ Y : Finset ι) {u e : ℝ}
    (hu : trNorm (marg (Z ∪ Y) ρ - marg (Z ∪ Y) σ) / 2 ≤ u)
    (he : trNorm (marg (Z \ D₀ ∪ Y) ρ - marg (Z \ D₀ ∪ Y) σ) / 2 ≤ e) :
    |mi ρ Z Y - mi σ Z Y| ≤ 4 * (1 + ∑ i ∈ D₀, Real.log (Fintype.card (R i))) * √u +
      4 * (1 + ∑ i ∈ Z, Real.log (Fintype.card (R i))) * √e := by
  have e1 : Z \ D₀ ∪ Z ∩ D₀ = Z := sdiff_union_inter Z D₀
  have h1 := cmi_continuity_of_marg hρ hσ (Z ∩ D₀) Y (Z \ D₀) (u := u) (by rwa [union_comm (Z ∩ D₀), e1])
  have h2 := mi_continuity_of_marg hρ hσ (Z \ D₀) Y he
  have h3 : ∑ i ∈ Z ∩ D₀, Real.log (Fintype.card (R i)) ≤ ∑ i ∈ D₀, Real.log (Fintype.card (R i)) :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right fun i _ _ => log_card_nonneg i
  have h4 : ∑ i ∈ Z \ D₀, Real.log (Fintype.card (R i)) ≤ ∑ i ∈ Z, Real.log (Fintype.card (R i)) :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset fun i _ _ => log_card_nonneg i
  have k1 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg u)
  have k2 := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg e)
  have c1 := mi_chain_left ρ (Z \ D₀) (Z ∩ D₀) Y
  have c2 := mi_chain_left σ (Z \ D₀) (Z ∩ D₀) Y
  rw [e1] at c1 c2
  rw [c1, c2]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Split

theorem sqrt_sqrt_eq (x : ℝ) (hx : 0 ≤ x) : √√x = x ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

section Free
variable {n : Type*} [Fintype n] [DecidableEq n] {K G X : Matrix n n ℂ} {ε : ℝ}

/-- Eqs. (314) and (315) before data processing: the free entropy is the pressure minus the relative entropy
with respect to the reference. -/
theorem abs_freeEnt_add_divExp_le (h : ‖G + K + (pressure K : ℂ) • 1‖ ≤ ε) (hX : IsDensity X) :
    |freeEnt K X - (pressure K - divExp G X)| ≤ ε := by
  have h1 := (abs_trace_mul_le (K := G + K + (pressure K : ℂ) • 1) hX).trans h
  have e : ((G + K + (pressure K : ℂ) • 1) * X).trace.re =
      (X * G).trace.re + (K * X).trace.re + pressure K := by
    rw [Matrix.add_mul, Matrix.add_mul, trace_add, trace_add, Matrix.smul_mul, Matrix.one_mul, trace_smul,
      hX.tr, smul_eq_mul, mul_one, Complex.add_re, Complex.add_re, Complex.ofReal_re, trace_mul_comm G]
  rw [e, abs_le] at h1
  rw [freeEnt, divExp, abs_le]
  constructor <;> linarith [h1.1, h1.2]

end Free
section Pairing
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {ρ σ : Matrix (Joint R) (Joint R) ℂ} {M D₀ : Finset ι}

/-- Eqs. (317) and (318), the pairing of the difference of two states with the logarithm. -/
theorem abs_pairing_sub_le {G' : Matrix (Part R M) (Part R M) ℂ} {Λ Λ₀ u w : ℝ} (hG : ‖G'‖ ≤ Λ)
    (hG₀ : ‖G' - averageOut (sdiff_subset : M \ D₀ ⊆ M) G'‖ ≤ Λ₀)
    (hu : trNorm (marg M ρ - marg M σ) ≤ u) (hw : trNorm (marg (M \ D₀) ρ - marg (M \ D₀) σ) ≤ w) :
    |(marg M ρ * G').trace.re - (marg M σ * G').trace.re| ≤ Λ₀ * u + Λ * w := by
  set Z := (Fintype.card (Part R (M \ (M \ D₀))) : ℂ)⁻¹ • margSub (sdiff_subset : M \ D₀ ⊆ M) G'
  have e1 : (marg M ρ * G').trace.re - (marg M σ * G').trace.re =
      ((G' - averageOut (sdiff_subset : M \ D₀ ⊆ M) G') * (marg M ρ - marg M σ)).trace.re +
      (Z * (marg (M \ D₀) ρ - marg (M \ D₀) σ)).trace.re := by
    have e2 : (Z * (marg (M \ D₀) ρ - marg (M \ D₀) σ)).trace =
        (averageOut (sdiff_subset : M \ D₀ ⊆ M) G' * (marg M ρ - marg M σ)).trace := by
      rw [averageOut, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_placeSub_mul_marg,
        trace_placeSub_mul_marg]
    rw [e2, ← Complex.add_re, ← trace_add, ← Matrix.add_mul, sub_add_cancel, Matrix.mul_sub, trace_sub,
      Complex.sub_re, trace_mul_comm G', trace_mul_comm G']
  have e3 := norm_average_le (sdiff_subset : M \ D₀ ⊆ M) G'
  rw [e1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Complex.abs_re_le_norm _).trans ((norm_trace_mul_le_opNorm_mul_trNorm _ _).trans ?_)
    exact mul_le_mul hG₀ hu (trNorm_nonneg _) ((norm_nonneg _).trans hG₀)
  · refine (Complex.abs_re_le_norm _).trans ((norm_trace_mul_le_opNorm_mul_trNorm _ _).trans ?_)
    exact mul_le_mul (e3.trans hG) hw (trNorm_nonneg _) ((norm_nonneg _).trans hG)

end Pairing

/-- The sum of the errors in Lemma 20. -/
theorem strip_errors_le {x d e w Λ Λ₀ L₀ LM LJ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hd : x ≤ d) (hΛ : 1 ≤ Λ)
    (hΛ₀ : 1 ≤ Λ₀) (hw : w ≤ √e) (h1 : L₀ ≤ Λ₀) (h2 : LM ≤ Λ) (h3 : LJ ≤ Λ) :
    2 * (1 + L₀) * √(3 / 2 * √x) + 2 * (1 + LM) * √e + (2 * (1 + L₀) * √x + 2 * (1 + LJ) * √e) +
      (Λ₀ * (2 * (3 / 2 * √x)) + Λ * (2 * w)) ≤ 12 * (Λ₀ * d ^ (1 / 4 : ℝ)) + 10 * (Λ * √e) := by
  have hs0 := Real.sqrt_nonneg x
  have hs1 : √x ≤ 1 := Real.sqrt_le_one.mpr hx1
  set t := √√x
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htt : t ^ 2 = √x := Real.sq_sqrt hs0
  have hsxt : √x ≤ t := Real.le_sqrt_of_sq_le (by nlinarith)
  have hut : √(3 / 2 * √x) ≤ 5 / 4 * t := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, htt]
    linarith
  have htd : t ≤ d ^ (1 / 4 : ℝ) := by
    rw [← sqrt_sqrt_eq d (hx0.trans hd)]
    exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hd)
  have hse := Real.sqrt_nonneg e
  have m1 : (1 + L₀) * √(3 / 2 * √x) ≤ 2 * Λ₀ * (5 / 4 * t) :=
    mul_le_mul (by linarith) hut (Real.sqrt_nonneg _) (by linarith)
  have m2 : (1 + L₀) * √x ≤ 2 * Λ₀ * t := mul_le_mul (by linarith) hsxt hs0 (by linarith)
  have m3 : (1 + LM) * √e ≤ 2 * Λ * √e := mul_le_mul_of_nonneg_right (by linarith) hse
  have m4 : (1 + LJ) * √e ≤ 2 * Λ * √e := mul_le_mul_of_nonneg_right (by linarith) hse
  have m5 : Λ * w ≤ Λ * √e := mul_le_mul_of_nonneg_left hw (by linarith)
  have m6 : Λ₀ * √x ≤ Λ₀ * t := mul_le_mul_of_nonneg_left hsxt (by linarith)
  have m7 : Λ₀ * t ≤ Λ₀ * d ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left htd (by linarith)
  linarith

end FieldsToPressure

/-! ### Main results -/

namespace Reg
open FieldsToPressure MarginalFix Registers

section Reference
variable {ι : Type*} [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
  {A B C M : Finset ι}

/-- Reductions of faithful states are faithful. -/
theorem posDef_margSub [Nonempty (Part R B)] (h : A ⊆ B) {τ : Matrix (Part R B) (Part R B) ℂ}
    (hτ : τ.PosDef) : (margSub h τ).PosDef := by
  haveI : Nonempty (Part R (B \ A)) := ‹Nonempty (Part R B)›.map (restrict₂ sdiff_subset)
  have e : margSub h τ = matPtrace2 (matReindex (join disjoint_sdiff (union_sdiff_of_subset h)) τ) := by
    ext x x'
    rfl
  rw [e]
  exact posDef_matPtrace2 (matReindex_posDef _ hτ)

/-- The reference of Section 12.5 in terms of a faithful density `τ`, its reduction `τ_M` and their
logarithms, as in Eqs. (276), (285) and (286). -/
theorem StripReference.of_posDef {hMC : M ⊆ C} {J : Finset ι} {hJM : J ⊆ M} {D₀ : Finset ι}
    {Kc τ : Matrix (Part R C) (Part R C) ℂ} {κ : Type*} [Fintype κ]
    {T : κ → Matrix (Part R C) (Part R M) ℂ} {ε Λ Λ₀ : ℝ} (hτ : τ.PosDef) (htr : τ.trace = 1)
    (hτM : (margSub hMC τ).PosDef)
    (log_le : ‖hermFn hτ.1 Real.log + Kc + (pressure Kc : ℂ) • 1‖ ≤ ε) (kraus : ∑ a, (T a)ᴴ * T a = 1)
    (recover : ∑ a, T a * margSub hMC τ * (T a)ᴴ = τ)
    (keep : ∀ X, IsDensity X →
      trNorm (margSub (hJM.trans hMC) (∑ a, T a * X * (T a)ᴴ) - margSub hJM X) ≤ ε)
    (log_marg_le : ‖hermFn hτM.1 Real.log‖ ≤ Λ)
    (log_average_le : ‖hermFn hτM.1 Real.log -
      averageOut (sdiff_subset : M \ D₀ ⊆ M) (hermFn hτM.1 Real.log)‖ ≤ Λ₀)
    (dim_le : ∑ i ∈ D₀, Real.log (Fintype.card (R i)) ≤ Λ₀) :
    StripReference hMC hJM D₀ Kc (hermFn hτ.1 Real.log) (hermFn hτM.1 Real.log) T ε Λ Λ₀ where
  herm := hermFn_isHermitian _ _
  herm_marg := hermFn_isHermitian _ _
  trace_eq := by rw [exp_hermFn_log hτ, htr]
  exp_marg := by rw [exp_hermFn_log hτM, exp_hermFn_log hτ]
  log_le := log_le
  kraus := kraus
  recover := by rw [exp_hermFn_log hτM, exp_hermFn_log hτ, recover]
  keep := keep
  log_marg_le := log_marg_le
  log_average_le := log_average_le
  dim_le := dim_le

end Reference

/-- **Lemma 20 (Completing a partially matched strip).** The Hamiltonians `Kp` on `A` and `Kc` on `C` overlap
in `J = A ∩ C`, and `joint` is Eq. (311). A trial `X` on `A` and a state `D` on `Q` agree on `J`, where `Q`
is the accessible part `J T_g` of the strip `M ⊆ C`, and the rest of `M` lies in `D₀`. If `D` is close to the
marginal of `σ` up to `d`, and up to `e` off `D₀`, then `X` can be completed almost as well as `σ`. -/
theorem partially_matched_strip {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*}
    [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] {A C M Q D₀ : Finset ι}
    {Kp : Matrix (Part R A) (Part R A) ℂ} {Kc ℓ : Matrix (Part R C) (Part R C) ℂ}
    {ℓM : Matrix (Part R M) (Part R M) ℂ} {κ : Type*} [Fintype κ] {T : κ → Matrix (Part R C) (Part R M) ℂ}
    [Nonempty (Joint R)] {η ε Λ Λ₀ d e : ℝ} (hMC : M ⊆ C) (hJQ : A ∩ C ⊆ Q) (hQM : Q ⊆ M) (hDQ : M \ D₀ ⊆ Q)
    (ref : StripReference hMC (hJQ.trans hQM) D₀ Kc ℓ ℓM T ε Λ Λ₀)
    (joint : CompatiblePressure Kp Kc η)
    (hΛ : 1 ≤ Λ) (hΛ₀ : 1 ≤ Λ₀) (hKc : ‖Kc‖ ≤ Λ) (hC : ∑ i ∈ C, Real.log (Fintype.card (R i)) ≤ Λ)
    {X : Matrix (Part R A) (Part R A) ℂ} {D : Matrix (Part R Q) (Part R Q) ℂ}
    {σ : Matrix (Part R C) (Part R C) ℂ} (hX : IsDensity X) (hD : IsDensity D) (hσ : IsDensity σ)
    (hXD : margSub inter_subset_left X = margSub hJQ D)
    (hd : trNorm (D - margSub (hQM.trans hMC) σ) / 2 ≤ d)
    (he : trNorm (margSub hDQ D - margSub (hDQ.trans (hQM.trans hMC)) σ) / 2 ≤ e) :
    freeEnt Kp X + freeEnt Kc σ - ent (margSub (inter_subset_right : A ∩ C ⊆ C) σ) - η -
      12 * (Λ₀ * d ^ (1 / 4 : ℝ) + Λ * √e + Λ * √ε + ε) ≤ pressure (totalHam Kp Kc) := by
  have hQC := hQM.trans hMC
  have hΛ' := zero_le_one.trans hΛ
  -- all states as states of all registers
  obtain ⟨σ', hσ', rfl⟩ := exists_lift C hσ
  simp only [margSub_marg] at hd he ⊢
  -- the extension of `D` to the strip
  obtain ⟨K, hK, hK'⟩ := exists_chan_marg_eq Q (hσ'.marg Q) hD
  obtain ⟨g1, -, g2, -⟩ := hK' σ' hσ' rfl
  set D' := chan Q K σ'
  have hD' : IsDensity D' := isDensity_chan hσ' hK
  subst g1
  set x := trNorm (marg Q σ' - marg Q D') / 2 with hx
  rw [trNorm_sub_comm, ← hx] at hd
  have hx0 : 0 ≤ x := div_nonneg (trNorm_nonneg _) zero_le_two
  have hx1 : x ≤ 1 := by
    have := (hσ'.marg Q).trNorm_sub_le hD
    rw [hx]; linarith
  have hd0 : 0 ≤ d := hx0.trans hd
  set u := 3 / 2 * √x with hu
  have hsx : x ≤ √x := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsx1 : √x ≤ 1 := Real.sqrt_le_one.mpr hx1
  have hDσ : ∀ Z, trNorm (marg Z D' - marg Z σ') ≤ 2 * u := fun Z =>
    (trNorm_marg_sub_le Z D' σ').trans (g2.trans (by rw [hu]; linarith))
  -- the state off the endpoints
  rw [margSub_marg] at he
  set w := trNorm (marg (M \ D₀) D' - marg (M \ D₀) σ') / 2 with hw
  have hw0 : 0 ≤ w := div_nonneg (trNorm_nonneg _) zero_le_two
  have hw1 : w ≤ 1 := by
    have := (hD'.marg (M \ D₀)).trNorm_sub_le (hσ'.marg (M \ D₀))
    rw [hw]; linarith
  have hwe : w ≤ √e := (Real.le_sqrt_of_sq_le (by nlinarith)).trans (Real.sqrt_le_sqrt he)
  -- the completed trial
  have htr' : (NormedSpace.exp ℓM).trace = 1 := by
    rw [ref.exp_marg, margSub, trace_ptr, ref.trace_eq]
  obtain ⟨hY, hdiv⟩ := divExp_kraus_le ref.kraus ref.herm ref.herm_marg htr' ref.recover (hD'.marg M)
  set Y := ∑ a, T a * marg M D' * (T a)ᴴ
  obtain ⟨Y', hY', hYe⟩ := exists_lift C hY
  have hε : 0 ≤ ε := (norm_nonneg _).trans ref.log_le
  have k1 := joint_le hΛ hKc hC joint hX hY' (t := ε) (by
    have h1 := ref.keep _ (hD'.marg M)
    rw [margSub_marg, ← margSub_marg hJQ, ← hXD] at h1
    rw [← margSub_marg (hJQ.trans hQC), hYe]
    exact (div_le_self (trNorm_nonneg _) one_le_two).trans h1)
  rw [hYe, hXD, margSub_marg] at k1
  -- the two relative entropies
  have k2 := (abs_le.mp (abs_freeEnt_add_divExp_le ref.log_le hY)).1
  have k3 := (abs_le.mp (abs_freeEnt_add_divExp_le ref.log_le (hσ'.marg C))).2
  have k4 := divExp_margSub_le hMC ref.herm ref.herm_marg ref.trace_eq ref.exp_marg (hσ'.marg C)
  rw [margSub_marg] at k4
  -- the entropies, split at the endpoints
  have hJM := hJQ.trans hQM
  have hsum : ∀ Z ⊆ C, ∑ i ∈ Z, Real.log (Fintype.card (R i)) ≤ Λ := fun Z hZ =>
    (sum_le_sum_of_subset_of_nonneg hZ fun i _ _ => log_card_nonneg i).trans hC
  have k5 := (abs_le.mp (abs_H_sub_le_split hD' hσ' M D₀ (u := u) (e := e)
    ((div_le_iff₀ two_pos).mpr ((hDσ M).trans_eq (mul_comm _ _))) he)).1
  have k6 := (abs_le.mp (abs_H_sub_le_split hD' hσ' (A ∩ C) D₀ (u := x) (e := e)
    (by
      rw [hx, trNorm_sub_comm (marg Q σ')]
      exact div_le_div_of_nonneg_right (trNorm_marg_mono hJQ D' σ') zero_le_two)
    ((div_le_div_of_nonneg_right (trNorm_marg_mono (sdiff_subset_sdiff hJM Subset.rfl) D' σ')
      zero_le_two).trans he))).2
  have k7 := (abs_le.mp (abs_pairing_sub_le ref.log_marg_le ref.log_average_le (hDσ M)
    (w := 2 * w) (by rw [hw]; linarith))).1
  -- collect the errors
  have k8 := strip_errors_le hx0 hx1 hd hΛ hΛ₀ hwe ref.dim_le (hsum M hMC)
    (hsum (A ∩ C) inter_subset_right)
  rw [← hu] at k8
  have m1 : 0 ≤ Λ * √ε := mul_nonneg hΛ' (Real.sqrt_nonneg _)
  have m2 : 0 ≤ Λ * √e := mul_nonneg hΛ' (Real.sqrt_nonneg _)
  have e4 : divExp ℓM (marg M D') = -H D' M - (marg M D' * ℓM).trace.re := rfl
  have e5 : divExp ℓM (marg M σ') = -H σ' M - (marg M σ' * ℓM).trace.re := rfl
  rw [e4] at hdiv
  rw [e5] at k4
  change _ + _ - H D' (A ∩ C) - η - _ ≤ _ at k1
  change _ + _ - H σ' (A ∩ C) - η - _ ≤ _
  linarith

section Comparison
variable {ι 𝒥 : Type*} [Fintype ι] [DecidableEq ι] [Fintype 𝒥] [DecidableEq 𝒥]
  {R : ι → Type*} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] {L : Overlap ι 𝒥}
  {Kp Km : Matrix (Part R L.A) (Part R L.A) ℂ} {Kc : Matrix (Part R L.C) (Part R L.C) ℂ}
  {ω : Matrix (Joint R) (Joint R) ℂ} {η η₀ H₀ Λ : ℝ}

omit [DecidableEq 𝒥] in
/-- Pinsker's inequality for the defects of Eqs. (322) and (323). -/
theorem Overlap.defect_le (hω : IsDensity ω) (hc : ∀ i ∈ L.Rec, Classical i ω) {X : 𝒥 → Finset ι}
    (hX : ∀ i, X i ⊆ L.G i) : L.defect ω X ≤ ∑ i, √(2 * cmi ω (X i) (L.N i) L.Rec) :=
  sum_le_sum fun i _ => sum_probOn_mul_traceDefect_le hω hc (disjoint_sdiff.mono_left (hX i))

omit [Fintype 𝒥] [DecidableEq 𝒥] in
/-- Eq. (321), split into the two assumptions on the marginals of `ω`. -/
theorem marg_of_accessible {Q : Finset ι} (hQ : Q ⊆ L.A ∪ L.C)
    {σ : Matrix (Part R (L.A ∪ L.C)) (Part R (L.A ∪ L.C)) ℂ}
    (h : marg (L.A ∪ Q) ω = margSub (union_subset subset_union_left hQ) σ) :
    marg L.A ω = margSub subset_union_left σ ∧ marg Q ω = margSub hQ σ := by
  rw [← margSub_marg (subset_union_left : L.A ⊆ L.A ∪ Q), ← margSub_marg (subset_union_right : Q ⊆ L.A ∪ Q),
    h, margSub_margSub, margSub_margSub]
  exact ⟨rfl, rfl⟩

/-- Purity given the records, from the unnormalized states for the readings of the records. -/
theorem exists_ket_condOn {K W : Finset ι} {r : Part R K}
    (h : ∃ v, marg W (blockOn K r ω) = ket v) (hω : IsDensity ω) : ∃ v, marg W (condOn K r ω) = ket v := by
  obtain ⟨v, hv⟩ := h
  refine ⟨(((√(probOn K r ω))⁻¹ : ℝ) : ℂ) • v, ?_⟩
  rw [condOn, map_smul, hv, ket_smul]
  congr 2
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (probOn_nonneg hω r)]

/-- **Proposition 11, Eq. (326): from separate fields to a joint pressure, direct matching.** If the mean
trace defects of the pieces `J i = B i ∩ C` of the overlap add up to at most `d`, then the comparison for
separate fields implies the one for the joint Hamiltonians, with the information cost `I = L.cost ω`. -/
theorem pressure_le_of_fields (h : FieldComparison L Kp Km Kc ω η η₀ H₀ Λ) {d : ℝ}
    (hd : L.defect ω (fun i => L.B i ∩ L.C) ≤ d) :
    pressure (totalHam Km Kc) - η₀ - η - L.cost ω - 20 * (Λ * √d + Λ ^ 2 / √H₀) ≤
      pressure (totalHam Kp Kc) := by
  have hω := h.dens
  haveI := hω.nonempty
  have hΛ := h.one_le
  have hd0 : 0 ≤ d := (defect_nonneg hω _).trans hd
  have hq : 0 ≤ Λ ^ 2 / √H₀ := by positivity
  have hsd : 0 ≤ Λ * √d := by positivity
  by_cases h0 : η₀ ≤ 2 * Λ ∧ 1 ≤ H₀
  swap
  · linarith [trivial_regime h h0]
  obtain ⟨ξ, hξ, hR, hm, hS, hX⟩ := exists_trial h h0.1 h0.2
  have hJ := hX (fun i => L.B i ∩ L.C) fun i => inter_subset_left.trans subset_union_left
  rw [biUnion_overlap] at hJ
  have hAY : Disjoint L.A L.Y := (L.Y_disj.mono_right L.A_sub).symm
  -- the comparison on `A`
  have k1 := free_entropy_le (δ := η₀ + 12 * (Λ ^ 2 / √H₀)) hξ hω hR hm (by rw [← sub_sub]; exact hS)
  have hJW : L.A ∩ L.C ⊆ L.W := inter_subset_left.trans L.A_sub
  have hlJ := sum_log_le h hJW
  have hu : ∀ T ⊆ L.Rec ∪ L.A ∩ L.C, trNorm (marg T ξ - marg T ω) / 2 ≤ d := fun T hT => by
    have h3 := (trNorm_marg_mono hT ξ ω).trans hJ
    exact (div_le_iff₀ two_pos).mpr (h3.trans (by linarith))
  have k2 := (abs_le.mp (mi_continuity_of_marg hξ hω (L.A ∩ L.C) L.Y
    (hu _ (union_subset subset_union_right (L.Y_sub_Rec.trans subset_union_left))))).1
  have k3 := (abs_le.mp (H_continuity_single_of_marg hξ hω (L.A ∩ L.C) (hu _ subset_union_right))).2
  -- the Gibbs state on all registers
  obtain ⟨σ, hσ, hσP⟩ := exists_gibbs h.Km_herm h.Kc_herm
  have hσA : marg L.A ω = marg L.A σ := by
    rw [h.marg_A, ← hσP, margSub_marg]
  have hσJ : marg (L.A ∩ L.C) ω = marg (L.A ∩ L.C) σ := marg_eq_of_subset inter_subset_left hσA
  have k4 := pressure_le_of_marg h.Km_herm h.Kc_herm hσ hσP
  have k5 := joint_le hΛ h.Kc_le (sum_log_le h L.C_sub) h.joint (hξ.marg L.A) hσ (t := d) (by
    rw [margSub_marg, ← hσJ, trNorm_sub_comm]
    exact hu _ subset_union_right)
  rw [margSub_marg] at k5
  change H ξ (L.A ∩ L.C) - H ω (L.A ∩ L.C) ≤ _ at k3
  have e1 : H ω (L.A ∩ L.C) = H σ (L.A ∩ L.C) := by rw [H, H, hσJ]
  rw [hσA] at k1
  change _ + _ - H ξ (L.A ∩ L.C) - η - _ ≤ _ at k5
  have hs := Real.sqrt_nonneg d
  have k6 : (1 + ∑ i ∈ L.A ∩ L.C, Real.log (Fintype.card (R i))) * √d ≤ 2 * (Λ * √d) := by nlinarith
  linarith

/-- **Proposition 11, Eq. (325): from separate fields to a joint pressure, with recovery.** The set `Q` is the
accessible part `J T_g` of the strip `M`. It contains the overlap and some of the registers `Fᵢ` in `C`. The
pieces in Eqs. (322) and (323) are `Rᵢ = (Bᵢ ∪ Fᵢ) ∩ Q` and `Rᵢ \ D₀`. The missing sites of `M` lie in `D₀`.
The full defect `d` is multiplied only by the size `Λ₀` of `D₀`, and the defect `e` off `D₀` by `Λ`. The state
`ω` has the marginals of `σ` on `A` and on `Q`, Eq. (321). -/
theorem pressure_le_of_fields_of_reference (h : FieldComparison L Kp Km Kc ω η η₀ H₀ Λ)
    {M Q D₀ : Finset ι} (hMC : M ⊆ L.C) (hJQ : L.A ∩ L.C ⊆ Q) (hQM : Q ⊆ M) (hQS : Q ⊆ L.S)
    (hDQ : M \ D₀ ⊆ Q) {ℓ : Matrix (Part R L.C) (Part R L.C) ℂ} {ℓM : Matrix (Part R M) (Part R M) ℂ}
    {κ : Type*} [Fintype κ] {T : κ → Matrix (Part R L.C) (Part R M) ℂ} {ε Λ₀ : ℝ}
    (ref : StripReference hMC (hJQ.trans hQM) D₀ Kc ℓ ℓM T ε Λ Λ₀) (hΛ₀ : 1 ≤ Λ₀)
    (hσ : marg Q ω =
      margSub ((hQM.trans hMC).trans subset_union_right) (gibbsState (totalHam Km Kc))) {d e : ℝ}
    (hd : L.defect ω (fun i => L.G i ∩ Q) ≤ d) (he : L.defect ω (fun i => (L.G i ∩ Q) \ D₀) ≤ e) :
    pressure (totalHam Km Kc) - η₀ - η - L.cost ω -
      24 * (Λ₀ * d ^ (1 / 4 : ℝ) + Λ * √e + Λ * √ε + Λ ^ 2 / √H₀) ≤ pressure (totalHam Kp Kc) := by
  have hω := h.dens
  haveI := hω.nonempty
  have hΛ := h.one_le
  have hd0 : 0 ≤ d := (defect_nonneg hω _).trans hd
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans ref.log_le
  have hq : 0 ≤ Λ ^ 2 / √H₀ := by positivity
  have p1 : 0 ≤ Λ₀ * d ^ (1 / 4 : ℝ) := mul_nonneg (by linarith) (Real.rpow_nonneg hd0 _)
  have p2 : 0 ≤ Λ * √e := by positivity
  have p3 : 0 ≤ Λ * √ε := by positivity
  by_cases h0 : η₀ ≤ 2 * Λ ∧ 1 ≤ H₀
  swap
  · linarith [trivial_regime h h0]
  by_cases hε1 : ε ≤ 1
  swap
  · have h1 : Λ * 1 ≤ Λ * √ε :=
      mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr (not_le.mp hε1).le) (by linarith)
    linarith [(crude_bound h).1]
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
  have k4 := partially_matched_strip hMC hJQ hQM hDQ ref h.joint hΛ hΛ₀ h.Kc_le (sum_log_le h L.C_sub)
    (hξ.marg L.A) (hξ.marg Q) (hσd.marg L.C) (by rw [margSub_marg, margSub_marg]) (d := d)
    (e := e) (by rw [margSub_marg, ← hσQ]; exact (hu _ subset_union_right).trans hxd)
    (by
      rw [margSub_marg, margSub_marg, ← marg_eq_of_subset hDQ hσQ]
      exact hue _ ((subset_sdiff.mpr ⟨hDQ, sdiff_disjoint⟩).trans subset_union_right))
  rw [margSub_marg] at k4
  rw [hσA] at k1
  change _ + _ - H σ (L.A ∩ L.C) - η - _ ≤ _ at k4
  -- collect the errors
  have hs1 : √x ≤ d ^ (1 / 4 : ℝ) := by
    rw [← sqrt_sqrt_eq d hd0]
    refine (Real.le_sqrt_of_sq_le ?_).trans (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hxd))
    rw [sq]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hx1)
  have m1 : (1 + ∑ i ∈ D₀, Real.log (Fintype.card (R i))) * √x ≤ 2 * Λ₀ * d ^ (1 / 4 : ℝ) :=
    mul_le_mul (by linarith [ref.dim_le]) hs1 (Real.sqrt_nonneg _) (by linarith)
  have m2 : (1 + ∑ i ∈ L.A ∩ L.C, Real.log (Fintype.card (R i))) * √e ≤ 2 * Λ * √e :=
    mul_le_mul_of_nonneg_right
      (by linarith [sum_log_le h ((inter_subset_left : L.A ∩ L.C ⊆ L.A).trans L.A_sub)])
      (Real.sqrt_nonneg _)
  have m3 : ε ≤ Λ * √ε := by
    have h1 : ε ≤ √ε := Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_left hε0 hε1)
    exact h1.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hΛ)
  linarith

end Comparison

end Reg
end GibbsDepth
