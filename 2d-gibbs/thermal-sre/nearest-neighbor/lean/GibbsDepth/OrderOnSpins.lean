import GibbsDepth.OrderFromPressure
import GibbsDepth.GibbsMarkov
import GibbsDepth.Insertion

/-!
# The relative order at a disk and at a corridor, for regions of spins

Section 11.2 asks for a positive combination `S` of allowed weights that agrees in relative order with the
outside weight `Q(M)` of a cut, Eq. (222). For a disk the allowed weights are those of the replacements of
the disk (Section 16.3), and for a corridor they are products of positive operators on the two outside
strips (Section 16.4). `OrderFromPressure.lean` derives both statements from a comparison of pressures, for
matrices on the words off the inside times the words on the inside. This file translates them to operators
on the spins `V`, where the inside is a region `N ⊆ V`. Proposition 9 is built in: the hypotheses on the
pressure corrections are replaced by estimates for real-time evolutions.

**The setting.**
* `cutWeight N G M = Tr_N [M† M G G†] / τ` is the outside weight, with `Tr_N M† M = τ 1`, see `cutWeight_eq`.
* `CutRegular N G K ε M`: the amplitude is `M = c U e^{-K/2} E` on `N`, with `E` close to one.
* `QuietCut N Y G K Λ ε₀ T`: the hypotheses of Proposition 9 for the Hamiltonian `K` on `N`. The gate `G` at
  the cut has the cost `Λ` and does not act on the region `Y ⊆ N`.
* `PressureComparison Z K₀ K b c₀`: a comparison of the pressures of `K ξ + B₁` and `K ξ + B₂` for all `ξ`
  implies the same comparison for `K₀`, with the loss `c₀`. The operators `B₁`, `B₂` act on `Z` and have norm
  at most `b`. Proposition 13 and Eq. (398) have this form.
* `RelOrder δ S Q`: relative order in both directions, and `S` is positive definite.

**The estimates for the evolutions.** Up to the time `T` the similarity by `G` moves the following evolutions
under `K₀` by at most `ε₀`:
* (q1) the evolution of the change `K ξ - K₀` of the Hamiltonian, for every `ξ`,
* (q2) the evolution of `W† K₀ W - K₀`, for every product `W` of one-site Weyl operators on `Y`. This is the
  field `quiet` of `QuietCut`.

Both follow from estimates for single terms of the Hamiltonian, see `QuietCut.sum_of_terms`,
`QuietCut.quiet_of_terms`, `QuietCut.quiet_of_card` and `QuietCut.quiet_of_local`.

**The results.**
* `order_disk`: a positive combination of the weights of the replacements agrees with the weight of the disk.
  In `order_disk_used` the replacements act on a part `U` of `N`, and the weights are partial traces over `U`.
* `order_corridor`: a positive combination of products on the two outside strips agrees with the weight of the
  corridor. The Hamiltonians `Kf θ` with separate fields act on two disjoint arms, `OnTwoArms`.
* The relative error is `cutOrderErr c₀ ε ε₀ Λ T`, a constant times `c₀ + ε + ε₁`, where `ε₁` is the error of
  Proposition 9, `cutMoveErr ε₀ Λ T`.
* `RelOrder.comp` combines the result with Proposition 10. This gives the fields `order_le` and `le_order` of
  `CutPass`.

**The proof.** The correction `B` of `K₀` is averaged over the spins in `Y`. The gate and the test do not act
on `Y`, so the correction of `W† K₀ W` is `W† B W` for all unitaries `W` on `Y`. By Proposition 9 it is close
to `B`. Hence `B` nearly commutes with all Weyl operators on `Y`, and it is close to its average, which acts
on `N \ Y`. Proposition 9 also compares the corrections of `K ξ` and `K₀`. Lemma 18 is not needed for this.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace GibbsDepth

open Insertion LinkedOperations
open Reg (IsDensity)

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-! ### Weights and regular amplitudes -/

/-- The normalization `τ` of an amplitude `M` on the inside `N`. By `ptrace_eq_cutNorm` it is the trace of
`M† M` over the spins of `N`. -/
def cutNorm (N : Finset V) (M : Op V q) : ℝ := (trace (restrict N (Mᴴ * M))).re

/-- **The outside weight** `Q(M) = Tr_N [M† M G G†] / τ` of an amplitude `M` on the inside `N`, Eqs. (221) and
(364). The gate `G` acts on both sides of the cut. The weight is an operator off `N`. -/
def cutWeight (N : Finset V) (G : Gate V q) (M : Op V q) : Op V q :=
  (((cutNorm N M)⁻¹ : ℝ) : ℂ) • Transport.ptrace N (Mᴴ * M * (G.op * G.opᴴ))

/-- The amplitude `M` on the inside `N` is `ε`-regular for the Hamiltonian `K`: it is `c U e^{-K/2} E` with a
unitary `U` and a factor `E` that is close to one, also after the similarity by the gate `G` at the cut,
Eq. (249). -/
def CutRegular (N : Finset V) (G : Gate V q) (K : Op V q) (ε : ℝ) (M : Op V q) : Prop :=
  ∃ (c : ℂ) (U E : Op V q), c ≠ 0 ∧ U ∈ unitary (Op V q) ∧ SupportedOn N U ∧ SupportedOn N E ∧
    M = c • (U * gibbsRoot K * E) ∧ ‖G.inv * (E - 1) * G.op‖ ≤ ε ∧ ‖E - 1‖ ≤ ε

namespace OrderOnSpins

/-! ### The coordinates of a cut -/

section Coordinates
variable {N Z : Finset V} {A B K X : Op V q}

/-- An operator on the spins as a matrix on the words off `N` times the words on `N`. -/
def cutMat (N : Finset V) (A : Op V q) :
    Matrix (((Nᶜ : Finset V) → Fin q) × (N → Fin q)) (((Nᶜ : Finset V) → Fin q) × (N → Fin q)) ℂ :=
  A.submatrix (cutEquiv N) (cutEquiv N)

theorem cutMat_mul (N : Finset V) (A B : Op V q) : cutMat N (A * B) = cutMat N A * cutMat N B :=
  (submatrix_mul_equiv A B _ _ _).symm

theorem cutMat_adj (N : Finset V) (A : Op V q) : cutMat N Aᴴ = (cutMat N A)ᴴ := rfl

theorem cutMat_sub (N : Finset V) (A B : Op V q) : cutMat N (A - B) = cutMat N A - cutMat N B := rfl

theorem cutMat_one (N : Finset V) : cutMat N (1 : Op V q) = 1 := submatrix_one_equiv _

theorem norm_cutMat (N : Finset V) (A : Op V q) : ‖cutMat N A‖ = ‖A‖ := by
  refine le_antisymm (norm_submatrix_le A (cutEquiv N).injective (cutEquiv N).injective) ?_
  have h := norm_submatrix_le (cutMat N A) (cutEquiv (q := q) N).symm.injective
    (cutEquiv (q := q) N).symm.injective
  have e : (cutMat N A).submatrix (cutEquiv N).symm (cutEquiv N).symm = A := by
    rw [cutMat, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  rwa [e] at h

/-- An operator on the inside is `1 ⊗ A`. -/
theorem cutMat_inn (h : SupportedOn N A) :
    cutMat N A = (1 : Matrix ((Nᶜ : Finset V) → Fin q) ((Nᶜ : Finset V) → Fin q) ℂ) ⊗ₖ restrict N A := by
  conv_lhs => rw [← embed_restrict h]
  exact submatrix_cutEquiv_embed N _

theorem commute_cutMat (h : Commute A B) : Commute (cutMat N A) (cutMat N B) := by
  rw [Commute, SemiconjBy, ← cutMat_mul, ← cutMat_mul, h.eq]

theorem cutMat_op_inv (N : Finset V) (G : Gate V q) : (cutMat N G.op)⁻¹ = cutMat N G.inv :=
  inv_eq_right_inv (by rw [← cutMat_mul, G.op_inv, cutMat_one])

theorem isUnit_cutMat_op (N : Finset V) (G : Gate V q) : IsUnit (cutMat N G.op) :=
  isUnit_of_mul (B := cutMat N G.inv) (by rw [← cutMat_mul, G.op_inv, cutMat_one])

/-! ### Operators on a region as matrices -/

theorem restrict_mul (hA : SupportedOn Z A) (B : Op V q) :
    restrict Z (A * B) = restrict Z A * restrict Z B := by
  conv_lhs => rw [← embed_restrict hA]
  exact restrict_embed_mul _ _

theorem restrict_hermitian (Z : Finset V) (h : A.IsHermitian) : (restrict Z A).IsHermitian := by
  rw [IsHermitian, ← restrict_conjTranspose, h.eq]

theorem embed_hermitian {M : Matrix (Z → Fin q) (Z → Fin q) ℂ} (h : M.IsHermitian) :
    (embed Z M).IsHermitian := by
  rw [IsHermitian, ← embed_conjTranspose, h.eq]

theorem supportedOn_evo (hK : SupportedOn Z K) (hX : SupportedOn Z X) (s : ℝ) : SupportedOn Z (evo K s X) :=
  ((hK.smul _).exp.mul hX).mul (hK.smul _).exp

theorem supportedOn_gibbsRoot (hK : SupportedOn Z K) : SupportedOn Z (gibbsRoot K) := (hK.smul _).exp

theorem posDef_embed {M : Matrix (Z → Fin q) (Z → Fin q) ℂ} (hM : M.PosDef) : (embed Z M).PosDef :=
  (embed_posSemidef hM.posSemidef).posDef_iff_isUnit.mpr (hM.isUnit.map (embed Z))

variable [NeZero q]

theorem restrict_unitary (hA : SupportedOn Z A) (h : A ∈ unitary (Op V q)) :
    restrict Z A ∈ unitary (Matrix (Z → Fin q) (Z → Fin q) ℂ) :=
  embed_mem_unitary_iff.mp (by rwa [embed_restrict hA])

theorem restrict_exp (hA : SupportedOn Z A) :
    restrict Z (NormedSpace.exp A) = NormedSpace.exp (restrict Z A) := by
  conv_lhs => rw [← embed_restrict hA, ← embed_exp, restrict_embed]

theorem restrict_gibbsRoot (hK : SupportedOn Z K) : restrict Z (gibbsRoot K) = gibbsRoot (restrict Z K) := by
  rw [gibbsRoot, gibbsRoot, restrict_exp (hK.smul _), map_smul]

theorem restrict_evo (hK : SupportedOn Z K) (hX : SupportedOn Z X) (s : ℝ) :
    restrict Z (evo K s X) = evo (restrict Z K) s (restrict Z X) := by
  rw [evo, evo, restrict_mul ((hK.smul _).exp.mul hX), restrict_mul (hK.smul _).exp, restrict_exp (hK.smul _),
    restrict_exp (hK.smul _), map_smul, map_smul]

end Coordinates

end OrderOnSpins

open OrderOnSpins

section Weight
variable {N U Z : Finset V} {G : Gate V q} {K M X : Op V q} {ε : ℝ}

theorem OrderOnSpins.trace_restrict_gram (N : Finset V) (M : Op V q) :
    trace (restrict N (Mᴴ * M)) = (cutNorm N M : ℂ) :=
  OrderFromPressure.trace_eq_re (restrict_posSemidef N (posSemidef_conjTranspose_mul_self M))

theorem cutNorm_nonneg (N : Finset V) (M : Op V q) : 0 ≤ cutNorm N M :=
  (Complex.nonneg_iff.mp (restrict_posSemidef N (posSemidef_conjTranspose_mul_self M)).trace_nonneg).1

/-- The normalization is the trace of `M† M` over the spins of `N`. -/
theorem ptrace_eq_cutNorm (hM : SupportedOn N M) :
    Transport.ptrace N (Mᴴ * M) = (cutNorm N M : ℂ) • 1 := by
  have h : matPtrace2 (cutMat N (Mᴴ * M)) =
      (cutNorm N M : ℂ) • (1 : Matrix ((Nᶜ : Finset V) → Fin q) ((Nᶜ : Finset V) → Fin q) ℂ) := by
    rw [cutMat_inn (hM.conjTranspose.mul hM), ← trace_restrict_gram]
    exact matPtrace2_matKron _ _
  rw [← embed_matPtrace2]
  change embed Nᶜ (matPtrace2 (cutMat N (Mᴴ * M))) = _
  rw [h, map_smul, map_one]

/-- The outside weight in the coordinates of the cut. -/
theorem OrderOnSpins.embed_outsideWeight (hM : SupportedOn N M) :
    embed Nᶜ (outsideWeight (cutMat N G.op) (restrict N M)) = cutWeight N G M := by
  have h : (restrict N M)ᴴ * restrict N M = restrict N (Mᴴ * M) := by
    rw [restrict_mul hM.conjTranspose, restrict_conjTranspose]
  rw [outsideWeight, h, trace_restrict_gram, ← cutMat_inn (hM.conjTranspose.mul hM), ← cutMat_adj,
    ← cutMat_mul, ← cutMat_mul, map_smul, cutWeight, Complex.ofReal_inv]
  congr 1
  exact embed_matPtrace2 N _

/-- The weight acts on the outside part of the support of the gate. -/
theorem supportedOn_cutWeight (hM : SupportedOn N M) (hG : SupportedOn Z G.op) :
    SupportedOn (Z \ N) (cutWeight N G M) := by
  have h1 : SupportedOn (N ∪ Z) (Mᴴ * M * (G.op * G.opᴴ)) :=
    ((hM.conjTranspose.mul hM).mono subset_union_left).mul ((hG.mul hG.conjTranspose).mono subset_union_right)
  have h2 := (h1.expect N).smul ((q : ℂ) ^ #N)
  rw [union_sdiff_left] at h2
  exact h2.smul _

theorem OrderOnSpins.ptrace_of_subset (hU : U ⊆ N) (hX : SupportedOn (N \ U)ᶜ X) :
    Transport.ptrace N X = ((q : ℂ) ^ #(N \ U)) • Transport.ptrace U X := by
  have h1 := expect_expect U (N \ U) X
  rw [expect_eq_self hX, union_sdiff_of_subset hU] at h1
  rw [Transport.ptrace_apply, Transport.ptrace_apply, h1, smul_smul, ← pow_add,
    card_sdiff_add_card_eq_card hU]

variable [NeZero q]

/-- The weight for a given normalization `Tr_N M† M = τ 1`. -/
theorem cutWeight_eq {τ : ℝ} (h : Transport.ptrace N (Mᴴ * M) = (τ : ℂ) • 1) (hM : SupportedOn N M) :
    cutWeight N G M = ((τ⁻¹ : ℝ) : ℂ) • Transport.ptrace N (Mᴴ * M * (G.op * G.opᴴ)) := by
  rw [ptrace_eq_cutNorm hM] at h
  rw [cutWeight, Complex.ofReal_injective (smul_left_injective ℂ (one_ne_zero (α := Op V q)) h)]

/-- The weight of an invertible amplitude is positive definite. -/
theorem cutWeight_posDef (hM : SupportedOn N M) (h : IsUnit M) : (cutWeight N G M).PosDef := by
  rw [← embed_outsideWeight hM]
  exact posDef_embed (OrderFromPressure.outsideWeight_posDef (isUnit_cutMat_op N G) (isUnit_restrict h hM))

/-- If the amplitude acts only on the part `U` of the inside, and the gate at the cut does not act on the rest
of the inside, then the weight can be computed with the partial trace over `U`. -/
theorem cutWeight_of_subset (hU : U ⊆ N) (hM : SupportedOn U M) (hG : G.supp ∩ N ⊆ U) :
    cutWeight N G M = cutWeight U G M := by
  have hc : (q : ℂ) ^ #(N \ U) ≠ 0 := pow_ne_zero' _
  have h1 : SupportedOn (N \ U)ᶜ (Mᴴ * M) := (hM.conjTranspose.mul hM).mono fun x hx =>
    mem_compl.mpr fun h => (mem_sdiff.mp h).2 hx
  have h2 : SupportedOn (N \ U)ᶜ (G.op * G.opᴴ) := (G.supp_op.mul G.supp_op.conjTranspose).mono fun x hx =>
    mem_compl.mpr fun h => (mem_sdiff.mp h).2 (hG (mem_inter.mpr ⟨hx, (mem_sdiff.mp h).1⟩))
  have h3 : (cutNorm N M : ℂ) = (q : ℂ) ^ #(N \ U) * cutNorm U M := by
    refine smul_left_injective ℂ (one_ne_zero (α := Op V q)) ?_
    beta_reduce
    rw [← ptrace_eq_cutNorm (hM.mono hU), ptrace_of_subset hU h1, ptrace_eq_cutNorm hM, smul_smul]
  rw [cutWeight, cutWeight, ptrace_of_subset hU (h1.mul h2), smul_smul, Complex.ofReal_inv, h3, mul_inv,
    mul_right_comm, inv_mul_cancel₀ hc, one_mul, Complex.ofReal_inv]

namespace CutRegular

omit [NeZero q] in
theorem mono (h : CutRegular N G K ε M) {ε' : ℝ} (hε : ε ≤ ε') : CutRegular N G K ε' M := by
  obtain ⟨c, U, E, hc, hU, hUN, hEN, hM, h1, h2⟩ := h
  exact ⟨c, U, E, hc, hU, hUN, hEN, hM, h1.trans hε, h2.trans hε⟩

omit [NeZero q] in
theorem nonneg (h : CutRegular N G K ε M) : 0 ≤ ε := by
  obtain ⟨c, U, E, -, -, -, -, -, -, h2⟩ := h
  exact (norm_nonneg _).trans h2

omit [NeZero q] in
/-- An amplitude that is regular on a part of the inside is regular on the inside. -/
theorem of_subset (h : CutRegular U G K ε M) (hU : U ⊆ N) : CutRegular N G K ε M := by
  obtain ⟨c, W, E, hc, hW, hWU, hEU, hM, h1, h2⟩ := h
  exact ⟨c, W, E, hc, hW, hWU.mono hU, hEU.mono hU, hM, h1, h2⟩

omit [NeZero q] in
theorem supportedOn (h : CutRegular N G K ε M) (hK : SupportedOn N K) : SupportedOn N M := by
  obtain ⟨c, U, E, -, -, hUN, hEN, rfl, -, -⟩ := h
  exact ((hUN.mul (supportedOn_gibbsRoot hK)).mul hEN).smul c

/-- A regular amplitude is regular as a matrix on the words on `N`. -/
theorem regularFor (h : CutRegular N G K ε M) (hK : SupportedOn N K) :
    RegularFor (cutMat N G.op) (restrict N K) ε (restrict N M) := by
  obtain ⟨c, U, E, hc, hU, hUN, hEN, rfl, h1, h2⟩ := h
  refine ⟨c, restrict N U, restrict N E, hc, restrict_unitary hUN hU, ?_, ?_, ?_⟩
  · rw [map_smul, restrict_mul (hUN.mul (supportedOn_gibbsRoot hK)), restrict_mul hUN, restrict_gibbsRoot hK]
  · rw [← restrict_one (q := q) N, ← map_sub, ← cutMat_inn (hEN.sub (SupportedOn.one N)), cutMat_op_inv,
      ← cutMat_mul, ← cutMat_mul, norm_cutMat]
    exact h1
  · rw [← restrict_one (q := q) N, ← map_sub]
    exact (norm_restrict_le N _).trans h2

/-- A regular amplitude is invertible if `ε < 1`. -/
theorem isUnit (h : CutRegular N G K ε M) (hK : SupportedOn N K) (hε : ε < 1) : IsUnit M := by
  have h1 := (h.regularFor hK).isUnit hε
  rw [← embed_restrict (h.supportedOn hK)]
  exact h1.map (embed N)

end CutRegular

end Weight

/-! ### Proposition 9 at a cut, and the local correction -/

/-- The error `ε₁` of Proposition 9 at a cut, a constant times `ε₀ T + Λ / cosh T + e^{-T}`. -/
def cutMoveErr (ε₀ Λ T : ℝ) : ℝ :=
  slopeBound * (4 * (ε₀ * T) + 2 * Λ / Real.cosh T + Real.exp (-T))

/-- **The hypotheses of Proposition 9 at a cut** around the inside `N`, for the Hamiltonian `K` on `N`. The
gate `G` at the cut has the logarithmic cost `Λ`, and `Y` is a region of the inside on which `G` does not act.
The field `quiet` is the estimate (q2): up to the time `T` the similarity by `G` moves the evolution of the
change `W† K W - K` by at most `ε₀`, for every product `W` of one-site Weyl operators on `Y`. The fields
`time`, `tail` and `small` are the conditions on the scalars in `BoundaryTest.pressure_move`. -/
structure QuietCut (N Y : Finset V) (G : Gate V q) (K : Op V q) (Λ ε₀ T : ℝ) : Prop where
  subset : Y ⊆ N
  away : Disjoint G.supp Y
  herm : K.IsHermitian
  supp : SupportedOn N K
  cost : G.CostLE Λ
  time : 1 ≤ T
  tail : 4 * Λ ≤ Real.cosh T
  small : ε₀ * T ≤ 1 / 2
  quiet : ∀ (w : Y → Fin q × Fin q) (s : ℝ), |s| ≤ T →
    ‖G.inv * evo K s ((weyl w)ᴴ * K * weyl w - K) * G.op - evo K s ((weyl w)ᴴ * K * weyl w - K)‖ ≤ ε₀

namespace OrderOnSpins

/-! #### Conjugation of the correction by a unitary -/

section Conj
variable {o ι : Type*} [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι]
  {G : Matrix (o × ι) (o × ι) ℂ} {ζ : Matrix o o ℂ} {K W X : Matrix ι ι ℂ}

theorem exp_conj_unitary (hW : W ∈ unitary (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) :
    NormedSpace.exp (Wᴴ * X * W) = Wᴴ * NormedSpace.exp X * W := by
  letI : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
  obtain ⟨h1, h2⟩ := Unitary.mem_iff.mp hW
  exact Matrix.exp_units_conj (⟨Wᴴ, W, h1, h2⟩ : (Matrix ι ι ℂ)ˣ) X

theorem gibbsRoot_conj (hW : W ∈ unitary (Matrix ι ι ℂ)) (K : Matrix ι ι ℂ) :
    gibbsRoot (Wᴴ * K * W) = Wᴴ * gibbsRoot K * W := by
  rw [gibbsRoot, gibbsRoot, ← exp_conj_unitary hW, Matrix.mul_smul, Matrix.smul_mul]

theorem conj_mul_conj (hW : W ∈ unitary (Matrix ι ι ℂ)) (A B : Matrix ι ι ℂ) :
    Wᴴ * A * W * (Wᴴ * B * W) = Wᴴ * (A * B) * W := by
  have h : W * Wᴴ = 1 := (Unitary.mem_iff.mp hW).2
  calc _ = Wᴴ * A * (W * Wᴴ) * B * W := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- If the unitary `W` commutes with the test, then the correction of `W† K W` is `W† B W`, where `B` is the
correction of `K`. -/
theorem pressureCorrection_conj (hG : IsUnit G) (hζ : IsDensity ζ) (hK : K.IsHermitian)
    (hW : W ∈ unitary (Matrix ι ι ℂ)) (hc : Commute W (insideTest G ζ)) :
    pressureCorrection G (Wᴴ * K * W) ζ = Wᴴ * pressureCorrection G K ζ * W := by
  obtain ⟨A, R, -, -, hRR, -, -, hL⟩ := exists_boundaryTest hG hζ
  have hJ := hL K hK
  have hN : Wᴴ * (R * R) * W = R * R := by
    have h : Wᴴ * W = 1 := (Unitary.mem_iff.mp hW).1
    rw [hRR, Matrix.mul_assoc, ← hc.eq, ← Matrix.mul_assoc, h, Matrix.one_mul]
  have hJ' : LogTest (Wᴴ * testLog G K ζ * W) (Wᴴ * K * W) R R⁻¹ :=
    { hermJ := isHermitian_conjTranspose_mul_mul W hJ.hermJ
      hermK := isHermitian_conjTranspose_mul_mul W hK
      hermR := hJ.hermR
      inv := hJ.inv
      rel := by
        rw [exp_conj_unitary hW, hJ.rel, gibbsRoot_conj hW]
        conv_rhs => rw [← hN]
        rw [conj_mul_conj hW, conj_mul_conj hW] }
  rw [pressureCorrection, testLog_eq hJ' hRR, pressureCorrection, Matrix.mul_add, Matrix.add_mul]

end Conj

/-! #### The local correction -/

section Local
variable {N Y : Finset V} {G : Gate V q} {K K₁ : Op V q} {Λ ε₀ T : ℝ}
  {ζ : Matrix ((Nᶜ : Finset V) → Fin q) ((Nᶜ : Finset V) → Fin q) ℂ}

theorem cutMoveErr_pos (hε₀ : 0 ≤ ε₀) (hT : 0 ≤ T) (hΛ : 0 ≤ Λ) : 0 < cutMoveErr ε₀ Λ T := by
  have h1 := slopeBound_pos
  have h2 := Real.exp_pos (-T)
  have h3 := Real.cosh_pos T
  unfold cutMoveErr
  positivity

/-- The correction of `K`, averaged over the spins in `Y`. It acts on the part of the inside near the cut. -/
def localCorrection (N Y : Finset V) (G : Gate V q) (K : Op V q)
    (ζ : Matrix ((Nᶜ : Finset V) → Fin q) ((Nᶜ : Finset V) → Fin q) ℂ) : Op V q :=
  expect Y (embed N (pressureCorrection (cutMat N G.op) (restrict N K) ζ))

theorem supportedOn_localCorrection (N Y : Finset V) (G : Gate V q) (K : Op V q)
    (ζ : Matrix ((Nᶜ : Finset V) → Fin q) ((Nᶜ : Finset V) → Fin q) ℂ) :
    SupportedOn (N \ Y) (localCorrection N Y G K ζ) := (supportedOn_embed N _).expect Y

theorem localCorrection_isHermitian (Y : Finset V) (G : Gate V q) (hK : K.IsHermitian) (hζ : IsDensity ζ) :
    (localCorrection N Y G K ζ).IsHermitian :=
  expect_isHermitian Y (embed_hermitian
    (pressureCorrection_isHermitian (isUnit_cutMat_op N G) hζ (restrict_hermitian N hK)))

variable [NeZero q]

theorem cost_nonneg (h : G.CostLE Λ) : 0 ≤ Λ := by
  have h1 : (1 : ℝ) ≤ Real.exp (2 * Λ) := by
    calc (1 : ℝ) = ‖G.op * G.inv‖ := by rw [G.op_inv, CStarRing.norm_one]
      _ ≤ ‖G.op‖ * ‖G.inv‖ := norm_mul_le _ _
      _ ≤ Real.exp Λ * Real.exp Λ := mul_le_mul h.1 h.2 (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * Λ) := by rw [← Real.exp_add, two_mul]
  linarith [Real.one_le_exp_iff.mp h1]

theorem eps_nonneg (h : QuietCut N Y G K Λ ε₀ T) : 0 ≤ ε₀ :=
  (norm_nonneg _).trans (h.quiet (fun _ => (0, 0)) 0 (by rw [abs_zero]; linarith [h.time]))

theorem moveErr_pos (h : QuietCut N Y G K Λ ε₀ T) : 0 < cutMoveErr ε₀ Λ T :=
  cutMoveErr_pos (eps_nonneg h) (zero_le_one.trans h.time) (cost_nonneg h.cost)

/-- **Proposition 9 at a cut on the spins.** -/
theorem norm_correction_sub_le (h : QuietCut N Y G K Λ ε₀ T) (hK₁ : K₁.IsHermitian) (hN : SupportedOn N K₁)
    (hq : ∀ s, |s| ≤ T → ‖G.inv * evo K s (K₁ - K) * G.op - evo K s (K₁ - K)‖ ≤ ε₀) (hζ : IsDensity ζ) :
    ‖pressureCorrection (cutMat N G.op) (restrict N K₁) ζ -
      pressureCorrection (cutMat N G.op) (restrict N K) ζ‖ ≤ cutMoveErr ε₀ Λ T := by
  refine norm_pressureCorrection_sub_le (isUnit_cutMat_op N G) hζ (restrict_hermitian N hK₁)
    (restrict_hermitian N h.herm) h.time (cost_nonneg h.cost) h.tail (eps_nonneg h) h.small
    ((norm_cutMat N _).trans_le h.cost.1) (by rw [cutMat_op_inv, norm_cutMat]; exact h.cost.2) fun s hs => ?_
  have hd := hN.sub h.supp
  rw [← map_sub, ← restrict_evo h.supp hd, ← cutMat_inn (supportedOn_evo h.supp hd s), cutMat_op_inv,
    ← cutMat_mul, ← cutMat_mul, ← cutMat_sub, norm_cutMat]
  exact hq s hs

theorem norm_localCorrection_le (h : QuietCut N Y G K Λ ε₀ T) (hζ : IsDensity ζ) :
    ‖localCorrection N Y G K ζ‖ ≤ 2 * Λ :=
  (norm_expect_le Y _).trans ((norm_embed_le _).trans (norm_pressureCorrection_le (isUnit_cutMat_op N G) hζ
    (restrict_hermitian N h.herm) (cost_nonneg h.cost) ((norm_cutMat N _).trans_le h.cost.1)
    (by rw [cutMat_op_inv, norm_cutMat]; exact h.cost.2)))

/-- **The correction is local.** The gate and the test do not act on `Y`. So Proposition 9 for the
Hamiltonians `W† K W` and `K` shows that the correction nearly commutes with all Weyl operators `W` on `Y`,
and it is close to its average over `Y`. -/
theorem norm_correction_sub_local_le (h : QuietCut N Y G K Λ ε₀ T) (hζ : IsDensity ζ) :
    ‖pressureCorrection (cutMat N G.op) (restrict N K) ζ - restrict N (localCorrection N Y G K ζ)‖ ≤
      cutMoveErr ε₀ Λ T := by
  have hG := isUnit_cutMat_op N G
  set B := pressureCorrection (cutMat N G.op) (restrict N K) ζ with hB
  have key : ∀ w : Y → Fin q × Fin q, ‖embed N B * weyl w - weyl w * embed N B‖ ≤ cutMoveErr ε₀ Λ T := by
    intro w
    have hWs : SupportedOn N (weyl w) := (supportedOn_weyl w).mono h.subset
    have hWu := restrict_unitary hWs (weyl_mem_unitary w)
    have hc : ∀ {A : Op V q}, SupportedOn G.supp A → Commute (weyl w) A := fun hA =>
      (supportedOn_weyl w).commute hA h.away.symm
    have hcomm : Commute (restrict N (weyl w)) (insideTest (cutMat N G.op) ζ) := by
      refine commute_insideTest hζ ?_ ?_
      · rw [← cutMat_inn hWs]; exact commute_cutMat (hc G.supp_op)
      · rw [← cutMat_inn hWs, ← cutMat_adj]; exact commute_cutMat (hc G.supp_op.conjTranspose)
    have h1 := norm_correction_sub_le h (isHermitian_conjTranspose_mul_mul (weyl w) h.herm)
      ((hWs.conjTranspose.mul h.supp).mul hWs) (h.quiet w) hζ
    rw [restrict_mul (hWs.conjTranspose.mul h.supp), restrict_mul hWs.conjTranspose, restrict_conjTranspose,
      pressureCorrection_conj hG hζ (restrict_hermitian N h.herm) hWu hcomm, ← hB] at h1
    set W := restrict N (weyl w) with hW
    have h2 : embed N B * weyl w - weyl w * embed N B = embed N (W * (Wᴴ * B * W - B)) := by
      have h3 : W * (Wᴴ * B * W) = B * W := by
        have h4 : W * Wᴴ = 1 := (Unitary.mem_iff.mp hWu).2
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h4, Matrix.one_mul]
      rw [Matrix.mul_sub, h3, map_sub, map_mul, map_mul, hW, embed_restrict hWs]
    rw [h2]
    refine (norm_embed_le _).trans ?_
    rw [CStarRing.norm_mem_unitary_mul _ hWu]
    exact h1
  have h5 := norm_sub_expect_le_of_weyl (moveErr_pos h).le key
  have h6 : B - restrict N (localCorrection N Y G K ζ) = restrict N (embed N B - expect Y (embed N B)) := by
    rw [map_sub, restrict_embed]; rfl
  rw [h6]
  exact (norm_restrict_le N _).trans h5

/-- The local correction of `K` is close to the correction of every Hamiltonian that satisfies (q1). -/
theorem norm_correction_sub_local_le' (h : QuietCut N Y G K Λ ε₀ T) (hK₁ : K₁.IsHermitian)
    (hN : SupportedOn N K₁)
    (hq : ∀ s, |s| ≤ T → ‖G.inv * evo K s (K₁ - K) * G.op - evo K s (K₁ - K)‖ ≤ ε₀) (hζ : IsDensity ζ) :
    ‖pressureCorrection (cutMat N G.op) (restrict N K₁) ζ - restrict N (localCorrection N Y G K ζ)‖ ≤
      2 * cutMoveErr ε₀ Λ T := by
  have h1 := norm_correction_sub_le h hK₁ hN hq hζ
  have h2 := norm_correction_sub_local_le h hζ
  rw [← sub_add_sub_cancel _ (pressureCorrection (cutMat N G.op) (restrict N K) ζ) _, two_mul]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

end Local

end OrderOnSpins

/-! ### Comparison of pressures, and relative order -/

/-- **The comparison of pressures**, in the form of Proposition 13 and Eq. (398). Let `B₁`, `B₂` be Hermitian
operators on the region `Z` with norms at most `b`. If `P(K ξ + B₂) - η₀ ≤ P(K ξ + B₁)` for all members of the
family `K ξ`, then the same holds for `K₀`, with the additional error `c₀`. -/
def PressureComparison {Ξ : Type*} (Z : Finset V) (K₀ : Op V q) (K : Ξ → Op V q) (b c₀ : ℝ) : Prop :=
  ∀ B₁ B₂ : Op V q, B₁.IsHermitian → B₂.IsHermitian → SupportedOn Z B₁ → SupportedOn Z B₂ →
    ‖B₁‖ ≤ b → ‖B₂‖ ≤ b → ∀ η₀ : ℝ,
    (∀ ξ, Reg.pressure (K ξ + B₂) - η₀ ≤ Reg.pressure (K ξ + B₁)) →
      Reg.pressure (K₀ + B₂) - η₀ - c₀ ≤ Reg.pressure (K₀ + B₁)

namespace PressureComparison
variable {Ξ : Type*} {Z : Finset V} {K₀ : Op V q} {K : Ξ → Op V q} {b c₀ : ℝ}

theorem mono (h : PressureComparison Z K₀ K b c₀) {Z' : Finset V} {b' c₀' : ℝ} (hZ : Z' ⊆ Z) (hb : b' ≤ b)
    (hc : c₀ ≤ c₀') : PressureComparison Z' K₀ K b' c₀' := fun B₁ B₂ h₁ h₂ s₁ s₂ n₁ n₂ η₀ hη => by
  linarith [h B₁ B₂ h₁ h₂ (s₁.mono hZ) (s₂.mono hZ) (n₁.trans hb) (n₂.trans hb) η₀ hη]

/-- The loss is nonnegative. -/
theorem nonneg (h : PressureComparison Z K₀ K b c₀) (hb : 0 ≤ b) : 0 ≤ c₀ := by
  have h1 := h 0 0 isHermitian_zero isHermitian_zero (supportedOn_zero Z) (supportedOn_zero Z)
    (by rwa [norm_zero]) (by rwa [norm_zero]) 0 fun ξ => by linarith
  linarith

/-- The family is not empty, since the comparison is assumed for all `η₀`. -/
theorem nonempty (h : PressureComparison Z K₀ K b c₀) (hb : 0 ≤ b) : Nonempty Ξ := by
  by_contra h0
  haveI := not_nonempty_iff.mp h0
  have h1 := h 0 0 isHermitian_zero isHermitian_zero (supportedOn_zero Z) (supportedOn_zero Z)
    (by rwa [norm_zero]) (by rwa [norm_zero]) (-c₀ - 1) fun ξ => isEmptyElim ξ
  linarith

end PressureComparison

/-- The comparison for the local corrections and for matrices on the words on `N`. The scalars `t₁`, `t₂` are
those of Eq. (393). -/
theorem OrderOnSpins.comparison_on_words [NeZero q] {Ξ : Type*} {N Y : Finset V} {G : Gate V q}
    {K₀ : Op V q} {K : Ξ → Op V q} {Λ ε₀ T c₀ : ℝ}
    (hP : PressureComparison (N \ Y) K₀ K (2 * Λ) c₀) (h : QuietCut N Y G K₀ Λ ε₀ T)
    (hK : ∀ ξ, (K ξ).IsHermitian) (hKN : ∀ ξ, SupportedOn N (K ξ))
    {ζ₁ ζ₂ : Matrix ((Nᶜ : Finset V) → Fin q) ((Nᶜ : Finset V) → Fin q) ℂ} (h₁ : IsDensity ζ₁)
    (h₂ : IsDensity ζ₂) {t₁ t₂ r : ℝ}
    (hc : ∀ ξ, Reg.pressure (restrict N (K ξ) - restrict N (localCorrection N Y G K₀ ζ₂)) + t₂ - r ≤
      Reg.pressure (restrict N (K ξ) - restrict N (localCorrection N Y G K₀ ζ₁)) + t₁) :
    Reg.pressure (restrict N K₀ - restrict N (localCorrection N Y G K₀ ζ₂)) + t₂ - r - c₀ ≤
      Reg.pressure (restrict N K₀ - restrict N (localCorrection N Y G K₀ ζ₁)) + t₁ := by
  have b₁ := localCorrection_isHermitian Y G h.herm h₁
  have b₂ := localCorrection_isHermitian Y G h.herm h₂
  have s₁ := supportedOn_localCorrection N Y G K₀ ζ₁
  have s₂ := supportedOn_localCorrection N Y G K₀ ζ₂
  have e : ∀ {K : Op V q}, K.IsHermitian → SupportedOn N K → ∀ η₀ : ℝ,
      (Reg.pressure (restrict N K - restrict N (localCorrection N Y G K₀ ζ₂)) - η₀ ≤
        Reg.pressure (restrict N K - restrict N (localCorrection N Y G K₀ ζ₁)) ↔
      Reg.pressure (K + -localCorrection N Y G K₀ ζ₂) - η₀ ≤
        Reg.pressure (K + -localCorrection N Y G K₀ ζ₁)) := fun hK hKN η₀ => by
    rw [← map_sub, ← map_sub, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact Reg.pressure_restrict_le_iff (hK.sub b₂) (hK.sub b₁) (hKN.sub (s₂.mono sdiff_subset))
      (hKN.sub (s₁.mono sdiff_subset))
  have h3 := hP _ _ b₁.neg b₂.neg s₁.neg s₂.neg (by rw [norm_neg]; exact norm_localCorrection_le h h₁)
    (by rw [norm_neg]; exact norm_localCorrection_le h h₂) (r + t₁ - t₂) fun ξ =>
      (e (hK ξ) (hKN ξ) _).mp (by linarith [hc ξ])
  have h4 := (e h.herm h.supp (r + t₁ - t₂ + c₀)).mpr (by linarith)
  linarith

/-- **Relative order**, Eq. (222). The operators `S` and `Q` agree up to the relative error `δ`, in both
directions. The first two fields have the form in which the order enters `CutPass`. -/
structure RelOrder {n : Type*} [Fintype n] (δ : ℝ) (S Q : Matrix n n ℂ) : Prop where
  order_le : ((1 - δ : ℝ) : ℂ) • S ≤ Q
  le_order : Q ≤ ((1 + δ : ℝ) : ℂ) • S
  order_le' : ((1 - δ : ℝ) : ℂ) • Q ≤ S
  le_order' : S ≤ ((1 + δ : ℝ) : ℂ) • Q
  posDef : S.PosDef

/-- The relative error in `order_disk` and `order_corridor`. The three terms are the loss `c₀` in the
comparison of pressures, the error `ε` of the regular amplitudes, and the error `ε₁` of Proposition 9. -/
def cutOrderErr (c₀ ε ε₀ Λ T : ℝ) : ℝ := 210 * (c₀ + ε + cutMoveErr ε₀ Λ T)

section Order
variable {n : Type*} [Fintype n] {S Q X : Matrix n n ℂ} {δ δ' η : ℝ}

namespace OrderOnSpins

theorem smul_mono_left (hS : S.PosSemidef) {r r' : ℝ} (h : r ≤ r') : (r : ℂ) • S ≤ (r' : ℂ) • S := by
  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
  exact posSemidef_smul_nonneg hS (sub_nonneg.mpr h)

theorem smul_mono_right (h : S ≤ Q) {r : ℝ} (hr : 0 ≤ r) : (r : ℂ) • S ≤ (r : ℂ) • Q := by
  rw [Matrix.le_iff, ← smul_sub]
  exact posSemidef_smul_nonneg (Matrix.le_iff.mp h) hr

/-- The order relative to `Q`, with half the error, implies the order relative to `S`. -/
theorem relOrder_of_half (hQ : Q.PosDef) (h0 : 0 ≤ δ') (h1 : 2 * δ' ≤ δ) (h2 : δ ≤ 1)
    (l : ((1 - δ' : ℝ) : ℂ) • Q ≤ S) (u : S ≤ ((1 + δ' : ℝ) : ℂ) • Q) : RelOrder δ S Q := by
  have hS : S.PosDef := by
    have h3 : (((1 - δ' : ℝ) : ℂ) • Q).PosDef := posDef_smul_real hQ (by linarith)
    have h4 := PosDef.posSemidef_add (Matrix.le_iff.mp l) h3
    rwa [sub_add_cancel] at h4
  refine ⟨?_, ?_, (smul_mono_left hQ.posSemidef (by linarith)).trans l,
    u.trans (smul_mono_left hQ.posSemidef (by linarith)), hS⟩
  · calc ((1 - δ : ℝ) : ℂ) • S ≤ ((1 - δ : ℝ) : ℂ) • ((1 + δ' : ℝ) : ℂ) • Q :=
          smul_mono_right u (by linarith)
      _ = (((1 - δ) * (1 + δ') : ℝ) : ℂ) • Q := by rw [smul_smul, ← Complex.ofReal_mul]
      _ ≤ ((1 : ℝ) : ℂ) • Q := smul_mono_left hQ.posSemidef (by nlinarith)
      _ = Q := by rw [Complex.ofReal_one, one_smul]
  · calc Q = ((1 : ℝ) : ℂ) • Q := by rw [Complex.ofReal_one, one_smul]
      _ ≤ (((1 + δ) * (1 - δ') : ℝ) : ℂ) • Q := smul_mono_left hQ.posSemidef (by nlinarith)
      _ = ((1 + δ : ℝ) : ℂ) • ((1 - δ' : ℝ) : ℂ) • Q := by rw [smul_smul, ← Complex.ofReal_mul]
      _ ≤ ((1 + δ : ℝ) : ℂ) • S := smul_mono_right l (by linarith)

end OrderOnSpins

/-- **Eqs. (236) and (237).** If `S` agrees with the weight `Q`, and `Q` agrees with `X = K K†` as in
Proposition 10, then `S` agrees with `X`. These are the fields `order_le` and `le_order` of `CutPass`. -/
theorem RelOrder.comp (h : RelOrder δ S Q) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (l : ((1 - η : ℝ) : ℂ) • Q ≤ X) (u : X ≤ ((1 + η : ℝ) : ℂ) • Q) :
    ((1 - (δ + 2 * η) : ℝ) : ℂ) • S ≤ X ∧ X ≤ ((1 + (δ + 2 * η) : ℝ) : ℂ) • S := by
  have hS := h.posDef.posSemidef
  constructor
  · calc ((1 - (δ + 2 * η) : ℝ) : ℂ) • S ≤ (((1 - η) * (1 - δ) : ℝ) : ℂ) • S :=
          smul_mono_left hS (by nlinarith)
      _ = ((1 - η : ℝ) : ℂ) • ((1 - δ : ℝ) : ℂ) • S := by rw [smul_smul, ← Complex.ofReal_mul]
      _ ≤ ((1 - η : ℝ) : ℂ) • Q := smul_mono_right h.order_le (by linarith)
      _ ≤ X := l
  · calc X ≤ ((1 + η : ℝ) : ℂ) • Q := u
      _ ≤ ((1 + η : ℝ) : ℂ) • ((1 + δ : ℝ) : ℂ) • S := smul_mono_right h.le_order (by linarith)
      _ = (((1 + η) * (1 + δ) : ℝ) : ℂ) • S := by rw [smul_smul, ← Complex.ofReal_mul]
      _ ≤ _ := smul_mono_left hS (by nlinarith)

end Order

/-! ### The disk -/

section Disk
variable [NeZero q] {Ξ : Type*} {N U Y : Finset V} {G : Gate V q} {K₀ M₀ : Op V q} {K M : Ξ → Op V q}
  {Λ ε₀ T ε c₀ δ : ℝ}

/-- **Section 16.3: the relative order at a disk**, Eq. (222) for the first cuts. The disk is the inside `N`
of a cut with the gate `G`. Its amplitude `M₀` is regular for `K₀`, and the amplitudes `M ξ` of the
replacements are regular for `K ξ`. The changes `K ξ - K₀` satisfy the estimate (q1): up to the time `T` the
similarity by `G` moves their evolution by at most `ε₀`. If the comparison of pressures passes from the
replacements to the disk with the loss `c₀`, then a positive combination of the weights of finitely many
replacements agrees with the weight of the disk in relative order. -/
theorem order_disk (h : QuietCut N Y G K₀ Λ ε₀ T) (hK : ∀ ξ, (K ξ).IsHermitian)
    (hKN : ∀ ξ, SupportedOn N (K ξ))
    (hq : ∀ ξ s, |s| ≤ T → ‖G.inv * evo K₀ s (K ξ - K₀) * G.op - evo K₀ s (K ξ - K₀)‖ ≤ ε₀)
    (hM₀ : CutRegular N G K₀ ε M₀) (hM : ∀ ξ, CutRegular N G (K ξ) ε (M ξ))
    (hP : PressureComparison (N \ Y) K₀ K (2 * Λ) c₀)
    (hδ : cutOrderErr c₀ ε ε₀ Λ T ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (ξ : Fin n → Ξ), (∀ j, 0 ≤ a j) ∧
      RelOrder δ (∑ j, (a j : ℂ) • cutWeight N G (M (ξ j))) (cutWeight N G M₀) := by
  have hΛ := cost_nonneg h.cost
  have hc₀ := hP.nonneg (by linarith)
  haveI := hP.nonempty (by linarith)
  have hε := hM₀.nonneg
  have hε₁ := moveErr_pos h
  rw [cutOrderErr] at hδ
  obtain ⟨n, a, ξ, ha, r1, r2⟩ := order_of_family_of_bounded (G := cutMat N G.op) (Λ := Λ) (c₀ := c₀)
    (ε := ε + 2 * cutMoveErr ε₀ Λ T) (K₀ := restrict N K₀) (M₀ := restrict N M₀)
    (K := fun ξ => restrict N (K ξ)) (M := fun ξ => restrict N (M ξ))
    (Bc := fun ζ => restrict N (localCorrection N Y G K₀ ζ))
    (isUnit_cutMat_op N G) ((norm_cutMat N _).trans_le h.cost.1)
    (by rw [cutMat_op_inv, norm_cutMat]; exact h.cost.2) (by linarith) (restrict_hermitian N h.herm)
    (fun ξ => restrict_hermitian N (hK ξ)) ((hM₀.mono (by linarith)).regularFor h.supp)
    (fun ξ => ((hM ξ).mono (by linarith)).regularFor (hKN ξ))
    (fun ζ hζ => restrict_hermitian N (localCorrection_isHermitian Y G h.herm hζ))
    (fun ζ hζ => (norm_correction_sub_local_le h hζ).trans (by linarith))
    (fun ζ hζ ξ => (norm_correction_sub_local_le' h (hK ξ) (hKN ξ) (hq ξ) hζ).trans (by linarith))
    (fun ζ₁ ζ₂ h₁ h₂ t₁ t₂ _ _ hc => comparison_on_words hP h hK hKN h₁ h₂ hc) hε₁
  have hN₀ := hM₀.supportedOn h.supp
  have es : embed Nᶜ (∑ j, (a j : ℂ) • outsideWeight (cutMat N G.op) (restrict N (M (ξ j)))) =
      ∑ j, (a j : ℂ) • cutWeight N G (M (ξ j)) := by
    rw [map_sum]
    exact sum_congr rfl fun j _ => by rw [map_smul, embed_outsideWeight ((hM _).supportedOn (hKN _))]
  have q1 := embed_posSemidef r1
  have q2 := embed_posSemidef r2
  rw [map_sub, map_smul, es, embed_outsideWeight hN₀, ← Matrix.le_iff] at q1 q2
  exact ⟨n, a, ξ, ha, relOrder_of_half (cutWeight_posDef hN₀ (hM₀.isUnit h.supp (by linarith)))
    (by linarith) (by linarith) hδ1 q1 q2⟩

/-- **The disk, in the form of the field `S_eq` of `DiskPass`.** The replacements act only on the part `U` of
the disk, which contains the inside part of the support of the gate at the cut. Then the positive
combination can be written with the partial traces over `U`, without normalization. -/
theorem order_disk_used (h : QuietCut N Y G K₀ Λ ε₀ T) (hK : ∀ ξ, (K ξ).IsHermitian)
    (hKN : ∀ ξ, SupportedOn N (K ξ))
    (hq : ∀ ξ s, |s| ≤ T → ‖G.inv * evo K₀ s (K ξ - K₀) * G.op - evo K₀ s (K ξ - K₀)‖ ≤ ε₀)
    (hM₀ : CutRegular N G K₀ ε M₀) (hM : ∀ ξ, CutRegular N G (K ξ) ε (M ξ))
    (hP : PressureComparison (N \ Y) K₀ K (2 * Λ) c₀)
    (hδ : cutOrderErr c₀ ε ε₀ Λ T ≤ δ) (hδ1 : δ ≤ 1)
    (hU : U ⊆ N) (hGU : G.supp ∩ N ⊆ U) (hMU : ∀ ξ, SupportedOn U (M ξ)) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (ξ : Fin n → Ξ), (∀ j, 0 ≤ a j) ∧
      RelOrder δ (∑ j, (a j : ℂ) • Transport.ptrace U ((M (ξ j))ᴴ * M (ξ j) * (G.op * G.opᴴ)))
        (cutWeight N G M₀) := by
  obtain ⟨n, a, ξ, ha, hr⟩ := order_disk h hK hKN hq hM₀ hM hP hδ hδ1
  refine ⟨n, fun j => a j * (cutNorm U (M (ξ j)))⁻¹, ξ,
    fun j => mul_nonneg (ha j) (inv_nonneg.mpr (cutNorm_nonneg U _)), ?_⟩
  have e : ∑ j, (a j : ℂ) • cutWeight N G (M (ξ j)) = ∑ j, ((a j * (cutNorm U (M (ξ j)))⁻¹ : ℝ) : ℂ) •
      Transport.ptrace U ((M (ξ j))ᴴ * M (ξ j) * (G.op * G.opᴴ)) :=
    sum_congr rfl fun j _ => by
      rw [cutWeight_of_subset hU (hMU _) hGU, cutWeight, smul_smul, Complex.ofReal_mul]
  rwa [e] at hr

end Disk

/-! ### The strips and arms of a corridor in coordinates -/

namespace OrderOnSpins

section Entries
variable {S S' : Finset V} {A B : Op V q}

/-- The entries of an operator on a region. -/
theorem apply_of_supportedOn (hA : SupportedOn S A) (i j : Word V q) :
    A i j = if AgreeOff S i j then restrict S A (S.restrict i) (S.restrict j) else 0 := by
  conv_lhs => rw [← embed_restrict hA]
  rfl

/-- The entries of a product of operators on disjoint regions. -/
theorem mul_apply_of_disjoint (hA : SupportedOn S A) (hB : SupportedOn S' B) (hd : Disjoint S S')
    (i j : Word V q) : (A * B) i j = if AgreeOff (S ∪ S') i j then
      restrict S A (S.restrict i) (S.restrict j) * restrict S' B (S'.restrict i) (S'.restrict j) else 0 := by
  conv_lhs => rw [← embed_restrict hA]
  have h1 : ∀ w : S → Fin q, S'.restrict (Function.updateFinset i S w) = S'.restrict i := fun w => by
    funext x
    simp [Function.updateFinset, disjoint_right.mp hd x.2]
  have h2 : ∀ w : S → Fin q, AgreeOff S' (Function.updateFinset i S w) j ↔
      w = S.restrict j ∧ AgreeOff (S ∪ S') i j := fun w => by
    constructor
    · refine fun h => ⟨funext fun x => ?_, fun x hx => ?_⟩
      · simpa [Function.updateFinset] using h x (disjoint_left.mp hd x.2)
      · rw [mem_union, not_or] at hx
        simpa [Function.updateFinset, hx.1] using h x hx.2
    · rintro ⟨rfl, h⟩ x hx
      by_cases h3 : x ∈ S
      · simp [Function.updateFinset, h3]
      · simpa [Function.updateFinset, h3] using h x (by rw [mem_union, not_or]; exact ⟨h3, hx⟩)
  rw [embed_mul_apply, sum_eq_single (S.restrict j)]
  · rw [apply_of_supportedOn hB, h1]
    by_cases h : AgreeOff (S ∪ S') i j
    · rw [if_pos ((h2 _).mpr ⟨rfl, h⟩), if_pos h]
    · rw [if_neg fun h3 => h ((h2 _).mp h3).2, if_neg h, mul_zero]
  · intro w _ hw
    rw [hB.zero _ _ fun h => hw ((h2 w).mp h).1, mul_zero]
  · simp

end Entries

section Parts
variable {A B : Finset V} (hd : Disjoint A B)

/-- Words on two disjoint regions as words on the union. -/
def glueWords (q : ℕ) : (A → Fin q) × (B → Fin q) ≃ ((A ∪ B : Finset V) → Fin q) :=
  Reg.join (R := fun _ : V => Fin q) hd rfl

/-- An operator on `A ∪ B` as a matrix on the words on `A` times the words on `B`. -/
def partMat (X : Op V q) : Matrix ((A → Fin q) × (B → Fin q)) ((A → Fin q) × (B → Fin q)) ℂ :=
  (restrict (A ∪ B) X).submatrix (glueWords hd q) (glueWords hd q)

theorem isUnit_partMat [NeZero q] {X : Op V q} (hX : SupportedOn (A ∪ B) X) (h : IsUnit X) :
    IsUnit (partMat hd X) := (isUnit_submatrix_equiv _ _).mpr (isUnit_restrict h hX)

theorem partMat_isHermitian {X : Op V q} (hX : X.IsHermitian) : (partMat hd X).IsHermitian :=
  (restrict_hermitian _ hX).submatrix _

omit [Fintype V] in
theorem glueWords_restrict (i : Word V q) :
    glueWords hd q (A.restrict i, B.restrict i) = (A ∪ B).restrict i :=
  (glueWords hd q).apply_symm_apply ((A ∪ B).restrict i)

theorem partMat_apply (X : Op V q) (i j : Word V q) :
    partMat hd X (A.restrict i, B.restrict i) (A.restrict j, B.restrict j) =
      restrict (A ∪ B) X ((A ∪ B).restrict i) ((A ∪ B).restrict j) := by
  rw [partMat, submatrix_apply, glueWords_restrict, glueWords_restrict]

end Parts

/-- The strips at a corridor with the inside `N`. The outside is divided into `O₁` and `O₂`, and the inside
into the two strips `I₁`, `I₂` and the rest `J`. -/
structure Strips (N O₁ O₂ I₁ I₂ J : Finset V) : Prop where
  outer : Disjoint O₁ O₂
  outer_union : O₁ ∪ O₂ = Nᶜ
  inner : Disjoint I₁ I₂
  rest : Disjoint (I₁ ∪ I₂) J
  inner_union : I₁ ∪ I₂ ∪ J = N

namespace Strips
variable {N O₁ O₂ I₁ I₂ J κ₁ κ₂ : Finset V} (h : Strips N O₁ O₂ I₁ I₂ J)
include h

theorem mem_out {x : V} : x ∉ N ↔ x ∈ O₁ ∨ x ∈ O₂ := by rw [← mem_union, h.outer_union, mem_compl]

theorem mem_inn {x : V} : x ∈ N ↔ (x ∈ I₁ ∨ x ∈ I₂) ∨ x ∈ J := by
  rw [← mem_union, ← mem_union, h.inner_union]

theorem disjoint₁ : Disjoint O₁ I₁ := disjoint_left.mpr fun _ h1 h2 =>
  h.mem_out.mpr (.inl h1) (h.mem_inn.mpr (.inl (.inl h2)))

theorem disjoint₂ : Disjoint O₂ I₂ := disjoint_left.mpr fun _ h1 h2 =>
  h.mem_out.mpr (.inr h1) (h.mem_inn.mpr (.inl (.inr h2)))

theorem disjoint_sides : Disjoint (O₁ ∪ I₁) (O₂ ∪ I₂) := by
  refine disjoint_left.mpr fun x h1 h2 => ?_
  rw [mem_union] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact disjoint_left.mp h.outer h1 h2
  · exact h.mem_out.mpr (.inl h1) (h.mem_inn.mpr (.inl (.inr h2)))
  · exact h.mem_out.mpr (.inr h2) (h.mem_inn.mpr (.inl (.inl h1)))
  · exact disjoint_left.mp h.inner h1 h2

theorem notMem_sides {x : V} : x ∉ O₁ ∪ I₁ ∪ (O₂ ∪ I₂) ↔ x ∈ J := by
  have h1 := h.mem_out (x := x)
  have h2 := h.mem_inn (x := x)
  have h3 : x ∈ I₁ ∪ I₂ → x ∉ J := fun h4 => disjoint_left.mp h.rest h4
  rw [mem_union] at h3
  simp only [mem_union]
  tauto

/-- Words off `N` as pairs of words on `O₁` and `O₂`. -/
def eo (q : ℕ) : ((Nᶜ : Finset V) → Fin q) ≃ (O₁ → Fin q) × (O₂ → Fin q) :=
  (Reg.join (R := fun _ : V => Fin q) h.outer h.outer_union).symm

/-- Words on `N` as triples of words on the two strips and on the rest. -/
def ei (q : ℕ) : (N → Fin q) ≃ ((I₁ → Fin q) × (I₂ → Fin q)) × (J → Fin q) :=
  (Reg.join (R := fun _ : V => Fin q) h.rest h.inner_union).symm.trans
    ((Reg.join (R := fun _ : V => Fin q) h.inner rfl).symm.prodCongr (Equiv.refl _))

/-- The product of two operators on the two sides of a corridor, in the coordinates of the cut. -/
theorem cutMat_eq_twoSided {A B : Op V q} (hA : SupportedOn (O₁ ∪ I₁) A) (hB : SupportedOn (O₂ ∪ I₂) B) :
    cutMat N (A * B) = twoSided (h.eo q) (h.ei q) (partMat h.disjoint₁ A) (partMat h.disjoint₂ B) := by
  ext p r
  obtain ⟨i, rfl⟩ := (cutEquiv N).symm.surjective p
  obtain ⟨j, rfl⟩ := (cutEquiv N).symm.surjective r
  have e1 : twoSided (h.eo q) (h.ei q) (partMat h.disjoint₁ A) (partMat h.disjoint₂ B)
      ((cutEquiv N).symm i) ((cutEquiv N).symm j) =
      partMat h.disjoint₁ A (O₁.restrict i, I₁.restrict i) (O₁.restrict j, I₁.restrict j) *
        partMat h.disjoint₂ B (O₂.restrict i, I₂.restrict i) (O₂.restrict j, I₂.restrict j) *
        (1 : Matrix (J → Fin q) (J → Fin q) ℂ) (J.restrict i) (J.restrict j) := rfl
  have e2 : AgreeOff (O₁ ∪ I₁ ∪ (O₂ ∪ I₂)) i j ↔ J.restrict i = J.restrict j := by
    rw [← agreeOn_iff_restrict]
    exact forall_congr' fun x => by rw [h.notMem_sides]
  rw [e1, partMat_apply, partMat_apply, cutMat, submatrix_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, mul_apply_of_disjoint hA hB h.disjoint_sides, one_apply, mul_ite, mul_one,
    mul_zero]
  exact if_congr e2 rfl rfl

/-- A Hamiltonian on two arms of the inside, in the coordinates of the strips. The arms are `I₁ ∪ κ₁` and
`I₂ ∪ κ₂`, where `κ₁` and `κ₂` divide the rest `J` of the inside. -/
theorem restrict_eq_onArms [NeZero q] (hκ : Disjoint κ₁ κ₂) (hJ : κ₁ ∪ κ₂ = J) (d₁ : Disjoint I₁ κ₁)
    (d₂ : Disjoint I₂ κ₂) {K₁ K₂ : Op V q} (h₁ : SupportedOn (I₁ ∪ κ₁) K₁) (h₂ : SupportedOn (I₂ ∪ κ₂) K₂) :
    restrict N (K₁ + K₂) = onArms (h.ei q) (Reg.join (R := fun _ : V => Fin q) hκ hJ).symm
      (partMat d₁ K₁) (partMat d₂ K₂) := by
  have hJ' : ∀ {x}, x ∈ J ↔ x ∈ κ₁ ∨ x ∈ κ₂ := by rw [← hJ]; exact mem_union
  have s₁ : I₁ ∪ κ₁ ⊆ N := fun x hx => h.mem_inn.mpr <| (mem_union.mp hx).elim (fun h1 => .inl (.inl h1))
    fun h1 => .inr (hJ'.mpr (.inl h1))
  have s₂ : I₂ ∪ κ₂ ⊆ N := fun x hx => h.mem_inn.mpr <| (mem_union.mp hx).elim (fun h1 => .inl (.inr h1))
    fun h1 => .inr (hJ'.mpr (.inr h1))
  ext y y'
  -- two words on `V` that agree off `N`
  set i : Word V q := split N (y, fun _ => 0) with hi
  set j : Word V q := split N (y', fun _ => 0) with hj
  have hij : AgreeOff N i j := agreeOff_split.mpr rfl
  have ei : N.restrict i = y := restrict_split
  have ej : N.restrict j = y' := restrict_split
  have e0 : ∀ {K : Op V q}, SupportedOn N K → restrict N K y y' = K i j := fun hK => by
    rw [apply_of_supportedOn hK, if_pos hij, ei, ej]
  have e1 : onArms (h.ei q) (Reg.join (R := fun _ : V => Fin q) hκ hJ).symm (partMat d₁ K₁) (partMat d₂ K₂)
      (N.restrict i) (N.restrict j) =
      partMat d₁ K₁ (I₁.restrict i, κ₁.restrict i) (I₁.restrict j, κ₁.restrict j) *
        (1 : Matrix ((I₂ → Fin q) × (κ₂ → Fin q)) ((I₂ → Fin q) × (κ₂ → Fin q)) ℂ)
          (I₂.restrict i, κ₂.restrict i) (I₂.restrict j, κ₂.restrict j) +
      (1 : Matrix ((I₁ → Fin q) × (κ₁ → Fin q)) ((I₁ → Fin q) × (κ₁ → Fin q)) ℂ)
          (I₁.restrict i, κ₁.restrict i) (I₁.restrict j, κ₁.restrict j) *
        partMat d₂ K₂ (I₂.restrict i, κ₂.restrict i) (I₂.restrict j, κ₂.restrict j) := rfl
  have a₁ : AgreeOff (I₁ ∪ κ₁) i j ↔
      (I₂.restrict i, κ₂.restrict i) = (I₂.restrict j, κ₂.restrict j) := by
    rw [Prod.mk.injEq, ← agreeOn_iff_restrict, ← agreeOn_iff_restrict]
    constructor
    · refine fun h1 => ⟨fun x hx => h1 x fun h2 => ?_, fun x hx => h1 x fun h2 => ?_⟩
      · rcases mem_union.mp h2 with h3 | h3
        · exact disjoint_left.mp h.inner h3 hx
        · exact disjoint_left.mp h.rest (mem_union_right _ hx) (hJ'.mpr (.inl h3))
      · rcases mem_union.mp h2 with h3 | h3
        · exact disjoint_left.mp h.rest (mem_union_left _ h3) (hJ'.mpr (.inr hx))
        · exact disjoint_left.mp hκ h3 hx
    · rintro ⟨h1, h2⟩ x hx
      rw [mem_union, not_or] at hx
      by_cases hN : x ∈ N
      · rcases h.mem_inn.mp hN with (h3 | h3) | h3
        · exact absurd h3 hx.1
        · exact h1 x h3
        · exact (hJ'.mp h3).elim (fun h4 => absurd h4 hx.2) (h2 x)
      · exact hij x hN
  have a₂ : AgreeOff (I₂ ∪ κ₂) i j ↔
      (I₁.restrict i, κ₁.restrict i) = (I₁.restrict j, κ₁.restrict j) := by
    rw [Prod.mk.injEq, ← agreeOn_iff_restrict, ← agreeOn_iff_restrict]
    constructor
    · refine fun h1 => ⟨fun x hx => h1 x fun h2 => ?_, fun x hx => h1 x fun h2 => ?_⟩
      · rcases mem_union.mp h2 with h3 | h3
        · exact disjoint_left.mp h.inner hx h3
        · exact disjoint_left.mp h.rest (mem_union_left _ hx) (hJ'.mpr (.inr h3))
      · rcases mem_union.mp h2 with h3 | h3
        · exact disjoint_left.mp h.rest (mem_union_right _ h3) (hJ'.mpr (.inl hx))
        · exact disjoint_left.mp hκ hx h3
    · rintro ⟨h1, h2⟩ x hx
      rw [mem_union, not_or] at hx
      by_cases hN : x ∈ N
      · rcases h.mem_inn.mp hN with (h3 | h3) | h3
        · exact h1 x h3
        · exact absurd h3 hx.1
        · exact (hJ'.mp h3).elim (h2 x) (fun h4 => absurd h4 hx.2)
      · exact hij x hN
  rw [ei, ej] at e1
  rw [e1, map_add, Matrix.add_apply, e0 (h₁.mono s₁), e0 (h₂.mono s₂), apply_of_supportedOn h₁,
    apply_of_supportedOn h₂, partMat_apply, partMat_apply, one_apply, one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul]
  exact congrArg₂ (· + ·) (if_congr a₁ rfl rfl) (if_congr a₂ rfl rfl)

/-- A product on the two parts of the outside, as an operator on the spins. -/
theorem embed_kronecker [NeZero q] (P₁ : Matrix (O₁ → Fin q) (O₁ → Fin q) ℂ)
    (P₂ : Matrix (O₂ → Fin q) (O₂ → Fin q) ℂ) :
    embed Nᶜ ((P₁ ⊗ₖ P₂).submatrix (h.eo q) (h.eo q)) = embed O₁ P₁ * embed O₂ P₂ := by
  ext i j
  rw [mul_apply_of_disjoint (supportedOn_embed O₁ P₁) (supportedOn_embed O₂ P₂) h.outer, restrict_embed,
    restrict_embed, h.outer_union]
  rfl

end Strips

end OrderOnSpins

/-! ### The corridor -/

/-- **Separate fields**, Section 16.4. The operator `K` on the inside `N` of a corridor is a sum of two
operators on disjoint arms. The arms contain the inside parts of the regions `Z₁` and `Z₂` near the two
sides. -/
def OnTwoArms (N Z₁ Z₂ : Finset V) (K : Op V q) : Prop :=
  ∃ (A₁ A₂ : Finset V) (K₁ K₂ : Op V q), A₁ ⊆ N ∧ A₂ ⊆ N ∧ Disjoint A₁ A₂ ∧ Z₁ ∩ N ⊆ A₁ ∧ Z₂ ∩ N ⊆ A₂ ∧
    SupportedOn A₁ K₁ ∧ SupportedOn A₂ K₂ ∧ K = K₁ + K₂

theorem OnTwoArms.supportedOn {N Z₁ Z₂ : Finset V} {K : Op V q} (h : OnTwoArms N Z₁ Z₂ K) :
    SupportedOn N K := by
  obtain ⟨A₁, A₂, K₁, K₂, h₁, h₂, -, -, -, s₁, s₂, rfl⟩ := h
  exact (s₁.mono h₁).add (s₂.mono h₂)

/-- A sum of terms is a Hamiltonian on two arms if every term acts on one of the arms. -/
theorem OnTwoArms.of_terms {I : Type*} {E : Finset I} {h : I → Op V q} {N Z₁ Z₂ A₁ A₂ : Finset V}
    (h₁ : A₁ ⊆ N) (h₂ : A₂ ⊆ N) (hd : Disjoint A₁ A₂) (z₁ : Z₁ ∩ N ⊆ A₁) (z₂ : Z₂ ∩ N ⊆ A₂)
    (hs : ∀ a ∈ E, SupportedOn A₁ (h a) ∨ SupportedOn A₂ (h a)) : OnTwoArms N Z₁ Z₂ (∑ a ∈ E, h a) := by
  classical
  refine ⟨A₁, A₂, ∑ a ∈ E with SupportedOn A₁ (h a), h a, ∑ a ∈ E with ¬ SupportedOn A₁ (h a), h a, h₁, h₂,
    hd, z₁, z₂, SupportedOn.sum fun a ha => (mem_filter.mp ha).2, SupportedOn.sum fun a ha => ?_,
    (sum_filter_add_sum_filter_not E _ h).symm⟩
  obtain ⟨h3, h4⟩ := mem_filter.mp ha
  exact (hs a h3).resolve_left h4

namespace OrderOnSpins
variable {N Z₁ Z₂ : Finset V}

/-- The strips for a gate on `Z₁` and a gate on `Z₂`. The outside sites off `Z₁` and `Z₂` belong to the first
part. -/
theorem strips (N : Finset V) (hd : Disjoint Z₁ Z₂) :
    Strips N (Nᶜ \ Z₂) (Z₂ \ N) (Z₁ ∩ N) (Z₂ ∩ N) (N \ (Z₁ ∪ Z₂)) where
  outer := disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
  outer_union := by
    ext x; simp only [mem_union, mem_sdiff, mem_compl]; tauto
  inner := hd.mono inter_subset_left inter_subset_left
  rest := disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 <|
    union_subset_union inter_subset_left inter_subset_left h1
  inner_union := by
    ext x; simp only [mem_union, mem_sdiff, mem_inter]; tauto

theorem subset_side₁ (hd : Disjoint Z₁ Z₂) : Z₁ ⊆ Nᶜ \ Z₂ ∪ Z₁ ∩ N := fun x hx => by
  have h := disjoint_left.mp hd hx
  simp only [mem_union, mem_sdiff, mem_inter, mem_compl]; tauto

omit [Fintype V] in
theorem subset_side₂ : Z₂ ⊆ Z₂ \ N ∪ Z₂ ∩ N := fun x hx => by
  simp only [mem_union, mem_sdiff, mem_inter]; tauto

/-- **The marginal in Section 16.4.** For a Hamiltonian on two arms the reduction of `e^{-K}` to the two
inside strips is a positive product. -/
theorem posProductSum_of_arms [NeZero q] (hd : Disjoint Z₁ Z₂) {K : Op V q} (hK : K.IsHermitian)
    (hA : OnTwoArms N Z₁ Z₂ K) :
    PosProductSum (stripMarginal ((strips N hd).ei q) (NormedSpace.exp (-restrict N K))) := by
  obtain ⟨A₁, A₂, K₁, K₂, h₁, h₂, hA, z₁, z₂, s₁, s₂, e⟩ := hA
  -- the two parts can be chosen Hermitian
  have e' : K = Transport.hermPart K₁ + Transport.hermPart K₂ := by
    rw [← Transport.hermPart_add, ← e, Transport.hermPart_eq_self hK]
  have hA' : ∀ x, x ∈ A₁ → x ∉ A₂ := fun _ h3 => disjoint_left.mp hA h3
  have hκ : Disjoint (A₁ \ Z₁) ((N \ A₁) \ Z₂) := disjoint_left.mpr fun x h3 h4 =>
    (mem_sdiff.mp (mem_sdiff.mp h4).1).2 (mem_sdiff.mp h3).1
  have hJ : A₁ \ Z₁ ∪ (N \ A₁) \ Z₂ = N \ (Z₁ ∪ Z₂) := by
    ext x
    have b1 := @h₁ x
    have b2 := fun h3 h4 => z₁ (mem_inter.mpr ⟨h3, h4⟩ : x ∈ Z₁ ∩ N)
    have b3 := fun h3 h4 => z₂ (mem_inter.mpr ⟨h3, h4⟩ : x ∈ Z₂ ∩ N)
    have b4 := hA' x
    simp only [mem_union, mem_sdiff]; tauto
  have d₁ : Disjoint (Z₁ ∩ N) (A₁ \ Z₁) := disjoint_left.mpr fun x h3 h4 =>
    (mem_sdiff.mp h4).2 (mem_inter.mp h3).1
  have d₂ : Disjoint (Z₂ ∩ N) ((N \ A₁) \ Z₂) := disjoint_left.mpr fun x h3 h4 =>
    (mem_sdiff.mp h4).2 (mem_inter.mp h3).1
  have t₁ : SupportedOn (Z₁ ∩ N ∪ A₁ \ Z₁) (Transport.hermPart K₁) :=
    (Transport.supportedOn_hermPart s₁).mono fun x hx => by
      have b1 := h₁ hx
      simp only [mem_union, mem_sdiff, mem_inter]; tauto
  have t₂ : SupportedOn (Z₂ ∩ N ∪ (N \ A₁) \ Z₂) (Transport.hermPart K₂) :=
    (Transport.supportedOn_hermPart s₂).mono fun x hx => by
      have b1 := h₂ hx
      have b2 := fun h3 => hA' x h3 hx
      simp only [mem_union, mem_sdiff, mem_inter]; tauto
  rw [e', (strips N hd).restrict_eq_onArms hκ hJ d₁ d₂ t₁ t₂]
  exact posProductSum_onArms _ (partMat_isHermitian d₁ (Transport.hermPart_isHermitian K₁))
    (partMat_isHermitian d₂ (Transport.hermPart_isHermitian K₂))

end OrderOnSpins

section Corridor
variable [NeZero q] {Θ : Type*} {N Y : Finset V} {G G₁ G₂ : Gate V q} {K M : Op V q} {Kf : Θ → Op V q}
  {Λ ε₀ T ε c₀ δ : ℝ}

/-- **Section 16.4: the relative order at a corridor**, Eq. (222) for the second cuts. The corridor is the
inside `N` of a cut. The gate at the cut is a product `G₁ G₂` of gates with disjoint supports on the two
sides. The amplitude `M` is regular for `K`. The Hamiltonians `Kf θ` with separate fields act on two disjoint
arms, and the changes `Kf θ - K` satisfy the estimate (q1). If the comparison of pressures passes from the
`Kf θ` to `K` with the loss `c₀`, then a positive combination of products on the two outside strips
`G₁.supp \ N` and `G₂.supp \ N` agrees with the weight of the corridor in relative order. -/
theorem order_corridor (h : QuietCut N Y G K Λ ε₀ T) (hG : G.op = G₁.op * G₂.op)
    (hd : Disjoint G₁.supp G₂.supp) (hKf : ∀ θ, (Kf θ).IsHermitian)
    (hA : ∀ θ, OnTwoArms N G₁.supp G₂.supp (Kf θ))
    (hq : ∀ θ s, |s| ≤ T → ‖G.inv * evo K s (Kf θ - K) * G.op - evo K s (Kf θ - K)‖ ≤ ε₀)
    (hM : CutRegular N G K ε M) (hP : PressureComparison (N \ Y) K Kf (2 * Λ) c₀)
    (hδ : cutOrderErr c₀ ε ε₀ Λ T ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (P₁ P₂ : Fin n → Op V q), (∀ j, 0 ≤ a j) ∧
      (∀ j, (P₁ j).PosSemidef ∧ SupportedOn (G₁.supp \ N) (P₁ j)) ∧
      (∀ j, (P₂ j).PosSemidef ∧ SupportedOn (G₂.supp \ N) (P₂ j)) ∧
      RelOrder δ (∑ j, (a j : ℂ) • (P₁ j * P₂ j)) (cutWeight N G M) := by
  have hΛ := cost_nonneg h.cost
  have hc₀ := hP.nonneg (by linarith)
  have hε := hM.nonneg
  have hε₁ := moveErr_pos h
  rw [cutOrderErr] at hδ
  have hKN := fun θ => (hA θ).supportedOn
  have hS := strips N hd
  have g₁ : SupportedOn (Nᶜ \ G₂.supp ∪ G₁.supp ∩ N) G₁.op := G₁.supp_op.mono (subset_side₁ hd)
  have g₂ : SupportedOn (G₂.supp \ N ∪ G₂.supp ∩ N) G₂.op := G₂.supp_op.mono subset_side₂
  obtain ⟨n, a, P₁, P₂, ha, hP₁, hP₂, r1, r2⟩ := order_of_fields (G := cutMat N G.op) (Λ := Λ)
    (c₀ := 2 * (ε + 2 * cutMoveErr ε₀ Λ T) + c₀) (ε := ε + 2 * cutMoveErr ε₀ Λ T) (K := restrict N K)
    (M := restrict N M) (Kf := fun θ => restrict N (Kf θ))
    (Bc := fun ζ => restrict N (localCorrection N Y G K ζ))
    (eo := hS.eo q) (ei := hS.ei q) (G₁ := partMat hS.disjoint₁ G₁.op) (G₂ := partMat hS.disjoint₂ G₂.op)
    (by rw [hG]; exact hS.cutMat_eq_twoSided g₁ g₂)
    (isUnit_partMat _ g₁ (isUnit_of_mul G₁.op_inv)) (isUnit_partMat _ g₂ (isUnit_of_mul G₂.op_inv))
    ((norm_cutMat N _).trans_le h.cost.1) (by rw [cutMat_op_inv, norm_cutMat]; exact h.cost.2) (by linarith)
    (restrict_hermitian N h.herm) ((hM.mono (by linarith)).regularFor h.supp)
    (fun θ => restrict_hermitian N (hKf θ)) (fun θ => posProductSum_of_arms hd (hKf θ) (hA θ))
    (fun ζ hζ => restrict_hermitian N (localCorrection_isHermitian Y G h.herm hζ))
    (fun ζ hζ => (norm_correction_sub_local_le h hζ).trans (by linarith))
    (fun ζ hζ θ => (norm_correction_sub_local_le' h (hKf θ) (hKN θ) (hq θ) hζ).trans (by linarith))
    (fun ζ₁ ζ₂ h₁ h₂ t₁ t₂ _ _ hc => by
      rw [← sub_sub]; exact comparison_on_words hP h hKf hKN h₁ h₂ hc)
  have hN₀ := hM.supportedOn h.supp
  -- the outside sites away from the gates are averaged out
  set R := (Nᶜ \ G₂.supp) \ G₁.supp with hR
  have hQ : expect R (cutWeight N G M) = cutWeight N G M := by
    refine expect_eq_self ((supportedOn_cutWeight (Z := G₁.supp ∪ G₂.supp) hN₀ ?_).mono fun x hx => ?_)
    · rw [hG]
      exact (G₁.supp_op.mono subset_union_left).mul (G₂.supp_op.mono subset_union_right)
    · simp only [hR, mem_compl, mem_sdiff, mem_union] at hx ⊢; tauto
  have es : expect R (embed Nᶜ (∑ j, (a j : ℂ) • (P₁ j ⊗ₖ P₂ j).submatrix (hS.eo q) (hS.eo q))) =
      ∑ j, (a j : ℂ) • (expect R (embed (Nᶜ \ G₂.supp) (P₁ j)) * embed (G₂.supp \ N) (P₂ j)) := by
    rw [map_sum, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, hS.embed_kronecker, expect_mul_right]
    refine (supportedOn_embed _ _).mono fun x hx => ?_
    simp only [hR, mem_compl, mem_sdiff] at hx ⊢; tauto
  have q1 := expect_posSemidef R (embed_posSemidef r1)
  have q2 := expect_posSemidef R (embed_posSemidef r2)
  rw [map_sub, map_sub, map_smul, map_smul, es, embed_outsideWeight hN₀, hQ, ← Matrix.le_iff] at q1 q2
  refine ⟨n, a, fun j => expect R (embed (Nᶜ \ G₂.supp) (P₁ j)), fun j => embed (G₂.supp \ N) (P₂ j), ha,
    fun j => ⟨expect_posSemidef R (embed_posSemidef (hP₁ j).psd), ?_⟩,
    fun j => ⟨embed_posSemidef (hP₂ j).psd, supportedOn_embed _ _⟩,
    relOrder_of_half (cutWeight_posDef hN₀ (hM.isUnit h.supp (by linarith))) (by linarith) (by linarith)
      hδ1 q1 q2⟩
  refine ((supportedOn_embed (Nᶜ \ G₂.supp) (P₁ j)).expect R).mono fun x hx => ?_
  simp only [hR, mem_compl, mem_sdiff] at hx ⊢; tauto

end Corridor

/-! ### The estimates for the evolutions, term by term -/

namespace OrderOnSpins

/-- A Weyl operator on `Y` as a product over the sites. -/
theorem weyl_eq_prodDens {Y : Finset V} (w : Y → Fin q × Fin q) :
    weyl w = Transport.prodDens Y fun x => if h : x ∈ Y then siteWeyl (w ⟨x, h⟩) else 1 := by
  ext i j
  rw [Transport.prodDens_apply, weyl, embed_apply]
  refine if_congr Iff.rfl ?_ rfl
  rw [weylAll, productOp_apply, ← prod_coe_sort Y]
  exact prod_congr rfl fun x _ => by rw [dif_pos x.2]; rfl

/-- The conjugation by a product of one-site unitaries does not enlarge a support. -/
theorem supportedOn_weyl_conj {Y Z : Finset V} {A : Op V q} (hA : SupportedOn Z A) (w : Y → Fin q × Fin q) :
    SupportedOn Z ((weyl w)ᴴ * A * weyl w) := by
  set ξ : V → Matrix (Fin q) (Fin q) ℂ := fun x => if h : x ∈ Y then siteWeyl (w ⟨x, h⟩) else 1 with hξ
  set W₁ : Op V q := Transport.prodDens (Y ∩ Z) ξ
  set W₂ : Op V q := Transport.prodDens (Y \ Z) ξ
  have e : weyl w = W₁ * W₂ := by
    rw [weyl_eq_prodDens, Transport.prodDens_mul_prodDens
      (disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2), union_comm,
      sdiff_union_inter]
  have h₁ : SupportedOn Z W₁ := (Transport.supportedOn_prodDens _ ξ).mono inter_subset_right
  have h₂ : SupportedOn (Y \ Z) W₂ := Transport.supportedOn_prodDens _ ξ
  have hu : W₂ᴴ * W₂ = 1 := by
    refine (Unitary.mem_iff.mp (productOp_mem_unitary fun x => ?_)).1
    by_cases hx : x ∈ Y \ Z
    · rw [if_pos hx, hξ]
      beta_reduce
      rw [dif_pos (mem_sdiff.mp hx).1]
      exact siteWeyl_mem_unitary _
    · rw [if_neg hx]; exact one_mem _
  have h₃ : SupportedOn Z (W₁ᴴ * A * W₁) := (h₁.conjTranspose.mul hA).mul h₁
  have h₄ := h₃.mul_comm h₂ (disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 h1)
  have e' : (weyl w)ᴴ * A * weyl w = W₁ᴴ * A * W₁ := by
    calc _ = W₂ᴴ * ((W₁ᴴ * A * W₁) * W₂) := by rw [e, conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = W₂ᴴ * W₂ * (W₁ᴴ * A * W₁) := by rw [h₄, ← Matrix.mul_assoc]
      _ = _ := by rw [hu, Matrix.one_mul]
  rw [e']
  exact h₃

end OrderOnSpins

namespace QuietCut
variable {I : Type*} {E : Finset I} {G : Gate V q} {K : Op V q} {Y : Finset V} {h : I → Op V q}
  {Sp : I → Finset V} {T ε₀ : ℝ}

/-- **The estimate (q1) from single terms.** The similarity by a gate moves the evolution of a sum by at most
the sum of the errors for the terms. This is used with the terms of `K ξ - K₀`. -/
theorem sum_of_terms {X : I → Op V q} {ε : I → ℝ} (hε : ∑ a ∈ E, ε a ≤ ε₀)
    (hq : ∀ a ∈ E, ∀ s, |s| ≤ T → ‖G.inv * evo K s (X a) * G.op - evo K s (X a)‖ ≤ ε a)
    (s : ℝ) (hs : |s| ≤ T) :
    ‖G.inv * evo K s (∑ a ∈ E, X a) * G.op - evo K s (∑ a ∈ E, X a)‖ ≤ ε₀ := by
  rw [evo_sum, Matrix.mul_sum, Matrix.sum_mul, ← sum_sub_distrib]
  exact (norm_sum_le_of_le _ fun a ha => hq a ha s hs).trans hε

/-- The same with the error `ε₀ / n` for each of the `n` terms. -/
theorem sum_of_card {X : I → Op V q} (hε : 0 ≤ ε₀)
    (hq : ∀ a ∈ E, ∀ s, |s| ≤ T → ‖G.inv * evo K s (X a) * G.op - evo K s (X a)‖ ≤ ε₀ / #E)
    (s : ℝ) (hs : |s| ≤ T) :
    ‖G.inv * evo K s (∑ a ∈ E, X a) * G.op - evo K s (∑ a ∈ E, X a)‖ ≤ ε₀ := by
  refine sum_of_terms ?_ hq s hs
  rw [sum_const, nsmul_eq_mul]
  rcases eq_or_ne (#E : ℝ) 0 with h0 | h0
  · rw [h0, zero_mul]; exact hε
  · exact (mul_div_cancel₀ ε₀ h0).le

/-- A conjugation by a unitary on `Y` changes only the terms that meet `Y`. -/
theorem conj_sum_sub (hs : ∀ a ∈ E, SupportedOn (Sp a) (h a)) {W : Op V q} (hW : W ∈ unitary (Op V q))
    (hWY : SupportedOn Y W) : Wᴴ * (∑ a ∈ E, h a) * W - ∑ a ∈ E, h a =
      ∑ a ∈ E with ¬ Disjoint (Sp a) Y, (Wᴴ * h a * W - h a) := by
  rw [sum_filter, Matrix.mul_sum, Matrix.sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun a ha => ?_
  by_cases h1 : Disjoint (Sp a) Y
  · have h2 : Wᴴ * W = 1 := (Unitary.mem_iff.mp hW).1
    rw [if_neg (not_not.mpr h1), Matrix.mul_assoc, (hs a ha).mul_comm hWY h1, ← Matrix.mul_assoc, h2,
      Matrix.one_mul, sub_self]
  · rw [if_pos h1]

/-- **The estimate (q2) from single terms.** Let `K = ∑ h a`. Only the terms that meet `Y` change under the
conjugation by a Weyl operator on `Y`. It suffices that the similarity moves the evolution of every
change `W† h a W - h a` by at most `ε a`, where the sum of these `ε a` is at most `ε₀`. -/
theorem quiet_of_terms (hK : K = ∑ a ∈ E, h a) (hs : ∀ a ∈ E, SupportedOn (Sp a) (h a)) {ε : I → ℝ}
    (hε : ∑ a ∈ E with ¬ Disjoint (Sp a) Y, ε a ≤ ε₀)
    (hq : ∀ a ∈ E, ¬ Disjoint (Sp a) Y → ∀ (w : Y → Fin q × Fin q) (s : ℝ), |s| ≤ T →
      ‖G.inv * evo K s ((weyl w)ᴴ * h a * weyl w - h a) * G.op -
        evo K s ((weyl w)ᴴ * h a * weyl w - h a)‖ ≤ ε a)
    (w : Y → Fin q × Fin q) (s : ℝ) (hsT : |s| ≤ T) :
    ‖G.inv * evo K s ((weyl w)ᴴ * K * weyl w - K) * G.op - evo K s ((weyl w)ᴴ * K * weyl w - K)‖ ≤ ε₀ := by
  have e := conj_sum_sub hs (weyl_mem_unitary w) (supportedOn_weyl w)
  rw [← hK] at e
  rw [e]
  refine sum_of_terms hε (fun a ha => ?_) s hsT
  obtain ⟨h1, h2⟩ := mem_filter.mp ha
  exact hq a h1 h2 w

/-- The same with the error `ε₀ / n` for each of the `n` terms that meet `Y`. -/
theorem quiet_of_card (hK : K = ∑ a ∈ E, h a) (hs : ∀ a ∈ E, SupportedOn (Sp a) (h a)) (hε : 0 ≤ ε₀)
    (hq : ∀ a ∈ E, ¬ Disjoint (Sp a) Y → ∀ (w : Y → Fin q × Fin q) (s : ℝ), |s| ≤ T →
      ‖G.inv * evo K s ((weyl w)ᴴ * h a * weyl w - h a) * G.op -
        evo K s ((weyl w)ᴴ * h a * weyl w - h a)‖ ≤ ε₀ / #{a ∈ E | ¬ Disjoint (Sp a) Y})
    (w : Y → Fin q × Fin q) (s : ℝ) (hsT : |s| ≤ T) :
    ‖G.inv * evo K s ((weyl w)ᴴ * K * weyl w - K) * G.op - evo K s ((weyl w)ᴴ * K * weyl w - K)‖ ≤ ε₀ := by
  have e := conj_sum_sub hs (weyl_mem_unitary w) (supportedOn_weyl w)
  rw [← hK] at e
  rw [e]
  refine sum_of_card hε (fun a ha => ?_) s hsT
  obtain ⟨h1, h2⟩ := mem_filter.mp ha
  exact hq a h1 h2 w

/-- **The estimate (q2) from the evolution of local operators.** The changes `W† h a W - h a` act on the
support of `h a` and have norm at most `2 ‖h a‖`. So it suffices to have an estimate for all operators with
these two properties. -/
theorem quiet_of_local (hK : K = ∑ a ∈ E, h a) (hs : ∀ a ∈ E, SupportedOn (Sp a) (h a)) {ε : I → ℝ}
    (hε : ∑ a ∈ E with ¬ Disjoint (Sp a) Y, ε a ≤ ε₀)
    (hq : ∀ a ∈ E, ¬ Disjoint (Sp a) Y → ∀ X : Op V q, SupportedOn (Sp a) X → ‖X‖ ≤ 2 * ‖h a‖ →
      ∀ s, |s| ≤ T → ‖G.inv * evo K s X * G.op - evo K s X‖ ≤ ε a)
    (w : Y → Fin q × Fin q) (s : ℝ) (hsT : |s| ≤ T) :
    ‖G.inv * evo K s ((weyl w)ᴴ * K * weyl w - K) * G.op - evo K s ((weyl w)ᴴ * K * weyl w - K)‖ ≤ ε₀ := by
  refine quiet_of_terms hK hs hε (fun a ha h1 w => hq a ha h1 _
    ((supportedOn_weyl_conj (hs a ha) w).sub (hs a ha)) ?_) w s hsT
  have h2 : ‖(weyl w)ᴴ * h a * weyl w‖ = ‖h a‖ := by
    rw [CStarRing.norm_mul_mem_unitary _ (weyl_mem_unitary w)]
    exact CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (weyl_mem_unitary w))
  linarith [norm_sub_le ((weyl w)ᴴ * h a * weyl w) (h a)]

end QuietCut

end GibbsDepth
