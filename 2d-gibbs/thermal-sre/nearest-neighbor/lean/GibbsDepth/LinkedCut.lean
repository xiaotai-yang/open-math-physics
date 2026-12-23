import GibbsDepth.LinkedCutAux

/-!
# Proposition 10 for a cut around a region of spins

The inside of the cut is a region `N` of the spins `V`. An operator is outside if it is supported on `Nᶜ` and
inside if it is supported on `N`. The theorem `linked_cut` is Proposition 10 of the paper, with its use in
Section 11.4, for operators on the spins. The matrix work is done in `LinkedOperations.lean`. Here the
hypotheses are supports, norms and a short list of locality estimates for real-time evolutions.

**The data**, `LinkedCut`. There are three nested regions: a narrow band `P₀` around the cut, a wide band `P`,
and a region `W` for everything near the cut.

* `Kn` is the Hamiltonian of the narrow band, `Kz` that of the rest of the wide band, and `X` consists of the
  terms across the edges of `P₀`. None of them has an interaction across the cut. `C.K = Kn + Kz + X` is the
  Hamiltonian of the band with the cut open, and in `C.K₀ = Kn + Kz` the edges of `P₀` are open as well.
* `G` is the ratio at the cut. It acts on both sides, inside `P₀`. `Gs` is the ratio at the outer edges of
  `P`, a product of an outside and an inside gate off `P₀`.
* The amplitude after the cut is `C.R = Lo M`, and Eq. (297) reads `R = U e^{-K/2} Lx E Gs`. The unitary `U`,
  which is `V` in the paper, and the relative error `E` act on `W`. The exterior amplitude `Lx` acts off `P`.
  It may overlap with `U` and `Gs` and need not commute with them. `factor_of_outer_cut` derives this form
  from a second cut at the outer edges of `P`.
* `C.Q` is the outside weight `Tr_N[M† M G G†] / τ` and `C.m = M M† / τ` is the normalized inside density.

**The estimates**, `LinkedCut.Estimates C ε Λ Λ' T`. For the crossing terms `X`, evolved with `K₀` up to the
time `T`, the similarities by `G`, `Gs G` and `Gs` are nearly trivial (`EvoQuiet`), and the evolution is
close to operators away from `G` (`EvoLocal`). The errors of the regular amplitudes on the band and on the
inside are small after the similarities.

**The conclusion**, `LinkedCut.Linked C T D κ η Λ`. The gates `T`, `D` and `κ = √Q D⁻¹` on `W` satisfy
`T R √Q = R G D` and `T R κ = R G` exactly. Up to the relative error `η` the product `κ κ†` is the weight `Q`,
and `T` is an isometry on the average over `m`. The error `η = linkedErr ε Λ Λ' T` is explicit.

**Which similarities enter Lemma 18.** The two polar unitaries of Eq. (293) belong to the tests `√(G G†)` and
`√Q`. For both of them only the similarity by `G` is used, because the approximating operators in `EvoLocal`
are Hermitian. If they are not, `EvoLocal.of_two_similarities` needs the similarities by `G` and by `(G†)⁻¹`.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace GibbsDepth

open PolarLog EvoAux LinkedOperations Insertion LinkedCutAux

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-! ### Operators and gates on the two sides of a cut -/

/-- An operator on each side of a cut around `N`: `out` acts on the sites of `Z` off `N`, and `inn` on the
sites of `Z` in `N`. -/
structure TwoSided (N Z : Finset V) (q : ℕ) where
  /-- The outside part. -/
  out : Op V q
  /-- The inside part. -/
  inn : Op V q
  supp_out : SupportedOn (Z \ N) out
  supp_inn : SupportedOn (Z ∩ N) inn

namespace TwoSided
variable {N Z : Finset V} (A : TwoSided N Z q)

/-- A Hamiltonian without interaction across the cut, `A_o + A_i`. -/
def sum : Op V q := A.out + A.inn

/-- A product operator, `A_o A_i`. -/
def prod : Op V q := A.out * A.inn

/-- Both parts are Hermitian. -/
def IsHermitian : Prop := A.out.IsHermitian ∧ A.inn.IsHermitian

/-- Both parts are unitary. -/
def IsUnitary : Prop := A.out ∈ unitary (Op V q) ∧ A.inn ∈ unitary (Op V q)

theorem out_compl : SupportedOn Nᶜ A.out := A.supp_out.mono fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2

omit [Fintype V] in
theorem inn_inside : SupportedOn N A.inn := A.supp_inn.mono inter_subset_right

theorem supportedOn_sum : SupportedOn Z A.sum :=
  (A.supp_out.mono sdiff_subset).add (A.supp_inn.mono inter_subset_left)

theorem supportedOn_prod : SupportedOn Z A.prod :=
  (A.supp_out.mono sdiff_subset).mul (A.supp_inn.mono inter_subset_left)

omit [Fintype V] in
variable {A} in
theorem IsHermitian.sum (h : A.IsHermitian) : A.sum.IsHermitian := h.1.add h.2

/-- The operator `A† B` with the parts `A_o† B_o` and `A_i† B_i`. -/
def adjMul (A B : TwoSided N Z q) : TwoSided N Z q where
  out := A.outᴴ * B.out
  inn := A.innᴴ * B.inn
  supp_out := A.supp_out.conjTranspose.mul B.supp_out
  supp_inn := A.supp_inn.conjTranspose.mul B.supp_inn

theorem adjMul_prod (A B : TwoSided N Z q) : (A.adjMul B).prod = A.prodᴴ * B.prod := by
  have h := (A.inn_inside.conjTranspose.mul_comm (A.out_compl.conjTranspose.mul B.out_compl)
    disjoint_compl_right)
  calc A.outᴴ * B.out * (A.innᴴ * B.inn) = (A.outᴴ * B.out * A.innᴴ) * B.inn := by
        simp only [Matrix.mul_assoc]
    _ = (A.innᴴ * (A.outᴴ * B.out)) * B.inn := by rw [h]
    _ = (A.out * A.inn)ᴴ * (B.out * B.inn) := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]

theorem IsUnitary.adjMul {A B : TwoSided N Z q} (hA : A.IsUnitary) (hB : B.IsUnitary) :
    (A.adjMul B).IsUnitary :=
  ⟨mul_mem (Unitary.star_mem hA.1) hB.1, mul_mem (Unitary.star_mem hA.2) hB.2⟩

theorem IsUnitary.prod {A : TwoSided N Z q} (hA : A.IsUnitary) : A.prod ∈ unitary (Op V q) :=
  mul_mem hA.1 hA.2

end TwoSided

/-- A gate on each side of a cut around `N`, with supports in `Z`. -/
structure TwoGates (N Z : Finset V) (q : ℕ) where
  /-- The outside gate. -/
  out : Gate V q
  /-- The inside gate. -/
  inn : Gate V q
  supp_out : out.supp ⊆ Z \ N
  supp_inn : inn.supp ⊆ Z ∩ N

namespace TwoGates
variable {N Z : Finset V} (A : TwoGates N Z q)

/-- The product of the two gates, `A_o A_i` with the inverse `A_i⁻¹ A_o⁻¹` and the declared support `Z`. -/
def gate : Gate V q := (A.out.mul A.inn).widen Z
  (union_subset (A.supp_out.trans sdiff_subset) (A.supp_inn.trans inter_subset_left))

theorem gate_op : A.gate.op = A.out.op * A.inn.op := rfl
theorem gate_inv : A.gate.inv = A.inn.inv * A.out.inv := rfl
theorem gate_supp : A.gate.supp = Z := rfl

theorem out_compl : SupportedOn Nᶜ A.out.op := A.out.supp_op.mono fun _ hx =>
  mem_compl.mpr (mem_sdiff.mp (A.supp_out hx)).2

theorem inn_inside : SupportedOn N A.inn.op := A.inn.supp_op.mono fun _ hx =>
  (mem_inter.mp (A.supp_inn hx)).2

variable {A} in
/-- The product acts on every region that contains both supports, also if the declared support is larger. -/
theorem supportedOn_gate {Z' : Finset V} (h₁ : A.out.supp ⊆ Z') (h₂ : A.inn.supp ⊆ Z') :
    SupportedOn Z' A.gate.op := (A.out.supp_op.mono h₁).mul (A.inn.supp_op.mono h₂)

end TwoGates

/-! ### Similarities by gates, and locality of evolutions -/

namespace Gate

/-- The similarity `D ↦ A⁻¹ D A` by a gate. -/
def sim (A : Gate V q) (D : Op V q) : Op V q := A.inv * D * A.op

variable (A : Gate V q) {D D' : Op V q}

theorem sim_sub (D D' : Op V q) : A.sim (D - D') = A.sim D - A.sim D' := by
  simp only [sim, Matrix.mul_sub, Matrix.sub_mul]

theorem sim_add (D D' : Op V q) : A.sim (D + D') = A.sim D + A.sim D' := by
  simp only [sim, Matrix.mul_add, Matrix.add_mul]

theorem sim_smul (c : ℂ) (D : Op V q) : A.sim (c • D) = c • A.sim D := by
  simp only [sim, Matrix.mul_smul, Matrix.smul_mul]

theorem sim_sum {ι : Type*} (I : Finset ι) (D : ι → Op V q) :
    A.sim (∑ i ∈ I, D i) = ∑ i ∈ I, A.sim (D i) := by
  simp only [sim, Matrix.mul_sum, Matrix.sum_mul]

/-- The similarity depends only on the matrix of the gate, for instance on the product of a list of gates. -/
theorem sim_congr {A A' : Gate V q} (h : A.op = A'.op) (D : Op V q) : A.sim D = A'.sim D := by
  rw [sim, sim, h, Gate.inv_eq_of_op_eq h]

variable {A}

/-- The similarity fixes the operators that miss the gate. -/
theorem sim_eq_self (h : SupportedOn A.suppᶜ D) : A.sim D = D := by
  rw [sim, A.supp_inv.mul_comm h disjoint_compl_right, Matrix.mul_assoc, A.inv_op, Matrix.mul_one]

/-- If `D` is close to an operator that misses the gate, also after the similarity, then the similarity barely
moves `D`. -/
theorem norm_sim_sub_le (h : SupportedOn A.suppᶜ D') {a b : ℝ} (h1 : ‖A.sim (D - D')‖ ≤ a)
    (h2 : ‖D - D'‖ ≤ b) : ‖A.sim D - D‖ ≤ a + b := by
  have e : A.sim D - D = A.sim (D - D') - (D - D') := by rw [sim_sub, sim_eq_self h]; abel
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-- The similarity by `(A†)⁻¹` is the similarity by `A` for the adjoints. -/
theorem sim_adj_symm (A : Gate V q) (D : Op V q) : A.adj.symm.sim D = (A.sim Dᴴ)ᴴ := by
  rw [sim, sim, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]; rfl

end Gate

/-- **Eq. (247).** The similarity by `A` moves the evolution of `Y` under `H` by at most `ε` up to the
time `T`. -/
def EvoQuiet (H : Op V q) (A : Gate V q) (ε T : ℝ) (Y : Op V q) : Prop :=
  ∀ s, |s| ≤ T → ‖A.sim (evo H s Y) - evo H s Y‖ ≤ ε

/-- **Restricted evolutions, Eq. (245).** Up to the time `T` the evolution of `Y` under `H` is within `ε` of
Hermitian operators `B` off the region `Z`, and the similarity by `A` moves the further evolution of `B` by at
most `ε`. In the applications `B` is the evolution of `Y` under a restricted Hamiltonian. -/
def EvoLocal (H : Op V q) (A : Gate V q) (Z : Finset V) (ε T : ℝ) (Y : Op V q) : Prop :=
  ∀ s, |s| ≤ T → ∃ B : Op V q, B.IsHermitian ∧ SupportedOn Zᶜ B ∧ ‖evo H s Y - B‖ ≤ ε ∧ EvoQuiet H A ε T B

section Evolution
variable {H H₁ Y : Op V q} {A : Gate V q} {Z : Finset V} {ε ε' T : ℝ}

theorem EvoQuiet.mono (h : EvoQuiet H A ε T Y) (hε : ε ≤ ε') : EvoQuiet H A ε' T Y :=
  fun s hs => (h s hs).trans hε

theorem EvoQuiet.congr {A' : Gate V q} (h : EvoQuiet H A ε T Y) (hA : A.op = A'.op) : EvoQuiet H A' ε T Y :=
  fun s hs => by rw [← Gate.sim_congr hA]; exact h s hs

/-- The estimates for the terms of a sum give one for the sum. -/
theorem EvoQuiet.sum {ι : Type*} {I : Finset ι} {Y : ι → Op V q} {ε : ι → ℝ}
    (h : ∀ i ∈ I, EvoQuiet H A (ε i) T (Y i)) : EvoQuiet H A (∑ i ∈ I, ε i) T (∑ i ∈ I, Y i) := fun s hs => by
  rw [evo_sum, Gate.sim_sum, ← sum_sub_distrib]
  exact norm_sum_le_of_le _ fun i hi => h i hi s hs

/-- If the evolution under a restricted Hamiltonian misses the gate and is close to the evolution of `Y`, also
after the similarity, then the similarity barely moves the evolution of `Y`. -/
theorem EvoQuiet.of_restricted (h₁ : SupportedOn A.suppᶜ H₁) (h₂ : SupportedOn A.suppᶜ Y) {a b : ℝ}
    (h : ∀ s, |s| ≤ T → ‖A.sim (evo H s Y - evo H₁ s Y)‖ ≤ a ∧ ‖evo H s Y - evo H₁ s Y‖ ≤ b) :
    EvoQuiet H A (a + b) T Y := fun s hs =>
  Gate.norm_sim_sub_le (((h₁.smul _).exp.mul h₂).mul (h₁.smul _).exp) (h s hs).1 (h s hs).2

theorem EvoLocal.mono (h : EvoLocal H A Z ε T Y) (hε : ε ≤ ε') : EvoLocal H A Z ε' T Y := fun s hs => by
  obtain ⟨B, h1, h2, h3, h4⟩ := h s hs
  exact ⟨B, h1, h2, h3.trans hε, h4.mono hε⟩

/-- The estimates for the terms of a sum give one for the sum. -/
theorem EvoLocal.sum {ι : Type*} {I : Finset ι} {Y : ι → Op V q} {ε : ι → ℝ}
    (h : ∀ i ∈ I, EvoLocal H A Z (ε i) T (Y i)) :
    EvoLocal H A Z (∑ i ∈ I, ε i) T (∑ i ∈ I, Y i) := fun s hs => by
  choose! B h1 h2 h3 h4 using fun i hi => h i hi s hs
  refine ⟨∑ i ∈ I, B i, ?_, SupportedOn.sum h2, ?_, EvoQuiet.sum h4⟩
  · rw [Matrix.IsHermitian, conjTranspose_sum]; exact sum_congr rfl fun i hi => (h1 i hi).eq
  · rw [evo_sum, ← sum_sub_distrib]; exact norm_sum_le_of_le _ h3

/-- The approximation by the evolution under a restricted Hamiltonian `H₁` on a region that misses `Z`. -/
theorem EvoLocal.of_restricted (hH₁ : H₁.IsHermitian) (hY : Y.IsHermitian) (h₁ : SupportedOn Zᶜ H₁)
    (h₂ : SupportedOn Zᶜ Y) (h : ∀ s, |s| ≤ T → ‖evo H s Y - evo H₁ s Y‖ ≤ ε)
    (hq : ∀ s, |s| ≤ T → EvoQuiet H A ε T (evo H₁ s Y)) : EvoLocal H A Z ε T Y := fun s hs =>
  ⟨evo H₁ s Y, evo_isHermitian hH₁ s hY, ((h₁.smul _).exp.mul h₂).mul (h₁.smul _).exp, h s hs, hq s hs⟩

/-- Approximating operators that are not Hermitian are allowed if the estimate holds for the similarities by
`A` and by `(A†)⁻¹`. -/
theorem EvoLocal.of_two_similarities (hH : H.IsHermitian) (hY : Y.IsHermitian)
    (h : ∀ s, |s| ≤ T → ∃ B : Op V q, SupportedOn Zᶜ B ∧ ‖evo H s Y - B‖ ≤ ε ∧ EvoQuiet H A ε T B ∧
      EvoQuiet H A.adj.symm ε T B) : EvoLocal H A Z ε T Y := fun s hs => by
  obtain ⟨B, h1, h2, h3, h4⟩ := h s hs
  refine ⟨Transport.hermPart B, Transport.hermPart_isHermitian B, Transport.supportedOn_hermPart h1, ?_,
    fun t ht => ?_⟩
  · rw [← Transport.hermPart_eq_self (evo_isHermitian hH s hY), ← Transport.hermPart_sub]
    exact (Transport.norm_hermPart_le _).trans h2
  · have b1 := h3 t ht
    have b2 := h4 t ht
    have e2 : A.adj.symm.sim (evo H t B) - evo H t B = (A.sim (evo H t Bᴴ) - evo H t Bᴴ)ᴴ := by
      rw [Gate.sim_adj_symm, conjTranspose_sub, evo_conjTranspose hH, conjTranspose_conjTranspose]
    rw [e2, l2_opNorm_conjTranspose] at b2
    have e : A.sim (evo H t (Transport.hermPart B)) - evo H t (Transport.hermPart B) = (1 / 2 : ℂ) •
        ((A.sim (evo H t B) - evo H t B) + (A.sim (evo H t Bᴴ) - evo H t Bᴴ)) := by
      rw [Transport.hermPart, evo_smul, evo_add, Gate.sim_smul, Gate.sim_add, ← smul_sub]
      congr 1; abel
    rw [e, norm_smul]
    have h5 := norm_add_le (A.sim (evo H t B) - evo H t B) (A.sim (evo H t Bᴴ) - evo H t Bᴴ)
    have h6 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h6]; linarith

end Evolution

/-! ### The data of a cut -/

/-- **The data of a cut around the region `N`.** See the header of this file for the role of each field. -/
structure LinkedCut (V : Type*) [Fintype V] [DecidableEq V] (q : ℕ) where
  /-- The inside of the cut. -/
  N : Finset V
  /-- The narrow band around the cut. -/
  P₀ : Finset V
  /-- The wide band around the cut. -/
  P : Finset V
  /-- A region for all the data near the cut: the wide band, and the supports of `Gs`, `E` and `U`. -/
  W : Finset V
  narrow_subset : P₀ ⊆ P
  band_subset : P ⊆ W
  /-- The Hamiltonian of the narrow band. -/
  Kn : TwoSided N P₀ q
  /-- The Hamiltonian of the rest of the wide band. -/
  Kz : TwoSided N (P \ P₀) q
  /-- The terms across the edges of the narrow band. -/
  X : TwoSided N P q
  herm_Kn : Kn.IsHermitian
  herm_Kz : Kz.IsHermitian
  herm_X : X.IsHermitian
  /-- The ratio at the cut. It acts on both sides. -/
  G : Gate V q
  supp_G : G.supp ⊆ P₀
  /-- The ratio `G_*` at the outer edges of the wide band. -/
  Gs : TwoGates N (W \ P₀) q
  /-- The relative error `E_P` of the regular amplitude on the band, Eq. (249). -/
  E : TwoGates N W q
  /-- The unitary `V = U_*† Z_P` of Eq. (297). -/
  U : TwoSided N W q
  unitary_U : U.IsUnitary
  /-- The exterior amplitude `L_*`. It may overlap with `U` and `Gs`. -/
  Lx : TwoSided N Pᶜ q
  /-- The outside factor of the amplitude after the cut. -/
  Lo : Op V q
  /-- The inside factor of the amplitude after the cut. -/
  M : Op V q
  supp_Lo : SupportedOn Nᶜ Lo
  supp_M : SupportedOn N M
  /-- **Eq. (297)**, `R = V (S ⊗ L_*) E_P G_*`. -/
  factor : Lo * M = U.prod * gibbsRoot (Kn.sum + Kz.sum + X.sum) * Lx.prod * E.gate.op * Gs.gate.op
  /-- The trace of `M† M` over the spins of `N`, see `exists_trace_inside`. -/
  τ : ℝ
  τ_pos : 0 < τ
  trace_M : Transport.ptrace N (Mᴴ * M) = (τ : ℂ) • 1

/-- **Eq. (297) from a cut at the outer edges of the band.** Let `A` be the amplitude after the central cut.
Suppose that a second cut gives `U_* A = A_P L_* G_*` with a unitary `U_*`, and that the isolated amplitude
of the band is `A_P = Z_P e^{-K/2} E_P`. This gives the field `factor` of `LinkedCut` with `U = U_*† Z_P`. The
exterior amplitude `L_*` only has to miss the band. In the field `rotation` of `LinkedCut.InsideForm` one can
take the inside parts of `U_*` and `Z_P`. -/
theorem factor_of_outer_cut {N P W : Finset V} {Us Zp : TwoSided N W q} (hu : Us.IsUnitary)
    {E Gs K A : Op V q} (hE : SupportedOn P E) {Lx : TwoSided N Pᶜ q}
    (h : Us.prod * A = Zp.prod * gibbsRoot K * E * Lx.prod * Gs) :
    A = (Us.adjMul Zp).prod * gibbsRoot K * Lx.prod * E * Gs := by
  have h1 : Us.prodᴴ * Us.prod = 1 := unitary_adj_mul hu.prod
  have h2 : E * Lx.prod = Lx.prod * E := hE.mul_comm Lx.supportedOn_prod disjoint_compl_right
  calc A = Us.prodᴴ * (Us.prod * A) := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    _ = Us.prodᴴ * Zp.prod * gibbsRoot K * (E * Lx.prod) * Gs := by rw [h]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h2, TwoSided.adjMul_prod]; simp only [Matrix.mul_assoc]

/-- An operator `M ≠ 0` on `N` has a positive normalization `τ = Tr_N M† M`. -/
theorem exists_trace_inside [NeZero q] {N : Finset V} {M : Op V q} (hM : SupportedOn N M) (h0 : M ≠ 0) :
    ∃ τ : ℝ, 0 < τ ∧ Transport.ptrace N (Mᴴ * M) = (τ : ℂ) • 1 := by
  have h1 : SupportedOn ∅ (expect N (Mᴴ * M)) := by
    have := (hM.conjTranspose.mul hM).expect N
    rwa [sdiff_self] at this
  have h2 := h1.eq_smul_one
  rw [trace_expect] at h2
  have h3 : 0 ≤ trace (Mᴴ * M) := (posSemidef_conjTranspose_mul_self M).trace_nonneg
  have h4 : trace (Mᴴ * M) ≠ 0 := fun h => h0 (trace_conjTranspose_mul_self_eq_zero_iff.mp h)
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ trace (Mᴴ * M) = t := by
    have h5 : trace (Mᴴ * M) = ((trace (Mᴴ * M)).re : ℂ) :=
      Complex.eq_re_of_ofReal_le (r := 0) (by rwa [Complex.ofReal_zero])
    refine ⟨(trace (Mᴴ * M)).re, lt_of_le_of_ne (Complex.le_def.mp h3).1 fun h6 => h4 ?_, h5⟩
    rw [h5, ← h6, Complex.ofReal_zero]
  refine ⟨(q : ℝ) ^ #N * (((q : ℝ) ^ Fintype.card V)⁻¹ * t), by positivity, ?_⟩
  rw [Transport.ptrace_apply, h2, ht, smul_smul]
  push_cast
  rfl

namespace LinkedCut
variable (C : LinkedCut V q)

/-- The Hamiltonian of the band with the cut and the edges of `P₀` open. -/
def K₀ : Op V q := C.Kn.sum + C.Kz.sum

/-- The Hamiltonian of the band with the cut open. -/
def K : Op V q := C.Kn.sum + C.Kz.sum + C.X.sum

/-- The product `G_* G` of the two ratios. -/
def GsG : Gate V q := C.Gs.gate.mul C.G

/-- The amplitude after the cut, `R = L_o M`. -/
def R : Op V q := C.Lo * C.M

/-- **Eq. (290).** The outside weight `Q = Tr_N[M† M G G†] / τ`, with the identity on the inside. -/
def Q : Op V q := ((C.τ⁻¹ : ℝ) : ℂ) • Transport.ptrace C.N (C.Mᴴ * C.M * (C.G.op * C.G.opᴴ))

/-- The normalized density of the inside, `m = M M† / τ`. -/
def m : Op V q := ((C.τ⁻¹ : ℝ) : ℂ) • (C.M * C.Mᴴ)

theorem GsG_op : C.GsG.op = C.Gs.gate.op * C.G.op := rfl
theorem GsG_inv : C.GsG.inv = C.G.inv * C.Gs.gate.inv := rfl

/-! ### The density of the inside -/

theorem M_mul_adj : C.M * C.Mᴴ = (C.τ : ℂ) • C.m := by
  rw [m, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ C.τ_pos.ne', Complex.ofReal_one, one_smul]

theorem posSemidef_m : C.m.PosSemidef :=
  (posSemidef_self_mul_conjTranspose C.M).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr C.τ_pos.le))

theorem supportedOn_m : SupportedOn C.N C.m := (C.supp_M.mul C.supp_M.conjTranspose).smul _

theorem ptrace_m : Transport.ptrace C.N C.m = 1 := by
  rw [m, map_smul, Transport.ptrace_mul_comm C.supp_M, C.trace_M, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ C.τ_pos.ne', Complex.ofReal_one, one_smul]

/-! ### Supports -/

theorem supportedOn_K₀ : SupportedOn C.P C.K₀ :=
  (C.Kn.supportedOn_sum.mono C.narrow_subset).add (C.Kz.supportedOn_sum.mono sdiff_subset)

theorem supportedOn_K : SupportedOn C.P C.K := C.supportedOn_K₀.add C.X.supportedOn_sum

theorem herm_K₀ : C.K₀.IsHermitian := C.herm_Kn.sum.add C.herm_Kz.sum
theorem herm_K : C.K.IsHermitian := C.herm_K₀.add C.herm_X.sum

/-- Outside operators evolve under the outside part of the Hamiltonian. -/
theorem evo_K₀_of_out {Y : Op V q} (hY : SupportedOn C.Nᶜ Y) (s : ℝ) :
    evo C.K₀ s Y = evo (C.Kn.out + C.Kz.out) s Y := by
  have hi := C.Kn.inn_inside.add C.Kz.inn_inside
  have e : C.K₀ = (C.Kn.out + C.Kz.out) + (C.Kn.inn + C.Kz.inn) := by
    rw [K₀, TwoSided.sum, TwoSided.sum]; abel
  rw [e]
  exact evo_add_eq_left s (hi.commute (C.Kn.out_compl.add C.Kz.out_compl) disjoint_compl_right)
    (hi.commute hY disjoint_compl_right)

/-- Inside operators evolve under the inside part of the Hamiltonian. -/
theorem evo_K₀_of_inn {Y : Op V q} (hY : SupportedOn C.N Y) (s : ℝ) :
    evo C.K₀ s Y = evo (C.Kn.inn + C.Kz.inn) s Y := by
  have ho := C.Kn.out_compl.add C.Kz.out_compl
  have e : C.K₀ = (C.Kn.inn + C.Kz.inn) + (C.Kn.out + C.Kz.out) := by
    rw [K₀, TwoSided.sum, TwoSided.sum]; abel
  rw [e]
  exact evo_add_eq_left s (ho.commute (C.Kn.inn_inside.add C.Kz.inn_inside) disjoint_compl_left)
    (ho.commute hY disjoint_compl_left)

/-- The weight acts on the outside sites of the ratio `G`. -/
theorem supportedOn_Q : SupportedOn (C.G.supp \ C.N) C.Q := by
  have h1 : SupportedOn (C.N ∪ C.G.supp) (C.Mᴴ * C.M * (C.G.op * C.G.opᴴ)) :=
    ((C.supp_M.conjTranspose.mul C.supp_M).mono subset_union_left).mul
      ((C.G.supp_op.mul C.G.supp_op.conjTranspose).mono subset_union_right)
  have h2 := h1.expect C.N
  rw [union_sdiff_left] at h2
  exact SupportedOn.smul ((C.τ⁻¹ : ℝ) : ℂ) (SupportedOn.smul ((q : ℂ) ^ #C.N) h2)

theorem supp_G_subset : C.G.supp \ C.N ⊆ C.W :=
  sdiff_subset.trans (C.supp_G.trans (C.narrow_subset.trans C.band_subset))

theorem supportedOn_Gs : SupportedOn C.P₀ᶜ C.Gs.gate.op := C.Gs.gate.supp_op.mono fun _ hx =>
  mem_compl.mpr (mem_sdiff.mp hx).2

/-! ### The data in the coordinates of the cut -/

/-- The matrices of Proposition 10. The inside amplitude is normalized. -/
def data : LinkedData (Out C.N q) (Inn C.N q) where
  Ko := restrict C.Nᶜ (C.Kn.out + C.Kz.out + C.X.out)
  Ki := restrict C.N (C.Kn.inn + C.Kz.inn + C.X.inn)
  Ko₀ := restrict C.Nᶜ (C.Kn.out + C.Kz.out)
  Ki₀ := restrict C.N (C.Kn.inn + C.Kz.inn)
  G := toCut C.N C.G.op
  Lo := ((√C.τ : ℝ) : ℂ) • restrict C.Nᶜ C.Lo
  M := (((√C.τ)⁻¹ : ℝ) : ℂ) • restrict C.N C.M
  Gso := restrict C.Nᶜ C.Gs.out.op
  Gsi := restrict C.N C.Gs.inn.op
  Eo := restrict C.Nᶜ C.E.out.op
  Ei := restrict C.N C.E.inn.op
  Vo := restrict C.Nᶜ C.U.out
  Vi := restrict C.N C.U.inn
  Lx := toCut C.N C.Lx.prod

theorem data_K₀ : C.data.K₀ = toCut C.N C.K₀ := by
  rw [LinkedData.K₀, data, ← toCut_out (C.Kn.out_compl.add C.Kz.out_compl),
    ← toCut_inn (C.Kn.inn_inside.add C.Kz.inn_inside), ← map_add, K₀, TwoSided.sum, TwoSided.sum]
  congr 1; abel

theorem data_K : C.data.K = toCut C.N C.K := by
  rw [LinkedData.K, data, ← toCut_out ((C.Kn.out_compl.add C.Kz.out_compl).add C.X.out_compl),
    ← toCut_inn ((C.Kn.inn_inside.add C.Kz.inn_inside).add C.X.inn_inside), ← map_add, K,
    TwoSided.sum, TwoSided.sum, TwoSided.sum]
  congr 1; abel

theorem data_S : C.data.S = toCut C.N (gibbsRoot C.K) := by
  rw [toCut_gibbsRoot, LinkedData.S, data_K]

theorem data_G : C.data.G = toCut C.N C.G.op := rfl
theorem data_Lx : C.data.Lx = toCut C.N C.Lx.prod := rfl
theorem data_Gs : C.data.Gs = toCut C.N C.Gs.gate.op := kron_toCut C.Gs.out_compl C.Gs.inn_inside
theorem data_E : C.data.E = toCut C.N C.E.gate.op := kron_toCut C.E.out_compl C.E.inn_inside
theorem data_V : C.data.V = toCut C.N C.U.prod := kron_toCut C.U.out_compl C.U.inn_inside

theorem data_GsG : C.data.Gs * C.data.G = toCut C.N C.GsG.op := by
  rw [data_Gs, data_G, ← map_mul, GsG_op]

theorem data_R : C.data.R = toCut C.N C.R := by
  rw [R, ← kron_toCut C.supp_Lo C.supp_M, LinkedData.R]
  change (((√C.τ : ℝ) : ℂ) • restrict C.Nᶜ C.Lo) ⊗ₖ ((((√C.τ)⁻¹ : ℝ) : ℂ) • restrict C.N C.M) = _
  rw [smul_kronecker, kronecker_smul, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr C.τ_pos).ne', Complex.ofReal_one, one_smul]

/-- **Eq. (297)** in the coordinates of the cut. -/
theorem data_factor : C.data.R = C.data.V * (C.data.S * C.data.Lx) * C.data.E * C.data.Gs := by
  have e : C.R = C.U.prod * (gibbsRoot C.K * C.Lx.prod) * C.E.gate.op * C.Gs.gate.op := by
    rw [R, C.factor, ← Matrix.mul_assoc C.U.prod]; rfl
  rw [data_R, data_V, data_S, data_Lx, data_E, data_Gs, e]
  simp only [map_mul]

theorem data_M_gram : C.data.Mᴴ * C.data.M = ((C.τ⁻¹ : ℝ) : ℂ) • restrict C.N (C.Mᴴ * C.M) := by
  change ((((√C.τ)⁻¹ : ℝ) : ℂ) • restrict C.N C.M)ᴴ * ((((√C.τ)⁻¹ : ℝ) : ℂ) • restrict C.N C.M) = _
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, restrict_mul C.supp_M.conjTranspose,
    restrict_conjTranspose, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt C.τ_pos.le]

/-- The normalized density in the coordinates of the cut. -/
theorem data_m : (1 : Matrix (Out C.N q) (Out C.N q) ℂ) ⊗ₖ (C.data.M * C.data.Mᴴ) = toCut C.N C.m := by
  have h : C.data.M * C.data.Mᴴ = ((C.τ⁻¹ : ℝ) : ℂ) • restrict C.N (C.M * C.Mᴴ) := by
    change ((((√C.τ)⁻¹ : ℝ) : ℂ) • restrict C.N C.M) * ((((√C.τ)⁻¹ : ℝ) : ℂ) • restrict C.N C.M)ᴴ = _
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, restrict_mul C.supp_M,
      restrict_conjTranspose, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt C.τ_pos.le]
  rw [h, kronecker_smul, ← toCut_inn (C.supp_M.mul C.supp_M.conjTranspose), m, map_smul]

/-- The weight in the coordinates of the cut. -/
theorem data_Q : C.data.Q ⊗ₖ (1 : Matrix (Inn C.N q) (Inn C.N q) ℂ) = toCut C.N C.Q := by
  rw [Q, map_smul, toCut_ptrace, LinkedData.Q, data_M_gram, kronecker_smul,
    ← toCut_inn (C.supp_M.conjTranspose.mul C.supp_M), data_G, ← toCut_adj, ← map_mul, Matrix.smul_mul,
    ← map_mul, ← smul_kronecker]
  congr 1
  ext i j
  simp only [matPtrace2, Matrix.smul_apply, smul_eq_mul, mul_sum]

theorem herm_Q : C.Q.IsHermitian := by
  rw [← toCut_hermitian (N := C.N), ← data_Q]
  exact isHermitian_out C.data.Q_isHermitian

/-- The positive square root of `Q`. -/
def rootQ : Op V q := hermFn C.herm_Q Real.sqrt

/-- The operator `T` of Eq. (300) on the spins. -/
def opT : Op V q := (toCut C.N).symm C.data.T

/-- The operator `D` of Eq. (301) on the spins. -/
def opD : Op V q := (toCut C.N).symm C.data.D

theorem toCut_opT : toCut C.N C.opT = C.data.T := (toCut C.N).apply_symm_apply _
theorem toCut_opD : toCut C.N C.opD = C.data.D := (toCut C.N).apply_symm_apply _

/-- The crossing terms on the outside. -/
theorem data_cross_out : (C.data.Ko - C.data.Ko₀) ⊗ₖ (1 : Matrix (Inn C.N q) (Inn C.N q) ℂ) =
    toCut C.N C.X.out := by
  rw [toCut_out C.X.out_compl]
  change (restrict C.Nᶜ (C.Kn.out + C.Kz.out + C.X.out) - restrict C.Nᶜ (C.Kn.out + C.Kz.out)) ⊗ₖ _ = _
  rw [← map_sub, add_sub_cancel_left]

/-- The crossing terms on the inside. -/
theorem data_cross_inn : (1 : Matrix (Out C.N q) (Out C.N q) ℂ) ⊗ₖ (C.data.Ki - C.data.Ki₀) =
    toCut C.N C.X.inn := by
  rw [toCut_inn C.X.inn_inside]
  change _ ⊗ₖ (restrict C.N (C.Kn.inn + C.Kz.inn + C.X.inn) - restrict C.N (C.Kn.inn + C.Kz.inn)) = _
  rw [← map_sub, add_sub_cancel_left]

theorem data_cross : C.data.K - C.data.K₀ = toCut C.N C.X.out + toCut C.N C.X.inn := by
  rw [data_K, data_K₀, ← map_sub, ← map_add, K, K₀, add_sub_cancel_left, TwoSided.sum]

section Regular
variable [NeZero q]

/-- The algebraic hypotheses of Proposition 10. -/
theorem regular : C.data.Regular where
  hermKo := restrict_hermitian _ ((C.herm_Kn.1.add C.herm_Kz.1).add C.herm_X.1)
  hermKi := restrict_hermitian _ ((C.herm_Kn.2.add C.herm_Kz.2).add C.herm_X.2)
  hermKo₀ := restrict_hermitian _ (C.herm_Kn.1.add C.herm_Kz.1)
  hermKi₀ := restrict_hermitian _ (C.herm_Kn.2.add C.herm_Kz.2)
  unitary_Vo := restrict_unitary C.U.out_compl C.unitary_U.1
  unitary_Vi := restrict_unitary C.U.inn_inside C.unitary_U.2
  isUnit_G := toCut_isUnit.mpr (isUnit_op C.G)
  isUnit_Gso := isUnit_restrict (isUnit_op C.Gs.out) C.Gs.out_compl
  isUnit_Gsi := isUnit_restrict (isUnit_op C.Gs.inn) C.Gs.inn_inside
  isUnit_Eo := isUnit_restrict (isUnit_op C.E.out) C.E.out_compl
  isUnit_Ei := isUnit_restrict (isUnit_op C.E.inn) C.E.inn_inside
  trace_M := by
    have h1 : Transport.ptrace C.N (((C.τ⁻¹ : ℝ) : ℂ) • (C.Mᴴ * C.M)) = 1 := by
      rw [map_smul, C.trace_M, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ C.τ_pos.ne',
        Complex.ofReal_one, one_smul]
    rw [data_M_gram, ← map_smul]
    exact trace_restrict_eq_one h1

/-- The weight is positive definite. -/
theorem posDef_Q : C.Q.PosDef := by
  rw [← toCut_posDef (N := C.N), ← data_Q]
  exact C.regular.posDef_Q.kronecker PosDef.one

theorem rootQ_sq : C.rootQ * C.rootQ = C.Q := hermFn_sqrt_sq C.posDef_Q.posSemidef

theorem posDef_rootQ : C.rootQ.PosDef :=
  hermFn_posDef _ fun i => Real.sqrt_pos.mpr (C.posDef_Q.eigenvalues_pos i)

/-- The square root of the weight acts on the same sites as the weight. -/
theorem supportedOn_rootQ : SupportedOn (C.G.supp \ C.N) C.rootQ :=
  supportedOn_of_commute fun _ hB => commute_hermFn _ (hB.commute C.supportedOn_Q disjoint_compl_left) _

theorem data_rootQ : C.data.rootQ ⊗ₖ (1 : Matrix (Inn C.N q) (Inn C.N q) ℂ) = toCut C.N C.rootQ := by
  refine posSemidef_sqrt_unique (toCut_posSemidef.mpr C.posDef_rootQ.posSemidef)
    (C.data.rootQ_posSemidef.kronecker PosSemidef.one) ?_
  rw [← out_mul, C.data.rootQ_sq, data_Q, ← map_mul, rootQ_sq]

end Regular

/-! ### Operators off the narrow band -/

section Commute
variable {B : Op V q}

theorem commute_Q (h : Commute B C.Q) :
    Commute (toCut C.N B) (C.data.Q ⊗ₖ (1 : Matrix (Inn C.N q) (Inn C.N q) ℂ)) := by
  rw [data_Q, toCut_commute]; exact h

theorem commute_G_adj (h : Commute B C.G.opᴴ) : Commute (toCut C.N B) C.data.Gᴴ := by
  rw [data_G, ← toCut_adj, toCut_commute]; exact h

theorem commute_G_Q (hB : SupportedOn C.G.suppᶜ B) :
    Commute B C.G.op ∧ Commute B C.G.opᴴ ∧ Commute B C.Q :=
  ⟨hB.commute C.G.supp_op disjoint_compl_left, hB.commute C.G.supp_op.conjTranspose disjoint_compl_left,
    hB.commute C.supportedOn_Q (disjoint_compl_left.mono_right sdiff_subset)⟩

variable [NeZero q]

/-- An operator off the narrow band commutes with the two polar unitaries and with `T₀`. The pieces of the
wide band beyond the edges of `P₀` do not enter these matrices. -/
theorem commute_polar (hB : SupportedOn C.P₀ᶜ B) : Commute (toCut C.N B) C.data.Y₀ ∧
    Commute (toCut C.N B) (C.data.W₀ ⊗ₖ (1 : Matrix (Inn C.N q) (Inn C.N q) ℂ)) ∧
      Commute (toCut C.N B) C.data.T₀ := by
  have hZ : SupportedOn C.P₀ᶜ C.Kz.sum := C.Kz.supportedOn_sum.mono fun _ hx =>
    mem_compl.mpr (mem_sdiff.mp hx).2
  have hG : C.P₀ᶜ ⊆ C.G.suppᶜ := compl_subset_compl.mpr C.supp_G
  obtain ⟨z1, z2, z3⟩ := C.commute_G_Q (hZ.mono hG)
  obtain ⟨b1, b2, b3⟩ := C.commute_G_Q (hB.mono hG)
  obtain ⟨h1, h2⟩ := C.regular.commute_narrow (Kn := toCut C.N C.Kn.sum) (Z := toCut C.N C.Kz.sum)
    (by rw [data_K₀, K₀, map_add]) (toCut_hermitian.mpr C.herm_Kn.sum) (toCut_hermitian.mpr C.herm_Kz.sum)
    (toCut_commute.mpr (hZ.commute C.Kn.supportedOn_sum disjoint_compl_left))
    (toCut_commute.mpr z1) (C.commute_G_adj z2) (C.commute_Q z3)
    (toCut_commute.mpr (hB.commute C.Kn.supportedOn_sum disjoint_compl_left))
    (toCut_commute.mpr b1) (C.commute_G_adj b2) (C.commute_Q b3)
  exact ⟨h1, h2, C.regular.commute_T₀ h1 h2 (C.commute_G_adj b2) (C.commute_Q b3)⟩

/-- **Locality of `T` and `D`, first version.** What commutes with all the data commutes with `T` and `D`. -/
theorem commute_opT_opD (h1 : Commute B C.K) (h2 : Commute B C.K₀) (h3 : Commute B C.G.op)
    (h4 : Commute B C.G.opᴴ) (h5 : Commute B C.Q) (h6 : Commute B C.Gs.gate.op)
    (h7 : Commute B C.E.gate.op) (h8 : Commute B C.U.prod) : Commute B C.opT ∧ Commute B C.opD := by
  have h := C.regular.linked_local (P := toCut C.N B) (by rw [data_K]; exact toCut_commute.mpr h1)
    (by rw [data_K₀]; exact toCut_commute.mpr h2) (toCut_commute.mpr h3) (C.commute_G_adj h4)
    (C.commute_Q h5) (by rw [data_Gs]; exact toCut_commute.mpr h6)
    (by rw [data_E]; exact toCut_commute.mpr h7) (by rw [data_V]; exact toCut_commute.mpr h8)
  rwa [← toCut_opT, ← toCut_opD, toCut_commute, toCut_commute] at h

/-- **Locality of `T` and `D`, second version.** Both operators are supported on `W`. -/
theorem supportedOn_opT_opD : SupportedOn C.W C.opT ∧ SupportedOn C.W C.opD := by
  have key : ∀ B : Op V q, SupportedOn C.Wᶜ B → Commute B C.opT ∧ Commute B C.opD := fun B hB => by
    have hBP : SupportedOn C.Pᶜ B := hB.mono (compl_subset_compl.mpr C.band_subset)
    obtain ⟨b1, b2, b3⟩ := C.commute_G_Q
      (hBP.mono (compl_subset_compl.mpr (C.supp_G.trans C.narrow_subset)))
    exact C.commute_opT_opD (hBP.commute C.supportedOn_K disjoint_compl_left)
      (hBP.commute C.supportedOn_K₀ disjoint_compl_left) b1 b2 b3
      (hB.commute C.Gs.gate.supp_op (disjoint_compl_left.mono_right sdiff_subset))
      (hB.commute C.E.gate.supp_op disjoint_compl_left)
      (hB.commute C.U.supportedOn_prod disjoint_compl_left)
  exact ⟨supportedOn_of_commute fun B hB => (key B hB).1, supportedOn_of_commute fun B hB => (key B hB).2⟩

end Commute

/-! ### The estimates -/

/-- **Eq. (249) for the whole inside amplitude**, `M = Z_i S_i F_i` with a unitary `Z_i`, a Hermitian `S_i`
that contains the normalization, and an error `F_i`. The inside part of the unitary of Eq. (297) is
`U_*† Z_P`, where `U_*` misses the ratio `G`. These bounds enter only in Eq. (298), the comparison of the
weights of `M† M` and of `U_i† M M† U_i`. The adjoint of the error `F_i` is not needed. -/
structure InsideForm (Zi Si Fi Us Zp : Op V q) (ε : ℝ) : Prop where
  supp_Zi : SupportedOn C.N Zi
  supp_Si : SupportedOn C.N Si
  supp_Fi : SupportedOn C.N Fi
  amplitude : C.M = Zi * Si * Fi
  unitary_Zi : Zi ∈ unitary (Op V q)
  herm_Si : Si.IsHermitian
  supp_Us : SupportedOn (C.N \ C.G.supp) Us
  supp_Zp : SupportedOn C.N Zp
  unitary_Us : Us ∈ unitary (Op V q)
  rotation : C.U.inn = Usᴴ * Zp
  err_Fi : ‖Fi - 1‖ ≤ ε
  err_Fi_G : ‖C.G.sim (Fi - 1)‖ ≤ ε
  err_Zi_G : ‖C.G.sim (Ziᴴ - 1)‖ ≤ ε
  err_Zp_G : ‖C.G.sim (Zp - 1)‖ ≤ ε

/-- **The hypotheses of Proposition 10 for a cut around a region.** All estimates have the error `ε`, for
times up to `T`. The ratios and the error of the amplitude have log cost at most `Λ`, and the parts of the
Hamiltonian of the band have total norm at most `Λ'`. -/
structure Estimates (ε Λ Λ' T : ℝ) : Prop where
  time : 1 ≤ T
  /-- The tails of the kernels absorb the norms. -/
  tail : Real.exp (8 * Λ) * Real.exp (-(1 / 8) * Real.exp T) ≤ ε
  norm_K : ‖C.Kn.out‖ + ‖C.Kn.inn‖ + ‖C.Kz.out‖ + ‖C.Kz.inn‖ + ‖C.X.out‖ + ‖C.X.inn‖ ≤ Λ'
  cost_G : C.G.CostLE Λ
  cost_Gs : C.Gs.gate.CostLE Λ
  cost_E : C.E.gate.CostLE Λ
  /-- Eq. (302) from Eq. (247) for the crossing terms on the two sides. -/
  quiet_G_out : EvoQuiet C.K₀ C.G ε T C.X.out
  quiet_G_inn : EvoQuiet C.K₀ C.G ε T C.X.inn
  quiet_GsG_out : EvoQuiet C.K₀ C.GsG ε T C.X.out
  quiet_GsG_inn : EvoQuiet C.K₀ C.GsG ε T C.X.inn
  quiet_Gs_inn : EvoQuiet C.K₀ C.Gs.gate ε T C.X.inn
  /-- The input of Lemma 18. On the outside the approximating operators are outside operators. -/
  local_out : EvoLocal C.K₀ C.G (C.N ∪ C.G.supp) ε T C.X.out
  local_inn : EvoLocal C.K₀ C.G C.G.supp ε T C.X.inn
  /-- Eq. (249) for the band. -/
  err_inv : ‖C.GsG.sim (C.E.gate.inv - 1)‖ ≤ ε
  err_out : ‖C.GsG.sim (C.E.out.op - 1)‖ ≤ ε
  err_inn : ‖C.Gs.gate.sim (C.E.inn.op - 1)‖ ≤ ε
  /-- Eq. (249) for the inside amplitude. -/
  inside : ∃ Zi Si Fi Us Zp : Op V q, C.InsideForm Zi Si Fi Us Zp ε

/-- **The conclusion of Proposition 10**, Eqs. (291), (235) and (236), for the gates `T`, `D` and
`κ = √Q D⁻¹` on `W`. -/
structure Linked (T D κ : Gate V q) (η Λ : ℝ) : Prop where
  supp_T : T.supp = C.W
  supp_D : D.supp = C.W
  supp_κ : κ.supp = C.W
  /-- The gates are the operators of Eqs. (300) and (301). -/
  op_T : T.op = C.opT
  op_D : D.op = C.opD
  op_κ : κ.op = C.rootQ * D.inv
  inv_κ : κ.inv = D.op * C.rootQ⁻¹
  /-- The exact relation of Eq. (291). -/
  exact : T.op * C.R * C.rootQ = C.R * C.G.op * D.op
  linked : T.op * C.R * κ.op = C.R * C.G.op
  /-- Eq. (236). -/
  order_ge : ((1 - η : ℝ) : ℂ) • C.Q ≤ κ.op * κ.opᴴ
  order_le : κ.op * κ.opᴴ ≤ ((1 + η : ℝ) : ℂ) • C.Q
  /-- The two Gram matrices of Eq. (291). -/
  gram : ‖Transport.ptrace C.N (C.m * (T.opᴴ * T.op)) - 1‖ ≤ η
  gram_copy : ‖D.opᴴ * D.op - 1‖ ≤ η
  norm_T : ‖T.op‖ ≤ Real.exp (2 * Λ)
  norm_T_inv : ‖T.inv‖ ≤ 2 * Real.exp (6 * Λ + ‖C.K‖)
  norm_D : ‖D.op‖ ≤ 2
  norm_D_inv : ‖D.inv‖ ≤ 2
  norm_κ : ‖κ.op‖ ≤ 2 * Real.exp Λ
  norm_κ_inv : ‖κ.inv‖ ≤ 2 * Real.exp Λ

/-! ### Lemma 18 for the two polar unitaries -/

/-- The scalar conditions of Lemma 18. -/
structure PolarScalars (ε Λ Λ' T : ℝ) : Prop where
  time : 1 ≤ T
  nonneg : 0 ≤ Λ
  nonneg' : 0 ≤ Λ'
  eps : 0 ≤ ε
  small : ε + Real.exp (-T) ≤ 1
  cosh : 4 * Λ ≤ Real.cosh T
  cost : C.G.CostLE Λ
  norm_K₀ : ‖C.K₀‖ ≤ Λ'
  norm_Ko₀ : ‖C.data.Ko₀‖ ≤ Λ'

variable {C} {ε Λ Λ' T : ℝ} {B : Op V q}

theorem quiet_toCut {A : Gate V q} {Y : Op V q} (h : EvoQuiet C.K₀ A ε T Y) {s : ℝ} (hs : |s| ≤ T) :
    ‖(toCut C.N A.op)⁻¹ * evo C.data.K₀ s (toCut C.N Y) * toCut C.N A.op -
      evo C.data.K₀ s (toCut C.N Y)‖ ≤ ε := by
  rw [data_K₀, ← toCut_evo, ← toCut_inv, inv_op_eq, ← map_mul, ← map_mul, ← map_sub, norm_toCut]
  exact h s hs

theorem PolarScalars.norm_G (h : C.PolarScalars ε Λ Λ' T) :
    ‖C.data.G‖ ≤ Real.exp Λ ∧ ‖C.data.G⁻¹‖ ≤ Real.exp Λ :=
  ⟨(norm_toCut _).trans_le h.cost.1, (norm_toCut_op_inv C.N C.G).trans_le h.cost.2⟩

variable [NeZero q]

/-- **Lemma 18 for `Y₀`**, with the test `√(G G†)`. -/
theorem norm_commutator_Y₀_le (hs : C.PolarScalars ε Λ Λ' T) (hBh : B.IsHermitian)
    (hBs : SupportedOn C.G.suppᶜ B) (hB1 : ‖B‖ ≤ 1 + Λ') (hq : EvoQuiet C.K₀ C.G ε T B) :
    ‖toCut C.N B * C.data.Y₀ - C.data.Y₀ * toCut C.N B‖ ≤ polarErr ε Λ Λ' T := by
  have hG := C.regular.isUnit_G
  have hK₀ := C.regular.hermK₀
  obtain ⟨b1, b2, -⟩ := C.commute_G_Q hBs
  have c1 : Commute (toCut C.N B) C.data.G := toCut_commute.mpr b1
  have c2 := C.commute_G_adj b2
  have hRu := isUnit_matAbs hG
  have hR : (matAbs C.data.Gᴴ).PosDef := (matAbs_posSemidef _).posDef_iff_isUnit.mpr hRu
  obtain ⟨J, hJ⟩ := exists_logTest hK₀ hR
  refine (C.data.commutator_Y₀_le hG hJ c1 c2).trans ?_
  have test : BoundaryTest (fun _ : PUnit.{1} => (1 : Matrix (Out C.N q × Inn C.N q)
      (Out C.N q × Inn C.N q) ℂ)) C.data.G C.data.G⁻¹ (matAbs C.data.Gᴴ) (matAbs C.data.Gᴴ)⁻¹ :=
    { inv := unit_mul_inv hG
      root := by rw [matAbs_adj_sq]; simp [unitalMap]
      hermR := (matAbs_isHermitian _).eq
      invR := unit_mul_inv hRu }
  have hc : Commute (toCut C.N B) (matAbs C.data.Gᴴ) := by
    have h3 : Commute (toCut C.N B) ((C.data.Gᴴ)ᴴ * C.data.Gᴴ) := by
      rw [conjTranspose_conjTranspose]; exact c1.mul_right c2
    exact commute_hermFn _ h3 _
  have hN : ‖toCut C.N B‖ ≤ 1 + Λ' := (norm_toCut _).trans_le hB1
  exact polar_fixed test hJ hc.eq hs.time hs.nonneg hs.nonneg' hs.eps hs.small hs.cosh
    (cost_test test (by simp) hs.norm_G.1 hs.norm_G.2)
    (by rw [data_K₀, norm_toCut]; exact hs.norm_K₀) hN
    (B := fun t => evo C.data.K₀ t (toCut C.N B))
    (fun t _ => ⟨fun _ => by rw [Matrix.mul_one, Matrix.one_mul], fun _ => by
      rw [Matrix.mul_one, Matrix.one_mul]⟩)
    (fun t _ => (evo_isHermitian hK₀ t (toCut_hermitian.mpr hBh)).eq)
    (fun t _ => by beta_reduce; rw [norm_evo hK₀]; exact hN) fun t ht => quiet_toCut hq ht

/-- **Lemma 18 for `W₀`**, with the test `√Q` on the outside. -/
theorem norm_commutator_W₀_le (hs : C.PolarScalars ε Λ Λ' T) (hBh : B.IsHermitian)
    (hBs : SupportedOn (C.N ∪ C.G.supp)ᶜ B) (hB1 : ‖B‖ ≤ 1 + Λ') (hq : EvoQuiet C.K₀ C.G ε T B) :
    ‖toCut C.N B * (C.data.W₀ ⊗ₖ (1 : Matrix (Inn C.N q) (Inn C.N q) ℂ)) -
      (C.data.W₀ ⊗ₖ (1 : Matrix (Inn C.N q) (Inn C.N q) ℂ)) * toCut C.N B‖ ≤ polarErr ε Λ Λ' T := by
  have hreg := C.regular
  obtain ⟨b1, b2, -⟩ := C.commute_G_Q (hBs.mono (compl_subset_compl.mpr subset_union_right))
  set b := restrict C.Nᶜ B with hb
  have e : toCut C.N B = b ⊗ₖ (1 : Matrix (Inn C.N q) (Inn C.N q) ℂ) :=
    toCut_out (hBs.mono (compl_subset_compl.mpr subset_union_left))
  have c3 : Commute b C.data.rootQ := by
    have h1 : Commute b C.data.Q := by
      rw [C.data.Q_eq]
      exact commute_weight _ (by rw [← e]; exact toCut_commute.mpr b1) (by rw [← e]; exact C.commute_G_adj b2)
    exact commute_hermFn _ h1 _
  obtain ⟨J, hJ⟩ := exists_logTest hreg.hermKo₀ hreg.posDef_rootQ
  have hbh : b.IsHermitian := restrict_hermitian _ hBh
  have hN : ‖b‖ ≤ 1 + Λ' := (norm_restrict_le _ _).trans hB1
  have hev : ∀ t, evo C.data.K₀ t (toCut C.N B) =
      evo C.data.Ko₀ t b ⊗ₖ (1 : Matrix (Inn C.N q) (Inn C.N q) ℂ) := fun t => by
    rw [e, LinkedData.evo_K₀_out, evo_out]
  have key : ‖b * C.data.W₀ - C.data.W₀ * b‖ ≤ polarErr ε Λ Λ' T := by
    refine (C.data.commutator_W₀_le hJ).trans ?_
    exact polar_fixed hreg.boundary hJ c3.eq hs.time hs.nonneg hs.nonneg' hs.eps hs.small hs.cosh
      (cost_test hreg.boundary hreg.sumKr hs.norm_G.1 hs.norm_G.2) hs.norm_Ko₀ hN
      (B := fun t => evo C.data.Ko₀ t b ⊗ₖ (1 : Matrix (Inn C.N q) (Inn C.N q) ℂ))
      (fun t _ => unchanged_out _ _)
      (fun t _ => (isHermitian_out (evo_isHermitian hreg.hermKo₀ t hbh)).eq)
      (fun t _ => (norm_out_le _).trans (by rw [norm_evo hreg.hermKo₀]; exact hN))
      (fun t ht => by beta_reduce; rw [← hev]; exact quiet_toCut hq ht)
  rw [e, ← out_mul, ← out_mul, ← out_sub]
  exact (norm_out_le _).trans key

/-! ### From the estimates to the hypotheses of `linked_operations` -/

namespace Estimates
variable (h : C.Estimates ε Λ Λ' T)
include h

omit [NeZero q] in
theorem eps_nonneg : 0 ≤ ε := (norm_nonneg _).trans h.err_inv

omit [NeZero q] in
theorem nonneg' : 0 ≤ Λ' := le_trans (by positivity) h.norm_K

theorem nonneg : 0 ≤ Λ := by
  haveI : Nonempty (Word V q) := ⟨fun _ => 0⟩
  exact h.cost_G.nonneg

omit [NeZero q] in
theorem time_nonneg : 0 ≤ T := zero_le_one.trans h.time

omit [NeZero q] in
theorem norm_bounds : ‖C.K₀‖ ≤ Λ' ∧ ‖C.data.Ko₀‖ ≤ Λ' ∧ ‖C.K‖ ≤ Λ' ∧ ‖C.X.out‖ ≤ Λ' ∧ ‖C.X.inn‖ ≤ Λ' := by
  have h0 := h.norm_K
  have p1 := norm_nonneg C.Kn.out
  have p2 := norm_nonneg C.Kn.inn
  have p3 := norm_nonneg C.Kz.out
  have p4 := norm_nonneg C.Kz.inn
  have p5 := norm_nonneg C.X.out
  have p6 := norm_nonneg C.X.inn
  have s1 : ‖C.Kn.sum‖ ≤ ‖C.Kn.out‖ + ‖C.Kn.inn‖ := norm_add_le _ _
  have s2 : ‖C.Kz.sum‖ ≤ ‖C.Kz.out‖ + ‖C.Kz.inn‖ := norm_add_le _ _
  have s3 : ‖C.X.sum‖ ≤ ‖C.X.out‖ + ‖C.X.inn‖ := norm_add_le _ _
  have s4 : ‖C.K₀‖ ≤ ‖C.Kn.sum‖ + ‖C.Kz.sum‖ := norm_add_le _ _
  have s5 : ‖C.K‖ ≤ ‖C.K₀‖ + ‖C.X.sum‖ := norm_add_le _ _
  have s6 : ‖C.data.Ko₀‖ ≤ ‖C.Kn.out‖ + ‖C.Kz.out‖ := (norm_restrict_le _ _).trans (norm_add_le _ _)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

variable (hs : linkedErr ε Λ Λ' T ≤ 1)
include hs

theorem small : ε + Real.exp (-T) ≤ 1 / 10 ^ 4 :=
  small_of_linkedErr h.time_nonneg h.nonneg h.nonneg' h.eps_nonneg hs

theorem scalars : C.PolarScalars ε Λ Λ' T where
  time := h.time
  nonneg := h.nonneg
  nonneg' := h.nonneg'
  eps := h.eps_nonneg
  small := (h.small hs).trans (by norm_num)
  cosh := by
    have h1 : Real.exp (8 * Λ + -(1 / 8) * Real.exp T) ≤ 1 := by
      rw [Real.exp_add]
      linarith [h.tail, h.small hs, Real.exp_pos (-T)]
    have h2 := Real.exp_le_one_iff.mp h1
    have h3 : Real.exp T / 2 ≤ Real.cosh T := by
      rw [Real.cosh_eq]; have := Real.exp_pos (-T); linarith
    linarith [h.nonneg]
  cost := h.cost_G
  norm_K₀ := h.norm_bounds.1
  norm_Ko₀ := h.norm_bounds.2.1

/-- The operators that approximate the evolution of a crossing term are bounded. -/
theorem norm_approx_le {Y : Op V q} (hY : ‖Y‖ ≤ Λ') {s : ℝ} (hBn : ‖evo C.K₀ s Y - B‖ ≤ ε) :
    ‖B‖ ≤ 1 + Λ' := by
  calc ‖B‖ = ‖evo C.K₀ s Y - (evo C.K₀ s Y - B)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖Y‖ + ε := (norm_sub_le _ _).trans (add_le_add (norm_evo C.herm_K₀ s Y).le hBn)
    _ ≤ 1 + Λ' := by linarith [h.small hs, Real.exp_pos (-T)]

/-- The evolved crossing terms nearly commute with `Y₀`. -/
theorem commutator_Y₀ {s : ℝ} (ht : |s| ≤ T) :
    ‖evo C.data.K₀ s (C.data.K - C.data.K₀) * C.data.Y₀ -
      C.data.Y₀ * evo C.data.K₀ s (C.data.K - C.data.K₀)‖ ≤ 4 * ε + 2 * polarErr ε Λ Λ' T := by
  have hY : ‖C.data.Y₀‖ ≤ 1 := norm_unitary_le C.regular.unitary_Y₀
  have key : ∀ {Z : Finset V} {D : Op V q}, C.G.supp ⊆ Z → ‖D‖ ≤ Λ' → EvoLocal C.K₀ C.G Z ε T D →
      ‖evo C.data.K₀ s (toCut C.N D) * C.data.Y₀ - C.data.Y₀ * evo C.data.K₀ s (toCut C.N D)‖ ≤
        2 * ε + polarErr ε Λ Λ' T := by
    intro Z D hZ hD hl
    obtain ⟨B, hBh, hBs, hBn, hBq⟩ := hl s ht
    refine commutator_near (B := toCut C.N B) hY ?_ (norm_commutator_Y₀_le (h.scalars hs) hBh
      (hBs.mono (compl_subset_compl.mpr hZ)) (h.norm_approx_le hs hD hBn) hBq)
    rw [data_K₀, ← toCut_evo, ← map_sub, norm_toCut]
    exact hBn
  have k1 := key subset_union_right h.norm_bounds.2.2.2.1 h.local_out
  have k2 := key Subset.rfl h.norm_bounds.2.2.2.2 h.local_inn
  rw [data_cross, evo_add]
  set A₁ := evo C.data.K₀ s (toCut C.N C.X.out)
  set A₂ := evo C.data.K₀ s (toCut C.N C.X.inn)
  have e : (A₁ + A₂) * C.data.Y₀ - C.data.Y₀ * (A₁ + A₂) =
      (A₁ * C.data.Y₀ - C.data.Y₀ * A₁) + (A₂ * C.data.Y₀ - C.data.Y₀ * A₂) := by
    rw [Matrix.add_mul, Matrix.mul_add]; abel
  rw [e]
  exact (norm_add_le _ _).trans ((add_le_add k1 k2).trans_eq (by ring))

/-- The evolved crossing terms on the outside nearly commute with `W₀`. -/
theorem commutator_W₀ {s : ℝ} (ht : |s| ≤ T) :
    ‖evo C.data.Ko₀ s (C.data.Ko - C.data.Ko₀) * C.data.W₀ -
      C.data.W₀ * evo C.data.Ko₀ s (C.data.Ko - C.data.Ko₀)‖ ≤ 2 * ε + polarErr ε Λ Λ' T := by
  haveI := C.regular.nonempty_inside
  have hW : ‖C.data.W₀ ⊗ₖ (1 : Matrix (Inn C.N q) (Inn C.N q) ℂ)‖ ≤ 1 :=
    norm_unitary_le C.regular.unitary_W₀'
  obtain ⟨B, hBh, hBs, hBn, hBq⟩ := h.local_out s ht
  refine (norm_out_ge (ι := Inn C.N q) _).trans ?_
  rw [out_sub, out_mul, out_mul, ← evo_out, ← LinkedData.evo_K₀_out, data_cross_out]
  refine commutator_near (B := toCut C.N B) hW ?_ (norm_commutator_W₀_le (h.scalars hs) hBh hBs
    (h.norm_approx_le hs h.norm_bounds.2.2.2.1 hBn) hBq)
  rw [data_K₀, ← toCut_evo, ← map_sub, norm_toCut]
  exact hBn

/-- The error of `linked_operations` dominates the errors of the estimates. -/
theorem bandErr_facts : ε ≤ bandErr ε Λ Λ' T ∧ 10 * ε ≤ bandErr ε Λ Λ' T ∧ ε * T ≤ bandErr ε Λ Λ' T ∧
    ε * T ≤ 2 ∧ (4 * ε + 2 * polarErr ε Λ Λ' T) * (T / 2) ≤ bandErr ε Λ Λ' T ∧
      (2 * ε + polarErr ε Λ Λ' T) * (T / 2) ≤ bandErr ε Λ Λ' T := by
  have hT0 := h.time_nonneg
  have hε := h.eps_nonneg
  have hpe := polarErr_nonneg h.time_nonneg h.nonneg h.nonneg' hε
  have hbs : 1000 * (bandErr ε Λ Λ' T * (1 + Λ)) ≤ 1 :=
    (bandErr_le h.time_nonneg h.nonneg h.nonneg' hε).trans hs
  have e : bandErr ε Λ Λ' T = 10 * (T * ε) + T * polarErr ε Λ Λ' T := by rw [bandErr]; ring
  have p0 : ε ≤ T * ε := le_mul_of_one_le_left hε h.time
  have p1 := mul_nonneg hT0 hε
  have p2 := mul_nonneg hT0 hpe
  have b0 : 0 ≤ bandErr ε Λ Λ' T := by rw [e]; linarith
  have b1 : bandErr ε Λ Λ' T ≤ bandErr ε Λ Λ' T * (1 + Λ) :=
    le_mul_of_one_le_right b0 (by linarith [h.nonneg])
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · calc _ = 2 * (T * ε) + T * polarErr ε Λ Λ' T := by ring
      _ ≤ _ := by linarith
  · calc _ = T * ε + T * polarErr ε Λ Λ' T / 2 := by ring
      _ ≤ _ := by linarith

end Estimates

omit [NeZero q] in
theorem quiet_out {A : Gate V q} (h₁ : C.data.Ko.IsHermitian) (h₂ : C.data.Ko₀.IsHermitian)
    (hA : EvoQuiet C.K₀ A ε T C.X.out) (hT : 0 ≤ T) (hε : ε * T ≤ 2) {t : ℝ} (ht : |t| ≤ T) :
    Quiet (toCut C.N A.op) (C.data.Wo t ⊗ₖ 1) (ε * T) :=
  C.data.quiet_Wo (toCut_isUnit.mpr (isUnit_op A)) h₁ h₂ hε
    (fun s hs => by rw [data_cross_out]; exact quiet_toCut hA (hs.trans (by linarith))) ht

omit [NeZero q] in
theorem quiet_inn {A : Gate V q} (h₁ : C.data.Ki.IsHermitian) (h₂ : C.data.Ki₀.IsHermitian)
    (hA : EvoQuiet C.K₀ A ε T C.X.inn) (hT : 0 ≤ T) (hε : ε * T ≤ 2) {t : ℝ} (ht : |t| ≤ T) :
    Quiet (toCut C.N A.op) (1 ⊗ₖ C.data.Wi t) (ε * T) :=
  C.data.quiet_Wi (toCut_isUnit.mpr (isUnit_op A)) h₁ h₂ hε
    (fun s hs => by rw [data_cross_inn]; exact quiet_toCut hA (hs.trans (by linarith))) ht

omit [NeZero q] in
theorem norm_data_sim (A : Gate V q) (D : Op V q) :
    ‖(toCut C.N A.op)⁻¹ * toCut C.N D * toCut C.N A.op‖ = ‖A.sim D‖ := by
  rw [← toCut_inv, inv_op_eq, ← map_mul, ← map_mul, norm_toCut, Gate.sim]

omit [NeZero q] in
theorem data_err_inv : ‖(C.data.Gs * C.data.G)⁻¹ * (C.data.E⁻¹ - 1) * (C.data.Gs * C.data.G)‖ =
    ‖C.GsG.sim (C.E.gate.inv - 1)‖ := by
  have e : C.data.E⁻¹ - 1 = toCut C.N (C.E.gate.inv - 1) := by
    rw [data_E, ← toCut_inv, inv_op_eq, map_sub, map_one]
  rw [data_GsG, e, norm_data_sim]

theorem toCut_out_sub_one {A : Op V q} (hA : SupportedOn C.Nᶜ A) :
    (restrict C.Nᶜ A - 1) ⊗ₖ (1 : Matrix (Inn C.N q) (Inn C.N q) ℂ) = toCut C.N (A - 1) := by
  rw [toCut_out (hA.sub (SupportedOn.one _)), map_sub, restrict_one]

theorem toCut_inn_sub_one {A : Op V q} (hA : SupportedOn C.N A) :
    (1 : Matrix (Out C.N q) (Out C.N q) ℂ) ⊗ₖ (restrict C.N A - 1) = toCut C.N (A - 1) := by
  rw [toCut_inn (hA.sub (SupportedOn.one _)), map_sub, restrict_one]

theorem data_err_out :
    ‖(C.data.Gs * C.data.G)⁻¹ * ((C.data.Eo - 1) ⊗ₖ (1 : Matrix (Inn C.N q) (Inn C.N q) ℂ)) *
      (C.data.Gs * C.data.G)‖ = ‖C.GsG.sim (C.E.out.op - 1)‖ := by
  rw [data_GsG, ← norm_data_sim, ← toCut_out_sub_one C.E.out_compl]; rfl

theorem data_err_inn :
    ‖C.data.Gs⁻¹ * ((1 : Matrix (Out C.N q) (Out C.N q) ℂ) ⊗ₖ (C.data.Ei - 1)) * C.data.Gs‖ =
      ‖C.Gs.gate.sim (C.E.inn.op - 1)‖ := by
  rw [data_Gs, ← norm_data_sim, ← toCut_inn_sub_one C.E.inn_inside]; rfl

/-- **Eq. (298)** from the regular form of the inside amplitude. -/
theorem InsideForm.weight {Zi Si Fi Us Zp : Op V q} (h : C.InsideForm Zi Si Fi Us Zp ε) (hε : ε ≤ 1 / 40) :
    ((1 - 10 * ε : ℝ) : ℂ) • C.data.Q ≤ C.data.Q' ∧ C.data.Q' ≤ ((1 + 10 * ε : ℝ) : ℂ) • C.data.Q := by
  have hsim : ∀ {A : Op V q}, SupportedOn C.N A →
      ‖C.data.G⁻¹ * ((1 : Matrix (Out C.N q) (Out C.N q) ℂ) ⊗ₖ (restrict C.N A - 1)) * C.data.G‖ =
        ‖C.G.sim (A - 1)‖ := fun {A} hA => by
    rw [toCut_inn_sub_one hA, data_G, norm_data_sim]
  have hUs := h.supp_Us.mono (sdiff_subset (s := C.N) (t := C.G.supp))
  refine C.regular.relative_weight (Z := restrict C.N Zi) (S := (((√C.τ)⁻¹ : ℝ) : ℂ) • restrict C.N Si)
    (E := restrict C.N Fi) (U := restrict C.N Us) (Zp := restrict C.N Zp) ?_ ?_ ?_ ?_ ?_ ?_ hε ?_ ?_ ?_ ?_
  · change (((√C.τ)⁻¹ : ℝ) : ℂ) • restrict C.N C.M = _
    rw [h.amplitude, restrict_mul (h.supp_Zi.mul h.supp_Si), restrict_mul h.supp_Zi, Matrix.mul_smul,
      Matrix.smul_mul]
  · change restrict C.N C.U.inn = _
    rw [h.rotation, restrict_mul hUs.conjTranspose, restrict_conjTranspose]
  · rw [Matrix.IsHermitian, conjTranspose_smul, (restrict_hermitian _ h.herm_Si).eq, Complex.star_def,
      Complex.conj_ofReal]
  · exact restrict_unitary h.supp_Zi h.unitary_Zi
  · exact restrict_unitary hUs h.unitary_Us
  · rw [← toCut_inn hUs]
    exact toCut_commute.mpr (h.supp_Us.commute C.G.supp_op sdiff_disjoint)
  · rw [← restrict_one (V := V) C.N, ← map_sub]; exact (norm_restrict_le _ _).trans h.err_Fi
  · exact (hsim h.supp_Fi).trans_le h.err_Fi_G
  · rw [← restrict_conjTranspose]; exact (hsim h.supp_Zi.conjTranspose).trans_le h.err_Zi_G
  · exact (hsim h.supp_Zp).trans_le h.err_Zp_G

omit [NeZero q] in
theorem smul_weight_mono {n : Type*} {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) {a b : ℝ} (hab : a ≤ b) :
    (a : ℂ) • Q ≤ (b : ℂ) • Q := by
  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
  exact hQ.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hab))

/-- **The hypotheses of `linked_operations`** follow from the estimates at the cut. -/
theorem Estimates.bounds (h : C.Estimates ε Λ Λ' T) (hs : linkedErr ε Λ Λ' T ≤ 1) :
    LinkedBounds C.data (bandErr ε Λ Λ' T) Λ T := by
  have hreg := C.regular
  have hT := h.time_nonneg
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := h.bandErr_facts hs
  have sLx : SupportedOn C.Pᶜ C.Lx.prod := C.Lx.supportedOn_prod
  have cGs := C.commute_polar C.supportedOn_Gs
  obtain ⟨g1, -, g3⟩ := C.commute_G_Q (C.supportedOn_Gs.mono (compl_subset_compl.mpr C.supp_G))
  obtain ⟨Zi, Si, Fi, Us, Zp, hin⟩ := h.inside
  obtain ⟨w1, w2⟩ := hin.weight (by linarith [h.small hs, Real.exp_pos (-T)])
  exact {
    toRegular := hreg
    factor := C.data_factor
    comm_Lx_K := by
      rw [data_K]; exact toCut_commute.mpr (sLx.commute C.supportedOn_K disjoint_compl_left)
    comm_Lx_K₀ := by
      rw [data_K₀]; exact toCut_commute.mpr (sLx.commute C.supportedOn_K₀ disjoint_compl_left)
    comm_Lx_T₀ := (C.commute_polar (sLx.mono (compl_subset_compl.mpr C.narrow_subset))).2.2
    comm_Gs_G := by rw [data_Gs]; exact toCut_commute.mpr g1
    comm_Gs_Q := by rw [data_Gs]; exact C.commute_Q g3
    comm_Gs_Y₀ := by rw [data_Gs]; exact cGs.1
    comm_Gs_W₀ := by rw [data_Gs]; exact cGs.2.1
    nonneg := h.nonneg
    time_nonneg := hT
    time := h.tail.trans b0
    norm_G := (h.scalars hs).norm_G.1
    norm_G_inv := (h.scalars hs).norm_G.2
    norm_Gs := by rw [data_Gs, norm_toCut]; exact h.cost_Gs.1
    norm_Gs_inv := by rw [data_Gs, norm_toCut_op_inv]; exact h.cost_Gs.2
    norm_E := by rw [data_E, norm_toCut]; exact h.cost_E.1
    norm_E_inv := by rw [data_E, norm_toCut_op_inv]; exact h.cost_E.2
    quiet_G_out := fun t ht => (quiet_out hreg.hermKo hreg.hermKo₀ h.quiet_G_out hT b3 ht).mono b2
    quiet_G_inn := fun t ht => (quiet_inn hreg.hermKi hreg.hermKi₀ h.quiet_G_inn hT b3 ht).mono b2
    quiet_GsG_out := fun t ht => by
      rw [data_GsG]; exact (quiet_out hreg.hermKo hreg.hermKo₀ h.quiet_GsG_out hT b3 ht).mono b2
    quiet_GsG_inn := fun t ht => by
      rw [data_GsG]; exact (quiet_inn hreg.hermKi hreg.hermKi₀ h.quiet_GsG_inn hT b3 ht).mono b2
    quiet_Gs_inn := fun t ht => by
      rw [data_Gs]; exact (quiet_inn hreg.hermKi hreg.hermKi₀ h.quiet_Gs_inn hT b3 ht).mono b2
    err_inv := data_err_inv.trans_le (h.err_inv.trans b0)
    err_out := data_err_out.trans_le (h.err_out.trans b0)
    err_inn := data_err_inn.trans_le (h.err_inn.trans b0)
    fixed_Y₀ := fun t ht => (LinkedData.fixed_of_local hreg.hermK hreg.hermK₀
      (fun s hs' => h.commutator_Y₀ hs (hs'.trans (by linarith))) ht).trans b4
    fixed_W₀ := fun t ht => (LinkedData.fixed_out_of_local hreg
      (fun s hs' => h.commutator_W₀ hs (hs'.trans (by linarith))) ht).trans b5
    weight_ge := (smul_weight_mono C.data.posSemidef_Q (by linarith)).trans w1
    weight_le := w2.trans (smul_weight_mono C.data.posSemidef_Q (by linarith)) }

end LinkedCut

/-! ### The theorem -/

/-- **Proposition 10 (Linked operations on the two sides of a cut), for a cut around a region of spins.**
Under the estimates `LinkedCut.Estimates` there are gates `T'`, `D` and `κ = √Q D⁻¹` on `W` with
`T' R √Q = R G D` and `T' R κ = R G`. The product `κ κ†` agrees with the weight `Q` in relative order, and
`T'` is nearly an isometry when the inside is in the state `m`. The error is `linkedErr ε Λ Λ' T`. The last
fields of `LinkedCut.Linked` bound the log costs. The norm of the Hamiltonian enters only in the cost of
`T'⁻¹`, and it is at most `Λ'` by `LinkedCut.Estimates.norm_bounds`. -/
theorem linked_cut [NeZero q] (C : LinkedCut V q) {ε Λ Λ' T : ℝ} (h : C.Estimates ε Λ Λ' T)
    (hs : linkedErr ε Λ Λ' T ≤ 1) :
    ∃ T' D κ : Gate V q, C.Linked T' D κ (linkedErr ε Λ Λ' T) Λ := by
  have hb := h.bounds hs
  have hle := bandErr_le h.time_nonneg h.nonneg h.nonneg' h.eps_nonneg
  have hbs := hle.trans hs
  obtain ⟨u1, u2, e1, e2, n1, n2, n3⟩ := linked_operations hb hbs
  obtain ⟨o1, o2⟩ := linked_weight hb hbs
  have n4 := hb.norm_D_le hbs
  have n5 := hb.norm_rootQ
  have n6 := hb.norm_rootQ_inv
  rw [← C.toCut_opT] at u1 e1 e2 n1 n2
  rw [← C.toCut_opD] at u2 e1 e2 n3 n4
  have uT : IsUnit C.opT := toCut_isUnit.mp u1
  have uD : IsUnit C.opD := toCut_isUnit.mp u2
  have uQ : IsUnit C.rootQ := C.posDef_rootQ.isUnit
  obtain ⟨sT, sD⟩ := C.supportedOn_opT_opD
  have sQ : SupportedOn C.W C.rootQ := C.supportedOn_rootQ.mono C.supp_G_subset
  have hQh : C.rootQᴴ = C.rootQ := C.posDef_rootQ.1.eq
  -- the exact relation on the spins
  have hex : C.opT * C.R * C.rootQ = C.R * C.G.op * C.opD := by
    rwa [C.data_R, C.data_rootQ, C.data_G, ← map_mul, ← map_mul, ← map_mul, ← map_mul, toCut_inj] at e1
  have hκ : C.rootQ * C.opD⁻¹ * (C.opD * C.rootQ⁻¹) = 1 := by
    calc _ = C.rootQ * (C.opD⁻¹ * C.opD) * C.rootQ⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [unit_inv_mul uD, Matrix.mul_one, unit_mul_inv uQ]
  -- the weight
  have hSig : C.data.Sig = toCut C.N (C.rootQ * C.opD⁻¹ * (C.rootQ * C.opD⁻¹)ᴴ) := by
    rw [LinkedData.Sig, C.data_rootQ, ← C.toCut_opD, ← toCut_inv, ← toCut_adj, ← map_mul, ← map_mul,
      ← map_mul, conjTranspose_mul, hQh]
    simp only [Matrix.mul_assoc]
  rw [hSig, C.data_Q] at o1 o2
  have o1' := toCut_le.mp ((map_smul (toCut (q := q) C.N) _ C.Q).le.trans o1)
  have o2' := toCut_le.mp (o2.trans (map_smul (toCut (q := q) C.N) _ C.Q).ge)
  have hmono := @LinkedCut.smul_weight_mono _ _ C.posDef_Q.posSemidef
  -- the two Gram matrices
  have g1 : ‖C.opDᴴ * C.opD - 1‖ ≤ linkedErr ε Λ Λ' T := by
    rw [← norm_toCut (N := C.N), map_sub, map_one, map_mul, toCut_adj]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (e2.trans hle)
  have g2 : ‖Transport.ptrace C.N (C.m * (C.opTᴴ * C.opT)) - 1‖ ≤ linkedErr ε Λ Λ' T := by
    rw [← norm_matPtrace2_sub_one, ← toCut_apply, map_mul, map_mul, toCut_adj, ← C.data_m]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (e2.trans hle)
  -- the norms
  have r1 : ‖C.rootQ‖ ≤ Real.exp Λ := by
    rw [← norm_toCut (N := C.N), ← C.data_rootQ]; exact (norm_out_le _).trans n5
  have r2 : ‖C.rootQ⁻¹‖ ≤ Real.exp Λ := by
    rw [← norm_toCut (N := C.N), toCut_inv, ← C.data_rootQ, inv_kronecker, inv_one]
    exact (norm_out_le _).trans n6
  rw [norm_toCut] at n1 n4
  rw [← toCut_inv, norm_toCut] at n2 n3
  have t2 : ‖C.opT⁻¹‖ ≤ 2 * Real.exp (6 * Λ + ‖C.K‖) := by
    refine n2.trans ?_
    rw [Real.exp_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) zero_le_two
    have := C.regular.norm_S_mul_le
    rwa [C.data_K, norm_toCut] at this
  refine ⟨Gate.ofMulEqOne C.W C.opT C.opT⁻¹ sT (unit_mul_inv uT),
    Gate.ofMulEqOne C.W C.opD C.opD⁻¹ sD (unit_mul_inv uD),
    Gate.ofMulEqOne C.W (C.rootQ * C.opD⁻¹) (C.opD * C.rootQ⁻¹) (sQ.mul sD.inv) hκ,
    { supp_T := rfl
      supp_D := rfl
      supp_κ := rfl
      op_T := rfl
      op_D := rfl
      op_κ := rfl
      inv_κ := rfl
      exact := hex
      linked := by
        change C.opT * C.R * (C.rootQ * C.opD⁻¹) = _
        rw [← Matrix.mul_assoc, hex, Matrix.mul_assoc, unit_mul_inv uD, Matrix.mul_one]
      order_ge := (hmono (by linarith)).trans o1'
      order_le := o2'.trans (hmono (by linarith))
      gram := g2
      gram_copy := g1
      norm_T := n1
      norm_T_inv := t2
      norm_D := n4
      norm_D_inv := n3
      norm_κ := (norm_mul_le _ _).trans (by
        rw [mul_comm]; exact mul_le_mul n3 r1 (norm_nonneg _) zero_le_two)
      norm_κ_inv := (norm_mul_le _ _).trans (mul_le_mul n4 r2 (norm_nonneg _) zero_le_two) }⟩

/-! ### The use in Section 11.4 -/

namespace LinkedCut.Linked
variable {C : LinkedCut V q} {T D κ : Gate V q} {η Λ : ℝ} (h : C.Linked T D κ η Λ)
include h

theorem supportedOn_T : SupportedOn C.W T.op := h.supp_T ▸ T.supp_op
theorem supportedOn_D : SupportedOn C.W D.op := h.supp_D ▸ D.supp_op
theorem supportedOn_κ : SupportedOn C.W κ.op := h.supp_κ ▸ κ.supp_op

/-- The three gates commute with every operator off `W`. -/
theorem commute_of_off {B : Op V q} (hB : SupportedOn C.Wᶜ B) :
    Commute B T.op ∧ Commute B D.op ∧ Commute B κ.op :=
  ⟨hB.commute h.supportedOn_T disjoint_compl_left, hB.commute h.supportedOn_D disjoint_compl_left,
    hB.commute h.supportedOn_κ disjoint_compl_left⟩

/-- **Eq. (235).** `T R Σ R† T† = R G G† R†` with `Σ = κ κ†`. -/
theorem gram_eq : T.op * C.R * (κ.op * κ.opᴴ) * (T.op * C.R)ᴴ = C.R * C.G.op * (C.R * C.G.op)ᴴ := by
  rw [← h.linked, conjTranspose_mul (T.op * C.R) κ.op]
  simp only [Matrix.mul_assoc]

/-- The log costs of the three gates. -/
theorem costs (hΛ : 0 ≤ Λ) : T.CostLE (1 + 6 * Λ + ‖C.K‖) ∧ D.CostLE 1 ∧ κ.CostLE (1 + Λ) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hE : 0 ≤ Real.exp Λ := (Real.exp_pos _).le
  have hK := norm_nonneg C.K
  refine ⟨⟨h.norm_T.trans (Real.exp_le_exp.mpr (by linarith)), ?_⟩,
    ⟨h.norm_D.trans h2, h.norm_D_inv.trans h2⟩, ⟨?_, ?_⟩⟩
  · rw [add_assoc, Real.exp_add]
    exact h.norm_T_inv.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
  · rw [Real.exp_add]; exact h.norm_κ.trans (mul_le_mul_of_nonneg_right h2 hE)
  · rw [Real.exp_add]; exact h.norm_κ_inv.trans (mul_le_mul_of_nonneg_right h2 hE)

/-- **Eq. (237).** If a reference `S` agrees with the weight up to the relative error `δ`, then `κ κ†` agrees
with `S` up to `2 (η + δ)`. -/
theorem order_reference [NeZero q] {S : Op V q} {δ : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hηδ : η + δ ≤ 1 / 2)
    (hS₁ : ((1 - δ : ℝ) : ℂ) • C.Q ≤ S) (hS₂ : S ≤ ((1 + δ : ℝ) : ℂ) • C.Q) :
    ((1 - 2 * (η + δ) : ℝ) : ℂ) • S ≤ κ.op * κ.opᴴ ∧ κ.op * κ.opᴴ ≤ ((1 + 2 * (η + δ) : ℝ) : ℂ) • S :=
  change_reference C.posDef_Q.posSemidef hη hδ hηδ h.order_ge h.order_le hS₁ hS₂

/-- **The insertion of a fresh inside at the cut**, Eqs. (239) and (241). The operation `T` acts on the sites
of `W` off `N` and on the band `W ∩ N`. The sites `Z₁` of `N` are temporary, and those in `Z₂` are maximally
mixed. -/
theorem insertionPatch {Z₁ Z₂ : Finset V} (h₁ : Z₁ ⊆ C.N) (h₂ : Z₂ ⊆ C.N \ Z₁) {H η' : ℝ}
    (hm : ‖C.m‖ ≤ Real.exp (-H)) (hsmall : η + 32 * Real.exp (4 * Λ) *
      (((q : ℝ) ^ (#Z₁ + #Z₂)) ^ (3 / 2 : ℝ) * (q : ℝ) ^ #(C.W ∩ C.N)) * Real.exp (-H / 2) ≤ η')
    (hη' : η' ≤ 1 / 2) :
    InsertionPatch C.N (C.W ∩ C.N) Z₁ (C.W \ C.N) Z₂ C.m T.op H η η' where
  band := inter_subset_right
  temporary := h₁
  mixed := h₂
  outside := sdiff_disjoint
  pos := C.posSemidef_m
  supp_m := C.supportedOn_m
  trace_m := C.ptrace_m
  norm_m := hm
  supp_T := by rw [sdiff_union_inter]; exact h.supportedOn_T
  gram := h.gram
  small := by
    have h3 : ‖T.op‖ ^ 2 ≤ Real.exp (4 * Λ) := by
      calc ‖T.op‖ ^ 2 ≤ Real.exp (2 * Λ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h.norm_T 2
        _ = Real.exp (4 * Λ) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    refine le_trans (add_le_add le_rfl ?_) hsmall
    gcongr
  half := hη'

end LinkedCut.Linked

end GibbsDepth
