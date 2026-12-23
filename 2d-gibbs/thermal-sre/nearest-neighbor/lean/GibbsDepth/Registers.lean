import GibbsDepth.Spectral

/-!
# Entropies of many registers

A family of registers is a finite index type `ι` with a finite basis `R i` for every `i : ι`. Joint
basis configurations are the functions `Joint R = (i : ι) → R i`, and those of a region `A : Finset ι`
are `Part R A`. A state is a matrix `ρ` on `Joint R` with `IsDensity ρ`. Regions, copies of regions and
classical records are all registers of one family, so every information inequality is a statement about
finsets.

**Main definitions**
* `marg A ρ` is the reduction to `A`, and `place A X` is the operator `X` on `A` times the identity.
* `ent ρ` is the von Neumann entropy (zero if `ρ` is not positive semidefinite), `H ρ A = S(A)`,
  `cmi ρ A C B = I(A : C | B)` with the conditioner last, and `mi ρ A C = I(A : C)`.
* `Classical i ρ`: the register `i` is classical. `probOn K r ρ` and `condOn K r ρ` are the probability
  and the conditional state for the reading `r` of the registers in `K`. The conditional state is again a
  state of all registers. `probAt i r ρ` and `condAt i r ρ` are the versions for one register.
* `pressure K = log Tr e^{-K}` and `gibbsState K`.
* `vecJoint M` is the vector `vec M` on the registers and their copies, `Doubled R`.

**Main results**
* Changes of the family: `H_transport`, `H_merge`, `H_relabel`, `H_pull`, `H_marg`.
* Eq. (50): `H_nonneg`, `H_le_sum_log_card`, `abs_H_union_sub_le`. Strong subadditivity `H_submod` and
  weak monotonicity `H_weak` for arbitrary finsets. Purity: `H_pure`, `cmi_pure`.
* `cmi_nonneg`, the chain rule `cmi_chain` of Eq. (49), `cmi_mono`, `cmi_union_cond_le`, `cmi_le`, and the
  same for `mi`.
* Eq. (52): `H_continuity_of_marg`, `H_continuity`, `cmi_continuity`, `mi_continuity`. The dimension of the
  conditioner does not enter.
* Classical registers: `H_union_classical`, `cmi_union_classical`, `H_le_H_union_classical`, and
  `H_insert_classical`, `cmi_insert_classical` for one register.
* Eq. (51) and concavity: `H_sum_le`, `H_sub_concave`.
* Eq. (54): `ent_sub_le_pressure`, `ent_gibbsState_sub`, `abs_pressure_sub_le`.
* The canonical vector: `H_vecJoint_orig`, `H_vecJoint_compl`, `H_vecJoint_both` (Eq. (151)) and
  `cmi_vecJoint_both` (Eq. (153)).

Disjointness is assumed only where it is needed. In particular the chain rules are identities for all
finsets. Channels, measurements and trace defects are in `GibbsDepth.RegisterChannels`.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace GibbsDepth

/-! ### Technical lemmas -/

namespace Registers

section Trace
variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] [DecidableEq X] [DecidableEq Y]
  [DecidableEq W]

/-- The partial trace over `Y`, along an identification `X × Y ≃ W`. -/
def ptr (e : X × Y ≃ W) : Matrix W W ℂ →ₗ[ℂ] Matrix X X ℂ where
  toFun M := of fun x x' => ∑ y, M (e (x, y)) (e (x', y))
  map_add' M N := by ext x x'; simp [sum_add_distrib]
  map_smul' c M := by ext x x'; simp [mul_sum]

omit [Fintype X] [Fintype W] [DecidableEq X] [DecidableEq Y] [DecidableEq W] in
theorem ptr_apply (e : X × Y ≃ W) (M : Matrix W W ℂ) (x x' : X) :
    ptr e M x x' = ∑ y, M (e (x, y)) (e (x', y)) := rfl

/-- The operator `M ⊗ 1`, along an identification `X × Y ≃ W`. -/
def amp (e : X × Y ≃ W) : Matrix X X ℂ →⋆ₐ[ℂ] Matrix W W ℂ where
  toFun M := of fun w w' =>
    if (e.symm w).2 = (e.symm w').2 then M (e.symm w).1 (e.symm w').1 else 0
  map_one' := by
    ext w w'
    simp only [of_apply, one_apply, ← ite_and, ← e.symm.injective.eq_iff (a := w), Prod.ext_iff]
    exact if_congr and_comm rfl rfl
  map_mul' M N := by
    ext w w'
    simp only [of_apply, mul_apply]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    split_ifs with h
    · refine sum_congr rfl fun x _ => ?_
      rw [sum_eq_single (e.symm w).2 (fun y _ hy => by rw [if_neg hy.symm, zero_mul]) (by simp),
        if_pos rfl, if_pos h]
    · refine (sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_).symm
      by_cases h1 : (e.symm w).2 = y
      · rw [if_neg fun h2 => h (h1.trans h2), mul_zero]
      · rw [if_neg h1, zero_mul]
  map_zero' := by ext w w'; simp
  map_add' M N := by ext w w'; simp only [of_apply, Matrix.add_apply]; split_ifs <;> simp
  commutes' c := by
    ext w w'
    simp only [of_apply, algebraMap_matrix_apply, ← ite_and, ← e.symm.injective.eq_iff (a := w),
      Prod.ext_iff]
    exact if_congr and_comm rfl rfl
  map_star' M := by
    ext w w'
    simp only [of_apply, star_apply]
    by_cases h : (e.symm w).2 = (e.symm w').2
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg fun h' => h h'.symm, star_zero]

theorem amp_apply (e : X × Y ≃ W) (M : Matrix X X ℂ) (x x' : X) (y y' : Y) :
    amp e M (e (x, y)) (e (x', y')) = if y = y' then M x x' else 0 := by
  change (if (e.symm (e (x, y))).2 = (e.symm (e (x', y'))).2 then
    M (e.symm (e (x, y))).1 (e.symm (e (x', y'))).1 else 0) = _
  simp only [Equiv.symm_apply_apply]

theorem amp_conjTranspose (e : X × Y ≃ W) (M : Matrix X X ℂ) : amp e Mᴴ = (amp e M)ᴴ :=
  map_star (amp e) M

theorem ptr_mul_amp (e : X × Y ≃ W) (M : Matrix W W ℂ) (N : Matrix X X ℂ) :
    ptr e (M * amp e N) = ptr e M * N := by
  ext x x'
  simp only [ptr_apply, mul_apply, sum_mul]
  rw [sum_comm]
  refine Eq.trans ?_ (sum_congr rfl fun _ _ => rfl)
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single y (fun y' _ h => by rw [amp_apply, if_neg h, mul_zero]) (by simp), amp_apply,
    if_pos rfl]

omit [Fintype X] [Fintype W] [DecidableEq X] [DecidableEq Y] [DecidableEq W] in
theorem ptr_conjTranspose (e : X × Y ≃ W) (M : Matrix W W ℂ) : ptr e Mᴴ = (ptr e M)ᴴ := by
  ext x x'
  simp [ptr_apply, star_sum]

theorem ptr_amp_mul (e : X × Y ≃ W) (N : Matrix X X ℂ) (M : Matrix W W ℂ) :
    ptr e (amp e N * M) = N * ptr e M := by
  rw [← conjTranspose_inj, ← ptr_conjTranspose, conjTranspose_mul, ← amp_conjTranspose,
    ptr_mul_amp, conjTranspose_mul, ptr_conjTranspose]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq W] in
theorem trace_ptr (e : X × Y ≃ W) (M : Matrix W W ℂ) : (ptr e M).trace = M.trace := by
  rw [trace, trace, ← e.sum_comp, Fintype.sum_prod_type]
  rfl

theorem trace_ptr_mul (e : X × Y ≃ W) (M : Matrix W W ℂ) (N : Matrix X X ℂ) :
    (ptr e M * N).trace = (M * amp e N).trace := by
  rw [← ptr_mul_amp, trace_ptr]

omit [Fintype X] [Fintype W] [DecidableEq X] [DecidableEq Y] [DecidableEq W] in
theorem ptr_posSemidef (e : X × Y ≃ W) {M : Matrix W W ℂ} (hM : M.PosSemidef) :
    (ptr e M).PosSemidef := by
  have h : ptr e M = ∑ y, M.submatrix (fun x => e (x, y)) fun x => e (x, y) := by
    ext x x'; simp [ptr_apply, Matrix.sum_apply]
  rw [h]
  exact posSemidef_sum _ fun y _ => hM.submatrix _

theorem amp_mem_unitary (e : X × Y ≃ W) {U : Matrix X X ℂ} (hU : U ∈ unitary (Matrix X X ℂ)) :
    amp e U ∈ unitary (Matrix W W ℂ) := Unitary.map_mem (amp e) hU

theorem opNorm_unitary_le {U : Matrix X X ℂ} (hU : U ∈ unitary (Matrix X X ℂ)) : opNorm U ≤ 1 := by
  rcases isEmpty_or_nonempty X with h | h
  · have : U = 0 := by ext i; exact h.elim i
    rw [this, opNorm_zero]; exact zero_le_one
  · exact (opNorm_unitary hU).le

/-- The partial trace does not increase the trace norm. -/
theorem trNorm_ptr_le (e : X × Y ≃ W) (M : Matrix W W ℂ) : trNorm (ptr e M) ≤ trNorm M := by
  refine trNorm_le_of_forall_unitary fun U hU => ?_
  rw [trace_mul_comm, trace_ptr_mul, trace_mul_comm]
  refine (norm_trace_mul_le_opNorm_mul_trNorm _ _).trans ?_
  exact mul_le_of_le_one_left (trNorm_nonneg _) (opNorm_unitary_le (amp_mem_unitary e hU))

end Trace

section Diagonal
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem xlogx_eq {x : ℝ} (hx : 0 ≤ x) : xlogx x = -Real.negMulLog x := by
  rcases hx.eq_or_lt with rfl | h
  · simp [xlogx]
  · simp [xlogx, not_le.mpr h, Real.negMulLog]

theorem exists_diag {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ U ∈ unitaryGroup n ℂ, A = U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ :=
  ⟨hA.eigenvectorUnitary, hA.eigenvectorUnitary.2, by
    simpa only [hermFn, id_eq, star_eq_conjTranspose] using (hermFn_eq_spectral hA).symm⟩

theorem exists_mul_conjTranspose {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ B : Matrix n n ℂ, A = B * Bᴴ :=
  ⟨hermFn hA.1 Real.sqrt, by rw [(hermFn_isHermitian hA.1 _).eq, hermFn_sqrt_sq hA]⟩

omit [Fintype n] in
theorem diagonal_posSemidef {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (diagonal (fun i => (d i : ℂ))).PosSemidef :=
  PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (hd i)

theorem trace_eq_sum {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.trace.re = ∑ i, hA.eigenvalues i := by
  rw [hA.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact sum_congr rfl fun i _ => Complex.ofReal_re _

end Diagonal

end Registers

/-! ### Density matrices and their entropy -/

namespace Reg
open Registers

section Entropy
variable {m n : Type*} [Fintype m] [Fintype n]

/-- A density matrix. -/
structure IsDensity {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop where
  psd : ρ.PosSemidef
  tr : ρ.trace = 1

namespace IsDensity
variable {ρ σ : Matrix n n ℂ}

theorem nonempty (h : IsDensity ρ) : Nonempty n := by
  by_contra hn
  rw [not_nonempty_iff] at hn
  have := h.tr
  simp [trace] at this

theorem submatrix (h : IsDensity ρ) (e : m ≃ n) : IsDensity (ρ.submatrix e e) where
  psd := h.psd.submatrix e
  tr := by rw [← h.tr, trace, trace, ← e.sum_comp]; rfl

theorem transpose (h : IsDensity ρ) : IsDensity ρᵀ := ⟨h.psd.transpose, by rw [trace_transpose, h.tr]⟩

theorem ket {v : n → ℂ} (hv : vnorm v = 1) : IsDensity (ket v) :=
  ⟨ket_posSemidef v, by rw [trace_ket, hv]; simp⟩

/-- A finite mixture of density matrices is a density matrix. Terms of weight zero are arbitrary. -/
theorem sum {κ : Type*} [Fintype κ] {p : κ → ℝ} {τ : κ → Matrix n n ℂ} (hp : ∀ a, 0 ≤ p a)
    (h1 : ∑ a, p a = 1) (hτ : ∀ a, p a ≠ 0 → IsDensity (τ a)) :
    IsDensity (∑ a, (p a : ℂ) • τ a) where
  psd := posSemidef_sum _ fun a _ => by
    by_cases h : p a = 0
    · rw [h, Complex.ofReal_zero, zero_smul]; exact .zero
    · exact posSemidef_smul_nonneg (hτ a h).psd (hp a)
  tr := by
    have h : ∀ a, ((p a : ℂ) • τ a).trace = (p a : ℂ) := fun a => by
      by_cases h : p a = 0
      · rw [h, Complex.ofReal_zero, zero_smul, trace_zero]
      · rw [trace_smul, (hτ a h).tr, smul_eq_mul, mul_one]
    rw [trace_sum, sum_congr rfl fun a _ => h a, ← Complex.ofReal_sum, h1, Complex.ofReal_one]

variable [DecidableEq n]

theorem trNorm_eq (h : IsDensity ρ) : trNorm ρ = 1 := by
  have := trNorm_of_posSemidef h.psd
  rw [this, h.tr, Complex.one_re]

/-- Two densities differ by at most two in trace norm. -/
theorem trNorm_sub_le (h : IsDensity ρ) (h' : IsDensity σ) : trNorm (ρ - σ) ≤ 2 := by
  have := trNorm_add_le ρ ((-1 : ℂ) • σ)
  rw [trNorm_smul, h.trNorm_eq, h'.trNorm_eq] at this
  rw [sub_eq_add_neg, ← neg_one_smul ℂ σ]
  refine this.trans_eq ?_
  norm_num

end IsDensity

variable [DecidableEq m] [DecidableEq n]

open Classical in
/-- The von Neumann entropy `-Tr ρ log ρ` of a positive semidefinite matrix. It is zero by
convention for other matrices. -/
def ent (ρ : Matrix n n ℂ) : ℝ := if h : ρ.PosSemidef then vnEntropy h else 0

variable {ρ : Matrix n n ℂ}

theorem ent_eq (h : ρ.PosSemidef) : ent ρ = vnEntropy h := dif_pos h

theorem ent_of_not (h : ¬ ρ.PosSemidef) : ent ρ = 0 := dif_neg h

theorem ent_eq_sum (h : ρ.PosSemidef) : ent ρ = ∑ i, Real.negMulLog (h.1.eigenvalues i) := by
  rw [ent_eq h, vnEntropy, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [xlogx_eq (h.eigenvalues_nonneg i), neg_neg]

/-- The entropy read off from any diagonalization. -/
theorem ent_eq_of_diag {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) {d : n → ℝ}
    (hd : ∀ i, 0 ≤ d i) (h : ρ = U * diagonal (fun i => (d i : ℂ)) * Uᴴ) :
    ent ρ = ∑ i, Real.negMulLog (d i) := by
  have hρ : ρ.PosSemidef := h ▸ (diagonal_posSemidef hd).mul_mul_conjTranspose_same U
  rw [ent_eq hρ, vnEntropy_eq_of_unitary_diag hρ hU d h, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [xlogx_eq (hd i), neg_neg]

theorem ent_diagonal {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ent (diagonal fun i => (d i : ℂ)) = ∑ i, Real.negMulLog (d i) :=
  ent_eq_of_diag (one_mem _) hd (by simp)

@[simp] theorem ent_zero : ent (0 : Matrix n n ℂ) = 0 := by
  have := ent_diagonal (n := n) (d := fun _ => 0) fun _ => le_rfl
  simpa using this

theorem ent_of_isEmpty [IsEmpty n] (ρ : Matrix n n ℂ) : ent ρ = 0 := by
  rw [Subsingleton.elim ρ 0, ent_zero]

/-- The entropy does not depend on the labels of the basis. -/
theorem ent_submatrix (e : m ≃ n) (ρ : Matrix n n ℂ) : ent (ρ.submatrix e e) = ent ρ := by
  by_cases h : ρ.PosSemidef
  · obtain ⟨U, hU, hd⟩ := exists_diag h.1
    rw [ent_eq_of_diag hU h.eigenvalues_nonneg hd,
      ent_eq_of_diag (U := U.submatrix e e) (d := h.1.eigenvalues ∘ e) ?_
        (fun i => h.eigenvalues_nonneg _) ?_, ← e.sum_comp]
    · rfl
    · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix,
        submatrix_mul_equiv, ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hU, submatrix_one_equiv]
    · conv_lhs => rw [hd]
      rw [conjTranspose_submatrix, ← submatrix_mul_equiv _ _ _ e _, ← submatrix_mul_equiv _ _ _ e _]
      rw [submatrix_diagonal_equiv]
      rfl
  · rw [ent_of_not h, ent_of_not (by rwa [posSemidef_submatrix_equiv])]

theorem ent_transpose (ρ : Matrix n n ℂ) : ent ρᵀ = ent ρ := by
  by_cases h : ρ.PosSemidef
  · rw [ent_eq h, ent_eq h.transpose, vnEntropy_transpose h h.transpose]
  · rw [ent_of_not h, ent_of_not fun h' => h (by simpa using h'.transpose)]

/-- Entrywise complex conjugation preserves the entropy. -/
theorem ent_map_star (ρ : Matrix n n ℂ) :
    ent (ρ.map star) = ent ρ := by
  have h : ∀ M : Matrix n n ℂ, M.PosSemidef → M.map star = Mᵀ := fun M hM =>
    congrArg transpose hM.1.eq
  by_cases hρ : ρ.PosSemidef
  · rw [h ρ hρ, ent_transpose]
  · rw [ent_of_not hρ, ent_of_not fun h' => hρ ?_]
    have h1 := h'.transpose
    rw [← h _ h'] at h1
    convert h1 using 1
    ext i j
    simp

/-- `A Aᴴ` and `Aᴴ A` have the same entropy. -/
theorem ent_mul_conjTranspose (A : Matrix m n ℂ) : ent (A * Aᴴ) = ent (Aᴴ * A) := by
  rw [ent_eq (CkgGap.posSemidef_mul_conjTranspose_self A),
    ent_eq (posSemidef_conjTranspose_mul_self A), vnEntropy_mul_conjTranspose_eq_conjTranspose_mul]

/-- Isometries preserve the entropy. -/
theorem ent_isometry {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) (ρ : Matrix n n ℂ) :
    ent (V * ρ * Vᴴ) = ent ρ := by
  by_cases h : ρ.PosSemidef
  · obtain ⟨B, rfl⟩ := exists_mul_conjTranspose h
    have e : V * (B * Bᴴ) * Vᴴ = V * B * (V * B)ᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [e, ent_mul_conjTranspose, ent_mul_conjTranspose, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
  · rw [ent_of_not h, ent_of_not fun h' => h ?_]
    have := h'.conjTranspose_mul_mul_same V
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.mul_assoc, hV,
      Matrix.mul_one] at this

theorem ent_unitary {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) (ρ : Matrix n n ℂ) :
    ent (U * ρ * Uᴴ) = ent ρ :=
  ent_isometry (Unitary.star_mul_self_of_mem hU) ρ

/-- The entropy of a multiple of a density. -/
theorem ent_smul (hρ : IsDensity ρ) {p : ℝ} (hp : 0 ≤ p) :
    ent ((p : ℂ) • ρ) = p * ent ρ + Real.negMulLog p := by
  obtain ⟨U, hU, hd⟩ := exists_diag hρ.psd.1
  rw [ent_eq_of_diag (d := fun i => p * hρ.psd.1.eigenvalues i) hU
    (fun i => mul_nonneg hp (hρ.psd.eigenvalues_nonneg i)) ?_, ent_eq_sum hρ.psd]
  · simp only [Real.negMulLog_mul, sum_add_distrib, ← mul_sum, ← sum_mul, ← trace_eq_sum, hρ.tr,
      Complex.one_re, one_mul]
    ring
  · conv_lhs => rw [hd]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    congr 3
    ext i
    simp

/-- The entropy of a density is nonnegative. -/
theorem ent_nonneg (h : IsDensity ρ) : 0 ≤ ent ρ := by
  rw [ent_eq_sum h.psd]
  have h1 : ∑ i, h.psd.1.eigenvalues i = 1 := by rw [← trace_eq_sum, h.tr, Complex.one_re]
  refine sum_nonneg fun i _ => Real.negMulLog_nonneg (h.psd.eigenvalues_nonneg i) ?_
  rw [← h1]
  exact single_le_sum (fun j _ => h.psd.eigenvalues_nonneg j) (mem_univ i)

theorem ent_of_unique [Unique n] (h : IsDensity ρ) : ent ρ = 0 := by
  have h1 : ∑ i, h.psd.1.eigenvalues i = 1 := by rw [← trace_eq_sum, h.tr, Complex.one_re]
  rw [Fintype.sum_unique] at h1
  rw [ent_eq_sum h.psd, Fintype.sum_unique, h1, Real.negMulLog_one]

/-- The entropy is at most the logarithm of the dimension. -/
theorem ent_le_log_card (h : IsDensity ρ) : ent ρ ≤ Real.log (Fintype.card n) := by
  haveI := h.nonempty
  have h' := h.submatrix (Equiv.prodPUnit.{0} n)
  have h1 := abs_condEntropy_le_log_card h'.psd h'.tr
  have h2 := ent_of_unique (ρ := matPtrace1 (ρ.submatrix (Equiv.prodPUnit.{0} n) (Equiv.prodPUnit.{0} n)))
    ⟨posSemidef_matPtrace1 h'.psd, by rw [trace_matPtrace1, h'.tr]⟩
  rw [condEntropy, ← ent_eq, ← ent_eq, h2, sub_zero, ent_submatrix] at h1
  exact (le_abs_self _).trans h1

/-- The entropy is at most the logarithm of the rank. -/
theorem ent_le_log_rank (h : IsDensity ρ) : ent ρ ≤ Real.log ρ.rank := by
  set d := h.psd.1.eigenvalues
  set s := univ.filter fun i => d i ≠ 0
  have hr : ρ.rank = #s := by
    rw [h.psd.1.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have h1 : ∑ i ∈ s, d i = 1 := by
    rw [sum_filter_ne_zero, ← trace_eq_sum, h.tr, Complex.one_re]
  have hs : (0 : ℝ) < #s := by
    rw [Nat.cast_pos, card_pos, nonempty_iff_ne_empty]
    intro h0
    rw [h0, sum_empty] at h1
    exact zero_ne_one h1
  have h2 : ent ρ = ∑ i ∈ s, Real.negMulLog (d i) := by
    rw [ent_eq_sum h.psd]
    have h0 : ∀ i ∈ univ, Real.negMulLog (d i) ≠ 0 → d i ≠ 0 := fun i _ hi h0 =>
      hi (by rw [h0, Real.negMulLog_zero])
    exact (sum_filter_of_ne h0).symm
  have h3 := Real.concaveOn_negMulLog.le_map_sum (t := s) (w := fun _ => (#s : ℝ)⁻¹) (p := d)
    (fun _ _ => inv_nonneg.mpr hs.le) (by simp [hs.ne']) fun i _ => h.psd.eigenvalues_nonneg i
  simp only [smul_eq_mul, ← mul_sum] at h3
  rw [h1, ← h2, mul_one, Real.negMulLog, Real.log_inv, neg_mul_neg] at h3
  rw [hr]
  exact le_of_mul_le_mul_left h3 (inv_pos.mpr hs)

/-- Pure states have no entropy. -/
theorem ent_ket {v : n → ℂ} (hv : vnorm v = 1) : ent (ket v) = 0 := by
  have h : ket v = replicateCol Unit v * (replicateCol Unit v)ᴴ := by
    ext i j; simp [ket, vecMulVec_apply, mul_apply]
  rw [h, ent_mul_conjTranspose]
  exact ent_of_unique ⟨posSemidef_conjTranspose_mul_self _, by
    rw [trace_mul_comm, ← h, trace_ket, hv]; simp⟩

end Entropy

/-! ### Regions, reductions and local operators -/

/-- Basis configurations of a family of registers. -/
abbrev Joint {ι : Type*} (R : ι → Type*) := (i : ι) → R i

/-- Basis configurations of the registers in `A`. -/
abbrev Part {ι : Type*} (R : ι → Type*) (A : Finset ι) := (i : A) → R i

section Configurations
variable {ι : Type*} [DecidableEq ι] {R : ι → Type*} {A B C S T : Finset ι}

/-- Configurations of a disjoint union of two regions. -/
def join (hd : Disjoint A B) (hS : A ∪ B = S) : Part R A × Part R B ≃ Part R S where
  toFun p i := if h : (i : ι) ∈ A then p.1 ⟨i, h⟩ else
    p.2 ⟨i, (mem_union.mp (hS.symm ▸ i.2)).resolve_left h⟩
  invFun w := (fun i => w ⟨i, hS ▸ mem_union_left _ i.2⟩, fun i => w ⟨i, hS ▸ mem_union_right _ i.2⟩)
  left_inv p := Prod.ext (funext fun i => dif_pos i.2)
    (funext fun i => dif_neg fun h => disjoint_left.mp hd h i.2)
  right_inv w := by funext i; by_cases h : (i : ι) ∈ A <;> simp [h]

theorem join_apply_left (hd : Disjoint A B) (hS : A ∪ B = S) (x : Part R A) (y : Part R B)
    {i : ι} (h : i ∈ A) (h' : i ∈ S) : join hd hS (x, y) ⟨i, h'⟩ = x ⟨i, h⟩ := dif_pos h

theorem join_apply_right (hd : Disjoint A B) (hS : A ∪ B = S) (x : Part R A) (y : Part R B)
    {i : ι} (h : i ∈ B) (h' : i ∈ S) : join hd hS (x, y) ⟨i, h'⟩ = y ⟨i, h⟩ :=
  dif_neg fun h1 => disjoint_left.mp hd h1 h

theorem join_swap (hd : Disjoint A B) (hS : A ∪ B = S) (x : Part R A) (y : Part R B) :
    join hd hS (x, y) = join hd.symm ((union_comm B A).trans hS) (y, x) := by
  funext ⟨i, hi⟩
  rcases mem_union.mp (hS.symm ▸ hi) with h | h
  · rw [join_apply_left hd hS x y h, join_apply_right hd.symm _ y x h]
  · rw [join_apply_right hd hS x y h, join_apply_left hd.symm _ y x h]

variable [Fintype ι]

/-- Joint configurations as pairs of a configuration of `A` and one of its complement. -/
def glue (A : Finset ι) : Part R A × Part R Aᶜ ≃ Joint R where
  toFun p i := if h : i ∈ A then p.1 ⟨i, h⟩ else p.2 ⟨i, mem_compl.mpr h⟩
  invFun w := (A.restrict w, Aᶜ.restrict w)
  left_inv p := Prod.ext (funext fun i => dif_pos i.2) (funext fun i => dif_neg (mem_compl.mp i.2))
  right_inv w := by funext i; by_cases h : i ∈ A <;> simp [h]

theorem glue_apply_mem (x : Part R A) (y : Part R Aᶜ) {i : ι} (h : i ∈ A) :
    glue A (x, y) i = x ⟨i, h⟩ := dif_pos h

theorem glue_apply_notMem (x : Part R A) (y : Part R Aᶜ) {i : ι} (h : i ∉ A) :
    glue A (x, y) i = y ⟨i, mem_compl.mpr h⟩ := dif_neg h

@[simp] theorem restrict_glue (x : Part R A) (y : Part R Aᶜ) : A.restrict (glue A (x, y)) = x :=
  congrArg Prod.fst ((glue A).symm_apply_apply (x, y))

@[simp] theorem restrict_compl_glue (x : Part R A) (y : Part R Aᶜ) :
    Aᶜ.restrict (glue A (x, y)) = y :=
  congrArg Prod.snd ((glue A).symm_apply_apply (x, y))

@[simp] theorem glue_restrict (w : Joint R) : glue A (A.restrict w, Aᶜ.restrict w) = w :=
  (glue A).apply_symm_apply w

theorem glue_symm_apply (w : Joint R) : (glue A).symm w = (A.restrict w, Aᶜ.restrict w) := rfl

theorem disjoint_compl_union (hS : A ∪ B = S) : Disjoint B Sᶜ :=
  disjoint_compl_right.mono_left (hS ▸ subset_union_right)

theorem union_compl_eq (hd : Disjoint A B) (hS : A ∪ B = S) : B ∪ Sᶜ = Aᶜ := by
  have h := @disjoint_left _ A B
  ext i
  rw [mem_union, mem_compl, mem_compl, ← hS, mem_union]
  exact ⟨fun h1 h2 => h1.elim (h.mp hd h2) fun h3 => h3 (.inl h2),
    fun h1 => or_iff_not_imp_left.mpr fun h2 h3 => h3.elim h1 h2⟩

theorem glue_join (hd : Disjoint A B) (hS : A ∪ B = S) (x : Part R A) (y : Part R B)
    (z : Part R Sᶜ) : glue S (join hd hS (x, y), z) =
      glue A (x, join (disjoint_compl_union hS) (union_compl_eq hd hS) (y, z)) := by
  funext i
  by_cases hA : i ∈ A
  · have h : i ∈ S := hS ▸ mem_union_left _ hA
    rw [glue_apply_mem _ _ h, glue_apply_mem _ _ hA, join_apply_left hd hS x y hA]
  · rw [glue_apply_notMem _ _ hA]
    by_cases hB : i ∈ B
    · have h : i ∈ S := hS ▸ mem_union_right _ hB
      rw [glue_apply_mem _ _ h, join_apply_right hd hS x y hB, join_apply_left _ _ y z hB]
    · have h : i ∉ S := fun h => (mem_union.mp (hS.symm ▸ h)).elim hA hB
      rw [glue_apply_notMem _ _ h, join_apply_right _ _ y z (mem_compl.mpr h)]

/-- Configurations of all registers. -/
def univEquiv : Part R univ ≃ Joint R where
  toFun x i := x ⟨i, mem_univ i⟩
  invFun w i := w i
  left_inv _ := rfl
  right_inv _ := rfl

end Configurations

section Reductions
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A B C S T : Finset ι} {ρ σ : Matrix (Joint R) (Joint R) ℂ}

/-- The reduction of a matrix to the registers in `A`: the partial trace over all others. -/
def marg (A : Finset ι) : Matrix (Joint R) (Joint R) ℂ →ₗ[ℂ] Matrix (Part R A) (Part R A) ℂ :=
  ptr (glue A)

/-- The operator that acts as `X` on the registers in `A` and as the identity on the others. -/
def place (A : Finset ι) : Matrix (Part R A) (Part R A) ℂ →⋆ₐ[ℂ] Matrix (Joint R) (Joint R) ℂ :=
  amp (glue A)

/-- The partial trace from the registers in `B` to those in a subset `A`. -/
def margSub (h : A ⊆ B) : Matrix (Part R B) (Part R B) ℂ →ₗ[ℂ] Matrix (Part R A) (Part R A) ℂ :=
  ptr (join disjoint_sdiff (union_sdiff_of_subset h))

/-- The operator on `B` that acts as `X` on `A` and as the identity on the rest of `B`. -/
def placeSub (h : A ⊆ B) :
    Matrix (Part R A) (Part R A) ℂ →⋆ₐ[ℂ] Matrix (Part R B) (Part R B) ℂ :=
  amp (join disjoint_sdiff (union_sdiff_of_subset h))

omit [∀ i, DecidableEq (R i)] in
theorem marg_apply (A : Finset ι) (ρ : Matrix (Joint R) (Joint R) ℂ) (x y : Part R A) :
    marg A ρ x y = ∑ z : Part R Aᶜ, ρ (glue A (x, z)) (glue A (y, z)) := rfl

theorem place_glue_apply (X : Matrix (Part R A) (Part R A) ℂ) (x x' : Part R A) (y y' : Part R Aᶜ) :
    place A X (glue A (x, y)) (glue A (x', y')) = if y = y' then X x x' else 0 := amp_apply _ X x x' y y'

/-- An entry of `place A X` vanishes unless its two configurations agree off `A`. -/
theorem place_apply (X : Matrix (Part R A) (Part R A) ℂ) (w w' : Joint R) :
    place A X w w' = if ∀ i, i ∉ A → w i = w' i then X (A.restrict w) (A.restrict w') else 0 := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (glue A).surjective w
  obtain ⟨⟨x', y'⟩, rfl⟩ := (glue A).surjective w'
  rw [place, amp_apply, restrict_glue, restrict_glue]
  refine if_congr ⟨fun h i hi => ?_, fun h => funext fun i => ?_⟩ rfl rfl
  · rw [glue_apply_notMem _ _ hi, glue_apply_notMem _ _ hi, h]
  · have hi := mem_compl.mp i.2
    have := h i hi
    rwa [glue_apply_notMem _ _ hi, glue_apply_notMem _ _ hi] at this

omit [∀ i, DecidableEq (R i)] in
theorem ptr_join (hd : Disjoint A B) (hS : A ∪ B = S) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    ptr (join hd hS) (marg S ρ) = marg A ρ := by
  ext x x'
  rw [marg_apply, ptr_apply, ← (join (disjoint_compl_union hS) (union_compl_eq hd hS)).sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  rw [glue_join, glue_join]

omit [∀ i, DecidableEq (R i)] in
/-- Reductions can be taken in stages. -/
@[simp] theorem margSub_marg (h : A ⊆ B) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    margSub h (marg B ρ) = marg A ρ := ptr_join _ _ ρ

omit [∀ i, DecidableEq (R i)] in
@[simp] theorem trace_marg (A : Finset ι) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    (marg A ρ).trace = ρ.trace := trace_ptr _ ρ

/-- Duality between the reduction to `A` and the operators acting on `A`. -/
theorem trace_marg_mul (A : Finset ι) (ρ : Matrix (Joint R) (Joint R) ℂ)
    (X : Matrix (Part R A) (Part R A) ℂ) : (marg A ρ * X).trace = (ρ * place A X).trace :=
  trace_ptr_mul _ ρ X

/-- The reduction is determined by the expectations of the operators acting on `A`. -/
theorem marg_eq_iff {M : Matrix (Part R A) (Part R A) ℂ} :
    marg A ρ = M ↔ ∀ X, (ρ * place A X).trace = (M * X).trace := by
  simp only [ext_iff_trace_mul_right, trace_marg_mul]

theorem marg_mul_place (A : Finset ι) (ρ : Matrix (Joint R) (Joint R) ℂ)
    (X : Matrix (Part R A) (Part R A) ℂ) : marg A (ρ * place A X) = marg A ρ * X :=
  ptr_mul_amp _ ρ X

theorem marg_place_mul (A : Finset ι) (X : Matrix (Part R A) (Part R A) ℂ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : marg A (place A X * ρ) = X * marg A ρ :=
  ptr_amp_mul _ X ρ

/-- An operator on `A ⊆ B` can be placed in two stages. -/
theorem place_placeSub (h : A ⊆ B) (X : Matrix (Part R A) (Part R A) ℂ) :
    place B (placeSub h X) = place A X := by
  rw [ext_iff_trace_mul_left]
  intro ρ
  rw [← trace_marg_mul, placeSub, ← trace_ptr_mul, ← trace_marg_mul]
  exact congrArg (fun M => (M * X).trace) (margSub_marg h ρ)

@[simp] theorem place_conjTranspose (A : Finset ι) (X : Matrix (Part R A) (Part R A) ℂ) :
    place A Xᴴ = (place A X)ᴴ := amp_conjTranspose _ X

omit [Fintype ι] in
@[simp] theorem placeSub_conjTranspose (h : A ⊆ B) (X : Matrix (Part R A) (Part R A) ℂ) :
    placeSub h Xᴴ = (placeSub h X)ᴴ := amp_conjTranspose _ X

/-- Operators on `A ⊆ B` can be applied before or after the reduction to `B`. -/
theorem marg_place_mul_mul (h : A ⊆ B) (X Y : Matrix (Part R A) (Part R A) ℂ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    marg B (place A X * ρ * place A Y) = placeSub h X * marg B ρ * placeSub h Y := by
  rw [← place_placeSub h X, ← place_placeSub h Y, marg_mul_place, marg_place_mul]

/-- Conjugation by an operator on `A ⊆ B` commutes with the reduction to `B`. -/
theorem marg_place_conj (h : A ⊆ B) (X : Matrix (Part R A) (Part R A) ℂ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : marg B (place A X * ρ * (place A X)ᴴ) =
      placeSub h X * marg B ρ * (placeSub h X)ᴴ := by
  rw [← place_conjTranspose, marg_place_mul_mul h, placeSub_conjTranspose]

theorem place_compl_apply (Y : Matrix (Part R Aᶜ) (Part R Aᶜ) ℂ) (x x' : Part R A)
    (y y' : Part R Aᶜ) :
    place Aᶜ Y (glue A (x, y)) (glue A (x', y')) = if x = x' then Y y y' else 0 := by
  rw [place_apply, restrict_compl_glue, restrict_compl_glue]
  refine if_congr ⟨fun h => funext fun i => ?_, fun h i hi => ?_⟩ rfl rfl
  · have := h i (by simp)
    rwa [glue_apply_mem _ _ i.2, glue_apply_mem _ _ i.2] at this
  · have hi : i ∈ A := by simpa using hi
    rw [glue_apply_mem _ _ hi, glue_apply_mem _ _ hi, h]

/-- Operators on disjoint sets of registers commute. -/
theorem place_commute (h : Disjoint A B) (X : Matrix (Part R A) (Part R A) ℂ)
    (Y : Matrix (Part R B) (Part R B) ℂ) : Commute (place A X) (place B Y) := by
  have hB : B ⊆ Aᶜ := subset_compl_iff_disjoint_left.mpr h
  rw [← place_placeSub hB]
  generalize placeSub hB Y = Y
  ext w w'
  obtain ⟨⟨x, y⟩, rfl⟩ := (glue A).surjective w
  obtain ⟨⟨x', y'⟩, rfl⟩ := (glue A).surjective w'
  rw [mul_apply, mul_apply, ← (glue A).sum_comp, ← (glue A).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [place_glue_apply, place_compl_apply, ite_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq,
    sum_ite_eq', mem_univ, if_true, sum_ite_irrel, sum_const_zero]
  exact mul_comm _ _

theorem place_injective [Nonempty (Joint R)] (A : Finset ι) :
    Function.Injective (place (R := R) A) := by
  intro X Y h
  obtain ⟨w⟩ := ‹Nonempty (Joint R)›
  ext x x'
  have := congrFun (congrFun h (glue A (x, Aᶜ.restrict w))) (glue A (x', Aᶜ.restrict w))
  rwa [place_glue_apply, place_glue_apply, if_pos rfl, if_pos rfl] at this

omit [∀ i, DecidableEq (R i)] in
theorem marg_posSemidef (A : Finset ι) (h : ρ.PosSemidef) : (marg A ρ).PosSemidef :=
  ptr_posSemidef _ h

omit [∀ i, DecidableEq (R i)] in
theorem marg_conjTranspose (A : Finset ι) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    marg A ρᴴ = (marg A ρ)ᴴ := ptr_conjTranspose _ ρ

omit [∀ i, DecidableEq (R i)] in
theorem marg_isHermitian (A : Finset ι) (h : ρ.IsHermitian) : (marg A ρ).IsHermitian := by
  rw [IsHermitian, ← marg_conjTranspose, h.eq]

omit [∀ i, DecidableEq (R i)] in
/-- Reductions preserve the positive semidefinite order. -/
theorem marg_mono (A : Finset ι) (h : ρ ≤ σ) : marg A ρ ≤ marg A σ := by
  rw [Matrix.le_iff] at h ⊢
  rw [← map_sub]
  exact marg_posSemidef A h

omit [∀ i, DecidableEq (R i)] in
/-- Reductions of densities are densities. -/
theorem IsDensity.marg (h : IsDensity ρ) (A : Finset ι) : IsDensity (marg A ρ) :=
  ⟨marg_posSemidef A h.psd, by rw [trace_marg, h.tr]⟩

omit [∀ i, DecidableEq (R i)] in
theorem IsDensity.nonempty_register (h : IsDensity ρ) (i : ι) : Nonempty (R i) :=
  h.nonempty.map fun w => w i

/-- Reductions do not increase the trace norm. -/
theorem trNorm_marg_le (A : Finset ι) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    trNorm (marg A ρ) ≤ trNorm ρ := trNorm_ptr_le _ ρ

/-- Reductions are contractions for the trace norm. -/
theorem trNorm_marg_sub_le (A : Finset ι) (ρ σ : Matrix (Joint R) (Joint R) ℂ) :
    trNorm (marg A ρ - marg A σ) ≤ trNorm (ρ - σ) := by
  rw [← map_sub]; exact trNorm_marg_le A _

/-- Reductions to smaller regions are closer in trace norm. -/
theorem trNorm_marg_mono (h : A ⊆ B) (ρ σ : Matrix (Joint R) (Joint R) ℂ) :
    trNorm (marg A ρ - marg A σ) ≤ trNorm (marg B ρ - marg B σ) := by
  rw [← margSub_marg h, ← margSub_marg h, ← map_sub]
  exact trNorm_ptr_le _ _

omit [∀ i, DecidableEq (R i)] in
/-- The reduction to `B` determines those to its subsets. -/
theorem marg_eq_of_subset (h : A ⊆ B) (e : marg B ρ = marg B σ) : marg A ρ = marg A σ := by
  rw [← margSub_marg h, ← margSub_marg h, e]

omit [∀ i, DecidableEq (R i)] in
/-- The reduction to all registers is the matrix itself, up to labels. -/
theorem marg_univ (ρ : Matrix (Joint R) (Joint R) ℂ) :
    marg univ ρ = ρ.submatrix univEquiv univEquiv := by
  ext x y
  have hz : ∀ (x : Part R univ) (z : Part R univᶜ), glue univ (x, z) = univEquiv x := fun x z =>
    funext fun i => glue_apply_mem x z (mem_univ i)
  haveI : Unique (Part R univᶜ) :=
    { default := fun i => absurd (mem_univ _) (mem_compl.mp i.2)
      uniq := fun z => funext fun i => absurd (mem_univ _) (mem_compl.mp i.2) }
  rw [marg_apply, submatrix_apply]
  simp only [hz, sum_const, card_univ, Fintype.card_unique, one_smul]

/-! ### Entropies of regions -/

/-- `S(A)`, the entropy of the registers in `A`. -/
def H (ρ : Matrix (Joint R) (Joint R) ℂ) (A : Finset ι) : ℝ := ent (marg A ρ)

/-- `I(A : C | B)`, for disjoint `A`, `C`, `B`. The conditioner is the last argument. -/
def cmi (ρ : Matrix (Joint R) (Joint R) ℂ) (A C B : Finset ι) : ℝ :=
  H ρ (A ∪ B) + H ρ (B ∪ C) - H ρ B - H ρ (A ∪ B ∪ C)

/-- `I(A : C)`, for disjoint `A` and `C`. -/
def mi (ρ : Matrix (Joint R) (Joint R) ℂ) (A C : Finset ι) : ℝ := H ρ A + H ρ C - H ρ (A ∪ C)

theorem H_eq_of_subset (h : A ⊆ B) (e : marg B ρ = marg B σ) : H ρ A = H σ A := by
  rw [H, H, marg_eq_of_subset h e]

/-- The entropy of all registers. -/
theorem H_univ (ρ : Matrix (Joint R) (Joint R) ℂ) : H ρ univ = ent ρ := by
  rw [H, marg_univ, ent_submatrix]

omit [∀ i, DecidableEq (R i)] in
theorem marg_transpose (A : Finset ι) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    marg A ρᵀ = (marg A ρ)ᵀ := rfl

/-- Transposition in the product basis preserves the entropies of all regions. -/
theorem H_transpose (ρ : Matrix (Joint R) (Joint R) ℂ) (A : Finset ι) : H ρᵀ A = H ρ A := by
  rw [H, marg_transpose, ent_transpose, H]

omit [∀ i, DecidableEq (R i)] in
theorem marg_map_star (A : Finset ι) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    marg A (ρ.map star) = (marg A ρ).map star := by
  ext x y
  simp [marg_apply]

/-- Entrywise complex conjugation preserves the entropies of all regions. -/
theorem H_map_star (ρ : Matrix (Joint R) (Joint R) ℂ) (A : Finset ι) : H (ρ.map star) A = H ρ A := by
  rw [H, marg_map_star, ent_map_star, H]

variable {ι' : Type*} [Fintype ι'] [DecidableEq ι'] {R' : ι' → Type*} [∀ i, Fintype (R' i)]
  [∀ i, DecidableEq (R' i)]

/-- Regions of two families have the same entropy if their reductions agree up to labels. -/
theorem H_eq_of_equiv {ρ' : Matrix (Joint R') (Joint R') ℂ} {A' : Finset ι'}
    (f : Part R' A' ≃ Part R A) (h : marg A' ρ' = (marg A ρ).submatrix f f) : H ρ' A' = H ρ A := by
  rw [H, H, h, ent_submatrix]

theorem H_of_isEmpty [IsEmpty (Joint R)] (ρ : Matrix (Joint R) (Joint R) ℂ) (A : Finset ι) :
    H ρ A = 0 := by
  rw [H, Subsingleton.elim ρ 0, map_zero, ent_zero]

/-- Change of register family. The equivalence `e` of joint configurations matches the letters on
`A'` with those on `A`, and the letters off `A'` with those off `A`. -/
theorem H_transport (e : Joint R' ≃ Joint R) {A' : Finset ι'} {A : Finset ι}
    (h1 : ∀ w w', (∀ j ∈ A', w j = w' j) ↔ ∀ i ∈ A, e w i = e w' i)
    (h2 : ∀ w w', (∀ j ∉ A', w j = w' j) ↔ ∀ i ∉ A, e w i = e w' i)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : H (ρ.submatrix e e) A' = H ρ A := by
  rcases isEmpty_or_nonempty (Joint R') with hR | ⟨⟨w₀⟩⟩
  · haveI : IsEmpty (Joint R) := e.symm.isEmpty
    rw [H_of_isEmpty, H_of_isEmpty]
  have k1 : ∀ x x' : Part R' A', ∀ z z', (∀ i ∈ A, e (glue A' (x, z)) i = e (glue A' (x', z')) i) ↔
      x = x' := by
    intro x x' z z'
    rw [← h1]
    refine ⟨fun h => funext fun j => ?_, fun h j hj => ?_⟩
    · have := h j j.2
      rwa [glue_apply_mem _ _ j.2, glue_apply_mem _ _ j.2] at this
    · rw [glue_apply_mem _ _ hj, glue_apply_mem _ _ hj, h]
  have k2 : ∀ x x' : Part R' A', ∀ z z', (∀ i ∉ A, e (glue A' (x, z)) i = e (glue A' (x', z')) i) ↔
      z = z' := by
    intro x x' z z'
    rw [← h2]
    refine ⟨fun h => funext fun j => ?_, fun h j hj => ?_⟩
    · have hj := mem_compl.mp j.2
      have := h j hj
      rwa [glue_apply_notMem _ _ hj, glue_apply_notMem _ _ hj] at this
    · rw [glue_apply_notMem _ _ hj, glue_apply_notMem _ _ hj, h]
  set x₀ := A'.restrict w₀
  set z₀ := A'ᶜ.restrict w₀
  let f : Part R' A' → Part R A := fun x => A.restrict (e (glue A' (x, z₀)))
  let g : Part R' A'ᶜ → Part R Aᶜ := fun z => Aᶜ.restrict (e (glue A' (x₀, z)))
  have hfg : ∀ x z, e (glue A' (x, z)) = glue A (f x, g z) := by
    intro x z
    funext i
    by_cases hi : i ∈ A
    · rw [glue_apply_mem _ _ hi]
      exact (k1 x x z z₀).mpr rfl i hi
    · rw [glue_apply_notMem _ _ hi]
      exact (k2 x x₀ z z).mpr rfl i hi
  have hf : f.Bijective := by
    refine ⟨fun x x' h => (k1 x x' z₀ z₀).mp fun i hi => congrFun h ⟨i, hi⟩, fun y => ?_⟩
    obtain ⟨⟨x, z⟩, hw⟩ := (glue A').surjective (e.symm (glue A (y, Aᶜ.restrict (e w₀))))
    refine ⟨x, funext fun i => ?_⟩
    have := (k1 x x z₀ z).mpr rfl i i.2
    rw [hw, Equiv.apply_symm_apply, glue_apply_mem _ _ i.2] at this
    exact this
  have hg : g.Bijective := by
    refine ⟨fun z z' h => (k2 x₀ x₀ z z').mp fun i hi => congrFun h ⟨i, mem_compl.mpr hi⟩, fun y => ?_⟩
    obtain ⟨⟨x, z⟩, hw⟩ := (glue A').surjective (e.symm (glue A (A.restrict (e w₀), y)))
    refine ⟨z, funext fun i => ?_⟩
    have hi := mem_compl.mp i.2
    have := (k2 x₀ x z z).mpr rfl i hi
    rw [hw, Equiv.apply_symm_apply, glue_apply_notMem _ _ hi] at this
    exact this
  refine H_eq_of_equiv (Equiv.ofBijective f hf) ?_
  ext x x'
  rw [marg_apply, submatrix_apply, marg_apply, ← (Equiv.ofBijective g hg).sum_comp]
  exact sum_congr rfl fun z _ => by rw [submatrix_apply, hfg, hfg]; rfl

/-- The equivalence `e` identifies the register `j` of a coarser family with the group of registers
`i` with `f i = j`. -/
def Respects (f : ι → ι') (e : Joint R' ≃ Joint R) : Prop :=
  ∀ (w w' : Joint R') (j : ι'), w j = w' j ↔ ∀ i, f i = j → e w i = e w' i

/-- Merging registers: a set of merged registers has the entropy of its preimage. -/
theorem H_merge {f : ι → ι'} {e : Joint R' ≃ Joint R} (h : Respects f e)
    (ρ : Matrix (Joint R) (Joint R) ℂ) (A : Finset ι') :
    H (ρ.submatrix e e) A = H ρ (univ.filter fun i => f i ∈ A) := by
  refine H_transport e (fun w w' => ?_) (fun w w' => ?_) ρ
  · simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun k i hi => (h w w' (f i)).mp (k _ hi) i rfl,
      fun k j hj => (h w w' j).mpr fun i hi => k i (hi ▸ hj)⟩
  · simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun k i hi => (h w w' (f i)).mp (k _ hi) i rfl,
      fun k j hj => (h w w' j).mpr fun i hi => k i (hi ▸ hj)⟩

/-- Relabeling of registers along `f`, with identifications of the local bases. -/
theorem H_relabel (f : ι' ≃ ι) (g : ∀ j, R' j ≃ R (f j)) (ρ : Matrix (Joint R) (Joint R) ℂ)
    (A : Finset ι') : H (ρ.submatrix (f.piCongr g) (f.piCongr g)) A = H ρ (A.map f.toEmbedding) := by
  refine H_transport _ (fun w w' => ?_) (fun w w' => ?_) ρ <;>
  · rw [f.surjective.forall]
    simp [Equiv.piCongr_apply_apply]

/-- The canonical coarser family: the register `j` collects all registers `i` with `f i = j`. -/
abbrev Merged (f : ι → ι') (R : ι → Type*) (j : ι') := (i : {i // f i = j}) → R i

/-- The joint configurations of `Merged f R` are those of `R`. -/
def mergeEquiv (f : ι → ι') (R : ι → Type*) : Joint (Merged f R) ≃ Joint R where
  toFun w i := w (f i) ⟨i, rfl⟩
  invFun w _ i := w i
  left_inv w := by funext j ⟨i, hi⟩; subst hi; rfl
  right_inv _ := rfl

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] [Fintype ι']
  [DecidableEq ι'] in
theorem respects_mergeEquiv (f : ι → ι') : Respects f (mergeEquiv f R) := by
  intro w w' j
  refine ⟨fun h i hi => ?_, fun h => funext fun ⟨i, hi⟩ => ?_⟩
  · subst hi; exact congrFun h _
  · subst hi; exact h i rfl

/-- Merging registers, for the canonical coarser family. -/
theorem H_merged (f : ι → ι') (ρ : Matrix (Joint R) (Joint R) ℂ) (A : Finset ι') :
    H (ρ.submatrix (mergeEquiv f R) (mergeEquiv f R)) A = H ρ (univ.filter fun i => f i ∈ A) :=
  H_merge (respects_mergeEquiv f) ρ A

/-! ### Subfamilies of registers -/

/-- The registers of a region of a subfamily, as registers of its image. -/
def imageEquiv (φ : ι' ↪ ι) {A : Finset ι'} {S : Finset ι} (hS : A.map φ = S) : A ≃ S :=
  Equiv.ofBijective (fun j => ⟨φ j, hS ▸ mem_map_of_mem φ j.2⟩)
    ⟨fun j j' h => Subtype.ext (φ.injective (congrArg Subtype.val h)), fun i => by
      obtain ⟨j, hj, h⟩ := mem_map.mp (show (i : ι) ∈ A.map φ by rw [hS]; exact i.2)
      exact ⟨⟨j, hj⟩, Subtype.ext h⟩⟩

/-- Configurations of a region of a subfamily, as configurations of its image. -/
def mapPart (φ : ι' ↪ ι) {A : Finset ι'} {S : Finset ι} (hS : A.map φ = S) :
    Part (fun j => R (φ j)) A ≃ Part R S :=
  Equiv.piCongrLeft (fun i : S => R i) (imageEquiv φ hS)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] [Fintype ι']
  [DecidableEq ι'] in
theorem mapPart_apply (φ : ι' ↪ ι) {A : Finset ι'} {S : Finset ι} (hS : A.map φ = S)
    (w : Part (fun j => R (φ j)) A) {j : ι'} (hj : j ∈ A) (h : φ j ∈ S) :
    mapPart φ hS w ⟨φ j, h⟩ = w ⟨j, hj⟩ :=
  Equiv.piCongrLeft_apply_apply (fun i : S => R i) (imageEquiv φ hS) w ⟨j, hj⟩

omit [∀ i, DecidableEq (R i)] in
theorem marg_pull_aux (φ : ι' ↪ ι) {S : Finset ι} (hS : univ.map φ = S)
    (E : Joint (fun j => R (φ j)) ≃ Part R S) (hE : ∀ w j h, E w ⟨φ j, h⟩ = w j)
    (ρ : Matrix (Joint R) (Joint R) ℂ) (A : Finset ι') :
    marg A ((marg S ρ).submatrix E E) =
      (marg (A.map φ) ρ).submatrix (mapPart φ rfl) (mapPart φ rfl) := by
  have hd : Disjoint (A.map φ) (Aᶜ.map φ) := (disjoint_map φ).mpr disjoint_compl_right
  have hS' : A.map φ ∪ Aᶜ.map φ = S := by rw [← map_union, union_compl, hS]
  have key : ∀ (x : Part (fun j => R (φ j)) A) (z : Part (fun j => R (φ j)) Aᶜ),
      E (glue A (x, z)) = join hd hS' (mapPart φ rfl x, mapPart φ rfl z) := by
    intro x z
    funext ⟨i, hi⟩
    obtain ⟨j, -, rfl⟩ := mem_map.mp (hS.symm ▸ hi)
    rw [hE]
    by_cases hj : j ∈ A
    · rw [glue_apply_mem _ _ hj, join_apply_left _ _ _ _ (mem_map_of_mem φ hj),
        mapPart_apply φ rfl x hj]
    · have hj' := mem_compl.mpr hj
      rw [glue_apply_notMem _ _ hj, join_apply_right _ _ _ _ (mem_map_of_mem φ hj'),
        mapPart_apply φ rfl z hj']
  ext x x'
  rw [submatrix_apply, ← ptr_join hd hS', ptr_apply, marg_apply, ← (mapPart φ rfl).sum_comp]
  exact sum_congr rfl fun z _ => by rw [submatrix_apply, key, key]

/-- The state of the registers `φ j`, as a matrix over the family `R ∘ φ`. -/
def pull (φ : ι' ↪ ι) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    Matrix (Joint fun j => R (φ j)) (Joint fun j => R (φ j)) ℂ :=
  (marg (univ.map φ) ρ).submatrix (univEquiv.symm.trans (mapPart φ rfl))
    (univEquiv.symm.trans (mapPart φ rfl))

omit [∀ i, DecidableEq (R i)] [DecidableEq ι'] in
theorem pull_apply (φ : ι' ↪ ι) (ρ : Matrix (Joint R) (Joint R) ℂ) (x y : Joint fun j => R (φ j)) :
    pull φ ρ x y = ∑ z : Part R (univ.map φ)ᶜ,
      ρ (glue (univ.map φ) (mapPart φ rfl (univEquiv.symm x), z))
        (glue (univ.map φ) (mapPart φ rfl (univEquiv.symm y), z)) := rfl

omit [∀ i, DecidableEq (R i)] in
@[simp] theorem trace_pull (φ : ι' ↪ ι) (ρ : Matrix (Joint R) (Joint R) ℂ) : (pull φ ρ).trace = ρ.trace := by
  rw [← trace_marg (univ.map φ) ρ, trace, trace,
    ← (univEquiv.symm.trans (mapPart (R := R) φ rfl)).sum_comp]
  rfl

omit [∀ i, DecidableEq (R i)] in
theorem marg_pull (φ : ι' ↪ ι) (ρ : Matrix (Joint R) (Joint R) ℂ) (A : Finset ι') :
    marg A (pull φ ρ) = (marg (A.map φ) ρ).submatrix (mapPart φ rfl) (mapPart φ rfl) :=
  marg_pull_aux φ rfl _ (fun w _ h => mapPart_apply φ rfl (univEquiv.symm w) (mem_univ _) h) ρ A

/-- The entropies of a subfamily of registers. -/
theorem H_pull (φ : ι' ↪ ι) (ρ : Matrix (Joint R) (Joint R) ℂ) (A : Finset ι') :
    H (pull φ ρ) A = H ρ (A.map φ) := H_eq_of_equiv _ (marg_pull φ ρ A)

omit [∀ i, DecidableEq (R i)] in
theorem IsDensity.pull (h : IsDensity ρ) (φ : ι' ↪ ι) : IsDensity (pull φ ρ) :=
  (h.marg _).submatrix _

/-- The reduction to `B` is a state of the registers in `B`. Its entropies are those of `ρ`. -/
theorem H_marg (B : Finset ι) (ρ : Matrix (Joint R) (Joint R) ℂ) (A : Finset B) :
    H (R := fun i : B => R i) (marg B ρ) A = H ρ (A.map (Function.Embedding.subtype _)) :=
  H_eq_of_equiv (mapPart (Function.Embedding.subtype _) rfl)
    (marg_pull_aux (Function.Embedding.subtype _) attach_map_val (Equiv.refl _) (fun _ _ _ => rfl) ρ A)

/-- The entropies of `marg B ρ` for the part of a region inside `B`. -/
theorem H_marg_subtype (B : Finset ι) (ρ : Matrix (Joint R) (Joint R) ℂ) (A : Finset ι) :
    H (R := fun i : B => R i) (marg B ρ) (A.subtype (· ∈ B)) = H ρ (A ∩ B) := by
  rw [H_marg]
  congr 1
  ext i
  simp

end Reductions

/-! ### Entropy inequalities -/

section Matrices
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]
  [DecidableEq Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
  {M : Matrix ((X × Y) × Z) ((X × Y) × Z) ℂ}

/-- Strong subadditivity for a matrix on three systems. -/
theorem ent_ssa (hM : M.PosSemidef) :
    ent M + ent (matPtrace1 (matPtrace2 M)) ≤
      ent (matPtrace2 M) + ent (matPtrace1 (matReindex (Equiv.prodAssoc X Y Z).symm M)) := by
  have h := strong_subadditivity hM
  dsimp only at h
  rwa [← ent_eq, ← ent_eq, ← ent_eq, ← ent_eq] at h

/-- Weak monotonicity for a matrix on three systems. -/
theorem ent_weak (hM : M.PosSemidef) :
    ent (matPtrace2 (matPtrace2 M)) +
        ent (matPtrace1 (matPtrace1 (matReindex (Equiv.prodAssoc X Y Z).symm M))) ≤
      ent (matPtrace2 M) + ent (matPtrace1 (matReindex (Equiv.prodAssoc X Y Z).symm M)) := by
  have h := weak_monotonicity hM
  dsimp only at h
  rwa [← ent_eq, ← ent_eq, ← ent_eq, ← ent_eq] at h

end Matrices

section Inequalities
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A B C D S : Finset ι} {ρ σ : Matrix (Joint R) (Joint R) ℂ}

omit [∀ i, DecidableEq (R i)] in
theorem matPtrace2_marg (hd : Disjoint A B) (hS : A ∪ B = S) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    matPtrace2 ((marg S ρ).submatrix (join hd hS) (join hd hS)) = marg A ρ := ptr_join hd hS ρ

omit [∀ i, DecidableEq (R i)] in
theorem matPtrace1_marg (hd : Disjoint A B) (hS : A ∪ B = S) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    matPtrace1 ((marg S ρ).submatrix (join hd hS) (join hd hS)) = marg B ρ := by
  rw [← ptr_join hd.symm ((union_comm B A).trans hS)]
  ext y y'
  exact sum_congr rfl fun x _ => by
    rw [submatrix_apply, join_swap hd hS x y, join_swap hd hS x y']

/-- The reduction to two disjoint regions, as a matrix on pairs of their configurations. -/
def pair (hd : Disjoint A B) : Matrix (Joint R) (Joint R) ℂ →ₗ[ℂ]
    Matrix (Part R A × Part R B) (Part R A × Part R B) ℂ where
  toFun ρ := (marg (A ∪ B) ρ).submatrix (join hd rfl) (join hd rfl)
  map_add' ρ σ := by rw [map_add]; rfl
  map_smul' c ρ := by rw [map_smul]; rfl

omit [∀ i, DecidableEq (R i)] in
theorem pair_eq (hd : Disjoint A B) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    pair hd ρ = (marg (A ∪ B) ρ).submatrix (join hd rfl) (join hd rfl) := rfl

omit [∀ i, DecidableEq (R i)] in
@[simp] theorem matPtrace2_pair (hd : Disjoint A B) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    matPtrace2 (pair hd ρ) = marg A ρ := matPtrace2_marg hd rfl ρ

omit [∀ i, DecidableEq (R i)] in
@[simp] theorem matPtrace1_pair (hd : Disjoint A B) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    matPtrace1 (pair hd ρ) = marg B ρ := matPtrace1_marg hd rfl ρ

omit [∀ i, DecidableEq (R i)] in
theorem IsDensity.pair (h : IsDensity ρ) (hd : Disjoint A B) : IsDensity (pair hd ρ) :=
  (h.marg _).submatrix _

theorem ent_pair (hd : Disjoint A B) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    ent (pair hd ρ) = H ρ (A ∪ B) := ent_submatrix _ _

omit [∀ i, DecidableEq (R i)] in
/-- The reduction to a complement, as a sum over the configurations of the region. -/
theorem marg_compl_apply (A : Finset ι) (ρ : Matrix (Joint R) (Joint R) ℂ) (y y' : Part R Aᶜ) :
    marg Aᶜ ρ y y' = ∑ x : Part R A, ρ (glue A (x, y)) (glue A (x, y')) := by
  rw [← matPtrace1_marg disjoint_compl_right (union_compl A) ρ, marg_univ]
  rfl

/-- The identification of a region with three disjoint parts. -/
def join₃ (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) :
    (Part R A × Part R B) × Part R C ≃ Part R (A ∪ B ∪ C) :=
  ((join hAB rfl).prodCongr (Equiv.refl _)).trans (join hC rfl)

omit [∀ i, DecidableEq (R i)] in
theorem matPtrace2_join₃ (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C)
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    matPtrace2 ((marg (A ∪ B ∪ C) ρ).submatrix (join₃ hAB hC) (join₃ hAB hC)) =
      (marg (A ∪ B) ρ).submatrix (join hAB rfl) (join hAB rfl) := by
  rw [← ptr_join hC rfl ρ]
  rfl

omit [∀ i, DecidableEq (R i)] in
theorem matPtrace1_join₃ (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) (hBC : Disjoint B C)
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    matPtrace1 (matReindex (Equiv.prodAssoc (Part R A) (Part R B) (Part R C)).symm
        ((marg (A ∪ B ∪ C) ρ).submatrix (join₃ hAB hC) (join₃ hAB hC))) =
      (marg (B ∪ C) ρ).submatrix (join hBC rfl) (join hBC rfl) := by
  have hd : Disjoint (B ∪ C) A :=
    disjoint_union_left.mpr ⟨hAB.symm, (hC.mono_left subset_union_left).symm⟩
  have hS : B ∪ C ∪ A = A ∪ B ∪ C := by rw [union_comm, union_assoc]
  have key : ∀ (x : Part R A) (y : Part R B) (z : Part R C),
      join₃ hAB hC ((x, y), z) = join hd hS (join hBC rfl (y, z), x) := by
    intro x y z
    change join hC rfl (join hAB rfl (x, y), z) = _
    funext ⟨i, hi⟩
    rcases mem_union.mp hi with h | h
    · rw [join_apply_left _ _ _ _ h]
      rcases mem_union.mp h with h' | h'
      · rw [join_apply_left _ _ _ _ h', join_apply_right _ _ _ _ h']
      · rw [join_apply_right _ _ _ _ h', join_apply_left _ _ _ _ (mem_union_left _ h'),
          join_apply_left _ _ _ _ h']
    · rw [join_apply_right _ _ _ _ h, join_apply_left _ _ _ _ (mem_union_right _ h),
        join_apply_right _ _ _ _ h]
  rw [← ptr_join hd hS ρ]
  ext ⟨y, z⟩ ⟨y', z'⟩
  refine sum_congr rfl fun x _ => ?_
  change marg _ ρ (join₃ hAB hC ((x, y), z)) (join₃ hAB hC ((x, y'), z')) = _
  rw [key, key]

omit [∀ i, DecidableEq (R i)] in
theorem IsDensity.nonempty_part (h : IsDensity ρ) (A : Finset ι) : Nonempty (Part R A) :=
  h.nonempty.map A.restrict

/-- Strong subadditivity (the conditional mutual information is nonnegative), for three disjoint
regions. -/
theorem H_ssa_disjoint (hρ : IsDensity ρ) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) : H ρ (A ∪ B ∪ C) + H ρ B ≤ H ρ (A ∪ B) + H ρ (B ∪ C) := by
  have hC : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨hAC, hBC⟩
  haveI := hρ.nonempty_part A
  haveI := hρ.nonempty_part B
  haveI := hρ.nonempty_part C
  have h := ent_ssa (((hρ.marg (A ∪ B ∪ C)).psd).submatrix (join₃ hAB hC))
  rwa [matPtrace1_join₃ hAB hC hBC, matPtrace2_join₃, matPtrace1_marg, ent_submatrix, ent_submatrix,
    ent_submatrix] at h

theorem H_weak_disjoint (hρ : IsDensity ρ) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) : H ρ A + H ρ C ≤ H ρ (A ∪ B) + H ρ (B ∪ C) := by
  have hC : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨hAC, hBC⟩
  haveI := hρ.nonempty_part A
  haveI := hρ.nonempty_part B
  haveI := hρ.nonempty_part C
  have h := ent_weak (((hρ.marg (A ∪ B ∪ C)).psd).submatrix (join₃ hAB hC))
  rwa [matPtrace1_join₃ hAB hC hBC, matPtrace2_join₃, matPtrace2_marg, matPtrace1_marg, ent_submatrix,
    ent_submatrix] at h

/-- Strong subadditivity, for arbitrary regions. -/
theorem H_submod (hρ : IsDensity ρ) (A B : Finset ι) :
    H ρ (A ∪ B) + H ρ (A ∩ B) ≤ H ρ A + H ρ B := by
  have h := H_ssa_disjoint hρ (A := A \ B) (B := A ∩ B) (C := B \ A)
    (disjoint_sdiff_inter A B) (disjoint_sdiff_sdiff) (by
      rw [inter_comm]; exact (disjoint_sdiff_inter B A).symm)
  have e1 : A \ B ∪ A ∩ B = A := sdiff_union_inter A B
  have e2 : A ∩ B ∪ B \ A = B := by rw [union_comm, inter_comm, sdiff_union_inter]
  rwa [e1, e2, union_sdiff_self_eq_union] at h

/-- Weak monotonicity, for arbitrary regions. -/
theorem H_weak (hρ : IsDensity ρ) (A B : Finset ι) :
    H ρ (A \ B) + H ρ (B \ A) ≤ H ρ A + H ρ B := by
  have h := H_weak_disjoint hρ (A := A \ B) (B := A ∩ B) (C := B \ A)
    (disjoint_sdiff_inter A B) (disjoint_sdiff_sdiff) (by
      rw [inter_comm]; exact (disjoint_sdiff_inter B A).symm)
  have e1 : A \ B ∪ A ∩ B = A := sdiff_union_inter A B
  have e2 : A ∩ B ∪ B \ A = B := by rw [union_comm, inter_comm, sdiff_union_inter]
  rwa [e1, e2] at h

/-- Entropies are nonnegative, Eq. (50). -/
theorem H_nonneg (hρ : IsDensity ρ) (A : Finset ι) : 0 ≤ H ρ A := ent_nonneg (hρ.marg A)

/-- The empty region has no entropy. -/
theorem H_empty (hρ : IsDensity ρ) : H ρ ∅ = 0 := ent_of_unique (hρ.marg ∅)

omit [∀ i, DecidableEq (R i)] in
theorem log_card_part (hρ : IsDensity ρ) (A : Finset ι) :
    Real.log (Fintype.card (Part R A)) = ∑ i ∈ A, Real.log (Fintype.card (R i)) := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod]
  · exact sum_coe_sort A fun i => Real.log (Fintype.card (R i))
  · intro i _
    haveI := hρ.nonempty_register i
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

omit [∀ i, DecidableEq (R i)] [Fintype ι] [DecidableEq ι] in
theorem log_card_nonneg (i : ι) : 0 ≤ Real.log (Fintype.card (R i)) := Real.log_natCast_nonneg _

omit [∀ i, DecidableEq (R i)] [Fintype ι] [DecidableEq ι] in
theorem sum_log_card_nonneg (A : Finset ι) : 0 ≤ ∑ i ∈ A, Real.log (Fintype.card (R i)) :=
  sum_nonneg fun i _ => log_card_nonneg i

/-- The dimension bound in Eq. (50). -/
theorem H_le_sum_log_card (hρ : IsDensity ρ) (A : Finset ι) :
    H ρ A ≤ ∑ i ∈ A, Real.log (Fintype.card (R i)) := by
  rw [← log_card_part hρ]
  exact ent_le_log_card (hρ.marg A)

/-- The entropy of a region is at most the logarithm of the rank of its reduction. -/
theorem H_le_log_rank (hρ : IsDensity ρ) (A : Finset ι) : H ρ A ≤ Real.log (marg A ρ).rank :=
  ent_le_log_rank (hρ.marg A)

/-- Subadditivity. -/
theorem H_union_le (hρ : IsDensity ρ) (A B : Finset ι) : H ρ (A ∪ B) ≤ H ρ A + H ρ B := by
  linarith [H_submod hρ A B, H_nonneg hρ (A ∩ B)]

/-- The Araki-Lieb inequality. -/
theorem H_sdiff_le (hρ : IsDensity ρ) (A B : Finset ι) : H ρ (A \ B) ≤ H ρ A + H ρ B := by
  linarith [H_weak hρ A B, H_nonneg hρ (B \ A)]

/-- A conditional entropy is bounded by an entropy: `|S(A | B)| ≤ S(A \ B)`. -/
theorem abs_H_union_sub_le_H (hρ : IsDensity ρ) (A B : Finset ι) :
    |H ρ (A ∪ B) - H ρ B| ≤ H ρ (A \ B) := by
  rw [abs_le]
  constructor
  · have h := H_sdiff_le hρ (A ∪ B) (A \ B)
    have e : (A ∪ B) \ (A \ B) = B := by
      rw [← sdiff_union_self_eq_union, union_sdiff_cancel_left sdiff_disjoint]
    rw [e] at h
    linarith
  · have h := H_union_le hρ (A \ B) B
    rw [sdiff_union_self_eq_union] at h
    linarith

/-- The conditional entropy bound in Eq. (50): `|S(A | B)| ≤ log dim (A \ B)`. -/
theorem abs_H_union_sub_le (hρ : IsDensity ρ) (A B : Finset ι) :
    |H ρ (A ∪ B) - H ρ B| ≤ ∑ i ∈ A \ B, Real.log (Fintype.card (R i)) :=
  (abs_H_union_sub_le_H hρ A B).trans (H_le_sum_log_card hρ _)

/-- Conditioning on more registers does not increase a conditional entropy. -/
theorem H_sub_anti (hρ : IsDensity ρ) {B' : Finset ι} (h : B ⊆ B') (hd : Disjoint A B') :
    H ρ (A ∪ B') - H ρ B' ≤ H ρ (A ∪ B) - H ρ B := by
  have h1 := H_submod hρ (A ∪ B) B'
  have e1 : A ∪ B ∪ B' = A ∪ B' := by rw [union_assoc, union_eq_right.mpr h]
  have e2 : (A ∪ B) ∩ B' = B := by
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hd, empty_union, inter_eq_left.mpr h]
  rw [e1, e2] at h1
  linarith

/-- Subadditivity of conditional entropies over a family of disjoint regions. -/
theorem H_biUnion_sub_le (hρ : IsDensity ρ) {J : Type*} (s : Finset J) (F : J → Finset ι)
    (hF : (s : Set J).PairwiseDisjoint F) (B : Finset ι) :
    H ρ (s.biUnion F ∪ B) - H ρ B ≤ ∑ j ∈ s, (H ρ (F j ∪ B) - H ρ B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [coe_insert] at hF
    have ih' := ih (hF.subset (Set.subset_insert _ _))
    have hd : Disjoint (F j) (s.biUnion F) := by
      rw [disjoint_biUnion_right]
      intro k hk
      exact hF (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hk) fun h => hj (h ▸ hk)
    have h1 := H_submod hρ (F j ∪ B) (s.biUnion F ∪ B)
    have e1 : F j ∪ B ∪ (s.biUnion F ∪ B) = F j ∪ s.biUnion F ∪ B := by
      rw [union_union_union_comm, union_self]
    have e2 : (F j ∪ B) ∩ (s.biUnion F ∪ B) = B := by
      rw [← inter_union_distrib_right, disjoint_iff_inter_eq_empty.mp hd, empty_union]
    rw [e1, e2] at h1
    rw [sum_insert hj, biUnion_insert]
    linarith

/-- A region without entropy can be added to any other region. -/
theorem H_union_of_H_eq_zero (hρ : IsDensity ρ) (h : H ρ (A \ B) = 0) : H ρ (A ∪ B) = H ρ B := by
  have h1 := abs_H_union_sub_le_H hρ A B
  rw [h, abs_nonpos_iff, sub_eq_zero] at h1
  exact h1

/-- Registers that have a definite reading have no entropy. -/
theorem H_eq_zero_of_fixed (hρ : IsDensity ρ) (a : Part R A)
    (h : ∀ x y, ρ x y ≠ 0 → A.restrict x = a ∧ A.restrict y = a) : H ρ A = 0 := by
  have hτ := hρ.marg A
  have h0 : ∀ x y, (x ≠ a ∨ y ≠ a) → marg A ρ x y = 0 := by
    intro x y hxy
    rw [Reg.marg_apply]
    refine sum_eq_zero fun z _ => ?_
    by_contra hne
    have h2 := h _ _ hne
    rw [restrict_glue, restrict_glue] at h2
    exact hxy.elim (fun h3 => h3 h2.1) fun h3 => h3 h2.2
  have h1 : marg A ρ a a = 1 := by
    rw [← hτ.tr, trace]
    exact (sum_eq_single a (fun x _ hx => h0 x x (.inl hx)) (fun h => absurd (mem_univ a) h)).symm
  have h2 : marg A ρ = diagonal fun x => ((if x = a then 1 else 0 : ℝ) : ℂ) := by
    ext x y
    rw [diagonal_apply]
    split_ifs with hxy hx
    · rw [← hxy, hx, h1, Complex.ofReal_one]
    · rw [h0 x y (.inl hx), Complex.ofReal_zero]
    · exact h0 x y (not_and_or.mp fun h3 => hxy (h3.1.trans h3.2.symm))
  rw [H, h2, ent_diagonal fun x => by split_ifs <;> norm_num]
  exact sum_eq_zero fun x _ => by split_ifs <;> simp

/-- Complementary regions of a pure state have the same entropy. -/
theorem H_pure (v : Joint R → ℂ) (A : Finset ι) : H (ket v) A = H (ket v) Aᶜ := by
  let M : Matrix (Part R A) (Part R Aᶜ) ℂ := of fun x y => v (glue A (x, y))
  have h1 : marg A (ket v) = M * Mᴴ := by
    ext x x'
    simp [marg_apply, ket, vecMulVec_apply, M, mul_apply]
  have h2 : (marg Aᶜ (ket v)) = (Mᴴ * M)ᵀ := by
    ext y y'
    simp [marg_compl_apply, ket, vecMulVec_apply, M, mul_apply, mul_comm]
  rw [H, H, h1, h2, ent_transpose, ent_mul_conjTranspose]

/-! ### Conditional mutual information -/

/-- The conditional mutual information is symmetric in the two ends. -/
theorem cmi_comm (ρ : Matrix (Joint R) (Joint R) ℂ) (A C B : Finset ι) :
    cmi ρ A C B = cmi ρ C A B := by
  have e : C ∪ B ∪ A = A ∪ B ∪ C := by rw [union_comm (C ∪ B), union_comm C, union_assoc]
  rw [cmi, cmi, e, union_comm C B, union_comm B A]
  ring

/-- The conditional mutual information as a difference of conditional entropies, Eq. (48). -/
theorem cmi_eq_sub (ρ : Matrix (Joint R) (Joint R) ℂ) (A C B : Finset ι) :
    cmi ρ A C B = (H ρ (A ∪ B) - H ρ B) - (H ρ (A ∪ (B ∪ C)) - H ρ (B ∪ C)) := by
  rw [cmi, union_assoc]
  ring

/-- The conditional mutual information is nonnegative. -/
theorem cmi_nonneg (hρ : IsDensity ρ) (hAC : Disjoint A C) (B : Finset ι) : 0 ≤ cmi ρ A C B := by
  have h := H_submod hρ (A ∪ B) (B ∪ C)
  have e1 : A ∪ B ∪ (B ∪ C) = A ∪ B ∪ C := by rw [← union_assoc, union_assoc A B B, union_self]
  have e2 : (A ∪ B) ∩ (B ∪ C) = B := by
    rw [union_comm A B, ← union_inter_distrib_left, disjoint_iff_inter_eq_empty.mp hAC, union_empty]
  rw [e1, e2] at h
  rw [cmi]
  linarith

/-- The chain rule, Eq. (49). It is an identity for arbitrary regions. -/
theorem cmi_chain (ρ : Matrix (Joint R) (Joint R) ℂ) (A C D B : Finset ι) :
    cmi ρ A (C ∪ D) B = cmi ρ A C B + cmi ρ A D (B ∪ C) := by
  simp only [cmi, union_assoc]
  ring

/-- The chain rule in the first argument. -/
theorem cmi_chain_left (ρ : Matrix (Joint R) (Joint R) ℂ) (A D C B : Finset ι) :
    cmi ρ (A ∪ D) C B = cmi ρ A C B + cmi ρ D C (B ∪ A) := by
  rw [cmi_comm ρ (A ∪ D), cmi_chain, cmi_comm ρ C A, cmi_comm ρ C D]

@[simp] theorem cmi_empty_left (ρ : Matrix (Joint R) (Joint R) ℂ) (C B : Finset ι) :
    cmi ρ ∅ C B = 0 := by
  rw [cmi, empty_union]
  ring

@[simp] theorem cmi_empty_right (ρ : Matrix (Joint R) (Joint R) ℂ) (A B : Finset ι) :
    cmi ρ A ∅ B = 0 := by
  rw [cmi_comm, cmi_empty_left]

/-- The chain rule for a list of registers, exposed one group `C k` at a time. -/
theorem cmi_chain_range (ρ : Matrix (Joint R) (Joint R) ℂ) (A B : Finset ι) (C : ℕ → Finset ι)
    (n : ℕ) : cmi ρ A ((range n).biUnion C) B =
      ∑ k ∈ range n, cmi ρ A (C k) (B ∪ (range k).biUnion C) := by
  induction n with
  | zero => simp
  | succ n ih => rw [range_add_one, biUnion_insert, union_comm (C n), cmi_chain, ih,
      sum_insert notMem_range_self, add_comm]

/-- Some group of a list of `n` has at most `1 / n` of the total conditional information, given the
earlier ones. -/
theorem exists_cmi_le_div (ρ : Matrix (Joint R) (Joint R) ℂ) (A B : Finset ι) (C : ℕ → Finset ι)
    {n : ℕ} (hn : 0 < n) : ∃ k < n, cmi ρ A (C k) (B ∪ (range k).biUnion C) ≤
      cmi ρ A ((range n).biUnion C) B / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨k, hk, h⟩ := exists_le_of_sum_le (s := range n)
    (f := fun k => cmi ρ A (C k) (B ∪ (range k).biUnion C))
    (g := fun _ => cmi ρ A ((range n).biUnion C) B / n) (nonempty_range_iff.mpr hn.ne') (by
      rw [← cmi_chain_range, sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hn'.ne'])
  exact ⟨k, mem_range.mp hk, h⟩

/-- Discarding registers at the second end. -/
theorem cmi_mono_right (hρ : IsDensity ρ) (hAC : Disjoint A C) (h : D ⊆ C) (B : Finset ι) :
    cmi ρ A D B ≤ cmi ρ A C B := by
  rw [← union_sdiff_of_subset h, cmi_chain]
  linarith [cmi_nonneg hρ (hAC.mono_right (sdiff_subset : C \ D ⊆ C)) (B ∪ D)]

/-- Discarding registers at the first end. -/
theorem cmi_mono_left (hρ : IsDensity ρ) (hAC : Disjoint A C) (h : D ⊆ A) (B : Finset ι) :
    cmi ρ D C B ≤ cmi ρ A C B := by
  rw [cmi_comm ρ D, cmi_comm ρ A]
  exact cmi_mono_right hρ hAC.symm h B

/-- Discarding registers at both ends does not increase the conditional mutual information. -/
theorem cmi_mono (hρ : IsDensity ρ) {A' C' : Finset ι} (hAC : Disjoint A C) (hA : A' ⊆ A)
    (hC : C' ⊆ C) (B : Finset ι) : cmi ρ A' C' B ≤ cmi ρ A C B :=
  (cmi_mono_left hρ (hAC.mono_right hC) hA B).trans (cmi_mono_right hρ hAC hC B)

/-- Moving a part `C` of an end into the conditioner. -/
theorem cmi_union_cond_le (hρ : IsDensity ρ) (hAC : Disjoint A C) (D B : Finset ι) :
    cmi ρ A D (B ∪ C) ≤ cmi ρ A (C ∪ D) B := by
  rw [cmi_chain]
  linarith [cmi_nonneg hρ hAC B]

/-- The conditional mutual information is at most twice the entropy of an end. -/
theorem cmi_le_two_mul_H (hρ : IsDensity ρ) (hAB : Disjoint A B) (hAC : Disjoint A C) :
    cmi ρ A C B ≤ 2 * H ρ A := by
  have h1 := (abs_le.mp (abs_H_union_sub_le_H hρ A B)).2
  have h2 := (abs_le.mp (abs_H_union_sub_le_H hρ A (B ∪ C))).1
  rw [sdiff_eq_self_of_disjoint hAB] at h1
  rw [sdiff_eq_self_of_disjoint (disjoint_union_right.mpr ⟨hAB, hAC⟩)] at h2
  rw [cmi_eq_sub]
  linarith

/-- The conditional mutual information is at most twice the log dimension of an end. -/
theorem cmi_le (hρ : IsDensity ρ) (A C B : Finset ι) :
    cmi ρ A C B ≤ 2 * ∑ i ∈ A, Real.log (Fintype.card (R i)) := by
  have h1 := (abs_le.mp (abs_H_union_sub_le hρ A B)).2
  have h2 := (abs_le.mp (abs_H_union_sub_le hρ A (B ∪ C))).1
  have h3 : ∀ T, ∑ i ∈ A \ T, Real.log (Fintype.card (R i)) ≤ ∑ i ∈ A, Real.log (Fintype.card (R i)) :=
    fun T => sum_le_sum_of_subset_of_nonneg sdiff_subset fun i _ _ => log_card_nonneg i
  rw [cmi_eq_sub]
  linarith [h3 B, h3 (B ∪ C)]

/-- Purity duality: for a pure state on all registers the conditioner may be replaced by the
registers that do not occur. -/
theorem cmi_pure (v : Joint R → ℂ) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    cmi (ket v) A C B = cmi (ket v) A C (A ∪ B ∪ C)ᶜ := by
  have hAB := @disjoint_left _ A B |>.mp hAB
  have hAC := @disjoint_left _ A C |>.mp hAC
  have hBC := @disjoint_left _ B C |>.mp hBC
  have e1 : (A ∪ B)ᶜ = (A ∪ B ∪ C)ᶜ ∪ C := by
    ext i
    have := hAC (a := i)
    have := hBC (a := i)
    simp only [mem_compl, mem_union]
    tauto
  have e2 : (B ∪ C)ᶜ = A ∪ (A ∪ B ∪ C)ᶜ := by
    ext i
    have := hAB (a := i)
    have := hAC (a := i)
    simp only [mem_compl, mem_union]
    tauto
  have e3 : Bᶜ = A ∪ (A ∪ B ∪ C)ᶜ ∪ C := by
    ext i
    have := hAB (a := i)
    have := hBC (a := i)
    simp only [mem_compl, mem_union]
    tauto
  rw [cmi, cmi, H_pure v (A ∪ B), H_pure v (B ∪ C), H_pure v B, H_pure v (A ∪ B ∪ C), e1, e2, e3]
  ring

/-! ### Mutual information -/

/-- The mutual information is the conditional one with the empty conditioner. -/
theorem mi_eq_cmi (hρ : IsDensity ρ) (A C : Finset ι) : mi ρ A C = cmi ρ A C ∅ := by
  rw [mi, cmi, H_empty hρ, union_empty, empty_union]
  ring

theorem mi_comm (ρ : Matrix (Joint R) (Joint R) ℂ) (A C : Finset ι) : mi ρ A C = mi ρ C A := by
  rw [mi, mi, union_comm C A]
  ring

/-- The chain rule for the mutual information, an identity for arbitrary regions. -/
theorem mi_chain (ρ : Matrix (Joint R) (Joint R) ℂ) (A C D : Finset ι) :
    mi ρ A (C ∪ D) = mi ρ A C + cmi ρ A D C := by
  simp only [mi, cmi, union_assoc]
  ring

/-- The chain rule for the mutual information with a list of registers. -/
theorem mi_chain_range (hρ : IsDensity ρ) (A : Finset ι) (C : ℕ → Finset ι) (n : ℕ) :
    mi ρ A ((range n).biUnion C) = ∑ k ∈ range n, cmi ρ A (C k) ((range k).biUnion C) := by
  rw [mi_eq_cmi hρ, cmi_chain_range]
  simp only [empty_union]

theorem mi_chain_left (ρ : Matrix (Joint R) (Joint R) ℂ) (A D C : Finset ι) :
    mi ρ (A ∪ D) C = mi ρ A C + cmi ρ D C A := by
  rw [mi_comm, mi_chain, mi_comm, cmi_comm]

/-- The mutual information is nonnegative. -/
theorem mi_nonneg (hρ : IsDensity ρ) (A C : Finset ι) : 0 ≤ mi ρ A C := by
  rw [mi]
  linarith [H_union_le hρ A C]

/-- Discarding registers does not increase the mutual information. -/
theorem mi_mono (hρ : IsDensity ρ) {A' C' : Finset ι} (hAC : Disjoint A C) (hA : A' ⊆ A)
    (hC : C' ⊆ C) : mi ρ A' C' ≤ mi ρ A C := by
  rw [mi_eq_cmi hρ, mi_eq_cmi hρ]
  exact cmi_mono hρ hAC hA hC ∅

/-- Moving the conditioner to an end. -/
theorem cmi_le_mi (hρ : IsDensity ρ) (A C B : Finset ι) : cmi ρ A C B ≤ mi ρ A (B ∪ C) := by
  rw [mi_chain]
  linarith [mi_nonneg hρ A B]

/-- The mutual information is at most twice the log dimension of an end. -/
theorem mi_le (hρ : IsDensity ρ) (A C : Finset ι) :
    mi ρ A C ≤ 2 * ∑ i ∈ A, Real.log (Fintype.card (R i)) := by
  rw [mi_eq_cmi hρ]
  exact cmi_le hρ A C ∅

/-- The mutual information is at most twice the entropy of an end. -/
theorem mi_le_two_mul_H (hρ : IsDensity ρ) (hAC : Disjoint A C) : mi ρ A C ≤ 2 * H ρ A := by
  rw [mi_eq_cmi hρ]
  exact cmi_le_two_mul_H hρ (disjoint_empty_right A) hAC

/-- A pure state has no entropy. -/
theorem H_pure_univ {v : Joint R → ℂ} (hv : vnorm v = 1) : H (ket v) univ = 0 := by
  rw [H_univ, ent_ket hv]

/-- A pure state on two complementary regions. -/
theorem mi_pure {v : Joint R → ℂ} (hv : vnorm v = 1) (A : Finset ι) :
    mi (ket v) A Aᶜ = 2 * H (ket v) A := by
  rw [mi, ← H_pure, union_compl, H_pure_univ hv]
  ring

/-! ### Continuity -/

/-- The entropy remainder in Eq. (52). -/
theorem mul_binEntropy_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (1 + u) * binEntropy (u / (1 + u)) ≤ 2 * √u := by
  rcases h0.eq_or_lt with rfl | hu
  · simp [binEntropy, xlogx]
  have hp : 0 < 1 + u := by linarith
  have e : 1 - u / (1 + u) = (1 + u)⁻¹ := by field_simp; ring
  have h2 : (1 + u) * binEntropy (u / (1 + u)) = (1 + u) * Real.log (1 + u) - u * Real.log u := by
    rw [binEntropy, e, xlogx, xlogx, if_neg (not_le.mpr (div_pos hu hp)),
      if_neg (not_le.mpr (inv_pos.mpr hp)), Real.log_div hu.ne' hp.ne', Real.log_inv]
    field_simp
    ring
  have hs : 0 < √u := Real.sqrt_pos.mpr hu
  have hs1 : √u ≤ 1 := Real.sqrt_le_one.mpr h1
  have hsq : √u * √u = u := Real.mul_self_sqrt h0
  have h3 : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos hp]
  have h4 : Real.log u = 2 * Real.log √u := by
    conv_lhs => rw [← hsq]
    rw [Real.log_mul hs.ne' hs.ne']; ring
  have h5 := Real.one_sub_inv_le_log_of_pos hs
  have h6 : -(u * Real.log √u) ≤ √u - u := by
    have h7 := mul_le_mul_of_nonneg_left h5 h0
    have h8 : u * (√u)⁻¹ = √u := by
      rw [← div_eq_mul_inv, Real.div_sqrt]
    rw [mul_sub, h8] at h7
    linarith
  have h9 := mul_le_mul_of_nonneg_left h3 hp.le
  have h10 := mul_le_mul_of_nonneg_left h1 h0
  rw [h2, h4]
  linarith

theorem trNorm_submatrix_le {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) (M : Matrix Y Y ℂ) : trNorm (M.submatrix e e) ≤ trNorm M := by
  refine trNorm_le_of_forall_unitary fun U hU => ?_
  have h1 : (U * M.submatrix e e).trace = (U.submatrix e.symm e.symm * M).trace := by
    have : U = (U.submatrix e.symm e.symm).submatrix e e := by simp
    conv_lhs => rw [this, submatrix_mul_equiv]
    exact e.sum_comp fun i => (U.submatrix e.symm e.symm * M) i i
  have h2 : U.submatrix e.symm e.symm ∈ unitary (Matrix Y Y ℂ) := by
    change _ ∈ unitaryGroup Y ℂ
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
      ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hU, submatrix_one_equiv]
  rw [h1]
  refine (norm_trace_mul_le_opNorm_mul_trNorm _ _).trans ?_
  exact mul_le_of_le_one_left (trNorm_nonneg _) (opNorm_unitary_le h2)

/-- Relabeling the basis preserves the trace norm. -/
theorem trNorm_submatrix {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) (M : Matrix Y Y ℂ) : trNorm (M.submatrix e e) = trNorm M := by
  refine (trNorm_submatrix_le e M).antisymm ?_
  simpa using trNorm_submatrix_le e.symm (M.submatrix e e)

/-- Continuity of the conditional entropy of a state on two systems, Eq. (52). -/
theorem condEnt_continuity {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {ρ σ : Matrix (X × Y) (X × Y) ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) {u : ℝ}
    (hu : trNorm (ρ - σ) / 2 ≤ u) :
    |(ent ρ - ent (matPtrace1 ρ)) - (ent σ - ent (matPtrace1 σ))| ≤
      2 * (1 + Real.log (Fintype.card X)) * √u := by
  have hL : 0 ≤ Real.log (Fintype.card X) := Real.log_natCast_nonneg _
  wlog h1 : u ≤ 1 generalizing u with hw
  · have h := hw (u := 1) (by linarith [hρ.trNorm_sub_le hσ]) le_rfl
    exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (not_le.mp h1).le) (by positivity))
  have h0 : 0 ≤ u := le_trans (div_nonneg (trNorm_nonneg _) zero_le_two) hu
  haveI : Nonempty X := (nonempty_prod.mp hρ.nonempty).1
  haveI : Nonempty Y := (nonempty_prod.mp hρ.nonempty).2
  have h := winter_condEntropy_continuity hρ.psd hσ.psd hρ.tr hσ.tr hu
  rw [condEntropy, condEntropy, ← ent_eq, ← ent_eq, ← ent_eq, ← ent_eq] at h
  refine h.trans ?_
  have h2 := mul_binEntropy_le h0 h1
  have h4 : u ≤ √u := by
    conv_lhs => rw [← Real.mul_self_sqrt h0]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr h1)
  have h5 := mul_le_mul_of_nonneg_right h4 hL
  linarith

/-- Continuity of conditional entropies, Eq. (52). Only the reductions to `A ∪ B` need to be close,
and the dimension of the conditioner `B` does not enter. -/
theorem H_continuity_of_marg (hρ : IsDensity ρ) (hσ : IsDensity σ) (A B : Finset ι) {u : ℝ}
    (hu : trNorm (marg (A ∪ B) ρ - marg (A ∪ B) σ) / 2 ≤ u) :
    |(H ρ (A ∪ B) - H ρ B) - (H σ (A ∪ B) - H σ B)| ≤
      2 * (1 + ∑ i ∈ A, Real.log (Fintype.card (R i))) * √u := by
  have hd : Disjoint (A \ B) B := sdiff_disjoint
  have hS : A \ B ∪ B = A ∪ B := sdiff_union_self_eq_union
  have h := condEnt_continuity ((hρ.marg (A ∪ B)).submatrix (join hd hS))
    ((hσ.marg (A ∪ B)).submatrix (join hd hS)) (u := u) (by
      change trNorm ((marg (A ∪ B) ρ - marg (A ∪ B) σ).submatrix (join hd hS) (join hd hS)) / 2 ≤ u
      rwa [trNorm_submatrix])
  rw [matPtrace1_marg, matPtrace1_marg, ent_submatrix, ent_submatrix, log_card_part hρ] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have h3 : ∑ i ∈ A \ B, Real.log (Fintype.card (R i)) ≤ ∑ i ∈ A, Real.log (Fintype.card (R i)) :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset fun i _ _ => log_card_nonneg i
  linarith

/-- Continuity of conditional entropies, Eq. (52). -/
theorem H_continuity (hρ : IsDensity ρ) (hσ : IsDensity σ) (A B : Finset ι) {u : ℝ}
    (hu : trNorm (ρ - σ) / 2 ≤ u) :
    |(H ρ (A ∪ B) - H ρ B) - (H σ (A ∪ B) - H σ B)| ≤
      2 * (1 + ∑ i ∈ A, Real.log (Fintype.card (R i))) * √u :=
  H_continuity_of_marg hρ hσ A B
    (le_trans (div_le_div_of_nonneg_right (trNorm_marg_sub_le _ ρ σ) zero_le_two) hu)

/-- Continuity of the entropy of a region. -/
theorem H_continuity_single_of_marg (hρ : IsDensity ρ) (hσ : IsDensity σ) (A : Finset ι) {u : ℝ}
    (hu : trNorm (marg A ρ - marg A σ) / 2 ≤ u) :
    |H ρ A - H σ A| ≤ 2 * (1 + ∑ i ∈ A, Real.log (Fintype.card (R i))) * √u := by
  have h := H_continuity_of_marg hρ hσ A ∅ (u := u) (by rwa [union_empty])
  rwa [union_empty, H_empty hρ, H_empty hσ, sub_zero, sub_zero] at h

/-- Continuity of the entropy of a region, in terms of the whole states. -/
theorem H_continuity_single (hρ : IsDensity ρ) (hσ : IsDensity σ) (A : Finset ι) {u : ℝ}
    (hu : trNorm (ρ - σ) / 2 ≤ u) :
    |H ρ A - H σ A| ≤ 2 * (1 + ∑ i ∈ A, Real.log (Fintype.card (R i))) * √u :=
  H_continuity_single_of_marg hρ hσ A
    (le_trans (div_le_div_of_nonneg_right (trNorm_marg_sub_le _ ρ σ) zero_le_two) hu)

/-- Continuity of the conditional mutual information. Only the dimension of one end enters. -/
theorem cmi_continuity_of_marg (hρ : IsDensity ρ) (hσ : IsDensity σ) (A C B : Finset ι) {u : ℝ}
    (hu : trNorm (marg (A ∪ B ∪ C) ρ - marg (A ∪ B ∪ C) σ) / 2 ≤ u) :
    |cmi ρ A C B - cmi σ A C B| ≤ 4 * (1 + ∑ i ∈ A, Real.log (Fintype.card (R i))) * √u := by
  have h1 := H_continuity_of_marg hρ hσ A B
    (le_trans (div_le_div_of_nonneg_right (trNorm_marg_mono subset_union_left ρ σ) zero_le_two) hu)
  have h2 := H_continuity_of_marg hρ hσ A (B ∪ C) (u := u) (by rwa [← union_assoc])
  rw [cmi_eq_sub, cmi_eq_sub]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Continuity of the conditional mutual information, in terms of the whole states. -/
theorem cmi_continuity (hρ : IsDensity ρ) (hσ : IsDensity σ) (A C B : Finset ι) {u : ℝ}
    (hu : trNorm (ρ - σ) / 2 ≤ u) :
    |cmi ρ A C B - cmi σ A C B| ≤ 4 * (1 + ∑ i ∈ A, Real.log (Fintype.card (R i))) * √u :=
  cmi_continuity_of_marg hρ hσ A C B
    (le_trans (div_le_div_of_nonneg_right (trNorm_marg_sub_le _ ρ σ) zero_le_two) hu)

/-- Continuity of the mutual information. Only the dimension of one end enters. -/
theorem mi_continuity_of_marg (hρ : IsDensity ρ) (hσ : IsDensity σ) (A C : Finset ι) {u : ℝ}
    (hu : trNorm (marg (A ∪ C) ρ - marg (A ∪ C) σ) / 2 ≤ u) :
    |mi ρ A C - mi σ A C| ≤ 4 * (1 + ∑ i ∈ A, Real.log (Fintype.card (R i))) * √u := by
  rw [mi_eq_cmi hρ, mi_eq_cmi hσ]
  exact cmi_continuity_of_marg hρ hσ A C ∅ (by rwa [union_empty])

/-- Continuity of the mutual information, in terms of the whole states. -/
theorem mi_continuity (hρ : IsDensity ρ) (hσ : IsDensity σ) (A C : Finset ι) {u : ℝ}
    (hu : trNorm (ρ - σ) / 2 ≤ u) :
    |mi ρ A C - mi σ A C| ≤ 4 * (1 + ∑ i ∈ A, Real.log (Fintype.card (R i))) * √u := by
  rw [mi_eq_cmi hρ, mi_eq_cmi hσ]
  exact cmi_continuity hρ hσ A C ∅ hu

end Inequalities

/-! ### Block diagonal matrices and mixing -/

section Blocks
variable {X Y κ : Type*} [Fintype X] [Fintype Y] [Fintype κ] [DecidableEq X] [DecidableEq Y]
  [DecidableEq κ]

theorem blockDiagonal_posSemidef {M : κ → Matrix X X ℂ} (hM : ∀ a, (M a).PosSemidef) :
    (blockDiagonal M).PosSemidef := by
  choose B hB using fun a => exists_mul_conjTranspose (hM a)
  rw [show M = fun a => B a * (B a)ᴴ from funext hB, blockDiagonal_mul, ← blockDiagonal_conjTranspose]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- The entropy of a direct sum of positive matrices, with no normalization. -/
theorem ent_blockDiagonal {M : κ → Matrix X X ℂ} (hM : ∀ a, (M a).PosSemidef) :
    ent (blockDiagonal M) = ∑ a, ent (M a) := by
  choose U hU hd using fun a => exists_diag (hM a).1
  have hU' : blockDiagonal U ∈ unitaryGroup (X × κ) ℂ := by
    have h1 : (fun a => U a * (U a)ᴴ) = 1 := funext fun a => mem_unitaryGroup_iff.mp (hU a)
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, blockDiagonal_conjTranspose, ← blockDiagonal_mul,
      h1, blockDiagonal_one]
  let d : κ → X → ℝ := fun a i => (hM a).1.eigenvalues i
  have h : blockDiagonal M =
      blockDiagonal U * diagonal (fun p : X × κ => ((d p.2 p.1 : ℝ) : ℂ)) * (blockDiagonal U)ᴴ := by
    rw [← blockDiagonal_diagonal fun a i => ((d a i : ℝ) : ℂ), blockDiagonal_conjTranspose,
      ← blockDiagonal_mul, ← blockDiagonal_mul]
    exact congrArg blockDiagonal (funext hd)
  rw [ent_eq_of_diag hU' (d := fun p => d p.2 p.1) (fun p => (hM p.2).eigenvalues_nonneg p.1) h,
    Fintype.sum_prod_type_right]
  exact sum_congr rfl fun a _ => (ent_eq_sum (hM a)).symm

/-- Mixing increases the entropy by at most that of the label, Eq. (51), without normalization. -/
theorem ent_sum_le {M : κ → Matrix X X ℂ} (hM : ∀ a, (M a).PosSemidef) :
    ent (∑ a, M a) ≤ ∑ a, ent (M a) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [ent_of_isEmpty]
  let N : κ × κ → Matrix X X ℂ := fun p => if p.1 = p.2 then M p.1 else 0
  have hN : ∀ p, (N p).PosSemidef := fun p => by
    dsimp only [N]; split_ifs; exacts [hM _, .zero]
  let f : (κ × X) × κ ≃ X × (κ × κ) :=
    ⟨fun p => (p.1.2, (p.1.1, p.2)), fun p => ((p.2.1, p.1), p.2.2), fun _ => rfl, fun _ => rfl⟩
  have h := ent_ssa ((blockDiagonal_posSemidef hN).submatrix f)
  have h1 : ent ((blockDiagonal N).submatrix f f) = ∑ a, ent (M a) := by
    rw [ent_submatrix, ent_blockDiagonal hN, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single a (fun b _ hb => by simp [N, hb.symm]) (by simp)]
    simp [N]
  have h2 : matPtrace2 ((blockDiagonal N).submatrix f f) =
      (blockDiagonal M).submatrix (Equiv.prodComm κ X) (Equiv.prodComm κ X) := by
    ext ⟨a, x⟩ ⟨a', x'⟩
    simp only [matPtrace2, submatrix_apply, f, Equiv.coe_fn_mk, blockDiagonal_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.mk.injEq, and_true, N]
    split_ifs with haa
    · rw [sum_eq_single a (fun b _ hb => by simp [hb.symm]) (by simp)]
      simp
    · simp
  have h3 : matPtrace1 (matPtrace2 ((blockDiagonal N).submatrix f f)) = ∑ a, M a := by
    rw [h2]
    ext x x'
    simp [matPtrace1, blockDiagonal_apply, Matrix.sum_apply]
  have h4 : matPtrace1 (matReindex (Equiv.prodAssoc κ X κ).symm ((blockDiagonal N).submatrix f f)) =
      blockDiagonal M := by
    ext ⟨x, b⟩ ⟨x', b'⟩
    simp only [matPtrace1, matReindex, of_apply, submatrix_apply, f, Equiv.coe_fn_mk,
      blockDiagonal_apply, Equiv.prodAssoc_symm_apply, Prod.mk.injEq, true_and, N]
    split_ifs with hbb
    · rw [sum_eq_single b (fun a _ ha => by simp [ha]) (by simp)]
      simp
    · simp
  rw [h1, h3, h4, h2, ent_submatrix, ent_blockDiagonal hM] at h
  linarith

/-- Conditional entropies are concave, without normalization. -/
theorem condEnt_concave {M : κ → Matrix (X × Y) (X × Y) ℂ} (hM : ∀ a, (M a).PosSemidef) :
    ∑ a, (ent (M a) - ent (matPtrace1 (M a))) ≤ ent (∑ a, M a) - ent (matPtrace1 (∑ a, M a)) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have h0 : matPtrace1 (0 : Matrix (X × Y) (X × Y) ℂ) = 0 := by ext; simp [matPtrace1]
    simp [h0]
  rcases isEmpty_or_nonempty X with hX | hX
  · have h0 : ∀ Q : Matrix (X × Y) (X × Y) ℂ, matPtrace1 Q = 0 := fun Q => by ext; simp [matPtrace1]
    simp [h0, ent_of_isEmpty]
  rcases isEmpty_or_nonempty Y with hY | hY
  · simp [ent_of_isEmpty]
  have h := ent_ssa (blockDiagonal_posSemidef hM)
  have h2 : matPtrace2 (blockDiagonal M) = ∑ a, M a := by
    ext p p'
    simp [matPtrace2, blockDiagonal_apply, Matrix.sum_apply]
  have h4 : matPtrace1 (matReindex (Equiv.prodAssoc X Y κ).symm (blockDiagonal M)) =
      blockDiagonal fun a => matPtrace1 (M a) := by
    ext ⟨y, b⟩ ⟨y', b'⟩
    simp only [matPtrace1, matReindex, of_apply, blockDiagonal_apply, Equiv.prodAssoc_symm_apply]
    split_ifs <;> simp
  rw [h2, h4, ent_blockDiagonal hM, ent_blockDiagonal fun a => posSemidef_matPtrace1 (hM a)] at h
  rw [sum_sub_distrib]
  linarith

omit [Fintype Y] [DecidableEq Y] in
/-- The trace norm of a direct sum. -/
theorem trNorm_blockDiagonal (M : κ → Matrix X X ℂ) :
    trNorm (blockDiagonal M) = ∑ a, trNorm (M a) := by
  have h : matAbs (blockDiagonal M) = blockDiagonal fun a => matAbs (M a) := by
    refine posSemidef_sqrt_unique (blockDiagonal_posSemidef fun a => matAbs_posSemidef (M a))
      (matAbs_posSemidef _) ?_
    rw [matAbs_sq, ← blockDiagonal_mul, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    exact congrArg blockDiagonal (funext fun a => (matAbs_sq (M a)).symm)
  have h1 := trNorm_eq_trace_matAbs (blockDiagonal M)
  rw [h, trace_blockDiagonal, sum_congr rfl fun a _ => (trNorm_eq_trace_matAbs (M a)).symm,
    ← Complex.ofReal_sum, Complex.ofReal_inj] at h1
  exact h1

end Blocks

/-! ### Classical registers -/

section Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A B C D K L S X : Finset ι} {i : ι}
  {ρ σ : Matrix (Joint R) (Joint R) ℂ}

/-- The register `i` is classical: `ρ` has no matrix elements between different letters of `i`. -/
def Classical {ι : Type*} {R : ι → Type*} (i : ι) (ρ : Matrix (Joint R) (Joint R) ℂ) : Prop :=
  ∀ x y, x i ≠ y i → ρ x y = 0

omit [∀ i, DecidableEq (R i)] in
/-- Entries of a reduction between different letters of a classical register vanish. -/
theorem Classical.marg_apply (h : Classical i ρ) (hi : i ∈ A) {x y : Part R A}
    (hxy : x ⟨i, hi⟩ ≠ y ⟨i, hi⟩) : marg A ρ x y = 0 := by
  rw [Reg.marg_apply]
  refine sum_eq_zero fun z _ => h _ _ ?_
  rwa [glue_apply_mem _ _ hi, glue_apply_mem _ _ hi]

omit [∀ i, DecidableEq (R i)] in
/-- A classical register stays classical in every reduction that contains it. -/
theorem Classical.marg (h : Classical i ρ) (hi : i ∈ A) :
    Classical (R := fun j : A => R j) ⟨i, hi⟩ (marg A ρ) :=
  fun _ _ hxy => h.marg_apply hi hxy

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
theorem Classical.sum {κ : Type*} {s : Finset κ} {f : κ → Matrix (Joint R) (Joint R) ℂ}
    (h : ∀ a ∈ s, Classical i (f a)) : Classical i (∑ a ∈ s, f a) := by
  intro x y hxy
  rw [Matrix.sum_apply]
  exact sum_eq_zero fun a ha => h a ha x y hxy

/-- The part of `ρ` on which the registers in `K` read `r`, without normalization. -/
def blockOn (K : Finset ι) (r : Part R K) :
    Matrix (Joint R) (Joint R) ℂ →ₗ[ℂ] Matrix (Joint R) (Joint R) ℂ where
  toFun ρ := of fun x y => if K.restrict x = r ∧ K.restrict y = r then ρ x y else 0
  map_add' ρ σ := by ext x y; simp only [of_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' c ρ := by ext x y; simp

/-- The probability that the registers in `K` read `r`. -/
def probOn (K : Finset ι) (r : Part R K) (ρ : Matrix (Joint R) (Joint R) ℂ) : ℝ := (marg K ρ r r).re

/-- The state conditioned on reading `r` on the registers in `K`, as a state of all registers.
It is zero if this outcome has probability zero. -/
def condOn (K : Finset ι) (r : Part R K) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    Matrix (Joint R) (Joint R) ℂ := (((probOn K r ρ)⁻¹ : ℝ) : ℂ) • blockOn K r ρ

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (R i)] in
theorem blockOn_apply (r : Part R K) (ρ : Matrix (Joint R) (Joint R) ℂ) (x y : Joint R) :
    blockOn K r ρ x y = if K.restrict x = r ∧ K.restrict y = r then ρ x y else 0 := rfl

/-- `blockOn` is the compression by the projector onto the reading `r`. -/
theorem blockOn_eq_place (K : Finset ι) (r : Part R K) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    blockOn K r ρ = place K (single r r 1) * ρ * place K (single r r 1) := by
  have h : place K (single r r (1 : ℂ)) =
      diagonal fun x : Joint R => if K.restrict x = r then (1 : ℂ) else 0 := by
    ext x y
    rw [place_apply, diagonal_apply, single_apply]
    by_cases hxy : x = y
    · subst hxy; simp [eq_comm]
    · rw [if_neg hxy]
      by_cases h1 : ∀ i, i ∉ K → x i = y i
      · rw [if_pos h1, if_neg]
        rintro ⟨h2, h3⟩
        refine hxy (funext fun i => ?_)
        by_cases hi : i ∈ K
        · exact congrFun (h2.symm.trans h3) ⟨i, hi⟩
        · exact h1 i hi
      · rw [if_neg h1]
  ext x y
  rw [h, mul_diagonal, diagonal_mul, blockOn_apply]
  split_ifs <;> simp_all

theorem blockOn_posSemidef (h : ρ.PosSemidef) (r : Part R K) : (blockOn K r ρ).PosSemidef := by
  have e : blockOn K r ρ = diagonal (fun x : Joint R => if K.restrict x = r then (1 : ℂ) else 0) * ρ *
      (diagonal fun x : Joint R => if K.restrict x = r then (1 : ℂ) else 0)ᴴ := by
    ext x y
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul, blockOn_apply, Pi.star_apply]
    split_ifs with h1 h2 h3 <;> simp_all
  rw [e]
  exact h.mul_mul_conjTranspose_same _

theorem trace_blockOn (r : Part R K) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    (blockOn K r ρ).trace = marg K ρ r r := by
  rw [trace, ← (glue K).sum_comp, Fintype.sum_prod_type, sum_eq_single r, Reg.marg_apply]
  · exact sum_congr rfl fun z _ => by simp [blockOn_apply]
  · exact fun x _ hx => sum_eq_zero fun z _ => by simp [blockOn_apply, hx]
  · simp

omit [∀ i, DecidableEq (R i)] in
theorem probOn_nonneg (hρ : IsDensity ρ) (r : Part R K) : 0 ≤ probOn K r ρ :=
  (Complex.nonneg_iff.mp ((hρ.marg K).psd.diag_nonneg (i := r))).1

omit [∀ i, DecidableEq (R i)] in
theorem coe_probOn (hρ : IsDensity ρ) (r : Part R K) : (probOn K r ρ : ℂ) = marg K ρ r r :=
  Complex.ext rfl (Complex.nonneg_iff.mp ((hρ.marg K).psd.diag_nonneg (i := r))).2

omit [∀ i, DecidableEq (R i)] in
/-- The probabilities of the readings sum to one. -/
theorem sum_probOn (hρ : IsDensity ρ) (K : Finset ι) : ∑ r, probOn K r ρ = 1 := by
  have h := congrArg Complex.re (hρ.marg K).tr
  rwa [trace, Complex.re_sum, Complex.one_re] at h

theorem trace_blockOn' (hρ : IsDensity ρ) (r : Part R K) :
    (blockOn K r ρ).trace = (probOn K r ρ : ℂ) := by rw [trace_blockOn, coe_probOn hρ]

/-- Conditional states are densities if the reading has positive probability. -/
theorem isDensity_condOn (hρ : IsDensity ρ) {r : Part R K} (h : probOn K r ρ ≠ 0) :
    IsDensity (condOn K r ρ) where
  psd := posSemidef_smul_nonneg (blockOn_posSemidef hρ.psd r) (inv_nonneg.mpr (probOn_nonneg hρ r))
  tr := by
    rw [condOn, trace_smul, trace_blockOn' hρ, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ h,
      Complex.ofReal_one]

theorem condOn_of_probOn_eq_zero {r : Part R K} (h : probOn K r ρ = 0) : condOn K r ρ = 0 := by
  rw [condOn, h, _root_.inv_zero, Complex.ofReal_zero, zero_smul]

/-- Also when the reading `r` has probability zero. -/
theorem probOn_smul_condOn (hρ : IsDensity ρ) (r : Part R K) :
    (probOn K r ρ : ℂ) • condOn K r ρ = blockOn K r ρ := by
  by_cases h : probOn K r ρ = 0
  · have h1 := trace_blockOn' hρ r
    rw [h, Complex.ofReal_zero, (blockOn_posSemidef hρ.psd r).trace_eq_zero_iff] at h1
    rw [h1, h, Complex.ofReal_zero, zero_smul]
  · rw [condOn, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h, Complex.ofReal_one, one_smul]

theorem marg_blockOn_apply (hd : Disjoint K X) (hS : K ∪ X = S) (r : Part R K)
    (ρ : Matrix (Joint R) (Joint R) ℂ) (x x' : Part R X) :
    marg X (blockOn K r ρ) x x' = marg S ρ (join hd hS (r, x)) (join hd hS (r, x')) := by
  have hS' : X ∪ K = S := (union_comm X K).trans hS
  rw [Reg.marg_apply, Reg.marg_apply,
    ← (join (disjoint_compl_union hS') (union_compl_eq hd.symm hS')).sum_comp,
    Fintype.sum_prod_type]
  have key : ∀ (r' : Part R K) (z : Part R Sᶜ) (x : Part R X), K.restrict (glue X (x, join
      (disjoint_compl_union hS') (union_compl_eq hd.symm hS') (r', z))) = r' := by
    intro r' z x
    rw [← glue_join hd.symm hS' x r' z]
    funext ⟨j, hj⟩
    have h : j ∈ S := hS ▸ mem_union_left _ hj
    exact (glue_apply_mem _ _ h).trans (join_apply_right hd.symm hS' x r' hj h)
  rw [sum_eq_single r (fun r' _ hr => sum_eq_zero fun z _ => by simp [blockOn_apply, key, hr])
    (by simp)]
  refine sum_congr rfl fun z _ => ?_
  rw [blockOn_apply, if_pos ⟨key r z x, key r z x'⟩, ← glue_join hd.symm hS', ← glue_join hd.symm hS',
    join_swap hd hS, join_swap hd hS]

/-- The registers in `K` may be forgotten by averaging over their readings. -/
theorem sum_marg_blockOn (hd : Disjoint K X) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    ∑ r, marg X (blockOn K r ρ) = marg X ρ := by
  rw [← matPtrace1_marg hd rfl ρ]
  ext x x'
  rw [Matrix.sum_apply]
  exact sum_congr rfl fun r _ => marg_blockOn_apply hd rfl r ρ x x'

/-- The reduction of a state with classical registers is block diagonal. -/
theorem marg_eq_blockDiagonal (hK : ∀ i ∈ K, Classical i ρ) (hd : Disjoint K X) (hS : K ∪ X = S) :
    (marg S ρ).submatrix ((Equiv.prodComm _ _).trans (join hd hS))
      ((Equiv.prodComm _ _).trans (join hd hS)) = blockDiagonal fun r => marg X (blockOn K r ρ) := by
  ext ⟨x, r⟩ ⟨x', r'⟩
  rw [blockDiagonal_apply, submatrix_apply]
  change marg S ρ (join hd hS (r, x)) (join hd hS (r', x')) = _
  split_ifs with h
  · change r = r' at h
    subst h
    exact (marg_blockOn_apply hd hS r ρ x x').symm
  · obtain ⟨⟨j, hj⟩, hne⟩ := Function.ne_iff.mp h
    have hjS : j ∈ S := hS ▸ mem_union_left _ hj
    refine (hK j hj).marg_apply hjS ?_
    rwa [join_apply_left hd hS r x hj, join_apply_left hd hS r' x' hj]

theorem H_union_eq_sum_ent (hρ : ρ.PosSemidef) (hK : ∀ i ∈ K, Classical i ρ) (hd : Disjoint K X) :
    H ρ (K ∪ X) = ∑ r, ent (marg X (blockOn K r ρ)) := by
  rw [H, ← ent_submatrix ((Equiv.prodComm _ _).trans (join hd rfl)), marg_eq_blockDiagonal hK hd rfl,
    ent_blockDiagonal fun r => marg_posSemidef X (blockOn_posSemidef hρ r)]

theorem ent_marg_blockOn (hρ : IsDensity ρ) (r : Part R K) (X : Finset ι) :
    ent (marg X (blockOn K r ρ)) =
      probOn K r ρ * H (condOn K r ρ) X + Real.negMulLog (probOn K r ρ) := by
  rw [← probOn_smul_condOn hρ, map_smul]
  by_cases h : probOn K r ρ = 0
  · simp [h]
  · exact ent_smul ((isDensity_condOn hρ h).marg X) (probOn_nonneg hρ r)

theorem H_condOn_empty (hρ : IsDensity ρ) (r : Part R K) : H (condOn K r ρ) ∅ = 0 := by
  by_cases h : probOn K r ρ = 0
  · rw [condOn_of_probOn_eq_zero h, H, map_zero, ent_zero]
  · exact H_empty (isDensity_condOn hρ h)

/-- The entropy of classical registers is the Shannon entropy of their reading. -/
theorem H_eq_sum_negMulLog (hρ : IsDensity ρ) (hK : ∀ i ∈ K, Classical i ρ) :
    H ρ K = ∑ r, Real.negMulLog (probOn K r ρ) := by
  have h := H_union_eq_sum_ent hρ.psd hK (disjoint_empty_right K)
  rw [union_empty] at h
  rw [h]
  exact sum_congr rfl fun r _ => by rw [ent_marg_blockOn hρ, H_condOn_empty hρ, mul_zero, zero_add]

/-- The registers that have been read have no entropy afterwards. -/
theorem H_condOn_of_subset (hρ : IsDensity ρ) (hL : L ⊆ K) (r : Part R K) :
    H (condOn K r ρ) L = 0 := by
  by_cases h : probOn K r ρ = 0
  · rw [condOn_of_probOn_eq_zero h, H, map_zero, ent_zero]
  refine H_eq_zero_of_fixed (isDensity_condOn hρ h) (restrict₂ hL r) fun x y hxy => ?_
  rw [condOn, Matrix.smul_apply, blockOn_apply, smul_ite, smul_zero] at hxy
  obtain ⟨h1, h2⟩ := (ite_ne_right_iff.mp hxy).1
  exact ⟨h1 ▸ rfl, h2 ▸ rfl⟩

/-- Registers that have been read can be added to any region. -/
theorem H_condOn_union (hρ : IsDensity ρ) (hL : L ⊆ K) (r : Part R K) (A : Finset ι) :
    H (condOn K r ρ) (L ∪ A) = H (condOn K r ρ) A := by
  by_cases h : probOn K r ρ = 0
  · simp only [condOn_of_probOn_eq_zero h, H, map_zero, ent_zero]
  · exact H_union_of_H_eq_zero (isDensity_condOn hρ h)
      (H_condOn_of_subset hρ (sdiff_subset.trans hL) r)

/-- Entropies given classical registers are averages: `S(K A) = S(K) + ∑ r, p r * S(A)_r`. -/
theorem H_union_classical (hρ : IsDensity ρ) (hK : ∀ i ∈ K, Classical i ρ) (A : Finset ι) :
    H ρ (K ∪ A) = H ρ K + ∑ r, probOn K r ρ * H (condOn K r ρ) A := by
  have h1 : ∀ r, H (condOn K r ρ) A = H (condOn K r ρ) (A \ K) := fun r => by
    rw [← H_condOn_union hρ (inter_subset_right : A ∩ K ⊆ K) r (A \ K), union_comm,
      sdiff_union_inter]
  rw [← union_sdiff_self_eq_union, H_union_eq_sum_ent hρ.psd hK disjoint_sdiff,
    H_eq_sum_negMulLog hρ hK, ← sum_add_distrib]
  exact sum_congr rfl fun r _ => by rw [ent_marg_blockOn hρ, h1, add_comm]

/-- The conditional entropy given classical registers is the average over their readings. -/
theorem H_sub_union_classical (hρ : IsDensity ρ) (hK : ∀ i ∈ K, Classical i ρ) (A B : Finset ι) :
    H ρ (A ∪ (K ∪ B)) - H ρ (K ∪ B) =
      ∑ r, probOn K r ρ * (H (condOn K r ρ) (A ∪ B) - H (condOn K r ρ) B) := by
  rw [union_left_comm, H_union_classical hρ hK, H_union_classical hρ hK]
  simp only [mul_sub, sum_sub_distrib]
  ring

/-- The conditional mutual information given classical registers is the average over their
readings. -/
theorem cmi_union_classical (hρ : IsDensity ρ) (hK : ∀ i ∈ K, Classical i ρ) (A C B : Finset ι) :
    cmi ρ A C (K ∪ B) = ∑ r, probOn K r ρ * cmi (condOn K r ρ) A C B := by
  have e : A ∪ (K ∪ B) ∪ C = K ∪ (A ∪ B ∪ C) := by rw [union_left_comm, union_assoc]
  rw [cmi, e, union_left_comm, union_assoc]
  simp only [H_union_classical hρ hK, cmi, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  ring

/-- The mutual information given classical registers is the average over their readings. -/
theorem cmi_classical (hρ : IsDensity ρ) (hK : ∀ i ∈ K, Classical i ρ) (A C : Finset ι) :
    cmi ρ A C K = ∑ r, probOn K r ρ * mi (condOn K r ρ) A C := by
  have h := cmi_union_classical hρ hK A C ∅
  rw [union_empty] at h
  rw [h]
  refine sum_congr rfl fun r _ => ?_
  by_cases hr : probOn K r ρ = 0
  · rw [hr, zero_mul, zero_mul]
  · rw [mi_eq_cmi (isDensity_condOn hρ hr)]

/-- Classical registers do not decrease the entropy. -/
theorem H_le_H_union_classical (hρ : IsDensity ρ) (hK : ∀ i ∈ K, Classical i ρ) (A : Finset ι) :
    H ρ A ≤ H ρ (K ∪ A) := by
  rw [← sdiff_union_self_eq_union, H_union_eq_sum_ent hρ.psd (fun i hi => hK i (mem_sdiff.mp hi).1)
    sdiff_disjoint, H, ← sum_marg_blockOn (K := K \ A) sdiff_disjoint]
  exact ent_sum_le fun r => marg_posSemidef A (blockOn_posSemidef hρ.psd r)

/-- The conditional entropy of classical registers is nonnegative. -/
theorem H_sub_nonneg_of_classical (hρ : IsDensity ρ) (hA : ∀ i ∈ A, Classical i ρ) (B : Finset ι) :
    0 ≤ H ρ (A ∪ B) - H ρ B := sub_nonneg.mpr (H_le_H_union_classical hρ hA B)

/-- The information about classical registers is at most their Shannon entropy. -/
theorem cmi_le_H_of_classical (hρ : IsDensity ρ) (hA : ∀ i ∈ A, Classical i ρ) (C B : Finset ι) :
    cmi ρ A C B ≤ H ρ A := by
  have h1 := H_sub_nonneg_of_classical hρ hA (B ∪ C)
  have h2 := (abs_le.mp (abs_H_union_sub_le_H hρ A B)).2
  have h3 := H_le_H_union_classical hρ hA (A \ B)
  rw [union_eq_left.mpr sdiff_subset] at h3
  rw [cmi_eq_sub]
  linarith

/-- The information about classical registers is at most their log alphabet size. -/
theorem cmi_le_of_classical (hρ : IsDensity ρ) (hA : ∀ i ∈ A, Classical i ρ) (C B : Finset ι) :
    cmi ρ A C B ≤ ∑ i ∈ A, Real.log (Fintype.card (R i)) :=
  (cmi_le_H_of_classical hρ hA C B).trans (H_le_sum_log_card hρ A)

omit [Fintype ι] in
theorem sum_blockOn (hK : ∀ i ∈ K, Classical i ρ) :
    ∑ r, blockOn K r ρ = ρ := by
  ext x y
  rw [Matrix.sum_apply]
  by_cases h : K.restrict x = K.restrict y
  · simp [blockOn_apply, h]
  · obtain ⟨⟨j, hj⟩, hne⟩ := Function.ne_iff.mp h
    rw [hK j hj x y hne]
    refine sum_eq_zero fun r _ => ?_
    rw [blockOn_apply, if_neg fun h1 => h (h1.1.trans h1.2.symm)]

/-- A state with classical registers is the mixture of its conditional states. -/
theorem sum_probOn_smul_condOn (hρ : IsDensity ρ) (hK : ∀ i ∈ K, Classical i ρ) :
    ∑ r, (probOn K r ρ : ℂ) • condOn K r ρ = ρ := by
  simp only [probOn_smul_condOn hρ, sum_blockOn hK]

/-- The reduction away from `K` is the mixture of the conditional reductions. The registers in `K`
need not be classical. -/
theorem sum_probOn_smul_marg_condOn (hρ : IsDensity ρ) (hd : Disjoint K A) :
    ∑ r, (probOn K r ρ : ℂ) • marg A (condOn K r ρ) = marg A ρ := by
  simp only [← map_smul, probOn_smul_condOn hρ, sum_marg_blockOn hd]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (R i)] in
theorem Classical.blockOn (h : Classical i ρ) (r : Part R K) : Classical i (blockOn K r ρ) := by
  intro x y hxy
  rw [blockOn_apply, h x y hxy, ite_self]

omit [Fintype ι] in
/-- Classical registers stay classical under conditioning. -/
theorem Classical.condOn [Fintype ι] (h : Classical i ρ) (r : Part R K) :
    Classical i (condOn K r ρ) := by
  intro x y hxy
  rw [Reg.condOn, Matrix.smul_apply, h.blockOn r x y hxy, smul_zero]

/-- The registers that have been read are classical afterwards. -/
theorem classical_condOn (hi : i ∈ K) (r : Part R K) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    Classical i (condOn K r ρ) := by
  intro x y hxy
  rw [condOn, Matrix.smul_apply, blockOn_apply, if_neg, smul_zero]
  exact fun h => hxy ((congrFun h.1 ⟨i, hi⟩).trans (congrFun h.2 ⟨i, hi⟩).symm)

/-- With classical registers `K` the trace norm on `K ∪ X` is a sum over their readings. -/
theorem trNorm_marg_union_classical (hK : ∀ i ∈ K, Classical i ρ) (hd : Disjoint K X) :
    trNorm (marg (K ∪ X) ρ) = ∑ r, trNorm (marg X (blockOn K r ρ)) := by
  rw [← trNorm_submatrix ((Equiv.prodComm _ _).trans (join hd rfl)), marg_eq_blockDiagonal hK hd rfl,
    trNorm_blockDiagonal]

/-! ### One classical register -/

/-- A letter of the register `i`, as a configuration of the region `{i}`. -/
def letter (i : ι) : R i ≃ Part R {i} where
  toFun r j := (mem_singleton.mp j.2).symm ▸ r
  invFun w := w ⟨i, mem_singleton_self i⟩
  left_inv _ := rfl
  right_inv w := by funext ⟨j, hj⟩; obtain rfl := mem_singleton.mp hj; rfl

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
theorem restrict_singleton_eq_letter (x : Joint R) (r : R i) :
    ({i} : Finset ι).restrict x = letter i r ↔ x i = r := by
  rw [← Equiv.symm_apply_eq]
  rfl

/-- The probability that the register `i` reads `r`. -/
def probAt (i : ι) (r : R i) (ρ : Matrix (Joint R) (Joint R) ℂ) : ℝ := probOn {i} (letter i r) ρ

/-- The state conditioned on reading `r` on the register `i`, as a state of all registers. It is
zero if this outcome has probability zero. -/
def condAt (i : ι) (r : R i) (ρ : Matrix (Joint R) (Joint R) ℂ) : Matrix (Joint R) (Joint R) ℂ :=
  condOn {i} (letter i r) ρ

/-- The probability of a letter is the sum of the corresponding diagonal entries. -/
theorem coe_probAt (hρ : IsDensity ρ) (r : R i) :
    (probAt i r ρ : ℂ) = ∑ x : Joint R with x i = r, ρ x x := by
  rw [probAt, ← trace_blockOn' hρ, trace, sum_filter]
  exact sum_congr rfl fun x _ => by
    simp [blockOn_apply, restrict_singleton_eq_letter]

/-- The entries of the conditional state. -/
theorem condAt_apply (r : R i) (ρ : Matrix (Joint R) (Joint R) ℂ) (x y : Joint R) :
    condAt i r ρ x y = if x i = r ∧ y i = r then (probAt i r ρ : ℂ)⁻¹ * ρ x y else 0 := by
  rw [condAt, condOn, Matrix.smul_apply, blockOn_apply, smul_ite, smul_zero, Complex.ofReal_inv]
  exact if_congr (and_congr (restrict_singleton_eq_letter x r) (restrict_singleton_eq_letter y r))
    rfl rfl

omit [∀ i, DecidableEq (R i)] in
theorem probAt_nonneg (hρ : IsDensity ρ) (r : R i) : 0 ≤ probAt i r ρ := probOn_nonneg hρ _

omit [∀ i, DecidableEq (R i)] in
/-- The probabilities of the letters sum to one. -/
theorem sum_probAt (hρ : IsDensity ρ) (i : ι) : ∑ r, probAt i r ρ = 1 := by
  rw [← sum_probOn hρ {i}]
  exact (letter i).sum_comp fun r => probOn {i} r ρ

theorem isDensity_condAt (hρ : IsDensity ρ) {r : R i} (h : probAt i r ρ ≠ 0) :
    IsDensity (condAt i r ρ) := isDensity_condOn hρ h

theorem condAt_of_probAt_eq_zero {r : R i} (h : probAt i r ρ = 0) : condAt i r ρ = 0 :=
  condOn_of_probOn_eq_zero h

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
theorem Classical.singleton (h : Classical i ρ) : ∀ j ∈ ({i} : Finset ι), Classical j ρ :=
  fun _ hj => (mem_singleton.mp hj).symm ▸ h

/-- A state with a classical register is the mixture of its conditional states. -/
theorem sum_probAt_smul_condAt (hρ : IsDensity ρ) (hi : Classical i ρ) :
    ∑ r, (probAt i r ρ : ℂ) • condAt i r ρ = ρ := by
  conv_rhs => rw [← sum_probOn_smul_condOn hρ hi.singleton]
  exact (letter i).sum_comp fun r => (probOn {i} r ρ : ℂ) • condOn {i} r ρ

/-- Entropies given a classical register are averages: `S(i A) = S(i) + ∑ r, p r * S(A)_r`. -/
theorem H_insert_classical (hρ : IsDensity ρ) (hi : Classical i ρ) (A : Finset ι) :
    H ρ (insert i A) = H ρ {i} + ∑ r, probAt i r ρ * H (condAt i r ρ) A := by
  rw [insert_eq, H_union_classical hρ hi.singleton]
  exact congrArg _ ((letter i).sum_comp fun r => probOn {i} r ρ * H (condOn {i} r ρ) A).symm

/-- The conditional mutual information given a classical register is the average over its letters. -/
theorem cmi_insert_classical (hρ : IsDensity ρ) (hi : Classical i ρ) (A C B : Finset ι) :
    cmi ρ A C (insert i B) = ∑ r, probAt i r ρ * cmi (condAt i r ρ) A C B := by
  rw [insert_eq, cmi_union_classical hρ hi.singleton]
  exact ((letter i).sum_comp fun r => probOn {i} r ρ * cmi (condOn {i} r ρ) A C B).symm

/-- The mutual information given a classical register is the average over its letters. -/
theorem cmi_singleton_classical (hρ : IsDensity ρ) (hi : Classical i ρ) (A C : Finset ι) :
    cmi ρ A C {i} = ∑ r, probAt i r ρ * mi (condAt i r ρ) A C := by
  rw [cmi_classical hρ hi.singleton]
  exact ((letter i).sum_comp fun r => probOn {i} r ρ * mi (condOn {i} r ρ) A C).symm

/-- The entropy of a classical register is the Shannon entropy of its letter. -/
theorem H_singleton_classical (hρ : IsDensity ρ) (hi : Classical i ρ) :
    H ρ {i} = ∑ r, Real.negMulLog (probAt i r ρ) := by
  rw [H_eq_sum_negMulLog hρ hi.singleton]
  exact ((letter i).sum_comp fun r => Real.negMulLog (probOn {i} r ρ)).symm

/-- A classical register does not decrease the entropy. -/
theorem H_le_H_insert_classical (hρ : IsDensity ρ) (hi : Classical i ρ) (A : Finset ι) :
    H ρ A ≤ H ρ (insert i A) := by
  rw [insert_eq]
  exact H_le_H_union_classical hρ hi.singleton A

/-- The register that has been read can be added to any region. -/
theorem H_condAt_insert (hρ : IsDensity ρ) (r : R i) (A : Finset ι) :
    H (condAt i r ρ) (insert i A) = H (condAt i r ρ) A := by
  rw [insert_eq]
  exact H_condOn_union hρ Subset.rfl _ A

end Classical

/-! ### Mixtures -/

section Mixtures
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {κ : Type*} [Fintype κ] [DecidableEq κ] {p : κ → ℝ}
  {τ : κ → Matrix (Joint R) (Joint R) ℂ}

omit [Fintype κ] [DecidableEq κ] in
theorem ent_marg_smul (hp : ∀ a, 0 ≤ p a) (hτ : ∀ a, p a ≠ 0 → IsDensity (τ a)) (A : Finset ι)
    (a : κ) : (marg A ((p a : ℂ) • τ a)).PosSemidef ∧
      ent (marg A ((p a : ℂ) • τ a)) = p a * H (τ a) A + Real.negMulLog (p a) := by
  by_cases h : p a = 0
  · rw [h, Complex.ofReal_zero, zero_smul, map_zero]
    exact ⟨.zero, by simp⟩
  · rw [map_smul]
    exact ⟨posSemidef_smul_nonneg ((hτ a h).marg A).psd (hp a), ent_smul ((hτ a h).marg A) (hp a)⟩

/-- Mixing increases the entropy by at most that of the label, Eq. (51). -/
theorem H_sum_le (hp : ∀ a, 0 ≤ p a) (hτ : ∀ a, p a ≠ 0 → IsDensity (τ a)) (A : Finset ι) :
    H (∑ a, (p a : ℂ) • τ a) A ≤ ∑ a, p a * H (τ a) A + ∑ a, Real.negMulLog (p a) := by
  rw [H, map_sum, ← sum_add_distrib]
  exact (ent_sum_le fun a => (ent_marg_smul hp hτ A a).1).trans_eq
    (sum_congr rfl fun a _ => (ent_marg_smul hp hτ A a).2)

/-- Conditional entropies are concave. -/
theorem H_sub_concave (hp : ∀ a, 0 ≤ p a) (hτ : ∀ a, p a ≠ 0 → IsDensity (τ a)) (A B : Finset ι) :
    ∑ a, p a * (H (τ a) (A ∪ B) - H (τ a) B) ≤
      H (∑ a, (p a : ℂ) • τ a) (A ∪ B) - H (∑ a, (p a : ℂ) • τ a) B := by
  have hd : Disjoint (A \ B) B := sdiff_disjoint
  have hS : A \ B ∪ B = A ∪ B := sdiff_union_self_eq_union
  let M : κ → Matrix (Part R (A \ B) × Part R B) (Part R (A \ B) × Part R B) ℂ := fun a =>
    (marg (A ∪ B) ((p a : ℂ) • τ a)).submatrix (join hd hS) (join hd hS)
  have hM : ∀ a, (M a).PosSemidef := fun a => (ent_marg_smul hp hτ (A ∪ B) a).1.submatrix _
  have h1 : ∑ a, M a =
      (marg (A ∪ B) (∑ a, (p a : ℂ) • τ a)).submatrix (join hd hS) (join hd hS) := by
    ext x x'
    simp only [M, map_sum, Matrix.sum_apply, submatrix_apply]
  have h := condEnt_concave hM
  rw [h1, matPtrace1_marg, ent_submatrix] at h
  refine le_trans (le_of_eq (sum_congr rfl fun a _ => ?_)) h
  simp only [M]
  rw [matPtrace1_marg, ent_submatrix, (ent_marg_smul hp hτ _ a).2, (ent_marg_smul hp hτ _ a).2]
  ring

/-- Entropies are concave. -/
theorem H_concave (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1) (hτ : ∀ a, p a ≠ 0 → IsDensity (τ a))
    (A : Finset ι) : ∑ a, p a * H (τ a) A ≤ H (∑ a, (p a : ℂ) • τ a) A := by
  have h := H_sub_concave hp hτ A ∅
  rw [union_empty, H_empty (IsDensity.sum hp h1 hτ), sub_zero] at h
  refine le_trans (le_of_eq (sum_congr rfl fun a _ => ?_)) h
  by_cases h0 : p a = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [H_empty (hτ a h0), sub_zero]

end Mixtures

/-! ### The Gibbs variational principle -/

section Gibbs
variable {n : Type*} [Fintype n] [DecidableEq n] {K K' X ρ : Matrix n n ℂ}

/-- The pressure `P(K) = log Tr e^{-K}`, Eq. (53). -/
def pressure (K : Matrix n n ℂ) : ℝ := Real.log (NormedSpace.exp (-K)).trace.re

/-- The Gibbs density `e^{-K} / Tr e^{-K}`, Eq. (53). -/
def gibbsState (K : Matrix n n ℂ) : Matrix n n ℂ :=
  (NormedSpace.exp (-K)).trace⁻¹ • NormedSpace.exp (-K)

/-- Expectations of an operator in a density matrix are bounded by its norm. -/
theorem IsDensity.norm_trace_mul_le (h : IsDensity ρ) (A : Matrix n n ℂ) :
    ‖(A * ρ).trace‖ ≤ ‖A‖ := by
  have := norm_trace_mul_le_opNorm_mul_trNorm A ρ
  rwa [h.trNorm_eq, mul_one] at this

/-- The variational inequality of `CkgGap.gibbs_variational`, for singular densities as well. -/
theorem trace_mul_add_ent_le (hK : K.IsHermitian) (hρ : IsDensity ρ) :
    (ρ * K).trace.re + ent ρ ≤ Real.log (hermFn hK Real.exp).trace.re := by
  haveI := hρ.nonempty
  have hd : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  let ε : ℕ → ℝ := fun k => ((k : ℝ) + 2)⁻¹
  let τ : ℕ → Matrix n n ℂ := fun k =>
    ((1 - ε k : ℝ) : ℂ) • ρ + ((ε k / Fintype.card n : ℝ) : ℂ) • (1 : Matrix n n ℂ)
  have hε0 : ∀ k, 0 < ε k := fun k => by positivity
  have hε1 : ∀ k, ε k < 1 := fun k => inv_lt_one_of_one_lt₀ (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
  have hτ : ∀ k, (τ k).PosDef := fun k =>
    PosDef.posSemidef_add (posSemidef_smul_nonneg hρ.psd (sub_nonneg.mpr (hε1 k).le))
      (posDef_smul_real PosDef.one (div_pos (hε0 k) hd))
  have htr : ∀ k, (τ k).trace.re = 1 := fun k => by
    simp only [τ, trace_add, trace_smul, hρ.tr, trace_one, smul_eq_mul, mul_one]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, div_mul_cancel₀ _ hd.ne', ← Complex.ofReal_add,
      Complex.ofReal_re]
    ring
  have hle : ∀ k, (1 - ε k) * (ρ * K).trace.re + ε k / Fintype.card n * K.trace.re +
      vnEntropy (hτ k).posSemidef ≤ Real.log (hermFn hK Real.exp).trace.re := fun k => by
    refine le_trans (le_of_eq ?_) (gibbs_variational hK (hτ k) (htr k))
    congr 1
    simp only [τ, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, trace_add, trace_smul, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul]
  have hε : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (Filter.tendsto_add_atTop_nat 2)
    refine h.congr fun k => ?_
    simp [ε, one_div]
  have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hε).mul_const (ρ * K).trace.re).add
    ((hε.div_const (Fintype.card n : ℝ)).mul_const K.trace.re)
  have h2 := h1.add (tendsto_vnEntropy_mix_id hρ.psd)
  rw [sub_zero, one_mul, zero_div, zero_mul, add_zero, ← ent_eq] at h2
  exact le_of_tendsto' h2 hle

theorem exp_neg_eq (hK : K.IsHermitian) : NormedSpace.exp (-K) = hermFn hK.neg Real.exp :=
  hermFn_exp_eq_normedExp hK.neg

theorem trace_exp_neg (hK : K.IsHermitian) :
    (NormedSpace.exp (-K)).trace = ((∑ i, Real.exp (hK.neg.eigenvalues i) : ℝ) : ℂ) := by
  rw [exp_neg_eq hK, hermFn_trace, Complex.ofReal_sum]

/-- The Gibbs variational principle, Eq. (54). -/
theorem ent_sub_le_pressure (hK : K.IsHermitian) (hX : IsDensity X) :
    ent X - (K * X).trace.re ≤ pressure K := by
  have h := trace_mul_add_ent_le hK.neg hX
  rw [← exp_neg_eq hK, trace_mul_comm, Matrix.neg_mul, trace_neg, Complex.neg_re] at h
  rw [pressure]
  linarith

/-- The Gibbs density is a density. -/
theorem isDensity_gibbsState [Nonempty n] (hK : K.IsHermitian) : IsDensity (gibbsState K) := by
  have hZ : 0 < ∑ i, Real.exp (hK.neg.eigenvalues i) :=
    sum_pos (fun i _ => Real.exp_pos _) univ_nonempty
  constructor
  · rw [gibbsState, trace_exp_neg hK, ← Complex.ofReal_inv, exp_neg_eq hK]
    exact posSemidef_smul_nonneg (hermFn_posDef_exp hK.neg).posSemidef (inv_nonneg.mpr hZ.le)
  · rw [gibbsState, trace_smul, smul_eq_mul, inv_mul_cancel₀]
    rw [trace_exp_neg hK]
    exact Complex.ofReal_ne_zero.mpr hZ.ne'

/-- Equality in the variational principle at the Gibbs density. -/
theorem ent_gibbsState_sub (hK : K.IsHermitian) :
    ent (gibbsState K) - (K * gibbsState K).trace.re = pressure K := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [ent_of_isEmpty, pressure, trace]
  set d := hK.neg.eigenvalues
  set Z := ∑ i, Real.exp (d i)
  have hZ : 0 < Z := sum_pos (fun i _ => Real.exp_pos _) univ_nonempty
  have hE : NormedSpace.exp (-K) = hermFn hK.neg Real.exp := exp_neg_eq hK
  have hG : gibbsState K = hermFn hK.neg fun x => Z⁻¹ * Real.exp x := by
    rw [gibbsState, trace_exp_neg hK, hE, ← Complex.ofReal_inv]
    ext i j
    simp only [hermFn, Matrix.smul_apply, mul_apply, diagonal_apply, smul_eq_mul, mul_sum, mul_ite,
      mul_zero, sum_ite_eq', mem_univ, if_true, Complex.ofReal_mul]
    exact sum_congr rfl fun k _ => by ring
  have h1 : ent (gibbsState K) = ∑ i, Real.negMulLog (Z⁻¹ * Real.exp (d i)) :=
    ent_eq_of_diag hK.neg.eigenvectorUnitary.2 (d := fun i => Z⁻¹ * Real.exp (d i))
      (fun i => mul_nonneg (inv_nonneg.mpr hZ.le) (Real.exp_pos _).le) hG
  have h2 : (K * gibbsState K).trace.re = -∑ i, d i * (Z⁻¹ * Real.exp (d i)) := by
    have h3 : -K * gibbsState K = hermFn hK.neg fun x => x * (Z⁻¹ * Real.exp x) := by
      have h := hermFn_mul hK.neg id fun x => Z⁻¹ * Real.exp x
      rwa [hermFn_eq_spectral hK.neg, ← hG] at h
    have h4 := congrArg (fun M => M.trace.re) h3
    simp only [Matrix.neg_mul, trace_neg, Complex.neg_re, hermFn_trace, Complex.re_sum,
      Complex.ofReal_re] at h4
    linarith
  have h4 : ∑ i, Z⁻¹ * Real.exp (d i) = 1 := by rw [← mul_sum, inv_mul_cancel₀ hZ.ne']
  rw [h1, h2, pressure, trace_exp_neg hK, Complex.ofReal_re, sub_neg_eq_add, ← sum_add_distrib]
  have h5 : ∀ i, Real.negMulLog (Z⁻¹ * Real.exp (d i)) + d i * (Z⁻¹ * Real.exp (d i)) =
      Real.log Z * (Z⁻¹ * Real.exp (d i)) := fun i => by
    rw [Real.negMulLog, Real.log_mul (inv_ne_zero hZ.ne') (Real.exp_ne_zero _), Real.log_inv,
      Real.log_exp]
    ring
  rw [sum_congr rfl fun i _ => h5 i, ← mul_sum, h4, mul_one]

/-- The pressure is the maximum of the free entropy, Eq. (54). -/
theorem isGreatest_pressure [Nonempty n] (hK : K.IsHermitian) :
    IsGreatest {F | ∃ X, IsDensity X ∧ F = ent X - (K * X).trace.re} (pressure K) :=
  ⟨⟨gibbsState K, isDensity_gibbsState hK, (ent_gibbsState_sub hK).symm⟩, by
    rintro _ ⟨X, hX, rfl⟩; exact ent_sub_le_pressure hK hX⟩

/-- The tangent line of the pressure at `K`. -/
theorem pressure_ge [Nonempty n] (hK : K.IsHermitian) (hK' : K'.IsHermitian) :
    pressure K - ((K' - K) * gibbsState K).trace.re ≤ pressure K' := by
  have h := ent_sub_le_pressure hK' (isDensity_gibbsState hK)
  rw [← ent_gibbsState_sub hK, Matrix.sub_mul, trace_sub, Complex.sub_re]
  linarith

/-- The pressure is Lipschitz in the operator norm, Eq. (54). -/
theorem abs_pressure_sub_le (hK : K.IsHermitian) (hK' : K'.IsHermitian) :
    |pressure K - pressure K'| ≤ ‖K - K'‖ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [pressure, trace]
  have key : ∀ {K K' : Matrix n n ℂ}, K.IsHermitian → K'.IsHermitian →
      pressure K - pressure K' ≤ ‖K - K'‖ := by
    intro K K' hK hK'
    have h1 := pressure_ge hK hK'
    have h2 := (isDensity_gibbsState hK).norm_trace_mul_le (K' - K)
    have h3 := (Complex.abs_re_le_norm _).trans h2
    rw [norm_sub_rev]
    linarith [(abs_le.mp h3).2]
  rw [abs_le]
  have h1 := key hK hK'
  have h2 := key hK' hK
  rw [norm_sub_rev] at h2
  constructor <;> linarith

end Gibbs

/-! ### Copies of registers and the canonical vector -/

section Copies
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A B C : Finset ι} {M : Matrix (Joint R) (Joint R) ℂ}

/-- The registers together with one copy of each. The copy of `i` is `(i, true)`. -/
abbrev Doubled {ι : Type*} (R : ι → Type*) (p : ι × Bool) := R p.1

/-- The vector `vec M` of Eq. (55). The rows are indexed by the registers, the columns by the copies. -/
def vecJoint (M : Matrix (Joint R) (Joint R) ℂ) (w : Joint (Doubled R)) : ℂ :=
  M (fun i => w (i, false)) fun i => w (i, true)

/-- The register `i` or its copy, as an embedding. -/
def side (b : Bool) : ι ↪ ι × Bool := ⟨fun i => (i, b), fun _ _ h => congrArg Prod.fst h⟩

/-- The exchange of all registers with their copies. -/
def exchange : ι × Bool ≃ ι × Bool where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- The registers in `A`, without their copies. -/
def orig (A : Finset ι) : Finset (ι × Bool) := A.map (side false)

/-- The copies of the registers in `A`. -/
def copy (A : Finset ι) : Finset (ι × Bool) := A.map (side true)

/-- The registers in `A` together with their copies. -/
def both (A : Finset ι) : Finset (ι × Bool) := A ×ˢ univ

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem mem_orig {A : Finset ι} {p : ι × Bool} : p ∈ orig A ↔ p.1 ∈ A ∧ p.2 = false := by
  obtain ⟨i, b⟩ := p
  simp only [orig, mem_map, side, Function.Embedding.coeFn_mk, Prod.mk.injEq]
  exact ⟨fun ⟨j, hj, h1, h2⟩ => ⟨h1 ▸ hj, h2.symm⟩, fun h => ⟨i, h.1, rfl, h.2.symm⟩⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem mem_copy {A : Finset ι} {p : ι × Bool} : p ∈ copy A ↔ p.1 ∈ A ∧ p.2 = true := by
  obtain ⟨i, b⟩ := p
  simp only [copy, mem_map, side, Function.Embedding.coeFn_mk, Prod.mk.injEq]
  exact ⟨fun ⟨j, hj, h1, h2⟩ => ⟨h1 ▸ hj, h2.symm⟩, fun h => ⟨i, h.1, rfl, h.2.symm⟩⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem mem_both {A : Finset ι} {p : ι × Bool} : p ∈ both A ↔ p.1 ∈ A := by simp [both]

omit [Fintype ι] [DecidableEq ι] in
theorem mem_map_exchange {S : Finset (ι × Bool)} {p : ι × Bool} :
    p ∈ S.map exchange.toEmbedding ↔ (p.1, !p.2) ∈ S := by
  rw [mem_map_equiv]
  rfl

omit [∀ i, DecidableEq (R i)] in
/-- The reduction of `vec M` to the original registers is `M Mᴴ`. -/
theorem pull_vecJoint (M : Matrix (Joint R) (Joint R) ℂ) :
    pull (R := Doubled R) (side false) (ket (vecJoint M)) = M * Mᴴ := by
  have hS : univ.map (side (ι := ι) true) = (univ.map (side false))ᶜ := by
    ext p
    rw [mem_compl]
    change p ∈ copy univ ↔ p ∉ orig univ
    simp
  let g : Joint R ≃ Part (Doubled R) (univ.map (side (ι := ι) false))ᶜ :=
    univEquiv.symm.trans (mapPart (R := Doubled R) (side true) hS)
  let f : Joint R ≃ Part (Doubled R) (univ.map (side (ι := ι) false)) :=
    univEquiv.symm.trans (mapPart (R := Doubled R) (side false) rfl)
  have key : ∀ x y : Joint R, vecJoint M (glue _ (f x, g y)) = M x y := by
    intro x y
    refine congrArg₂ M (funext fun i => ?_) (funext fun i => ?_)
    · have h : side false i ∈ univ.map (side (ι := ι) false) := mem_map_of_mem _ (mem_univ i)
      exact (glue_apply_mem (f x) (g y) h).trans
        (mapPart_apply (R := Doubled R) (side false) rfl _ (mem_univ i) h)
    · have h : side true i ∉ univ.map (side (ι := ι) false) := by
        rw [← mem_compl, ← hS]; exact mem_map_of_mem _ (mem_univ i)
      exact (glue_apply_notMem (f x) (g y) h).trans
        (mapPart_apply (R := Doubled R) (side true) hS _ (mem_univ i) (mem_compl.mpr h))
  ext x x'
  change marg _ (ket (vecJoint M)) (f x) (f x') = _
  rw [marg_apply, ← g.sum_comp, mul_apply]
  refine sum_congr rfl fun y _ => ?_
  rw [ket, vecMulVec_apply, Pi.star_apply, key, key, conjTranspose_apply]

/-- The entropies of the original registers in `vec M` are those of `M Mᴴ`. -/
theorem H_vecJoint_orig (M : Matrix (Joint R) (Joint R) ℂ) (A : Finset ι) :
    H (ket (vecJoint M)) (orig A) = H (M * Mᴴ) A := by
  rw [← pull_vecJoint]
  exact (H_pull (R := Doubled R) (side false) _ A).symm

/-- For a Hermitian matrix `M` the vector `vec M` is symmetric under the exchange of all registers
with their copies, up to complex conjugation. -/
theorem H_vecJoint_exchange (hM : M.IsHermitian) (S : Finset (ι × Bool)) :
    H (ket (vecJoint M)) (S.map exchange.toEmbedding) = H (ket (vecJoint M)) S := by
  let g : ∀ p : ι × Bool, Doubled R p ≃ Doubled R (exchange p) := fun p => Equiv.refl (R p.1)
  rw [← H_relabel (R' := Doubled R) (R := Doubled R) exchange g, ← H_map_star (ket (vecJoint M)) S]
  congr 1
  have key : ∀ w : Joint (Doubled R), vecJoint M (exchange.piCongr g w) = star (vecJoint M w) := by
    intro w
    have h : ∀ i b, exchange.piCongr g w (i, !b) = w (i, b) := fun i b =>
      Equiv.piCongr_apply_apply exchange g w (i, b)
    have h1 : vecJoint M (exchange.piCongr g w) = M (fun i => w (i, true)) fun i => w (i, false) :=
      congrArg₂ M (funext fun i => h i true) (funext fun i => h i false)
    rw [h1, ← hM.eq, conjTranspose_apply, vecJoint, hM.eq]
  ext w w'
  rw [submatrix_apply, map_apply, ket, vecMulVec_apply, vecMulVec_apply, Pi.star_apply, Pi.star_apply,
    key, key, star_mul', star_star]

omit [∀ i, DecidableEq (R i)] in
/-- The canonical vector of a density matrix `ρ = M Mᴴ` is a unit vector. -/
theorem isDensity_vecJoint (h : IsDensity (M * Mᴴ)) : IsDensity (ket (vecJoint M)) :=
  ⟨ket_posSemidef _, by
    rw [← h.tr, ← pull_vecJoint]
    exact (trace_pull (R := Doubled R) (side false) _).symm⟩

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
/-- The square root to which `vecJoint` is applied for the canonical vector of `ρ`. -/
theorem exists_root {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ} (h : ρ.PosSemidef) :
    ∃ M : Matrix n n ℂ, M.PosSemidef ∧ M * Mᴴ = ρ :=
  ⟨hermFn h.1 Real.sqrt, hermFn_posSemidef h.1 fun _ => Real.sqrt_nonneg _, by
    rw [(hermFn_isHermitian h.1 _).eq, hermFn_sqrt_sq h]⟩

/-- Purity and the exchange symmetry of `vec M`. -/
theorem H_vecJoint_compl (hM : M.IsHermitian) (S : Finset (ι × Bool)) :
    H (ket (vecJoint M)) (Sᶜ.map exchange.toEmbedding) = H (ket (vecJoint M)) S := by
  rw [H_vecJoint_exchange hM, ← H_pure]

/-- Eq. (151): given the rest `B` of the registers, a region with its copy has no conditional entropy in
the canonical vector. -/
theorem H_vecJoint_both (hM : M.IsHermitian) (h : Bᶜ = A) :
    H (ket (vecJoint M)) (both A ∪ orig B) = H (ket (vecJoint M)) (orig B) := by
  rw [← H_vecJoint_compl hM (both A ∪ orig B)]
  congr 1
  ext p
  subst h
  rw [mem_map_exchange]
  simp only [mem_compl, mem_union, mem_both, mem_orig]
  cases p.2 <;> simp

/-- The first line of Eq. (153): for a partition into `A`, `B`, `C` the information between the paired
ends is twice a conditional entropy. -/
theorem cmi_vecJoint_both (hM : M.IsHermitian) (hAB : Disjoint A B) (h : (A ∪ B)ᶜ = C) :
    cmi (ket (vecJoint M)) (both A) (both C) (orig B) =
      2 * (H (ket (vecJoint M)) (both A ∪ orig B) - H (ket (vecJoint M)) (orig B)) := by
  have h1 : H (ket (vecJoint M)) (orig B ∪ both C) = H (ket (vecJoint M)) (both A ∪ orig B) := by
    rw [← H_vecJoint_compl hM (both A ∪ orig B)]
    congr 1
    ext p
    subst h
    have h3 : p.1 ∈ A → p.1 ∉ B := fun h1 => disjoint_left.mp hAB h1
    rw [mem_map_exchange]
    simp only [mem_compl, mem_union, mem_both, mem_orig]
    cases p.2 <;> simp
    tauto
  have h2 : H (ket (vecJoint M)) (both A ∪ orig B ∪ both C) = H (ket (vecJoint M)) (orig B) := by
    rw [← H_vecJoint_compl hM (orig B)]
    congr 1
    ext p
    subst h
    have h3 : p.1 ∈ A → p.1 ∉ B := fun h1 => disjoint_left.mp hAB h1
    rw [mem_map_exchange]
    simp only [mem_compl, mem_union, mem_both, mem_orig]
    cases p.2 <;> simp <;> tauto
  rw [cmi, h1, h2]
  ring

end Copies

end Reg

end GibbsDepth
