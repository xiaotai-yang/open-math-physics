import GibbsDepth.ManyReceivers
import GibbsDepth.TestsToTrace
import GibbsDepth.PairedInformation

/-!
# Lemma 12: a measurement on earlier emissions

A density on a family of registers has a reference `A`, a classical record `X` and a list of `n ^ 18` disjoint
outputs `Y t`. Every run of consecutive outputs has rank at most `e^{2 g₀}`, with `g₀ ≥ 1` and
`4 g₀ ≤ n^{1/10}`. `earlier_emissions` finds an output `Y t` and a measurement of the strictly earlier outputs
after which the mean trace defect between `A` and `Y t` is at most `12 n^{-1/3}`.

* In `earlier_emissions` the Kraus matrices `M x b` depend on the reading `x` of the record, as in
  `recorded_receivers`. The mean is a sum over unnormalized states.
* `earlier_emissions_joint` reads the record and measures the earlier outputs in one measurement.
  `earlier_emissions_record` writes its outcome into a register, in the language of `Reg.record`, `Reg.condAt`
  and `Reg.cmi`. `earlier_emissions_single` is the case without a record.
* `tests_to_trace_regions` and `tests_to_trace_recorded` are Lemma 11 for disjoint regions of a family of
  registers. Only the rank of the reduction to the conditioner enters, not its dimension.

The proof follows the paper, with these changes.

* The block `D` and the output `Y` of Eqs. (202) and (203) are chosen in the original density. The reference
  is `A` together with the record and all earlier batches, before they are measured. The rank bound holds for
  any reference, and the choice does not depend on the measurement. So Eq. (201) can be used as it is
  stated in `recorded_receivers`.
* The compression of the prefix `G` to its marginal support is the theorem `tests_to_trace_rank`.

The file also has the calculus of the trace defect `defect` and of the score `pptDefect` for unnormalized
states that is needed in Section 10.4. Both are homogeneous (`defect_smul`), Lipschitz with constant four in
trace norm (`defect_le_add`, `pptDefect_le_add`), and monotone under reductions (`defect_mono`,
`pptDefect_mono`). A measurement of one side with a recorded outcome increases the mean trace defect by at
most a factor four (`sum_defect_conj_le`). `sum_info_le` bounds the mean information.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset Gibbs JointAreaLaws CkgGap ThermalSeparability
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker MatrixOrder

namespace GibbsDepth
namespace EarlierEmissions
open Reg PairedInformation

section Isometries
variable {X Y Y' Z : Type} [Fintype X] [Fintype Y] [Fintype Y'] [Fintype Z] [DecidableEq X]
  [DecidableEq Y] [DecidableEq Y'] [DecidableEq Z]

/-- An isometry on a system disappears when this system is traced out. -/
theorem ptr2_right_conj {V : Matrix Y Y' ℂ} (hV : Vᴴ * V = 1) (M : Matrix (X × Y') (X × Y') ℂ) :
    matPtrace2 (((1 : Matrix X X ℂ) ⊗ₖ V) * M * ((1 : Matrix X X ℂ) ⊗ₖ V)ᴴ) = matPtrace2 M := by
  refine JointAreaLaws.trace_ext fun N => ?_
  have h : ∀ {W : Type} [Fintype W] [DecidableEq W] (Q : Matrix (X × W) (X × W) ℂ),
      (matPtrace2 Q * N).trace = (Q * (N ⊗ₖ (1 : Matrix W W ℂ))).trace := fun Q =>
    (trace_mul_matKron_left Q N).symm
  rw [h, h, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  congr 2
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, hV]

theorem ptr1_right_conj (V : Matrix Y Y' ℂ) (M : Matrix (X × Y') (X × Y') ℂ) :
    matPtrace1 (((1 : Matrix X X ℂ) ⊗ₖ V) * M * ((1 : Matrix X X ℂ) ⊗ₖ V)ᴴ) =
      V * matPtrace1 M * Vᴴ := by
  refine JointAreaLaws.trace_ext fun N => ?_
  have h : ∀ {W : Type} [Fintype W] [DecidableEq W] (Q : Matrix (X × W) (X × W) ℂ) (N : Matrix W W ℂ),
      (matPtrace1 Q * N).trace = (Q * ((1 : Matrix X X ℂ) ⊗ₖ N)).trace := fun Q N =>
    (trace_mul_matKron_right Q N).symm
  have e : (V * matPtrace1 M * Vᴴ * N).trace = (matPtrace1 M * (Vᴴ * N * V)).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [e, h, h, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  congr 2
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]

theorem ptr1_left_conj {V : Matrix Y Y' ℂ} (hV : Vᴴ * V = 1) (M : Matrix (Y' × X) (Y' × X) ℂ) :
    matPtrace1 ((V ⊗ₖ (1 : Matrix X X ℂ)) * M * (V ⊗ₖ (1 : Matrix X X ℂ))ᴴ) = matPtrace1 M := by
  refine JointAreaLaws.trace_ext fun N => ?_
  have h : ∀ {W : Type} [Fintype W] [DecidableEq W] (Q : Matrix (W × X) (W × X) ℂ),
      (matPtrace1 Q * N).trace = (Q * ((1 : Matrix W W ℂ) ⊗ₖ N)).trace := fun Q =>
    (trace_mul_matKron_right Q N).symm
  rw [h, h, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  congr 2
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, hV]

theorem one_kron_isometry {V : Matrix Y Y' ℂ} (hV : Vᴴ * V = 1) :
    ((1 : Matrix X X ℂ) ⊗ₖ V)ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ V) = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hV, Matrix.one_mul,
    one_kronecker_one]

theorem kron_one_isometry {V : Matrix Y Y' ℂ} (hV : Vᴴ * V = 1) :
    (V ⊗ₖ (1 : Matrix X X ℂ))ᴴ * (V ⊗ₖ (1 : Matrix X X ℂ)) = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hV, Matrix.one_mul,
    one_kronecker_one]

end Isometries

/-! ### Conditional information of a matrix on three systems -/

section CondMat
variable {A A' B B' C C' : Type} [Fintype A] [Fintype A'] [Fintype B] [Fintype B'] [Fintype C]
  [Fintype C'] [DecidableEq A] [DecidableEq A'] [DecidableEq B] [DecidableEq B'] [DecidableEq C]
  [DecidableEq C']

/-- `I(A : C | B)` of a matrix on `(A × B) × C`. -/
def condMat (M : Matrix ((A × B) × C) ((A × B) × C) ℂ) : ℝ :=
  ent (matPtrace2 M) + ent (matPtrace1 (M.submatrix (Equiv.prodAssoc A B C).symm
    (Equiv.prodAssoc A B C).symm)) - ent (matPtrace1 (matPtrace2 M)) - ent M

theorem conditional_eq_condMat (τ : State ((A × B) × C)) : conditional τ = condMat τ.mat := by
  rw [conditional, state_ent, state_ent, state_ent, state_ent, left_mat, right_mat, right_mat,
    left_mat, ungroup, State.relabel_mat]
  rfl

/-- Labels do not matter. -/
theorem condMat_relabel (a : A' ≃ A) (b : B' ≃ B) (c : C' ≃ C)
    (M : Matrix ((A × B) × C) ((A × B) × C) ℂ) :
    condMat (M.submatrix ((a.prodCongr b).prodCongr c) ((a.prodCongr b).prodCongr c)) = condMat M := by
  have h1 : matPtrace2 (M.submatrix ((a.prodCongr b).prodCongr c) ((a.prodCongr b).prodCongr c)) =
      (matPtrace2 M).submatrix (a.prodCongr b) (a.prodCongr b) := by
    ext p q
    exact c.sum_comp fun z => M (a.prodCongr b p, z) (a.prodCongr b q, z)
  have h2 : matPtrace1 ((matPtrace2 M).submatrix (a.prodCongr b) (a.prodCongr b)) =
      (matPtrace1 (matPtrace2 M)).submatrix b b := by
    ext p q
    exact a.sum_comp fun z => matPtrace2 M (z, b p) (z, b q)
  have h3 : matPtrace1 ((M.submatrix ((a.prodCongr b).prodCongr c) ((a.prodCongr b).prodCongr c)).submatrix
      (Equiv.prodAssoc A' B' C').symm (Equiv.prodAssoc A' B' C').symm) =
      (matPtrace1 (M.submatrix (Equiv.prodAssoc A B C).symm (Equiv.prodAssoc A B C).symm)).submatrix
        (b.prodCongr c) (b.prodCongr c) := by
    ext p q
    exact a.sum_comp fun z => M ((z, b p.1), c p.2) ((z, b q.1), c q.2)
  rw [condMat, h1, h2, h3, ent_submatrix, ent_submatrix, ent_submatrix, ent_submatrix, condMat]

/-- An isometry on the end `C` does not matter. -/
theorem condMat_right_conj {V : Matrix C C' ℂ} (hV : Vᴴ * V = 1)
    (M : Matrix ((A × B) × C') ((A × B) × C') ℂ) :
    condMat (((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ V) * M * ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ V)ᴴ) =
      condMat M := by
  have e : ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ V).submatrix (Equiv.prodAssoc A B C).symm
      (Equiv.prodAssoc A B C').symm = (1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ V) := by
    rw [← one_kronecker_one, kronecker_assoc']
  rw [condMat, ptr2_right_conj hV, ← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc A B C').symm,
    ← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc A B C').symm, ← conjTranspose_submatrix, e,
    ptr1_right_conj, ent_isometry (one_kron_isometry hV), ent_isometry (one_kron_isometry hV), condMat]

/-- An isometry on the conditioner does not matter. -/
theorem condMat_mid_conj {W : Matrix B B' ℂ} (hW : Wᴴ * W = 1)
    (M : Matrix ((A × B') × C) ((A × B') × C) ℂ) :
    condMat ((((1 : Matrix A A ℂ) ⊗ₖ W) ⊗ₖ (1 : Matrix C C ℂ)) * M *
      (((1 : Matrix A A ℂ) ⊗ₖ W) ⊗ₖ (1 : Matrix C C ℂ))ᴴ) = condMat M := by
  have e : (((1 : Matrix A A ℂ) ⊗ₖ W) ⊗ₖ (1 : Matrix C C ℂ)).submatrix (Equiv.prodAssoc A B C).symm
      (Equiv.prodAssoc A B' C).symm = (1 : Matrix A A ℂ) ⊗ₖ (W ⊗ₖ (1 : Matrix C C ℂ)) := by
    rw [kronecker_assoc']
  rw [condMat, matPtrace2_kron_conj, ptr1_right_conj, ent_isometry hW,
    ent_isometry (one_kron_isometry hW), ← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc A B' C).symm,
    ← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc A B' C).symm, ← conjTranspose_submatrix, e,
    ptr1_right_conj, ent_isometry (kron_one_isometry hW),
    ent_isometry (kron_one_isometry (one_kron_isometry hW)), condMat]

end CondMat

/-! ### Lemma 11 with the rank of the conditioner -/

section Rank
variable {R₀ R₁ A B C κ : Type} [Fintype R₀] [Fintype R₁] [Fintype A] [Fintype B] [Fintype C]
  [Fintype κ] [DecidableEq R₀] [DecidableEq R₁] [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- The support of a positive semidefinite matrix, as the range of an isometry. -/
theorem exists_support {M : Matrix B B ℂ} (hM : M.PosSemidef) :
    ∃ (B' : Type) (_ : Fintype B') (_ : DecidableEq B') (W : Matrix B B' ℂ),
      Fintype.card B' = M.rank ∧ Wᴴ * W = 1 ∧ W * Wᴴ = suppOf M := by
  classical
  let U : Matrix B B ℂ := hM.1.eigenvectorUnitary
  have hU : U ∈ unitaryGroup B ℂ := hM.1.eigenvectorUnitary.2
  let d := hM.1.eigenvalues
  let W : Matrix B {i // d i ≠ 0} ℂ := U.submatrix id Subtype.val
  refine ⟨{i // d i ≠ 0}, inferInstance, inferInstance, W, ?_, ?_, ?_⟩
  · rw [hM.1.rank_eq_card_non_zero_eigs]
  · have h := (mem_unitaryGroup_iff').mp hU
    ext i j
    have h1 := congrFun (congrFun h i.1) j.1
    rw [star_eq_conjTranspose, mul_apply] at h1
    rw [mul_apply]
    refine h1.trans ?_
    rw [one_apply, one_apply]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  · have h1 : suppOf M = U * diagonal (fun i => ((if d i ≠ 0 then 1 else 0 : ℝ) : ℂ)) * Uᴴ := by
      rw [suppOf_eq hM, hermFn]
      congr 3
      funext i
      by_cases h : d i = 0
      · simp [show hM.1.eigenvalues i = 0 from h, h]
      · have h2 : 0 < d i := lt_of_le_of_ne (hM.eigenvalues_nonneg i) (Ne.symm h)
        have h3 : √(d i) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
        rw [if_pos h]
        exact congrArg Complex.ofReal (mul_inv_cancel₀ h3)
    rw [h1]
    ext x y
    rw [mul_apply, mul_apply]
    simp only [mul_diagonal, conjTranspose_apply, W, submatrix_apply, id]
    have h2 : ∀ i, U x i * ((if d i ≠ 0 then 1 else 0 : ℝ) : ℂ) * star (U y i) =
        if d i ≠ 0 then U x i * star (U y i) else 0 := fun i => by split_ifs <;> simp
    rw [sum_congr rfl fun i _ => h2 i, ← sum_filter]
    exact (sum_subtype _ (fun i => by simp) fun i => U x i * star (U y i)).symm

/-- The reduction of a state on `RABC` to `B`. -/
def midMarg (ω : State ((R₀ × R₁) × A × B × C)) : Matrix B B ℂ :=
  matPtrace1 (matPtrace2 ((right ω).relabel (Equiv.prodAssoc A B C)).mat)

/-- **Lemma 11 with the rank of the conditioner.** In Eq. (178) the dimension of `B` may be replaced by the
rank of the reduction to `B`, since `B` can be compressed to the support of this reduction. -/
theorem tests_to_trace_rank (ω : State ((R₀ × R₁) × A × B × C)) {E : κ → Gibbs.Op R₁} (hE : IsPOVM E)
    {v L : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (hL : Real.log (midMarg ω).rank ≤ L)
    (h : conditional (ω.relabel (Equiv.prodAssoc (R₀ × R₁) A (B × C))) +
      conditional ((right ω).relabel (Equiv.prodAssoc A B C)) ≤ v) :
    ∑ z, defect (partRC (recorded ω.mat (E z))) ≤ ∑ z, pptDefect (partRA (recorded ω.mat (E z))) +
      17000 * (v ^ (1 / 4 : ℝ) * √(1 + Real.log ((1 + L) / v))) := by
  -- the state with `B` in front
  let e : B × ((R₀ × R₁) × A × C) ≃ (R₀ × R₁) × A × B × C :=
    { toFun := fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2)
      invFun := fun q => (q.2.2.1, (q.1, q.2.1, q.2.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hm : matPtrace2 (ω.mat.submatrix e e) = midMarg ω := by
    ext b b'
    let g : (R₀ × R₁) → A → C → ℂ := fun r a c => ω.mat (r, a, b, c) (r, a, b', c)
    have h1 : midMarg ω b b' = ∑ a, ∑ c, ∑ r, g r a c := by
      simp only [midMarg, matPtrace1, matPtrace2, State.relabel_mat, right_mat, submatrix_apply]
      rfl
    have h2 : matPtrace2 (ω.mat.submatrix e e) b b' = ∑ r, ∑ a, ∑ c, g r a c := by
      simp only [matPtrace2, submatrix_apply, Fintype.sum_prod_type (α₁ := R₀ × R₁),
        Fintype.sum_prod_type (α₁ := A)]
      rfl
    rw [h1, h2, sum_comm]
    exact sum_congr rfl fun a _ => sum_comm
  have hmp : (midMarg ω).PosSemidef := hm ▸ posSemidef_matPtrace2 (ω.psd.submatrix e)
  obtain ⟨B', _, _, W, hc, hW, hWs⟩ := exists_support hmp
  let K : Matrix ((R₀ × R₁) × A × B × C) ((R₀ × R₁) × A × B' × C) ℂ :=
    (1 : Matrix (R₀ × R₁) (R₀ × R₁) ℂ) ⊗ₖ ((1 : Matrix A A ℂ) ⊗ₖ (W ⊗ₖ (1 : Matrix C C ℂ)))
  -- the state is supported on the range of `K`
  have hKK : K * Kᴴ = (1 : Matrix (R₀ × R₁) (R₀ × R₁) ℂ) ⊗ₖ ((1 : Matrix A A ℂ) ⊗ₖ
      (suppOf (midMarg ω) ⊗ₖ (1 : Matrix C C ℂ))) := by
    simp only [K, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hWs]
  have hKe : (K * Kᴴ).submatrix e e =
      suppOf (midMarg ω) ⊗ₖ (1 : Matrix ((R₀ × R₁) × A × C) ((R₀ × R₁) × A × C) ℂ) := by
    rw [hKK]
    ext ⟨b, r, a, c⟩ ⟨b', r', a', c'⟩
    simp only [e, submatrix_apply, Equiv.coe_fn_mk, kroneckerMap_apply, one_apply, Prod.mk.injEq]
    by_cases h1 : r = r' <;> by_cases h2 : a = a' <;> by_cases h3 : c = c' <;> simp [h1, h2, h3]
  have hs : ω.mat * (K * Kᴴ) = ω.mat := by
    have h1 := rootOf_mul_suppOf_ptrace (ω.psd.submatrix e)
    rw [hm, ← hKe] at h1
    have h2 := congrArg (fun Z => rootOf (ω.mat.submatrix e e) * Z) h1
    dsimp only at h2
    rw [← Matrix.mul_assoc, rootOf_mul_self (ω.psd.submatrix e), submatrix_mul_equiv] at h2
    ext x y
    have h3 := congrFun (congrFun h2 (e.symm x)) (e.symm y)
    simpa only [submatrix_apply, Equiv.apply_symm_apply] using h3
  have hs' : K * Kᴴ * ω.mat = ω.mat := by
    have h1 := congrArg conjTranspose hs
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ω.psd.1.eq] at h1
  let ω' : State ((R₀ × R₁) × A × B' × C) := State.ofMatrix (Kᴴ * ω.mat * K)
    (ω.psd.conjTranspose_mul_mul_same K) (by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hs', ω.trace_mat])
  have hω : ω.mat = K * ω'.mat * Kᴴ := by
    rw [State.ofMatrix_mat]
    calc ω.mat = K * Kᴴ * ω.mat * (K * Kᴴ) := by rw [hs', hs]
      _ = _ := by simp only [Matrix.mul_assoc]
  -- the two conditional informations
  have k1 : conditional (ω.relabel (Equiv.prodAssoc (R₀ × R₁) A (B × C))) =
      conditional (ω'.relabel (Equiv.prodAssoc (R₀ × R₁) A (B' × C))) := by
    have e1 : K.submatrix (Equiv.prodAssoc (R₀ × R₁) A (B × C)) (Equiv.prodAssoc (R₀ × R₁) A (B' × C)) =
        (1 : Matrix ((R₀ × R₁) × A) ((R₀ × R₁) × A) ℂ) ⊗ₖ (W ⊗ₖ (1 : Matrix C C ℂ)) := by
      rw [← one_kronecker_one, show K = _ from (kronecker_assoc' _ _ _).symm, submatrix_submatrix]
      simp
    rw [conditional_eq_condMat, conditional_eq_condMat, State.relabel_mat, State.relabel_mat, hω,
      ← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (R₀ × R₁) A (B' × C)),
      ← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (R₀ × R₁) A (B' × C)), ← conjTranspose_submatrix, e1,
      condMat_right_conj (kron_one_isometry hW)]
  have k2 : conditional ((right ω).relabel (Equiv.prodAssoc A B C)) =
      conditional ((right ω').relabel (Equiv.prodAssoc A B' C)) := by
    have e1 : ((1 : Matrix A A ℂ) ⊗ₖ (W ⊗ₖ (1 : Matrix C C ℂ))).submatrix (Equiv.prodAssoc A B C)
        (Equiv.prodAssoc A B' C) = ((1 : Matrix A A ℂ) ⊗ₖ W) ⊗ₖ (1 : Matrix C C ℂ) := by
      rw [← kronecker_assoc', submatrix_submatrix]
      simp
    rw [conditional_eq_condMat, conditional_eq_condMat, State.relabel_mat, State.relabel_mat, right_mat,
      right_mat, hω, ptr1_right_conj, ← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc A B' C),
      ← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc A B' C), ← conjTranspose_submatrix, e1,
      condMat_mid_conj hW]
  have k3 : partRA ω.mat = partRA ω'.mat := by
    have e1 : K.submatrix (Equiv.prodAssoc (R₀ × R₁) A (B × C)) (Equiv.prodAssoc (R₀ × R₁) A (B' × C)) =
        (1 : Matrix ((R₀ × R₁) × A) ((R₀ × R₁) × A) ℂ) ⊗ₖ (W ⊗ₖ (1 : Matrix C C ℂ)) := by
      rw [← one_kronecker_one, show K = _ from (kronecker_assoc' _ _ _).symm, submatrix_submatrix]
      simp
    have h1 : partRA ω.mat = matPtrace2 (ω.mat.submatrix (Equiv.prodAssoc (R₀ × R₁) A (B × C))
        (Equiv.prodAssoc (R₀ × R₁) A (B × C))) := rfl
    have h2 : partRA ω'.mat = matPtrace2 (ω'.mat.submatrix (Equiv.prodAssoc (R₀ × R₁) A (B' × C))
        (Equiv.prodAssoc (R₀ × R₁) A (B' × C))) := rfl
    rw [h1, h2, hω, ← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (R₀ × R₁) A (B' × C)),
      ← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (R₀ × R₁) A (B' × C)), ← conjTranspose_submatrix, e1,
      ptr2_right_conj (kron_one_isometry hW)]
  have k4 : partRC ω.mat = partRC ω'.mat := by
    let o : ∀ B : Type, (A × B) × ((R₀ × R₁) × C) ≃ (R₀ × R₁) × A × B × C := fun B =>
      (TestsToTrace.outEquiv (R₀ × R₁) A B C).trans (TestsToTrace.turnEquiv (R₀ × R₁) A B C)
    have e1 : K.submatrix (o B) (o B') = ((1 : Matrix A A ℂ) ⊗ₖ W) ⊗ₖ
        (1 : Matrix ((R₀ × R₁) × C) ((R₀ × R₁) × C) ℂ) := by
      ext ⟨⟨a, b⟩, r, c⟩ ⟨⟨a', b'⟩, r', c'⟩
      change (1 : Matrix (R₀ × R₁) (R₀ × R₁) ℂ) r r' * ((1 : Matrix A A ℂ) a a' * (W b b' *
        (1 : Matrix C C ℂ) c c')) = (1 : Matrix A A ℂ) a a' * W b b' *
          (1 : Matrix ((R₀ × R₁) × C) ((R₀ × R₁) × C) ℂ) (r, c) (r', c')
      simp only [one_apply, Prod.mk.injEq]
      by_cases h1 : r = r' <;> by_cases h2 : a = a' <;> by_cases h3 : c = c' <;> simp [h1, h2, h3]
    have h1 : partRC ω.mat = matPtrace1 (ω.mat.submatrix (o B) (o B)) :=
      (TestsToTrace.out_marginal ω.mat).symm
    have h2 : partRC ω'.mat = matPtrace1 (ω'.mat.submatrix (o B') (o B')) :=
      (TestsToTrace.out_marginal ω'.mat).symm
    rw [h1, h2, hω, ← submatrix_mul_equiv _ _ _ (o B'), ← submatrix_mul_equiv _ _ _ (o B'),
      ← conjTranspose_submatrix, e1, ptr1_left_conj (one_kron_isometry hW)]
  have key := TestsToTrace.all_bound ω' hE hv hv1 (by rwa [← k1, ← k2])
  simp only [TestsToTrace.recorded_partRA, TestsToTrace.recorded_partRC, ← k3, ← k4] at key ⊢
  refine key.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) _)
  rw [TestsToTrace.testError, TestsToTrace.logTerm, hc]
  have h0 : 0 ≤ Real.log ((midMarg ω).rank : ℝ) := Real.log_natCast_nonneg _
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add_right ?_ _)) (Real.rpow_nonneg hv.le _)
  exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hv.le)

end Rank

/-! ### Lemma 11 for regions of a family of registers -/

section Regions
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] [Fintype κ] {A B C P F G Y S : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ}

/-- Entries of a reduction depend on the letters only. -/
theorem marg_congr {S S' : Finset ι} (h : S = S') (ρ : Matrix (Joint R) (Joint R) ℂ) {x y : Part R S}
    {x' y' : Part R S'} (hx : ∀ i (hi : i ∈ S) (hi' : i ∈ S'), x ⟨i, hi⟩ = x' ⟨i, hi'⟩)
    (hy : ∀ i (hi : i ∈ S) (hi' : i ∈ S'), y ⟨i, hi⟩ = y' ⟨i, hi'⟩) : marg S ρ x y = marg S' ρ x' y' := by
  subst h
  rw [show x = x' from funext fun i => hx i i.2 i.2, show y = y' from funext fun i => hy i i.2 i.2]

theorem condMat_chart (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) (hBC : Disjoint B C)
    (hS : A ∪ B ∪ C = S) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    condMat ((marg S ρ).submatrix (chart hAB hC hS) (chart hAB hC hS)) = cmi ρ A C B := by
  subst hS
  have e1 : matPtrace2 ((marg (A ∪ B ∪ C) ρ).submatrix (chart hAB hC rfl) (chart hAB hC rfl)) =
      (marg (A ∪ B) ρ).submatrix (join hAB rfl) (join hAB rfl) := matPtrace2_join₃ hAB hC ρ
  have e2 : matPtrace1 (((marg (A ∪ B ∪ C) ρ).submatrix (chart hAB hC rfl) (chart hAB hC rfl)).submatrix
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) =
      (marg (B ∪ C) ρ).submatrix (join hBC rfl) (join hBC rfl) := matPtrace1_join₃ hAB hC hBC ρ
  rw [condMat, e1, e2, matPtrace1_marg, ent_submatrix, ent_submatrix, ent_submatrix]
  rfl

/-- The recorded state of two regions. -/
theorem recorded_pair (hAP : Disjoint A P) (hd : Disjoint (A ∪ P) Y) (hAY : Disjoint A Y)
    (ρ : Matrix (Joint R) (Joint R) ℂ) (E : Matrix (Part R P) (Part R P) ℂ) :
    recorded ((pair hd ρ).submatrix ((join hAP rfl).prodCongr (Equiv.refl _))
      ((join hAP rfl).prodCongr (Equiv.refl _))) E = pair hAY (ρ * place P E) := by
  have hd' : Disjoint (A ∪ Y) P :=
    disjoint_union_left.mpr ⟨hAP, (hd.mono_left subset_union_right).symm⟩
  ext ⟨a, y⟩ ⟨a', y'⟩
  rw [TestsToTrace.recorded_apply, pair_eq hAY, submatrix_apply, ← ManyReceivers.after_pair hd',
    ManyReceivers.after_apply]
  refine sum_congr rfl fun p _ => sum_congr rfl fun p' _ => congrArg (· * E p' p) ?_
  have key : ∀ (a : Part R A) (p : Part R P) (y : Part R Y) (i : ι) (hi : i ∈ A ∪ P ∪ Y)
      (hi' : i ∈ A ∪ Y ∪ P), join hd rfl (join hAP rfl (a, p), y) ⟨i, hi⟩ =
        join hd' rfl (join hAY rfl (a, y), p) ⟨i, hi'⟩ := by
    intro a p y i hi hi'
    rcases mem_union.mp hi with h | h
    · rcases mem_union.mp h with h1 | h1
      · rw [join_apply_left _ _ _ _ h, join_apply_left _ _ _ _ h1,
          join_apply_left _ _ _ _ (mem_union_left _ h1), join_apply_left _ _ _ _ h1]
      · rw [join_apply_left _ _ _ _ h, join_apply_right _ _ _ _ h1, join_apply_right _ _ _ _ h1]
    · rw [join_apply_right _ _ _ _ h, join_apply_left _ _ _ _ (mem_union_right _ h),
        join_apply_right _ _ _ _ h]
  exact marg_congr (union_right_comm A P Y) ρ (key a p y) (key a' p' y')

/-- A measurement of `P` contracts the trace norm, summed over the outcomes. -/
theorem sum_trNorm_pair_le (hAP : Disjoint A P) (hd : Disjoint (A ∪ P) Y) (hAY : Disjoint A Y)
    {Z : Matrix (Joint R) (Joint R) ℂ} (hZ : Z.IsHermitian)
    {E : κ → Matrix (Part R P) (Part R P) ℂ} (hE : IsPOVM E) :
    ∑ z, trNorm (pair hAY (Z * place P (E z))) ≤ trNorm (marg (A ∪ P ∪ Y) Z) := by
  set X := (pair hd Z).submatrix ((join (R := R) hAP rfl).prodCongr (Equiv.refl _))
    ((join (R := R) hAP rfl).prodCongr (Equiv.refl _)) with hX
  have h0 : X.IsHermitian := ((marg_isHermitian _ hZ).submatrix _).submatrix _
  have h1 : trNorm X = trNorm (marg (A ∪ P ∪ Y) Z) :=
    (Reg.trNorm_submatrix ((join (R := R) hAP rfl).prodCongr (Equiv.refl _)) (pair hd Z)).trans
      (Reg.trNorm_submatrix (join hd rfl) (marg (A ∪ P ∪ Y) Z))
  have h2 : ∀ z, trNorm (pair hAY (Z * place P (E z))) = trNorm (recorded X (E z)) := fun z =>
    congrArg trNorm (recorded_pair hAP hd hAY Z (E z)).symm
  rw [← h1, sum_congr rfl fun z _ => h2 z]
  exact TestsToTrace.recorded_contract hE h0

theorem mid_chart (hAB : Disjoint A B) (hC : Disjoint (A ∪ B) C) (hS : A ∪ B ∪ C = S)
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    matPtrace1 (matPtrace2 ((marg S ρ).submatrix (chart hAB hC hS) (chart hAB hC hS))) = marg B ρ := by
  subst hS
  have e1 : matPtrace2 ((marg (A ∪ B ∪ C) ρ).submatrix (chart hAB hC rfl) (chart hAB hC rfl)) =
      (marg (A ∪ B) ρ).submatrix (join hAB rfl) (join hAB rfl) := matPtrace2_join₃ hAB hC ρ
  rw [e1, matPtrace1_marg]

end Regions
end EarlierEmissions

section Regions
open EarlierEmissions Reg PairedInformation
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] [Fintype κ] {A P F G Y : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ}

set_option synthInstance.maxSize 1000 in
/-- The reduction of a density to five disjoint regions, as a state on `((A × P) × F × G × Y)`, with its
conditional informations and its recorded states for the effects on `P`. -/
theorem EarlierEmissions.exists_regions_state (hρ : IsDensity ρ) (hAP : Disjoint A P) (hAF : Disjoint A F)
    (hAG : Disjoint A G) (hAY : Disjoint A Y) (hPF : Disjoint P F) (hPG : Disjoint P G)
    (hPY : Disjoint P Y) (hFG : Disjoint F G) (hFY : Disjoint F Y) (hGY : Disjoint G Y) :
    ∃ ω : State ((Part R A × Part R P) × Part R F × Part R G × Part R Y),
      conditional (ω.relabel (Equiv.prodAssoc (Part R A × Part R P) (Part R F) (Part R G × Part R Y))) =
        cmi ρ (A ∪ P) (G ∪ Y) F ∧
      conditional ((right ω).relabel (Equiv.prodAssoc (Part R F) (Part R G) (Part R Y))) = cmi ρ F Y G ∧
      midMarg ω = marg G ρ ∧
      ∀ E : Matrix (Part R P) (Part R P) ℂ, partRA (recorded ω.mat E) = pair hAF (ρ * place P E) ∧
        partRC (recorded ω.mat E) = pair hAY (ρ * place P E) := by
  have hTF : Disjoint (A ∪ P) F := disjoint_union_left.mpr ⟨hAF, hPF⟩
  have hTY : Disjoint (A ∪ P) Y := disjoint_union_left.mpr ⟨hAY, hPY⟩
  have hTG : Disjoint (A ∪ P) G := disjoint_union_left.mpr ⟨hAG, hPG⟩
  have hFU : Disjoint F (G ∪ Y) := disjoint_union_right.mpr ⟨hFG, hFY⟩
  have hTFU : Disjoint (A ∪ P ∪ F) (G ∪ Y) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hTG, hTY⟩, hFU⟩
  have hFGY : Disjoint (F ∪ G) Y := disjoint_union_left.mpr ⟨hFY, hGY⟩
  let e₁ : Part R A × Part R P ≃ Part R (A ∪ P) := join hAP rfl
  let e₃ : Part R G × Part R Y ≃ Part R (G ∪ Y) := join hGY rfl
  let M₁ := (marg (A ∪ P ∪ F ∪ (G ∪ Y)) ρ).submatrix (chart hTF hTFU rfl) (chart hTF hTFU rfl)
  let E₀ : (Part R A × Part R P) × Part R F × Part R G × Part R Y ≃
      (Part R (A ∪ P) × Part R F) × Part R (G ∪ Y) :=
    (Equiv.prodAssoc _ _ _).symm.trans ((e₁.prodCongr (Equiv.refl _)).prodCongr e₃)
  have hd : IsDensity (M₁.submatrix E₀ E₀) := ((hρ.marg _).submatrix _).submatrix _
  let ω : State ((Part R A × Part R P) × Part R F × Part R G × Part R Y) :=
    State.ofMatrix _ hd.psd hd.tr
  have hω : ω.mat = M₁.submatrix E₀ E₀ := State.ofMatrix_mat _ _ _
  -- the reductions of this state
  have k2 : ((right ω).relabel (Equiv.prodAssoc (Part R F) (Part R G) (Part R Y))).mat =
      (marg (F ∪ (G ∪ Y)) ρ).submatrix (chart hFG hFGY (union_assoc F G Y))
        (chart hFG hFGY (union_assoc F G Y)) := by
    rw [State.relabel_mat, right_mat, hω]
    ext ⟨⟨f, g⟩, y⟩ ⟨⟨f', g'⟩, y'⟩
    have h1 : matPtrace1 (M₁.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) =
        (marg (F ∪ (G ∪ Y)) ρ).submatrix (join hFU rfl) (join hFU rfl) := matPtrace1_join₃ hTF hTFU hFU ρ
    have h2 := congrFun (congrFun h1 (f, e₃ (g, y))) (f', e₃ (g', y'))
    have h3 : ∀ (f : Part R F) (g : Part R G) (y : Part R Y) (i : ι) (hi hi' : i ∈ F ∪ (G ∪ Y)),
        join hFU rfl (f, e₃ (g, y)) ⟨i, hi⟩ =
          chart hFG hFGY (union_assoc F G Y) ((f, g), y) ⟨i, hi'⟩ := by
      intro f g y i hi hi'
      rcases mem_union.mp hi with h4 | h4
      · rw [join_apply_left _ _ _ _ h4, chart_apply_left _ _ _ _ h4]
      · rw [join_apply_right _ _ _ _ h4]
        rcases mem_union.mp h4 with h5 | h5
        · rw [chart_apply_mid _ _ _ _ h5]
          exact join_apply_left _ _ _ _ h5 _
        · rw [chart_apply_right _ _ _ _ h5]
          exact join_apply_right _ _ _ _ h5 _
    refine Eq.trans ?_ (h2.trans (marg_congr rfl ρ (h3 f g y) (h3 f' g' y')))
    exact e₁.sum_comp fun t => M₁ ((t, f), e₃ (g, y)) ((t, f'), e₃ (g', y'))
  have k1 : conditional (ω.relabel (Equiv.prodAssoc (Part R A × Part R P) (Part R F)
      (Part R G × Part R Y))) = cmi ρ (A ∪ P) (G ∪ Y) F := by
    rw [conditional_eq_condMat, State.relabel_mat, hω, ← condMat_chart hTF hTFU hFU rfl ρ]
    exact condMat_relabel e₁ (Equiv.refl _) e₃ M₁
  have k2' : conditional ((right ω).relabel (Equiv.prodAssoc (Part R F) (Part R G) (Part R Y))) =
      cmi ρ F Y G := by
    rw [conditional_eq_condMat, k2, condMat_chart hFG hFGY hGY]
  have k3 : partRA ω.mat = (pair hTF ρ).submatrix (e₁.prodCongr (Equiv.refl _))
      (e₁.prodCongr (Equiv.refl _)) := by
    rw [hω]
    ext ⟨r, f⟩ ⟨r', f'⟩
    have h1 : matPtrace2 M₁ = pair hTF ρ := matPtrace2_join₃ hTF hTFU ρ
    rw [← h1]
    exact e₃.sum_comp fun u => M₁ ((e₁ r, f), u) ((e₁ r', f'), u)
  have k4 : partRC ω.mat = (pair hTY ρ).submatrix (e₁.prodCongr (Equiv.refl _))
      (e₁.prodCongr (Equiv.refl _)) := by
    rw [hω]
    ext ⟨r, y⟩ ⟨r', y'⟩
    have hT1 : Disjoint (A ∪ P) (F ∪ G) := disjoint_union_right.mpr ⟨hTF, hTG⟩
    have hT2 : Disjoint (A ∪ P ∪ (F ∪ G)) Y := disjoint_union_left.mpr ⟨hTY, hFGY⟩
    have h1 := pair_eq_sum_chart hT1 hT2 hTY ρ (e₁ r) (e₁ r') y y'
    rw [← (join hFG rfl).sum_comp, Fintype.sum_prod_type] at h1
    refine Eq.trans ?_ h1.symm
    refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
    have h3 : ∀ (t : Part R (A ∪ P)) (f : Part R F) (g : Part R G) (y : Part R Y) (i : ι)
        (hi : i ∈ A ∪ P ∪ F ∪ (G ∪ Y)) (hi' : i ∈ A ∪ P ∪ (F ∪ G) ∪ Y),
        chart hTF hTFU rfl ((t, f), e₃ (g, y)) ⟨i, hi⟩ =
          chart hT1 hT2 rfl ((t, join hFG rfl (f, g)), y) ⟨i, hi'⟩ := by
      intro t f g y i hi hi'
      rcases mem_union.mp hi with h4 | h4
      · rcases mem_union.mp h4 with h5 | h5
        · rw [chart_apply_left _ _ _ _ h5, chart_apply_left _ _ _ _ h5]
        · rw [chart_apply_mid _ _ _ _ h5, chart_apply_mid _ _ _ _ (mem_union_left _ h5)]
          exact (join_apply_left hFG rfl f g h5 _).symm
      · rw [chart_apply_right _ _ _ _ h4]
        rcases mem_union.mp h4 with h5 | h5
        · rw [chart_apply_mid _ _ _ _ (mem_union_right _ h5)]
          exact (join_apply_left hGY rfl g y h5 h4).trans
            (join_apply_right hFG rfl f g h5 (mem_union_right _ h5)).symm
        · rw [chart_apply_right _ _ _ _ h5]
          exact join_apply_right hGY rfl g y h5 h4
    refine marg_congr ?_ ρ (h3 (e₁ r) f g y) (h3 (e₁ r') f g y')
    simp only [union_assoc]
  have k5 : midMarg ω = marg G ρ := by
    rw [midMarg, k2, mid_chart]
  refine ⟨ω, k1, k2', k5, fun E => ⟨?_, ?_⟩⟩
  · rw [TestsToTrace.recorded_partRA, k3]
    exact recorded_pair hAP hTF hAF ρ E
  · rw [TestsToTrace.recorded_partRC, k4]
    exact recorded_pair hAP hTY hAY ρ E

/-- **Lemma 11 for disjoint regions of a family of registers.** The reference consists of `A` and `P`, and
`P` is measured. Instead of the dimension of the conditioner `G` only the rank of its reduction enters. -/
theorem tests_to_trace_regions (hρ : IsDensity ρ) (hAP : Disjoint A P) (hAF : Disjoint A F)
    (hAG : Disjoint A G) (hAY : Disjoint A Y) (hPF : Disjoint P F) (hPG : Disjoint P G)
    (hPY : Disjoint P Y) (hFG : Disjoint F G) (hFY : Disjoint F Y) (hGY : Disjoint G Y)
    {E : κ → Matrix (Part R P) (Part R P) ℂ} (hE : IsPOVM E) {v L : ℝ} (hv : 0 < v) (hv1 : v ≤ 1)
    (h : cmi ρ (A ∪ P) (G ∪ Y) F + cmi ρ F Y G ≤ v) (hL : Real.log (marg G ρ).rank ≤ L) :
    ∑ z, defect (pair hAY (ρ * place P (E z))) ≤ ∑ z, pptDefect (pair hAF (ρ * place P (E z))) +
      17000 * (v ^ (1 / 4 : ℝ) * √(1 + Real.log ((1 + L) / v))) := by
  obtain ⟨ω, k1, k2, k5, k6⟩ := exists_regions_state hρ hAP hAF hAG hAY hPF hPG hPY hFG hFY hGY
  have key := tests_to_trace_rank ω hE hv hv1 (L := L) (by rwa [k5]) (by rwa [k1, k2])
  simpa only [(k6 _).1, (k6 _).2] using key

end Regions

namespace EarlierEmissions
open Reg PairedInformation Registers

/-! ### Runs of consecutive outputs -/

section Runs
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {W : Finset ι} {Y : ℕ → Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ}

/-- The outputs `Y a, …, Y (b - 1)`. -/
def run (Y : ℕ → Finset ι) (a b : ℕ) : Finset ι := (Ico a b).biUnion Y

theorem run_self (Y : ℕ → Finset ι) (a : ℕ) : run Y a a = ∅ := by simp [run]

theorem run_union (Y : ℕ → Finset ι) {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c) :
    run Y a b ∪ run Y b c = run Y a c := by
  rw [run, run, run, ← union_biUnion, Ico_union_Ico_eq_Ico h h']

theorem run_succ (Y : ℕ → Finset ι) {a b : ℕ} (h : a ≤ b) : run Y a b ∪ Y b = run Y a (b + 1) := by
  rw [← run_union Y h (Nat.le_succ b)]
  congr 1
  simp [run]

theorem run_mono (Y : ℕ → Finset ι) {a b a' b' : ℕ} (h : a' ≤ a) (h' : b ≤ b') :
    run Y a b ⊆ run Y a' b' := biUnion_subset_biUnion_of_subset_left _ (Ico_subset_Ico h h')

theorem run_disjoint {N : ℕ} (hY : ∀ s t, s < t → t < N → Disjoint (Y s) (Y t)) {a b c d : ℕ}
    (h : b ≤ c) (hd : d ≤ N) : Disjoint (run Y a b) (run Y c d) := by
  rw [run, run, disjoint_biUnion_left]
  intro s hs
  rw [disjoint_biUnion_right]
  intro t ht
  rw [mem_Ico] at hs ht
  exact hY s t (by omega) (by omega)

theorem disjoint_run {a b : ℕ} (hW : ∀ t, a ≤ t → t < b → Disjoint W (Y t)) :
    Disjoint W (run Y a b) := by
  rw [run, disjoint_biUnion_right]
  exact fun t ht => hW t (mem_Ico.mp ht).1 (mem_Ico.mp ht).2

/-- Consecutive blocks of length `m`. -/
theorem biUnion_blocks (Y : ℕ → Finset ι) (a m k : ℕ) :
    (range k).biUnion (fun s => run Y (a + s * m) (a + (s + 1) * m)) = run Y a (a + k * m) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [range_add_one, biUnion_insert, ih, union_comm, run_union Y (by omega)]
    rw [Nat.add_mul]; omega

theorem biUnion_shift (Y : ℕ → Finset ι) (a k : ℕ) :
    (range k).biUnion (fun u => Y (a + u)) = run Y a (a + k) := by
  induction k with
  | zero => simp [run]
  | succ k ih => rw [range_add_one, biUnion_insert, ih, union_comm, run_succ Y (by omega), add_assoc]

/-- **The choice of an emission in one panel, Eqs. (202) and (203).** The panel consists of `m` blocks of
length `m`. There are an output `y` in the panel, its prefix `G` in its block, and the union `F` of the
earlier blocks, such that `I(W : G Y | F) + I(F : Y | G) ≤ 8 g / m` for any other region `W`. -/
theorem exists_emission (hρ : IsDensity ρ) {N : ℕ} (hY : ∀ s t, s < t → t < N → Disjoint (Y s) (Y t))
    {g : ℝ} (hg : ∀ a b, a ≤ b → b ≤ N → H ρ (run Y a b) ≤ 2 * g) {a m : ℕ} (hm : 0 < m)
    (ha : a + m * m ≤ N) (hW : ∀ t, a ≤ t → t < N → Disjoint W (Y t)) :
    ∃ s < m, ∃ u < m, cmi ρ W (run Y (a + s * m) (a + s * m + u) ∪ Y (a + s * m + u))
        (run Y a (a + s * m)) +
      cmi ρ (run Y a (a + s * m)) (Y (a + s * m + u)) (run Y (a + s * m) (a + s * m + u)) ≤
        8 * g / m := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hbound : ∀ (U : Finset ι) (c d : ℕ), c ≤ d → d ≤ N → Disjoint U (run Y c d) →
      cmi ρ U (run Y c d) ∅ ≤ 4 * g := by
    intro U c d hcd hd hU
    rw [← mi_eq_cmi hρ, mi_comm]
    linarith [mi_le_two_mul_H hρ hU.symm, hg c d hcd hd]
  -- a block
  obtain ⟨s, hs, h1⟩ := exists_cmi_le_div ρ W ∅ (fun s => run Y (a + s * m) (a + (s + 1) * m)) hm
  rw [biUnion_blocks, biUnion_blocks, empty_union] at h1
  have hsm : (s + 1) * m ≤ m * m := Nat.mul_le_mul_right m hs
  have hs1 : (s + 1) * m = s * m + m := Nat.succ_mul s m
  have h2 := h1.trans (div_le_div_of_nonneg_right
    (hbound W a (a + m * m) (by omega) ha (disjoint_run fun t h h' => hW t h (by omega))) hm'.le)
  -- an output in this block
  obtain ⟨u, hu, h3⟩ := exists_cmi_le_div ρ (run Y a (a + s * m)) ∅ (fun u => Y (a + s * m + u)) hm
  rw [biUnion_shift, biUnion_shift, empty_union] at h3
  have h4 := h3.trans (div_le_div_of_nonneg_right
    (hbound (run Y a (a + s * m)) (a + s * m) (a + s * m + m) (by omega) (by omega)
      (run_disjoint hY le_rfl (by omega))) hm'.le)
  refine ⟨s, hs, u, hu, ?_⟩
  have h5 : cmi ρ W (run Y (a + s * m) (a + s * m + u) ∪ Y (a + s * m + u)) (run Y a (a + s * m)) ≤
      cmi ρ W (run Y (a + s * m) (a + (s + 1) * m)) (run Y a (a + s * m)) := by
    rw [run_succ Y (by omega)]
    exact cmi_mono_right hρ (disjoint_run fun t h h' => hW t (by omega) (by omega))
      (run_mono Y le_rfl (by omega)) _
  have h6 : 8 * g / m = 4 * g / m + 4 * g / m := by ring
  linarith

end Runs

/-! ### The numbers -/

/-- The errors in the proof of Lemma 12. -/
theorem total_error {n : ℕ} {g : ℝ} (hg : 1 ≤ g) (hn : 4 * g ≤ (n : ℝ) ^ (1 / 10 : ℝ)) {v : ℝ}
    (hv : v = 8 * g / (n ^ 8 : ℕ)) :
    0 < v ∧ v ≤ 1 ∧ 11 * √(4 * g / n) + 17000 * (v ^ (1 / 4 : ℝ) * √(1 + Real.log ((1 + 2 * g) / v))) ≤
      12 * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
  set L : ℝ := (n : ℝ) with hL
  have hL0 : 0 ≤ L := Nat.cast_nonneg n
  have h4 : 4 ≤ L ^ (1 / 10 : ℝ) := by linarith
  have hroot : (L ^ (1 / 10 : ℝ)) ^ 10 = L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num
  have hbig : (4 : ℝ) ^ 10 ≤ L := by
    rw [← hroot]; exact pow_le_pow_left₀ (by norm_num) h4 10
  have hL1 : 1 ≤ L := le_trans (by norm_num) hbig
  have hLp : 0 < L := by linarith
  have hv' : v = 8 * g / L ^ 8 := by rw [hv]; push_cast; rfl
  have hv0 : 0 < v := by rw [hv']; positivity
  -- `v ≤ L⁻⁷`
  have hroot2 : 2 * L ^ (1 / 10 : ℝ) ≤ L := by
    set r := L ^ (1 / 10 : ℝ)
    have h1 : 2 ≤ r ^ 9 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h4 9)
    calc 2 * r ≤ r ^ 9 * r := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = L := by rw [← hroot]; ring
  have hv7 : v ≤ L ^ (-7 : ℝ) := by
    rw [hv', Real.rpow_neg hL0, show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast,
      div_le_iff₀ (by positivity)]
    have : (L ^ 7)⁻¹ * L ^ 8 = L := by field_simp
    rw [this]
    linarith
  have hv1 : v ≤ 1 := hv7.trans (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num))
  refine ⟨hv0, hv1, ?_⟩
  -- the first error
  have e1 : √(4 * g / L) ≤ L ^ (-(1 / 3) : ℝ) := by
    have h1 : 4 * g / L ≤ L ^ (-(9 / 10) : ℝ) := by
      rw [div_le_iff₀ hLp, ← Real.rpow_add_one hLp.ne']
      refine hn.trans (le_of_eq ?_)
      norm_num
    refine (Real.sqrt_le_sqrt h1).trans ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  -- the second error
  have e2 : v ^ (1 / 4 : ℝ) ≤ L ^ (-(7 / 4) : ℝ) := by
    refine (Real.rpow_le_rpow hv0.le hv7 (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul hL0]
    norm_num
  have e3 : √(1 + Real.log ((1 + 2 * g) / v)) ≤ 3 * L ^ (1 / 2 : ℝ) := by
    have h1 : (1 + 2 * g) / v ≤ L ^ 8 := by
      rw [hv', div_div_eq_mul_div, div_le_iff₀ (by positivity)]
      have : 0 < L ^ 8 := by positivity
      nlinarith
    have h2 : Real.log ((1 + 2 * g) / v) ≤ 8 * Real.log L := by
      refine (Real.log_le_log (by positivity) h1).trans (le_of_eq ?_)
      rw [Real.log_pow]; norm_num
    have h3 : 1 + Real.log ((1 + 2 * g) / v) ≤ 9 * L := by
      linarith [Real.log_le_sub_one_of_pos hLp]
    refine (Real.sqrt_le_sqrt h3).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      Real.sqrt_eq_rpow]
  have e4 : v ^ (1 / 4 : ℝ) * √(1 + Real.log ((1 + 2 * g) / v)) ≤ 3 * L ^ (-(5 / 4) : ℝ) := by
    refine (mul_le_mul e2 e3 (Real.sqrt_nonneg _) (Real.rpow_nonneg hL0 _)).trans (le_of_eq ?_)
    rw [mul_left_comm, ← Real.rpow_add hLp]
    norm_num
  have e5 : 51000 * L ^ (-(5 / 4) : ℝ) ≤ L ^ (-(1 / 3) : ℝ) := by
    have h1 : L ^ (-(5 / 4) : ℝ) = L ^ (-(1 / 3) : ℝ) * L ^ (-(11 / 12) : ℝ) := by
      rw [← Real.rpow_add hLp]; norm_num
    have h2 : (51000 : ℝ) ≤ L ^ (11 / 12 : ℝ) := by
      have h3 : ((4 : ℝ) ^ 10) ^ (11 / 12 : ℝ) ≤ L ^ (11 / 12 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hbig (by norm_num)
      refine le_trans ?_ h3
      have h5 : (4 : ℝ) ^ (9 : ℝ) ≤ ((4 : ℝ) ^ 10) ^ (11 / 12 : ℝ) := by
        rw [← Real.rpow_natCast 4 10, ← Real.rpow_mul (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      refine le_trans ?_ h5
      rw [show (9 : ℝ) = (9 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    have h6 : 51000 * L ^ (-(11 / 12) : ℝ) ≤ 1 := by
      rw [Real.rpow_neg hL0, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hLp _)]
      exact h2
    rw [h1]
    calc 51000 * (L ^ (-(1 / 3) : ℝ) * L ^ (-(11 / 12) : ℝ)) =
        L ^ (-(1 / 3) : ℝ) * (51000 * L ^ (-(11 / 12) : ℝ)) := by ring
      _ ≤ L ^ (-(1 / 3) : ℝ) * 1 := mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg hL0 _)
      _ = _ := mul_one _
  linarith


/-! ### The two defects of unnormalized states -/

section Types
variable {A C A' C' U W : Type} [Fintype A] [Fintype C] [Fintype A'] [Fintype C'] [Fintype U] [Fintype W]
  [DecidableEq A] [DecidableEq C] [DecidableEq A'] [DecidableEq C'] [DecidableEq U] [DecidableEq W]

theorem defect_smul (X : Gibbs.Op (A × C)) {c : ℝ} (hc : 0 ≤ c) :
    defect ((c : ℂ) • X) = c * defect X := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [Complex.ofReal_zero, zero_smul, zero_mul, defect, prodMarg, trace_zero, _root_.inv_zero, zero_smul,
      sub_zero, (trNorm_eq_zero_iff _).mpr rfl]
  · have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have h1 : prodMarg ((c : ℂ) • X) = (c : ℂ) • prodMarg X := by
      rw [prodMarg, prodMarg, trace_smul, matPtrace2_smul, matPtrace1_smul, smul_kronecker,
        kronecker_smul, smul_smul, smul_smul, smul_smul, smul_eq_mul]
      congr 1
      by_cases hX : trace X = 0
      · rw [hX]; simp
      · field_simp
    rw [defect, h1, ← smul_sub, trNorm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, defect]

theorem psd_trace {X : Gibbs.Op A} (h : X.PosSemidef) :
    ((trace X).re : ℂ) = trace X ∧ 0 ≤ (trace X).re ∧ trNorm X = (trace X).re :=
  ⟨(TestsToTrace.trace_real h).1, (TestsToTrace.trace_real h).2, trNorm_of_posSemidef h⟩

theorem ptr2_sub (X Z : Gibbs.Op (A × C)) : matPtrace2 (X - Z) = matPtrace2 X - matPtrace2 Z := by
  ext i j
  simp only [matPtrace2, Matrix.sub_apply, sum_sub_distrib]

/-- The product comparison is Lipschitz: first match the traces, then the two marginals. -/
theorem trNorm_prodMarg_sub_le {X Z : Gibbs.Op (A × C)} (hX : X.PosSemidef) (hZ : Z.PosSemidef) :
    trNorm (prodMarg X - prodMarg Z) ≤ 3 * trNorm (X - Z) := by
  obtain ⟨a1, a2, a3⟩ := psd_trace hX
  obtain ⟨c1, c2, c3⟩ := psd_trace hZ
  have h0 := trNorm_nonneg (X - Z)
  have hzero : prodMarg (0 : Gibbs.Op (A × C)) = 0 := by rw [prodMarg, trace_zero, _root_.inv_zero, zero_smul]
  by_cases hx0 : (trace X).re = 0
  · have : X = 0 := hX.trace_eq_zero_iff.mp (by rw [← a1, hx0, Complex.ofReal_zero])
    rw [this, hzero, tr_reverse 0, tr_reverse 0, sub_zero, sub_zero,
      trNorm_of_posSemidef (TestsToTrace.prodMarg_psd hZ), TestsToTrace.prodMarg_trace hZ, c3]
    linarith
  by_cases hz0 : (trace Z).re = 0
  · have : Z = 0 := hZ.trace_eq_zero_iff.mp (by rw [← c1, hz0, Complex.ofReal_zero])
    rw [this, hzero, sub_zero, sub_zero, trNorm_of_posSemidef (TestsToTrace.prodMarg_psd hX),
      TestsToTrace.prodMarg_trace hX, a3]
    linarith
  set a := (trace X).re
  set c := (trace Z).re
  have ha : 0 < a := lt_of_le_of_ne a2 (Ne.symm hx0)
  have hc : 0 < c := lt_of_le_of_ne c2 (Ne.symm hz0)
  have hh : (X - Z).IsHermitian := hX.1.sub hZ.1
  have m1 : trNorm (matPtrace2 X - matPtrace2 Z) ≤ trNorm (X - Z) := by
    rw [← ptr2_sub]; exact ptr2_trace_bound hh
  have m2 : trNorm (matPtrace1 X - matPtrace1 Z) ≤ trNorm (X - Z) := by
    rw [← ptr_sub]; exact ptr_trace_bound hh
  have m3 : |a - c| ≤ trNorm (X - Z) := by
    have h1 := norm_trace_mul_le_opNorm_mul_trNorm (1 : Gibbs.Op (A × C)) (X - Z)
    rw [Matrix.one_mul, trace_sub, ← a1, ← c1, ← Complex.ofReal_sub, Complex.norm_real] at h1
    refine h1.trans (mul_le_of_le_one_left h0 ?_)
    exact Registers.opNorm_unitary_le (one_mem _)
  have n1 : trNorm (matPtrace1 X) = a := by
    rw [trNorm_of_posSemidef (posSemidef_matPtrace1 hX), trace_matPtrace1]
  have n2 : trNorm (matPtrace2 Z) = c := by
    rw [trNorm_of_posSemidef (posSemidef_matPtrace2 hZ), trace_matPtrace2]
  -- the two steps
  have e : prodMarg X - prodMarg Z =
      ((a⁻¹ : ℝ) : ℂ) • ((matPtrace2 X - matPtrace2 Z) ⊗ₖ matPtrace1 X) +
        matPtrace2 Z ⊗ₖ (((a⁻¹ - c⁻¹ : ℝ) : ℂ) • matPtrace1 X +
          ((c⁻¹ : ℝ) : ℂ) • (matPtrace1 X - matPtrace1 Z)) := by
    rw [prodMarg, prodMarg, ← a1, ← c1]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul]
    push_cast
    ring
  have k1 : trNorm (((a⁻¹ : ℝ) : ℂ) • ((matPtrace2 X - matPtrace2 Z) ⊗ₖ matPtrace1 X)) ≤
      trNorm (X - Z) := by
    rw [trNorm_smul, TestsToTrace.tr_kron, n1, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    have : a⁻¹ * (trNorm (matPtrace2 X - matPtrace2 Z) * a) = trNorm (matPtrace2 X - matPtrace2 Z) := by
      field_simp
    rw [this]
    exact m1
  have k2 : trNorm (matPtrace2 Z ⊗ₖ (((a⁻¹ - c⁻¹ : ℝ) : ℂ) • matPtrace1 X +
      ((c⁻¹ : ℝ) : ℂ) • (matPtrace1 X - matPtrace1 Z))) ≤ 2 * trNorm (X - Z) := by
    rw [TestsToTrace.tr_kron, n2]
    have h1 := trNorm_add_le (((a⁻¹ - c⁻¹ : ℝ) : ℂ) • matPtrace1 X)
      (((c⁻¹ : ℝ) : ℂ) • (matPtrace1 X - matPtrace1 Z))
    rw [trNorm_smul, trNorm_smul, n1, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hc.le), Real.norm_eq_abs] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    have h3 : c * (|a⁻¹ - c⁻¹| * a) = |a - c| := by
      have h4 : c * (|a⁻¹ - c⁻¹| * a) = |c * (a⁻¹ - c⁻¹) * a| := by
        rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_pos ha]; ring
      rw [h4, abs_sub_comm]
      congr 1
      field_simp
    have h5 : c * (c⁻¹ * trNorm (matPtrace1 X - matPtrace1 Z)) = trNorm (matPtrace1 X - matPtrace1 Z) := by
      field_simp
    rw [mul_add, h3, h5] at h2
    linarith
  rw [e]
  linarith [trNorm_add_le (((a⁻¹ : ℝ) : ℂ) • ((matPtrace2 X - matPtrace2 Z) ⊗ₖ matPtrace1 X))
    (matPtrace2 Z ⊗ₖ (((a⁻¹ - c⁻¹ : ℝ) : ℂ) • matPtrace1 X +
      ((c⁻¹ : ℝ) : ℂ) • (matPtrace1 X - matPtrace1 Z)))]

theorem trNorm_centered_sub_le {X Z : Gibbs.Op (A × C)} (hX : X.PosSemidef) (hZ : Z.PosSemidef) :
    trNorm (X - prodMarg X - (Z - prodMarg Z)) ≤ 4 * trNorm (X - Z) := by
  have h1 := trNorm_prodMarg_sub_le hX hZ
  have e : X - prodMarg X - (Z - prodMarg Z) = (X - Z) + (prodMarg Z - prodMarg X) := by abel
  rw [e]
  have h2 := trNorm_add_le (X - Z) (prodMarg Z - prodMarg X)
  rw [tr_reverse (prodMarg Z)] at h2
  linarith

/-- The trace defect is Lipschitz. -/
theorem defect_le_add {X Z : Gibbs.Op (A × C)} (hX : X.PosSemidef) (hZ : Z.PosSemidef) :
    defect X ≤ defect Z + 4 * trNorm (X - Z) := by
  have h1 := trNorm_centered_sub_le hX hZ
  have h2 := trNorm_add_le (Z - prodMarg Z) (X - prodMarg X - (Z - prodMarg Z))
  rw [add_sub_cancel] at h2
  unfold defect
  linarith

/-- The score of the bounded tests is Lipschitz. -/
theorem pptDefect_le_add {X Z : Gibbs.Op (A × C)} (hX : X.PosSemidef) (hZ : Z.PosSemidef) :
    pptDefect X ≤ pptDefect Z + 4 * trNorm (X - Z) := by
  rcases isEmpty_or_nonempty (A × C) with h | h
  · rw [Subsingleton.elim X Z, sub_self, (trNorm_eq_zero_iff _).mpr rfl]
    simp
  · have h1 := (abs_le.mp (ppt_variation (X - prodMarg X) (Z - prodMarg Z))).2
    unfold pptDefect
    linarith [trNorm_centered_sub_le hX hZ]

/-! ### Reductions -/

/-- Letters of two systems with parts that are traced out. -/
def splitBoth (e₁ : A' × U ≃ A) (e₂ : C' × W ≃ C) : (A' × C') × (U × W) ≃ A × C :=
  (Equiv.prodProdProdComm A' C' U W).trans (e₁.prodCongr e₂)

theorem ptr_prodMarg (e₁ : A' × U ≃ A) (e₂ : C' × W ≃ C) (X : Gibbs.Op (A × C)) :
    Registers.ptr (splitBoth e₁ e₂) (prodMarg X) = prodMarg (Registers.ptr (splitBoth e₁ e₂) X) := by
  have h2 : matPtrace2 (Registers.ptr (splitBoth e₁ e₂) X) = Registers.ptr e₁ (matPtrace2 X) := by
    ext a a'
    simp only [matPtrace2, Registers.ptr_apply]
    let g : C' → U → W → ℂ := fun c u w => X (e₁ (a, u), e₂ (c, w)) (e₁ (a', u), e₂ (c, w))
    have h3 : ∀ u, ∑ c, X (e₁ (a, u), c) (e₁ (a', u), c) = ∑ c, ∑ w, g c u w := fun u => by
      rw [← e₂.sum_comp, Fintype.sum_prod_type]
    calc _ = ∑ c, ∑ u, ∑ w, g c u w := sum_congr rfl fun c _ => Fintype.sum_prod_type _
      _ = ∑ u, ∑ c, ∑ w, g c u w := sum_comm
      _ = _ := sum_congr rfl fun u _ => (h3 u).symm
  have h1 : matPtrace1 (Registers.ptr (splitBoth e₁ e₂) X) = Registers.ptr e₂ (matPtrace1 X) := by
    ext c c'
    simp only [matPtrace1, Registers.ptr_apply]
    let g : A' → U → W → ℂ := fun a u w => X (e₁ (a, u), e₂ (c, w)) (e₁ (a, u), e₂ (c', w))
    have h3 : ∀ w, ∑ a, X (a, e₂ (c, w)) (a, e₂ (c', w)) = ∑ a, ∑ u, g a u w := fun w => by
      rw [← e₁.sum_comp, Fintype.sum_prod_type]
    calc _ = ∑ a, ∑ u, ∑ w, g a u w := sum_congr rfl fun a _ => Fintype.sum_prod_type _
      _ = ∑ a, ∑ w, ∑ u, g a u w := sum_congr rfl fun a _ => sum_comm
      _ = ∑ w, ∑ a, ∑ u, g a u w := sum_comm
      _ = _ := sum_congr rfl fun w _ => (h3 w).symm
  rw [prodMarg, prodMarg, h1, h2, Registers.trace_ptr, map_smul]
  congr 1
  ext ⟨a, c⟩ ⟨a', c'⟩
  rw [Registers.ptr_apply, kroneckerMap_apply, Registers.ptr_apply, Registers.ptr_apply, sum_mul_sum,
    Fintype.sum_prod_type]
  rfl

/-- Reductions do not increase the trace defect. -/
theorem defect_ptr_le (e₁ : A' × U ≃ A) (e₂ : C' × W ≃ C) (X : Gibbs.Op (A × C)) :
    defect (Registers.ptr (splitBoth e₁ e₂) X) ≤ defect X := by
  rw [defect, ← ptr_prodMarg, ← map_sub]
  exact Registers.trNorm_ptr_le _ _

theorem amp_admissible (e₁ : A' × U ≃ A) (e₂ : C' × W ≃ C) {M : Gibbs.Op (A' × C')} (hM : Admissible M) :
    Admissible (Registers.amp (splitBoth e₁ e₂) M) := by
  have h : ∀ N : Gibbs.Op (A' × C'), ‖Registers.amp (splitBoth e₁ e₂) N‖ ≤ ‖N‖ := fun N =>
    embed_norm (Registers.amp (splitBoth e₁ e₂)) N
  refine ⟨?_, (h M).trans hM.2.1, ?_⟩
  · rw [IsHermitian, ← Registers.amp_conjTranspose, hM.1.eq]
  · have e : pt (Registers.amp (splitBoth e₁ e₂) M) = Registers.amp (splitBoth e₁ e₂) (pt M) := by
      ext x y
      obtain ⟨⟨⟨a, c⟩, u, w⟩, rfl⟩ := (splitBoth e₁ e₂).surjective x
      obtain ⟨⟨⟨a', c'⟩, u', w'⟩, rfl⟩ := (splitBoth e₁ e₂).surjective y
      rw [Registers.amp_apply]
      have h1 := Registers.amp_apply (splitBoth e₁ e₂) M (a', c) (a, c') (u', w) (u, w')
      refine h1.trans ?_
      simp only [pt, of_apply, Prod.mk.injEq]
      exact if_congr ⟨fun k => ⟨k.1.symm, k.2⟩, fun k => ⟨k.1.symm, k.2⟩⟩ rfl rfl
    rw [e]
    exact (h _).trans hM.2.2

/-- Reductions do not increase the score of the bounded tests. -/
theorem pptDefect_ptr_le (e₁ : A' × U ≃ A) (e₂ : C' × W ≃ C) (X : Gibbs.Op (A × C)) :
    pptDefect (Registers.ptr (splitBoth e₁ e₂) X) ≤ pptDefect X := by
  rw [pptDefect, ← ptr_prodMarg, ← map_sub, pptDefect]
  set Y := X - prodMarg X
  refine ppt_le fun M hM => ?_
  rcases isEmpty_or_nonempty (A × C) with h | h
  · have h0 : Y = 0 := Subsingleton.elim _ _
    rw [h0, map_zero, map_zero]
    have h1 := (pptScores_zero (0 : Gibbs.Op (A × C)))
    refine le_csSup ⟨0, ?_⟩ h1
    rintro _ ⟨T, -, rfl⟩
    rw [map_zero]
  · have h1 : evaluation M (Registers.ptr (splitBoth e₁ e₂) Y) =
        evaluation (Registers.amp (splitBoth e₁ e₂) M) Y := by
      change (trace (M * _)).re = (trace (_ * Y)).re
      rw [trace_mul_comm, Registers.trace_ptr_mul, trace_mul_comm]
    rw [h1]
    exact ppt_test Y (amp_admissible e₁ e₂ hM)

/-- The scores do not depend on the labels. -/
theorem defect_relabel (f : A' ≃ A) (g : C' ≃ C) (X : Gibbs.Op (A × C)) :
    defect (X.submatrix (f.prodCongr g) (f.prodCongr g)) = defect X := by
  have h : ∀ {A C A' C' : Type} [Fintype A] [Fintype C] [Fintype A'] [Fintype C'] [DecidableEq A]
      [DecidableEq C] [DecidableEq A'] [DecidableEq C'] (f : A' ≃ A) (g : C' ≃ C) (X : Gibbs.Op (A × C)),
      defect (X.submatrix (f.prodCongr g) (f.prodCongr g)) ≤ defect X := by
    intro A C A' C' _ _ _ _ _ _ _ _ f g X
    have h1 := defect_ptr_le ((Equiv.prodUnique A' Unit).trans f) ((Equiv.prodUnique C' Unit).trans g) X
    refine le_trans (le_of_eq (congrArg defect ?_)) h1
    ext x y
    rw [Registers.ptr_apply, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique]
    rfl
  refine (h f g X).antisymm ?_
  have h2 := h f.symm g.symm (X.submatrix (f.prodCongr g) (f.prodCongr g))
  rw [submatrix_submatrix] at h2
  have e : (f.prodCongr g : A' × C' → A × C) ∘ (f.symm.prodCongr g.symm) = id := by
    funext ⟨a, c⟩; simp
  rwa [e, submatrix_id_id] at h2

theorem pptDefect_relabel (f : A' ≃ A) (g : C' ≃ C) (X : Gibbs.Op (A × C)) :
    pptDefect (X.submatrix (f.prodCongr g) (f.prodCongr g)) = pptDefect X := by
  have h : ∀ {A C A' C' : Type} [Fintype A] [Fintype C] [Fintype A'] [Fintype C'] [DecidableEq A]
      [DecidableEq C] [DecidableEq A'] [DecidableEq C'] (f : A' ≃ A) (g : C' ≃ C) (X : Gibbs.Op (A × C)),
      pptDefect (X.submatrix (f.prodCongr g) (f.prodCongr g)) ≤ pptDefect X := by
    intro A C A' C' _ _ _ _ _ _ _ _ f g X
    have h1 := pptDefect_ptr_le ((Equiv.prodUnique A' Unit).trans f) ((Equiv.prodUnique C' Unit).trans g) X
    refine le_trans (le_of_eq (congrArg pptDefect ?_)) h1
    ext x y
    rw [Registers.ptr_apply, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique]
    rfl
  refine (h f g X).antisymm ?_
  have h2 := h f.symm g.symm (X.submatrix (f.prodCongr g) (f.prodCongr g))
  rw [submatrix_submatrix] at h2
  have e : (f.prodCongr g : A' × C' → A × C) ∘ (f.symm.prodCongr g.symm) = id := by
    funext ⟨a, c⟩; simp
  rwa [e, submatrix_id_id] at h2

/-- The trace defect is symmetric in the two systems. -/
theorem defect_swap (X : Gibbs.Op (A × C)) :
    defect (X.submatrix (Equiv.prodComm C A) (Equiv.prodComm C A)) = defect X := by
  have h1 : prodMarg (X.submatrix (Equiv.prodComm C A) (Equiv.prodComm C A)) =
      (prodMarg X).submatrix (Equiv.prodComm C A) (Equiv.prodComm C A) := by
    have h2 : trace (X.submatrix (Equiv.prodComm C A) (Equiv.prodComm C A)) = trace X :=
      (Equiv.prodComm C A).sum_comp fun i => X i i
    rw [prodMarg, prodMarg, h2]
    ext ⟨c, a⟩ ⟨c', a'⟩
    simp only [Matrix.smul_apply, kroneckerMap_apply, submatrix_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk, smul_eq_mul]
    rw [mul_comm (matPtrace2 X a a')]
    rfl
  rw [defect, h1, defect]
  exact Reg.trNorm_submatrix (Equiv.prodComm C A) (X - prodMarg X)

/-- Products have no defect. -/
theorem defect_product {α : Gibbs.Op A} {β : Gibbs.Op C} (hα : α.PosSemidef) (hβ : β.PosSemidef) (c : ℂ) :
    defect (c • (α ⊗ₖ β)) = 0 := by
  have h2 : matPtrace2 (α ⊗ₖ β) = trace β • α := by
    ext a a'
    simp only [matPtrace2, kroneckerMap_apply, Matrix.smul_apply, trace, diag_apply, smul_eq_mul, sum_mul]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have h1 : matPtrace1 (α ⊗ₖ β) = trace α • β := matPtrace1_matKron α β
  have h : prodMarg (c • (α ⊗ₖ β)) = c • (α ⊗ₖ β) := by
    by_cases hc : c = 0
    · rw [hc, zero_smul, prodMarg, trace_zero, _root_.inv_zero, zero_smul]
    by_cases ha : trace α = 0
    · rw [hα.trace_eq_zero_iff.mp ha, zero_kronecker, smul_zero, prodMarg, trace_zero, _root_.inv_zero,
        zero_smul]
    by_cases hb : trace β = 0
    · rw [hβ.trace_eq_zero_iff.mp hb, kronecker_zero, smul_zero, prodMarg, trace_zero, _root_.inv_zero,
        zero_smul]
    rw [prodMarg, trace_smul, matPtrace2_smul, matPtrace1_smul, h1, h2, trace_kronecker]
    simp only [smul_kronecker, kronecker_smul, smul_smul, smul_eq_mul]
    congr 1
    field_simp
  rw [defect, h, sub_self, (trNorm_eq_zero_iff _).mpr rfl]

end Types

section Regions
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] [Fintype κ] {A A' C C' D : Finset ι} {ρ W : Matrix (Joint R) (Joint R) ℂ}

theorem pair_psd (hd : Disjoint A C) (hW : W.PosSemidef) : (pair hd W).PosSemidef :=
  (marg_posSemidef _ hW).submatrix _

theorem conj_psd (hW : W.PosSemidef) (N : Matrix (Part R D) (Part R D) ℂ) :
    (place D N * W * (place D N)ᴴ).PosSemidef := hW.mul_mul_conjTranspose_same _

/-- The reduction to smaller regions, for pairs of regions. -/
theorem pair_eq_ptr (hd : Disjoint A C) (hA : A' ⊆ A) (hC : C' ⊆ C) (W : Matrix (Joint R) (Joint R) ℂ) :
    pair (hd.mono hA hC) W = Registers.ptr (splitBoth
      (join (R := R) disjoint_sdiff (union_sdiff_of_subset hA))
      (join (R := R) disjoint_sdiff (union_sdiff_of_subset hC))) (pair hd W) := by
  have hAC : ∀ {j}, j ∈ A → j ∉ C := fun h1 h2 => disjoint_left.mp hd h1 h2
  have hD1 : Disjoint (A \ A') (C \ C') := hd.mono sdiff_subset sdiff_subset
  have hD : Disjoint (A' ∪ C') (A \ A' ∪ C \ C') := by
    rw [disjoint_left]
    intro j h1 h2
    have h3 := @hAC j
    have h4 := @hA j
    have h5 := @hC j
    simp only [mem_union, mem_sdiff] at h1 h2
    tauto
  have hS : A' ∪ C' ∪ (A \ A' ∪ C \ C') = A ∪ C := by
    ext j
    have h4 := @hA j
    have h5 := @hC j
    simp only [mem_union, mem_sdiff]
    tauto
  ext ⟨a, c⟩ ⟨a', c'⟩
  rw [pair_eq, submatrix_apply, ← ptr_join hD hS W, Registers.ptr_apply, Registers.ptr_apply,
    ← (join hD1 rfl).sum_comp]
  refine sum_congr rfl fun ⟨u, w⟩ _ => ?_
  have key : ∀ (a : Part R A') (c : Part R C'),
      join hD hS (join (hd.mono hA hC) rfl (a, c), join hD1 rfl (u, w)) =
      join hd rfl (join (R := R) disjoint_sdiff (union_sdiff_of_subset hA) (a, u),
        join (R := R) disjoint_sdiff (union_sdiff_of_subset hC) (c, w)) := by
    intro a c
    funext ⟨j, hj⟩
    rcases mem_union.mp hj with h | h
    · rw [join_apply_left hd rfl _ _ h]
      by_cases h' : j ∈ A'
      · rw [join_apply_left hD hS _ _ (mem_union_left _ h'), join_apply_left _ _ _ _ h',
          join_apply_left _ _ _ _ h']
      · have h2 : j ∈ A \ A' := mem_sdiff.mpr ⟨h, h'⟩
        rw [join_apply_right hD hS _ _ (mem_union_left _ h2), join_apply_left _ _ _ _ h2,
          join_apply_right _ _ _ _ h2]
    · rw [join_apply_right hd rfl _ _ h]
      by_cases h' : j ∈ C'
      · rw [join_apply_left hD hS _ _ (mem_union_right _ h'), join_apply_right _ _ _ _ h',
          join_apply_left _ _ _ _ h']
      · have h2 : j ∈ C \ C' := mem_sdiff.mpr ⟨h, h'⟩
        rw [join_apply_right hD hS _ _ (mem_union_right _ h2), join_apply_right _ _ _ _ h2,
          join_apply_right _ _ _ _ h2]
  rw [key, key]
  rfl

/-- Discarding registers does not increase the trace defect. -/
theorem defect_mono (hd : Disjoint A C) (hA : A' ⊆ A) (hC : C' ⊆ C) (W : Matrix (Joint R) (Joint R) ℂ) :
    defect (pair (hd.mono hA hC) W) ≤ defect (pair hd W) := by
  rw [pair_eq_ptr hd hA hC]
  exact defect_ptr_le _ _ _

/-- Discarding registers does not increase the score of the bounded tests. -/
theorem pptDefect_mono (hd : Disjoint A C) (hA : A' ⊆ A) (hC : C' ⊆ C)
    (W : Matrix (Joint R) (Joint R) ℂ) :
    pptDefect (pair (hd.mono hA hC) W) ≤ pptDefect (pair hd W) := by
  rw [pair_eq_ptr hd hA hC]
  exact pptDefect_ptr_le _ _ _

theorem pair_symm (hd : Disjoint A C) (W : Matrix (Joint R) (Joint R) ℂ) :
    pair hd.symm W = (pair hd W).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
  ext ⟨c, a⟩ ⟨c', a'⟩
  rw [submatrix_apply, pair_eq, pair_eq, submatrix_apply, submatrix_apply]
  refine marg_congr (union_comm C A) W ?_ ?_ <;>
  · intro i hi hi'
    rcases mem_union.mp hi with h | h
    · rw [join_apply_left _ _ _ _ h]
      exact (join_apply_right hd rfl _ _ h hi').symm
    · rw [join_apply_right _ _ _ _ h]
      exact (join_apply_left hd rfl _ _ h hi').symm

theorem defect_symm (hd : Disjoint A C) (W : Matrix (Joint R) (Joint R) ℂ) :
    defect (pair hd.symm W) = defect (pair hd W) := by
  rw [pair_symm hd]
  exact defect_swap _

/-- **A measurement on one side.** The mean trace defect after a measurement of some registers of `C` is at
most four times the original one. The outcomes are part of the mean. -/
theorem sum_defect_conj_le (hW : W.PosSemidef) (hd : Disjoint A C) (hD : D ⊆ C) (hC : C' ⊆ C)
    (hDC : Disjoint C' D) {N : κ → Matrix (Part R D) (Part R D) ℂ} (hN : ∑ c, (N c)ᴴ * N c = 1) :
    ∑ c, defect (pair (hd.mono_right hC) (place D (N c) * W * (place D (N c))ᴴ)) ≤
      4 * defect (pair hd W) := by
  have hAD : Disjoint A D := hd.mono_right hD
  have hAC' : Disjoint A C' := hd.mono_right hC
  have hdU : Disjoint (C' ∪ D) A := disjoint_union_left.mpr ⟨hAC'.symm, hAD.symm⟩
  let e := (join (R := R) hDC rfl).prodCongr (Equiv.refl (Part R A))
  set X := (pair hdU W).submatrix e e with hX
  have hXp : X.PosSemidef := (pair_psd hdU hW).submatrix e
  -- the outcomes in terms of `X`
  have h1 : ∀ c, defect (pair hAC' (place D (N c) * W * (place D (N c))ᴴ)) =
      defect (recorded X ((N c)ᴴ * N c)) := fun c => by
    rw [← defect_symm hAC', ManyReceivers.pair_conj hAC'.symm (disjoint_union_left.mpr ⟨hDC, hAD⟩)]
    exact congrArg defect (recorded_pair hDC hdU hAC'.symm W _).symm
  -- the product comparison stays a product
  have h2 : ∀ c, defect (recorded (prodMarg X) ((N c)ᴴ * N c)) = 0 := fun c => by
    have e1 : recorded (prodMarg X) ((N c)ᴴ * N c) =
        (trace X)⁻¹ • (after (matPtrace2 X) ((N c)ᴴ * N c) ⊗ₖ matPtrace1 X) := by
      ext i j
      rw [TestsToTrace.recorded_apply, Matrix.smul_apply, kroneckerMap_apply, ManyReceivers.after_apply]
      simp only [prodMarg, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, sum_mul, mul_sum]
      exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring
    rw [e1]
    exact defect_product (ManyReceivers.after_psd (posSemidef_matPtrace2 hXp)
      (posSemidef_conjTranspose_mul_self _)) (posSemidef_matPtrace1 hXp) _
  have hP : (prodMarg X).PosSemidef := TestsToTrace.prodMarg_psd hXp
  have h3 : ∀ c, defect (recorded X ((N c)ᴴ * N c)) ≤
      4 * trNorm (recorded (X - prodMarg X) ((N c)ᴴ * N c)) := fun c => by
    have h4 := defect_le_add (TestsToTrace.recorded_psd hXp (posSemidef_conjTranspose_mul_self (N c)))
      (TestsToTrace.recorded_psd hP (posSemidef_conjTranspose_mul_self (N c)))
    rw [h2, zero_add, ← TestsToTrace.recorded_sub] at h4
    exact h4
  have h5 := TestsToTrace.recorded_contract (ManyReceivers.isPOVM_kraus hN) (hXp.1.sub hP.1)
  have h6 : defect X = defect (pair hdU W) :=
    defect_relabel (join (R := R) hDC rfl) (Equiv.refl (Part R A)) (pair hdU W)
  have h7 : defect (pair hdU W) ≤ defect (pair hd W) := by
    rw [← defect_symm hd]
    exact defect_mono hd.symm (union_subset hC hD) Subset.rfl W
  calc _ = ∑ c, defect (recorded X ((N c)ᴴ * N c)) := sum_congr rfl fun c _ => h1 c
    _ ≤ ∑ c, 4 * trNorm (recorded (X - prodMarg X) ((N c)ᴴ * N c)) := sum_le_sum fun c _ => h3 c
    _ = 4 * ∑ c, trNorm (recorded (X - prodMarg X) ((N c)ᴴ * N c)) := by rw [mul_sum]
    _ ≤ 4 * defect X := mul_le_mul_of_nonneg_left h5 (by norm_num)
    _ ≤ _ := by rw [h6]; linarith

/-- The trace defect of an unnormalized state. -/
theorem defect_eq_wt (hW : W.PosSemidef) (hd : Disjoint A C) :
    defect (pair hd W) = ManyReceivers.wt W * traceDefect (ManyReceivers.nrm W) A C := by
  conv_lhs => rw [← ManyReceivers.wt_smul_nrm hW, map_smul]
  rw [defect_smul _ (ManyReceivers.wt_nonneg hW)]
  by_cases h : ManyReceivers.wt W = 0
  · rw [h, zero_mul, zero_mul]
  · rw [defect_pair (ManyReceivers.isDensity_nrm hW h)]

/-- The mean information from the mean trace defect, for a family of unnormalized states of total weight
one. Only the dimension of one end enters. -/
theorem sum_info_le {W : κ → Matrix (Joint R) (Joint R) ℂ} (hW : ∀ q, (W q).PosSemidef)
    (h1 : ∑ q, ManyReceivers.wt (W q) = 1) (hd : Disjoint A C) {u : ℝ}
    (hu : ∑ q, defect (pair hd (W q)) ≤ u) :
    ∑ q, ManyReceivers.info A C (W q) ≤ 2 * (1 + ∑ i ∈ A, Real.log (Fintype.card (R i))) * √(u / 2) := by
  set L := ∑ i ∈ A, Real.log (Fintype.card (R i))
  have hL : 0 ≤ L := sum_log_card_nonneg A
  have h2 : ∀ q, ManyReceivers.info A C (W q) ≤
      2 * (1 + L) * (ManyReceivers.wt (W q) * √(traceDefect (ManyReceivers.nrm (W q)) A C / 2)) := fun q => by
    rw [ManyReceivers.info]
    by_cases h : ManyReceivers.wt (W q) = 0
    · rw [h, zero_mul, zero_mul, mul_zero]
    · have h3 := mul_le_mul_of_nonneg_left (mi_le_of_traceDefect
        (ManyReceivers.isDensity_nrm (hW q) h) hd le_rfl) (ManyReceivers.wt_nonneg (hW q))
      linarith
  refine (sum_le_sum fun q _ => h2 q).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (ManyReceivers.sum_mul_sqrt_le (fun q => ManyReceivers.wt_nonneg (hW q)) h1 fun q _ =>
    div_nonneg (traceDefect_nonneg _ _ _) zero_le_two).trans (Real.sqrt_le_sqrt ?_)
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hu zero_le_two)
  rw [sum_div]
  exact sum_congr rfl fun q _ => by rw [defect_eq_wt (hW q), mul_div_assoc]

/-- The mean information after a measurement, from the mean trace defect. -/
theorem sum_outcome_mi_le (hρ : IsDensity ρ) {M : κ → Matrix (Part R D) (Part R D) ℂ}
    (hM : ∑ a, (M a)ᴴ * M a = 1) (hd : Disjoint A C) {u : ℝ}
    (hu : ∑ a, defect (pair hd (place D (M a) * ρ * (place D (M a))ᴴ)) ≤ u) :
    ∑ a, outcomeProb D M a ρ * mi (outcomeState D M a ρ) A C ≤
      2 * (1 + ∑ i ∈ A, Real.log (Fintype.card (R i))) * √(u / 2) :=
  sum_info_le (fun a => conj_psd hρ.psd (M a)) (sum_outcomeProb hρ hM) hd hu

/-- The mean trace defect after a measurement, in the two notations. -/
theorem defect_outcome (hρ : IsDensity ρ) (M : κ → Matrix (Part R D) (Part R D) ℂ) (hd : Disjoint A C)
    (a : κ) : defect (pair hd (place D (M a) * ρ * (place D (M a))ᴴ)) =
      outcomeProb D M a ρ * traceDefect (outcomeState D M a ρ) A C :=
  defect_eq_wt (conj_psd hρ.psd (M a)) hd

/-- The conditional information given a record is the mean over the outcomes. -/
theorem cmi_record_eq_mean (hρ : IsDensity ρ) {M : κ → Matrix (Part R D) (Part R D) ℂ}
    (hM : ∑ a, (M a)ᴴ * M a = 1) {s : ι} (hs : s ∉ A ∪ C) {r : κ → R s} (hr : r.Injective) :
    cmi (record s r D M ρ) A C {s} = ∑ a, outcomeProb D M a ρ * mi (outcomeState D M a ρ) A C := by
  have h := cmi_record_eq_sum (A := A) (B := ∅) (C := C) hρ hM hr (by rwa [union_empty])
  rw [show insert s (∅ : Finset ι) = {s} from rfl] at h
  rw [h]
  refine sum_congr rfl fun a _ => ?_
  by_cases h0 : outcomeProb D M a ρ = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [mi_eq_cmi (isDensity_outcomeState hρ h0)]

/-- The mean trace defect given a record is the mean over the outcomes. -/
theorem sum_traceDefect_record (hρ : IsDensity ρ) {M : κ → Matrix (Part R D) (Part R D) ℂ}
    (hM : ∑ a, (M a)ᴴ * M a = 1) (hd : Disjoint A C) {s : ι} (hs : s ∉ A ∪ C) {r : κ → R s}
    (hr : r.Injective) :
    ∑ c, probAt s c (record s r D M ρ) * traceDefect (condAt s c (record s r D M ρ)) A C =
      ∑ a, outcomeProb D M a ρ * traceDefect (outcomeState D M a ρ) A C := by
  refine (Fintype.sum_of_injective r hr _ _ (fun b hb => ?_) fun a => ?_).symm
  · rw [probAt_record_of_notMem hb, zero_mul]
  · rw [probAt_record hρ hM hr]
    by_cases h0 : outcomeProb D M a ρ = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [← defect_pair (isDensity_outcomeState hρ h0) hd,
        ← defect_pair (isDensity_condAt (isDensity_record hρ r hM) (by rwa [probAt_record hρ hM hr])) hd,
        pair_eq, pair_eq, marg_condAt_record hρ hM hr hs]

/-- A bound for the mean trace defect of the unnormalized states, for the outcome in a register `s`. -/
theorem record_bounds (hρ : IsDensity ρ) {M : κ → Matrix (Part R D) (Part R D) ℂ}
    (hM : ∑ a, (M a)ᴴ * M a = 1) (hd : Disjoint A C) {s : ι} (hs : s ∉ A ∪ C) {r : κ → R s}
    (hr : r.Injective) {u : ℝ}
    (hu : ∑ a, defect (pair hd (place D (M a) * ρ * (place D (M a))ᴴ)) ≤ u) :
    ∑ c, probAt s c (record s r D M ρ) * traceDefect (condAt s c (record s r D M ρ)) A C ≤ u ∧
      cmi (record s r D M ρ) A C {s} ≤
        2 * (1 + ∑ i ∈ A, Real.log (Fintype.card (R i))) * √(u / 2) := by
  rw [sum_traceDefect_record hρ hM hd hs hr, cmi_record_eq_mean hρ hM hs hr]
  refine ⟨?_, sum_outcome_mi_le hρ hM hd hu⟩
  rwa [← sum_congr rfl fun a _ => defect_outcome hρ M hd a]

/-- The powers in Lemma 12 and Eq. (207). -/
theorem root_error (f : ℕ) {c c' : ℝ} (h : c ≤ 2 * c' ^ 2) (hc' : 0 ≤ c') :
    √(c * (f : ℝ) ^ (-(1 / 3) : ℝ) / 2) ≤ c' * (f : ℝ) ^ (-(1 / 6) : ℝ) := by
  have hf : (0 : ℝ) ≤ f := Nat.cast_nonneg f
  rw [show -(1 / 3 : ℝ) = -(1 / 6) + -(1 / 6) by norm_num]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hc' (Real.rpow_nonneg hf _), ?_⟩
  have h1 : (f : ℝ) ^ (-(1 / 6) + -(1 / 6) : ℝ) = ((f : ℝ) ^ (-(1 / 6) : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hf]
    norm_num
  rw [h1, mul_pow]
  have h2 : 0 ≤ ((f : ℝ) ^ (-(1 / 6) : ℝ)) ^ 2 := sq_nonneg _
  nlinarith

end Regions

end EarlierEmissions

section Main
open EarlierEmissions Reg PairedInformation
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A C P X : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ}

/-- Reading the record and then measuring `P` is one measurement of both. -/
theorem EarlierEmissions.joint_effect (hd : Disjoint A C) (hX : Disjoint (A ∪ C) X)
    (hP : Disjoint (A ∪ C) P) (hXP : Disjoint X P) (x : Part R X) (N : Matrix (Part R P) (Part R P) ℂ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    pair hd (ρ * place (X ∪ P) (placeSub subset_union_left (Matrix.single x x 1) *
        placeSub subset_union_right (Nᴴ * N))) =
      pair hd (place P N * blockOn X x ρ * (place P N)ᴴ) := by
  rw [ManyReceivers.pair_conj hd hP, ManyReceivers.pair_blockOn hd hX hXP, map_mul (place (X ∪ P)),
    place_placeSub, place_placeSub]

/-- Lemma 11 for a state with a record in the registers `X`, and a measurement of `P` that may depend on the
reading of the record. -/
theorem tests_to_trace_recorded {β : Type} [Fintype β] {F G Y : Finset ι} (hρ : IsDensity ρ)
    (hAX : Disjoint A X) (hAP : Disjoint A P) (hAF : Disjoint A F) (hAG : Disjoint A G)
    (hAY : Disjoint A Y) (hXP : Disjoint X P) (hXF : Disjoint X F) (hXG : Disjoint X G)
    (hXY : Disjoint X Y) (hPF : Disjoint P F) (hPG : Disjoint P G) (hPY : Disjoint P Y)
    (hFG : Disjoint F G) (hFY : Disjoint F Y) (hGY : Disjoint G Y)
    {M : Part R X → β → Matrix (Part R P) (Part R P) ℂ} (hM : ∀ x, ∑ b, (M x b)ᴴ * M x b = 1)
    {v L : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (h : cmi ρ (A ∪ (X ∪ P)) (G ∪ Y) F + cmi ρ F Y G ≤ v)
    (hL : Real.log (marg G ρ).rank ≤ L) :
    ∑ x, ∑ b, defect (pair hAY (place P (M x b) * blockOn X x ρ * (place P (M x b))ᴴ)) ≤
      ∑ x, ∑ b, pptDefect (pair hAF (place P (M x b) * blockOn X x ρ * (place P (M x b))ᴴ)) +
        17000 * (v ^ (1 / 4 : ℝ) * √(1 + Real.log ((1 + L) / v))) := by
  haveI := hρ.nonempty
  have key := tests_to_trace_regions hρ (disjoint_union_right.mpr ⟨hAX, hAP⟩) hAF hAG hAY
    (disjoint_union_left.mpr ⟨hXF, hPF⟩) (disjoint_union_left.mpr ⟨hXG, hPG⟩)
    (disjoint_union_left.mpr ⟨hXY, hPY⟩) hFG hFY hGY
    (ManyReceivers.isPOVM_joint hXP fun x => ManyReceivers.isPOVM_kraus (hM x)) hv hv1 h hL
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at key
  have e : ∀ {C : Finset ι} (hd : Disjoint A C) (_ : Disjoint X C) (_ : Disjoint P C) (x : Part R X)
      (b : β), pair hd (ρ * place (X ∪ P) (placeSub subset_union_left (Matrix.single x x 1) *
        placeSub subset_union_right ((M x b)ᴴ * M x b))) =
      pair hd (place P (M x b) * blockOn X x ρ * (place P (M x b))ᴴ) := fun hd h1 h2 x b =>
    joint_effect hd (disjoint_union_left.mpr ⟨hAX, h1.symm⟩) (disjoint_union_left.mpr ⟨hAP, h2.symm⟩)
      hXP x (M x b) ρ
  simpa only [e hAY hXY hPY, e hAF hXF hPF] using key

/-- The proof of Lemma 12, for a list of length `N = n ^ 18`. -/
theorem EarlierEmissions.earlier_emissions_aux (hρ : IsDensity ρ) (hX : ∀ i ∈ X, Classical i ρ)
    (hAX : Disjoint A X) {n N : ℕ} (hN : N = n ^ 18)
    (Y : Fin N → Finset ι) (hAY : ∀ t, Disjoint A (Y t)) (hXY : ∀ t, Disjoint X (Y t))
    (hY : Pairwise fun s t => Disjoint (Y s) (Y t)) {g₀ : ℝ} (hg : 1 ≤ g₀)
    (hn : 4 * g₀ ≤ (n : ℝ) ^ (1 / 10 : ℝ))
    (hrank : ∀ s t : Fin N, ((marg ((Icc s t).biUnion Y) ρ).rank : ℝ) ≤ Real.exp (2 * g₀)) :
    ∃ (t : Fin N) (β : Type) (_ : Fintype β)
      (M : Part R X → β → Matrix (Part R ((Iio t).biUnion Y)) (Part R ((Iio t).biUnion Y)) ℂ),
      (∀ x, ∑ b, (M x b)ᴴ * M x b = 1) ∧
      ∑ x, ∑ b, defect (pair (hAY t) (place _ (M x b) * blockOn X x ρ * (place _ (M x b))ᴴ)) ≤
        12 * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero, Real.zero_rpow (by norm_num)] at hn
      linarith
    · exact h
  haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  -- the outputs as a sequence
  let Y' : ℕ → Finset ι := fun t => if h : t < N then Y ⟨t, h⟩ else ∅
  have hY' : ∀ t (h : t < N), Y' t = Y ⟨t, h⟩ := fun t h => dif_pos h
  have hdY : ∀ s t, s < t → t < N → Disjoint (Y' s) (Y' t) := by
    intro s t hst ht
    rw [hY' s (hst.trans ht), hY' t ht]
    exact hY fun h => hst.ne (congrArg Fin.val h)
  have hAY' : ∀ t, Disjoint A (Y' t) := by
    intro t
    by_cases h : t < N
    · rw [hY' t h]; exact hAY _
    · rw [show Y' t = ∅ from dif_neg h]; exact disjoint_empty_right _
  have hXY' : ∀ t, Disjoint X (Y' t) := by
    intro t
    by_cases h : t < N
    · rw [hY' t h]; exact hXY _
    · rw [show Y' t = ∅ from dif_neg h]; exact disjoint_empty_right _
  have hlog : ∀ a b, a ≤ b → b ≤ N → Real.log (marg (run Y' a b) ρ).rank ≤ 2 * g₀ := by
    intro a b hab hb
    rcases hab.eq_or_lt with rfl | hab
    · rw [run_self]
      have h1 := Matrix.rank_le_card_width (marg (∅ : Finset ι) ρ)
      have h2 : Fintype.card (Part R (∅ : Finset ι)) = 1 := Fintype.card_unique
      rw [h2] at h1
      have h3 : Real.log ((marg (∅ : Finset ι) ρ).rank : ℝ) ≤ 0 :=
        Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast h1)
      linarith
    · have h1 : run Y' a b = (Icc (⟨a, by omega⟩ : Fin N) ⟨b - 1, by omega⟩).biUnion Y := by
        ext i
        simp only [run, mem_biUnion, mem_Ico, mem_Icc]
        constructor
        · rintro ⟨t, ht, hi⟩
          have ht' : t < N := by omega
          rw [hY' t ht'] at hi
          exact ⟨⟨t, ht'⟩, ⟨Fin.mk_le_mk.mpr ht.1, Fin.mk_le_mk.mpr (by omega)⟩, hi⟩
        · rintro ⟨t, ht, hi⟩
          have h2 := Fin.le_def.mp ht.1
          have h3 := Fin.le_def.mp ht.2
          simp only at h2 h3
          exact ⟨t, ⟨h2, by omega⟩, by rwa [hY' t t.2]⟩
      rw [h1]
      rcases Nat.eq_zero_or_pos (marg ((Icc (⟨a, by omega⟩ : Fin N) ⟨b - 1, by omega⟩).biUnion Y) ρ).rank
        with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
      · exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr h0)).mpr (hrank _ _)
  have hent : ∀ a b, a ≤ b → b ≤ N → H ρ (run Y' a b) ≤ 2 * g₀ := fun a b hab hb =>
    (H_le_log_rank hρ _).trans (hlog a b hab hb)
  -- the arithmetic of the lengths
  set m := n ^ 8 with hm
  have hm0 : 0 < m := pow_pos hn0 8
  have hmm : m * m = n ^ 16 := by rw [hm]; ring
  have h17 : n * n ^ 16 = n ^ 17 := by ring
  have h18 : n * n ^ 17 = N := by rw [hN]; ring
  have hstep : ∀ {j k c : ℕ}, j < k → j * c + c ≤ k * c := fun {j k c} h => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right c h
  -- the batches
  let G : Fin n → Finset ι := fun j => run Y' (j * n ^ 17) ((j + 1) * n ^ 17)
  have hbatch : ∀ k ≤ n, ({i | (i : ℕ) < k} : Finset (Fin n)).biUnion G = run Y' 0 (k * n ^ 17) := by
    intro k hk
    have h1 := biUnion_blocks Y' 0 (n ^ 17) k
    simp only [zero_add] at h1
    rw [← h1]
    ext i
    simp only [G, mem_biUnion, mem_filter, mem_univ, true_and, mem_range]
    exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, h⟩, fun ⟨j, hj, h⟩ => ⟨⟨j, by omega⟩, hj, h⟩⟩
  have hIio : ∀ j : Fin n, (Iio j).biUnion G = run Y' 0 (j * n ^ 17) := by
    intro j
    rw [← hbatch j j.2.le]
    congr 1
    ext i
    simp
  have huniv : univ.biUnion G = run Y' 0 N := by
    rw [← h18, ← hbatch n le_rfl]
    congr 1
    ext i
    simp
  have hAG : ∀ j, Disjoint A (G j) := fun j => disjoint_run fun t _ _ => hAY' t
  have hk : cmi ρ A (univ.biUnion G) X ≤ 4 * g₀ := by
    rw [huniv, cmi_comm]
    have h1 : Disjoint (run Y' 0 N) X := (disjoint_run fun t _ _ => hXY' t).symm
    have h2 : Disjoint (run Y' 0 N) A := (disjoint_run fun t _ _ => hAY' t).symm
    linarith [cmi_le_two_mul_H hρ h1 h2, hent 0 N (Nat.zero_le _) le_rfl]
  -- the choice of an emission in every panel
  have hchoice : ∀ (j i : Fin n), ∃ s < m, ∃ u < m,
      cmi ρ (A ∪ (X ∪ (Iio j).biUnion G))
          (run Y' (j * n ^ 17 + i * n ^ 16 + s * m) (j * n ^ 17 + i * n ^ 16 + s * m + u) ∪
            Y' (j * n ^ 17 + i * n ^ 16 + s * m + u))
          (run Y' (j * n ^ 17 + i * n ^ 16) (j * n ^ 17 + i * n ^ 16 + s * m)) +
        cmi ρ (run Y' (j * n ^ 17 + i * n ^ 16) (j * n ^ 17 + i * n ^ 16 + s * m))
          (Y' (j * n ^ 17 + i * n ^ 16 + s * m + u))
          (run Y' (j * n ^ 17 + i * n ^ 16 + s * m) (j * n ^ 17 + i * n ^ 16 + s * m + u)) ≤
        8 * g₀ / m := by
    intro j i
    have h1 := hstep (c := n ^ 16) i.2
    have h2 := hstep (c := n ^ 17) j.2
    refine exists_emission hρ hdY hent hm0 (by omega) fun t ht ht' => ?_
    rw [hIio]
    refine disjoint_union_left.mpr ⟨hAY' t, disjoint_union_left.mpr ⟨hXY' t, ?_⟩⟩
    exact (disjoint_run fun r _ hr => (hdY r t (by omega) ht').symm).symm
  choose s hs u hu hsu using hchoice
  let F : Fin n → Fin n → Finset ι := fun j i =>
    run Y' (j * n ^ 17 + i * n ^ 16) (j * n ^ 17 + i * n ^ 16 + s j i * m)
  have hF : ∀ j i, F j i ⊆ G j := by
    intro j i
    have h1 := hstep (c := n ^ 16) i.2
    have h2 := hstep (c := m) (hs j i)
    have h3 := Nat.succ_mul (j : ℕ) (n ^ 17)
    exact run_mono Y' (by omega) (by simp only [Nat.succ_eq_add_one] at h3; omega)
  have hFd : ∀ j, Pairwise fun i i' => Disjoint (F j i) (F j i') := by
    intro j
    have key : ∀ i i' : Fin n, i < i' → Disjoint (F j i) (F j i') := by
      intro i i' h
      have h1 := hstep (c := n ^ 16) (Fin.lt_def.mp h)
      have h2 := hstep (c := m) (hs j i)
      have h3 := hstep (c := n ^ 16) i'.2
      have h4 := hstep (c := n ^ 17) j.2
      have h5 := hstep (c := m) (hs j i')
      exact run_disjoint hdY (by omega) (by omega)
    intro i i' h
    rcases lt_or_gt_of_ne h with h | h
    · exact key i i' h
    · exact (key i' i h).symm
  -- a batch, the measurement of the earlier ones, and a panel
  obtain ⟨j, β, _, M, hM, hle⟩ := recorded_receivers hρ hX hn0 G hAG F hF hFd hk
  obtain ⟨i, hi⟩ : ∃ i : Fin n, ∑ x, ∑ b, pptDefect (pair ((hAG j).mono_right (hF j i))
      (place _ (M x b) * blockOn X x ρ * (place _ (M x b))ᴴ)) ≤ 11 * √(4 * g₀ / n) := by
    by_contra! hcon
    have h1 := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin n))) univ_nonempty fun i _ => hcon i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [Fintype.card_fin, div_le_iff₀ (Nat.cast_pos.mpr hn0)] at hle
    linarith
  -- the selected output
  have b1 := hstep (c := n ^ 16) i.2
  have b2 := hstep (c := n ^ 17) j.2
  have b3 := hstep (c := m) (hs j i)
  have b4 := hu j i
  have ht : (j : ℕ) * n ^ 17 + i * n ^ 16 + s j i * m + u j i < N := by omega
  let t : Fin N := ⟨j * n ^ 17 + i * n ^ 16 + s j i * m + u j i, ht⟩
  have hYt : Y' (j * n ^ 17 + i * n ^ 16 + s j i * m + u j i) = Y t := hY' _ ht
  have hsub : (Iio j).biUnion G ⊆ (Iio t).biUnion Y := by
    rw [hIio]
    intro a ha
    obtain ⟨r, hr, har⟩ := mem_biUnion.mp ha
    rw [mem_Ico] at hr
    have hr' : r < N := by omega
    rw [hY' r hr'] at har
    exact mem_biUnion.mpr ⟨⟨r, hr'⟩, mem_Iio.mpr (Fin.mk_lt_mk.mpr (by omega)), har⟩
  refine ⟨t, β, inferInstance, fun x b => placeSub hsub (M x b), fun x => ?_, ?_⟩
  · simp only [← placeSub_conjTranspose, ← map_mul, ← map_sum, hM, map_one]
  -- disjointness of the regions
  have dAP : Disjoint A ((Iio j).biUnion G) := by rw [hIio]; exact disjoint_run fun t _ _ => hAY' t
  have dXP : Disjoint X ((Iio j).biUnion G) := by rw [hIio]; exact disjoint_run fun t _ _ => hXY' t
  have dPF : Disjoint ((Iio j).biUnion G) (F j i) := by
    rw [hIio]; exact run_disjoint hdY (by omega) (by omega)
  have dPG : Disjoint ((Iio j).biUnion G) (run Y' (j * n ^ 17 + i * n ^ 16 + s j i * m)
      (j * n ^ 17 + i * n ^ 16 + s j i * m + u j i)) := by
    rw [hIio]; exact run_disjoint hdY (by omega) (by omega)
  have dY : ∀ {a b : ℕ}, b ≤ j * n ^ 17 + i * n ^ 16 + s j i * m + u j i →
      Disjoint (run Y' a b) (Y t) := by
    intro a b hb
    rw [← hYt]
    exact (disjoint_run fun r _ hr => (hdY r _ (by omega) ht).symm).symm
  have dPY : Disjoint ((Iio j).biUnion G) (Y t) := by rw [hIio]; exact dY (by omega)
  have hc := hsu j i
  rw [hYt] at hc
  obtain ⟨hv0, hv1, hnum⟩ := total_error hg hn (v := 8 * g₀ / m) rfl
  have key := tests_to_trace_recorded hρ hAX dAP ((hAG j).mono_right (hF j i))
    (disjoint_run fun t _ _ => hAY' t) (hAY t) dXP (disjoint_run fun t _ _ => hXY' t)
    (disjoint_run fun t _ _ => hXY' t) (hXY t) dPF dPG dPY (run_disjoint hdY le_rfl (by omega))
    (dY (by omega)) (dY le_rfl) hM hv0 hv1 hc (hlog _ _ (by omega) (by omega))
  simp only [place_placeSub]
  exact key.trans ((add_le_add_left hi _).trans hnum)

/-- **Lemma 12 (a measurement on earlier emissions).** A density has a reference `A`, a classical record `X`
and a list of `n ^ 18` disjoint outputs `Y t`. The reduction to any run of consecutive outputs has rank at
most `e^{2 g₀}`, where `g₀ ≥ 1` and `4 g₀ ≤ n^{1/10}`. Then there are an output `Y t` and a measurement of the
strictly earlier outputs, with Kraus matrices `M x b` that may depend on the reading `x` of the record,
such that the mean trace defect between `A` and `Y t` is at most `12 n^{-1/3}`. The mean is a sum over the
unnormalized states `M x b ρ_x (M x b)ᴴ`, where `ρ_x` is the part of `ρ` on which the record reads `x`. -/
theorem earlier_emissions (hρ : IsDensity ρ) (hX : ∀ i ∈ X, Classical i ρ) (hAX : Disjoint A X) {n : ℕ}
    (Y : Fin (n ^ 18) → Finset ι) (hAY : ∀ t, Disjoint A (Y t)) (hXY : ∀ t, Disjoint X (Y t))
    (hY : Pairwise fun s t => Disjoint (Y s) (Y t)) {g₀ : ℝ} (hg : 1 ≤ g₀)
    (hn : 4 * g₀ ≤ (n : ℝ) ^ (1 / 10 : ℝ))
    (hrank : ∀ s t : Fin (n ^ 18), ((marg ((Icc s t).biUnion Y) ρ).rank : ℝ) ≤ Real.exp (2 * g₀)) :
    ∃ (t : Fin (n ^ 18)) (β : Type) (_ : Fintype β)
      (M : Part R X → β → Matrix (Part R ((Iio t).biUnion Y)) (Part R ((Iio t).biUnion Y)) ℂ),
      (∀ x, ∑ b, (M x b)ᴴ * M x b = 1) ∧
      ∑ x, ∑ b, defect (pair (hAY t) (place _ (M x b) * blockOn X x ρ * (place _ (M x b))ᴴ)) ≤
        12 * (n : ℝ) ^ (-(1 / 3) : ℝ) :=
  earlier_emissions_aux hρ hX hAX rfl Y hAY hXY hY hg hn hrank

/-- **Lemma 12 with one measurement of the record and the earlier outputs together.** -/
theorem earlier_emissions_joint (hρ : IsDensity ρ) (hX : ∀ i ∈ X, Classical i ρ) (hAX : Disjoint A X)
    {n : ℕ} (Y : Fin (n ^ 18) → Finset ι) (hAY : ∀ t, Disjoint A (Y t)) (hXY : ∀ t, Disjoint X (Y t))
    (hY : Pairwise fun s t => Disjoint (Y s) (Y t)) {g₀ : ℝ} (hg : 1 ≤ g₀)
    (hn : 4 * g₀ ≤ (n : ℝ) ^ (1 / 10 : ℝ))
    (hrank : ∀ s t : Fin (n ^ 18), ((marg ((Icc s t).biUnion Y) ρ).rank : ℝ) ≤ Real.exp (2 * g₀)) :
    ∃ (t : Fin (n ^ 18)) (β : Type) (_ : Fintype β)
      (K : β → Matrix (Part R (X ∪ (Iio t).biUnion Y)) (Part R (X ∪ (Iio t).biUnion Y)) ℂ),
      ∑ b, (K b)ᴴ * K b = 1 ∧
      ∑ b, defect (pair (hAY t) (place _ (K b) * ρ * (place _ (K b))ᴴ)) ≤
        12 * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
  obtain ⟨t, β, _, M, hM, h⟩ := earlier_emissions hρ hX hAX Y hAY hXY hY hg hn hrank
  have h1 : ∀ x : Part R X, (Matrix.single x x (1 : ℂ))ᴴ = Matrix.single x x 1 := fun x => by simp
  let K : Part R X × β → Matrix (Part R (X ∪ (Iio t).biUnion Y)) (Part R (X ∪ (Iio t).biUnion Y)) ℂ :=
    fun q => placeSub subset_union_right (M q.1 q.2) * placeSub subset_union_left (Matrix.single q.1 q.1 1)
  refine ⟨t, Part R X × β, inferInstance, K, ?_, ?_⟩
  · have h2 : ∀ x b, (K (x, b))ᴴ * K (x, b) = placeSub subset_union_left (Matrix.single x x 1) *
        placeSub subset_union_right ((M x b)ᴴ * M x b) *
          placeSub subset_union_left (Matrix.single x x 1) := fun x b => by
      simp only [K, conjTranspose_mul, map_mul, ← placeSub_conjTranspose, h1, Matrix.mul_assoc]
    have h3 : ∑ x : Part R X, Matrix.single x x (1 : ℂ) = 1 := by
      ext u v
      simp [Matrix.sum_apply, Matrix.single_apply, one_apply, ite_and]
    rw [Fintype.sum_prod_type]
    simp only [h2, ← sum_mul, ← mul_sum, ← map_sum, hM, map_one, Matrix.mul_one]
    simp only [← map_mul, Matrix.single_mul_single_same, mul_one, ← map_sum, h3, map_one]
  · rw [Fintype.sum_prod_type]
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun b _ => ?_)) h
    have h2 : place (X ∪ (Iio t).biUnion Y) (K (x, b)) = place _ (M x b) * place X (Matrix.single x x 1) := by
      simp only [K, map_mul, place_placeSub]
    rw [h2, conjTranspose_mul, ← place_conjTranspose X, h1, blockOn_eq_place]
    simp only [Matrix.mul_assoc]

/-- **Lemma 12 with the outcome in a register `s`.** The mean trace defect and the conditional mutual
information given the record are small. The register `s` lies outside `A` and the selected output, and it has
enough letters. Its previous content is discarded. -/
theorem earlier_emissions_record (hρ : IsDensity ρ) (hX : ∀ i ∈ X, Classical i ρ) (hAX : Disjoint A X)
    {n : ℕ} (Y : Fin (n ^ 18) → Finset ι) (hAY : ∀ t, Disjoint A (Y t)) (hXY : ∀ t, Disjoint X (Y t))
    (hY : Pairwise fun s t => Disjoint (Y s) (Y t)) {g₀ : ℝ} (hg : 1 ≤ g₀)
    (hn : 4 * g₀ ≤ (n : ℝ) ^ (1 / 10 : ℝ))
    (hrank : ∀ s t : Fin (n ^ 18), ((marg ((Icc s t).biUnion Y) ρ).rank : ℝ) ≤ Real.exp (2 * g₀)) :
    ∃ (t : Fin (n ^ 18)) (β : Type) (_ : Fintype β)
      (K : β → Matrix (Part R (X ∪ (Iio t).biUnion Y)) (Part R (X ∪ (Iio t).biUnion Y)) ℂ),
      ∑ b, (K b)ᴴ * K b = 1 ∧ ∀ (s : ι) (_ : s ∉ A ∪ Y t) (r : β → R s) (_ : r.Injective),
        ∑ c, probAt s c (record s r _ K ρ) * traceDefect (condAt s c (record s r _ K ρ)) A (Y t) ≤
            12 * (n : ℝ) ^ (-(1 / 3) : ℝ) ∧
          cmi (record s r _ K ρ) A (Y t) {s} ≤
            5 * (1 + ∑ i ∈ A, Real.log (Fintype.card (R i))) * (n : ℝ) ^ (-(1 / 6) : ℝ) := by
  obtain ⟨t, β, _, K, hK, h⟩ := earlier_emissions_joint hρ hX hAX Y hAY hXY hY hg hn hrank
  refine ⟨t, β, inferInstance, K, hK, fun s hs r hr => ?_⟩
  obtain ⟨h1, h2⟩ := record_bounds hρ hK (hAY t) hs hr h
  refine ⟨h1, h2.trans ?_⟩
  have hL := sum_log_card_nonneg (R := R) A
  have h3 := mul_le_mul_of_nonneg_left (root_error n (c := 12) (c' := 2.5) (by norm_num) (by norm_num))
    (show 0 ≤ 2 * (1 + ∑ i ∈ A, Real.log (Fintype.card (R i))) by linarith)
  linarith

/-- **Lemma 12 without a record.** The measurement of the earlier outputs has the Kraus matrices `M b`. -/
theorem earlier_emissions_single (hρ : IsDensity ρ) {n : ℕ} (Y : Fin (n ^ 18) → Finset ι)
    (hAY : ∀ t, Disjoint A (Y t)) (hY : Pairwise fun s t => Disjoint (Y s) (Y t)) {g₀ : ℝ} (hg : 1 ≤ g₀)
    (hn : 4 * g₀ ≤ (n : ℝ) ^ (1 / 10 : ℝ))
    (hrank : ∀ s t : Fin (n ^ 18), ((marg ((Icc s t).biUnion Y) ρ).rank : ℝ) ≤ Real.exp (2 * g₀)) :
    ∃ (t : Fin (n ^ 18)) (β : Type) (_ : Fintype β)
      (M : β → Matrix (Part R ((Iio t).biUnion Y)) (Part R ((Iio t).biUnion Y)) ℂ),
      ∑ b, (M b)ᴴ * M b = 1 ∧
      ∑ b, defect (pair (hAY t) (place _ (M b) * ρ * (place _ (M b))ᴴ)) ≤
        12 * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
  obtain ⟨t, β, _, M, hM, h⟩ := earlier_emissions (X := ∅) hρ (by simp) (disjoint_empty_right A) Y hAY
    (fun t => disjoint_empty_left (Y t)) hY hg hn hrank
  let x₀ : Part R (∅ : Finset ι) := fun i => absurd i.2 (notMem_empty _)
  refine ⟨t, β, inferInstance, M x₀, hM x₀, ?_⟩
  have h1 : blockOn ∅ x₀ ρ = ρ := by
    ext u v
    rw [blockOn_apply, if_pos ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩]
  rw [Fintype.sum_eq_single x₀ fun x hx => absurd (Subsingleton.elim x x₀) hx, h1] at h
  exact h

end Main

end GibbsDepth
