import GibbsDepth.FieldsToPressure
import GibbsDepth.GibbsMarkov
import GibbsDepth.LinkedCut

/-!
# Auxiliary results for the ordinary reference density (Section 12.5)

The matrix part of `OrdinaryReference.lean`. It contains no geometry.

* `row X` is the row `[X_a]_a` of a family of matrices. Its operator norm measures the family of the Kraus
  matrices of a channel as one isometry.
* `polar_row_comm`, `polar_row_move`, `one_site`: the polar comparison in the proof of Eq. (285), at one
  protected site. The amplitude is `A = U e^{-K/2} A_o G (1 + E)`, where `A_o` is the exterior factor of a cut
  and `G` the ratio of the cut. The factor `1 + E` is removed with Eq. (265), and Lemma 18 is applied with the
  Hamiltonian `K` plus the logarithm of the exterior row, Eqs. (280) and (281).
* `petz`: the Kraus matrices of the recovery channel, as products of two polar factors, Eq. (279).
  `petz_kraus`, `petz_recover`, `norm_petz_comm_le`.
* `norm_heisenberg_sub_le`: from the unitaries at single sites to all operators on a region.
* `compress`: Kraus matrices from the registers in `M` to those in `C`. `compress_keep` is the bound for the
  trace norm in Eq. (285).
* `weylKr`: the Weyl operators as Kraus matrices of a normalized partial trace.
* `norm_log_density_le`: Eq. (276). `norm_log_comm_le`: the last step in the proof of Eq. (286).
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace GibbsDepth
namespace OrdinaryReference
open PolarLog LinkedOperations

/-! ### Rows of matrices -/

section Rows
variable {m n κ : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype κ]
  [DecidableEq κ]

/-- The row `[X_a]_a`. -/
def row : (κ → Matrix m n ℂ) →ₗ[ℂ] Matrix m (κ × n) ℂ where
  toFun X := fun i p => X p.1 i p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ] in
theorem row_apply (X : κ → Matrix m n ℂ) (i : m) (p : κ × n) : row X i p = X p.1 i p.2 := rfl

omit [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ] in
theorem mul_row (B : Matrix m m ℂ) (X : κ → Matrix m n ℂ) : B * row X = row fun a => B * X a := by
  ext i p
  rfl

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
theorem row_mul (X : κ → Matrix m n ℂ) (B : Matrix n n ℂ) :
    row (fun a => X a * B) = row X * ((1 : Matrix κ κ ℂ) ⊗ₖ B) := by
  ext i ⟨a, j⟩
  rw [row_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · refine sum_congr rfl fun k _ => ?_
    rw [row_apply, kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
  · intro b _ hb
    exact sum_eq_zero fun k _ => by rw [kroneckerMap_apply, Matrix.one_apply_ne hb, zero_mul, mul_zero]
  · intro h; exact absurd (mem_univ a) h

omit [Fintype m] [DecidableEq m] [DecidableEq n] [DecidableEq κ] in
theorem row_mul_adj (X Y : κ → Matrix m n ℂ) : row X * (row Y)ᴴ = ∑ a, X a * (Y a)ᴴ := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  exact sum_congr rfl fun a _ => rfl

theorem norm_mul_row_le (B : Matrix m m ℂ) (X : κ → Matrix m n ℂ) :
    ‖row fun a => B * X a‖ ≤ ‖B‖ * ‖row X‖ := by
  rw [← mul_row]; exact l2_opNorm_mul _ _

omit [DecidableEq m] in
theorem norm_row_mul_le (X : κ → Matrix m n ℂ) (B : Matrix n n ℂ) :
    ‖row fun a => X a * B‖ ≤ ‖row X‖ * ‖B‖ := by
  rw [row_mul]
  exact (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left (norm_inn_le B) (norm_nonneg _))

theorem norm_row_sq (X : κ → Matrix m n ℂ) : ‖row X‖ * ‖row X‖ = ‖∑ a, X a * (X a)ᴴ‖ := by
  have h := l2_opNorm_conjTranspose_mul_self (row X)ᴴ
  rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose, row_mul_adj] at h
  exact h.symm

/-- A coisometry has norm at most one. -/
theorem norm_row_le_one {X : κ → Matrix m n ℂ} (h : ∑ a, X a * (X a)ᴴ = 1) : ‖row X‖ ≤ 1 := by
  have h1 := norm_row_sq X
  rw [h] at h1
  have h2 : ‖(1 : Matrix m m ℂ)‖ ≤ 1 := norm_one_matrix_le
  nlinarith [norm_nonneg (row X)]

/-- One entry of a row. -/
theorem norm_le_norm_row (X : κ → Matrix m n ℂ) (a : κ) : ‖X a‖ ≤ ‖row X‖ := by
  have e : X a = (row X).submatrix id fun j => (a, j) := rfl
  rw [e]
  exact norm_submatrix_le _ Function.injective_id fun j j' h => (Prod.mk.inj h).2

end Rows

/-! ### Square roots -/

section Roots
variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]

omit [DecidableEq n] in
theorem commute_star {A B : Matrix n n ℂ} (h : Commute A B) : Commute Aᴴ Bᴴ := by
  have h1 := congrArg conjTranspose h.eq
  rw [conjTranspose_mul, conjTranspose_mul] at h1
  exact h1.symm

omit [DecidableEq n] in
theorem commute_star_left {A B : Matrix n n ℂ} (hB : B.IsHermitian) (h : Commute A B) : Commute Aᴴ B := by
  have h1 := commute_star h
  rwa [hB.eq] at h1

theorem commute_adj {P X : Matrix n n ℂ} (hP : P ∈ unitary (Matrix n n ℂ)) (h : Commute P X) :
    Commute P Xᴴ := by
  have h1 := commute_star (commute_adj_of_unitary hP h.symm)
  rw [conjTranspose_conjTranspose] at h1
  exact h1.symm

omit [DecidableEq n] [DecidableEq κ] in
/-- The Kraus matrices of `X ↦ ∑ N_a X N_a†`. -/
theorem unital_eq (Nf : κ → Matrix n n ℂ) (X : Matrix n n ℂ) :
    unitalMap (fun a => (Nf a)ᴴ) X = ∑ a, Nf a * X * (Nf a)ᴴ := by
  simp only [unitalMap, conjTranspose_conjTranspose]

/-- The positive square root of `∑ N_a X X† N_a†`. -/
theorem exists_root {Nf : κ → Matrix n n ℂ} (h1 : ∑ a, Nf a * (Nf a)ᴴ = 1) {X Xi : Matrix n n ℂ}
    (hX : X * Xi = 1) : ∃ R : Matrix n n ℂ, R.PosDef ∧ BoundaryTest (fun a => (Nf a)ᴴ) X Xi R R⁻¹ ∧
      R * R = ∑ a, Nf a * (X * Xᴴ) * (Nf a)ᴴ ∧
      ∀ B, (∀ a, Commute B (Nf a) ∧ Commute B (Nf a)ᴴ) → Commute B X → Commute B Xᴴ → Commute B R := by
  have hu := isUnit_of_mul hX
  have h2 : ∑ a, ((Nf a)ᴴ)ᴴ * (Nf a)ᴴ = 1 := by simpa only [conjTranspose_conjTranspose] using h1
  have hN : (unitalMap (fun a => (Nf a)ᴴ) (X * Xᴴ)).PosDef := unitalMap_posDef h2
    ((posSemidef_self_mul_conjTranspose X).posDef_iff_isUnit.mpr (hu.mul (isUnit_adj hu)))
  have hRR := hermFn_sqrt_sq hN.posSemidef
  have hR : (hermFn hN.1 Real.sqrt).PosDef :=
    hermFn_posDef hN.1 fun i => Real.sqrt_pos.mpr (hN.eigenvalues_pos i)
  refine ⟨hermFn hN.1 Real.sqrt, hR, ⟨hX, hRR, hR.1, unit_mul_inv hR.isUnit⟩,
    hRR.trans (unital_eq Nf _), fun B hB h3 h4 => commute_hermFn hN.1 ?_ _⟩
  rw [unital_eq]
  exact Commute.sum_right _ _ _ fun a _ => ((hB a).1.mul_right (h3.mul_right h4)).mul_right (hB a).2

omit [DecidableEq κ] in
/-- The polar factor of a row is a coisometry. -/
theorem coisometry {Nf : κ → Matrix n n ℂ} {X R : Matrix n n ℂ} (hR : R.PosDef)
    (h : R * R = ∑ a, Nf a * (X * Xᴴ) * (Nf a)ᴴ) :
    ∑ a, R⁻¹ * (Nf a * X) * (R⁻¹ * (Nf a * X))ᴴ = 1 := by
  have h1 : (R⁻¹)ᴴ = R⁻¹ := by rw [conjTranspose_nonsing_inv, hR.1.eq]
  have h2 : ∀ a, R⁻¹ * (Nf a * X) * (R⁻¹ * (Nf a * X))ᴴ = R⁻¹ * (Nf a * (X * Xᴴ) * (Nf a)ᴴ) * R⁻¹ := by
    intro a
    rw [conjTranspose_mul, conjTranspose_mul, h1]; simp only [Matrix.mul_assoc]
  simp only [h2]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← h]
  calc R⁻¹ * (R * R) * R⁻¹ = (R⁻¹ * R) * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [unit_inv_mul hR.isUnit, unit_mul_inv hR.isUnit, Matrix.one_mul]

theorem smul_hermFn {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    (c : ℂ) • hermFn hA f = hermFn hA fun x => c * f x := by
  have h := hermFn_mul hA (fun _ => c) f
  rwa [hermFn_const, Matrix.smul_mul, Matrix.one_mul] at h

/-- A positive matrix with bounded condition is `e^{-K/2}` for a bounded `K`. -/
theorem exists_ham {R : Matrix n n ℂ} (hR : R.PosDef) {a : ℝ} (h1 : ‖R‖ ≤ Real.exp a)
    (h2 : ‖R⁻¹‖ ≤ Real.exp a) (ha : 0 ≤ a) : ∃ K : Matrix n n ℂ, K.IsHermitian ∧ gibbsRoot K = R ∧
      ‖K‖ ≤ 2 * a ∧ ∀ B, Commute B R → Commute B K := by
  refine ⟨hermFn hR.1 fun x => -2 * Real.log x, hermFn_isHermitian _ _, ?_, ?_,
    fun B hB => commute_hermFn hR.1 hB _⟩
  · have e : (-(1 / 2) : ℂ) • hermFn hR.1 (fun x => -2 * Real.log x) = hermFn hR.1 Real.log := by
      have h3 := smul_hermFn hR.1 (-(1 / 2)) fun x => -2 * Real.log x
      push_cast at h3
      rw [h3]
      congr 1; funext x; ring
    rw [gibbsRoot, e]
    exact FieldsToPressure.exp_hermFn_log hR
  · refine norm_hermFn_le hR.1 (by linarith) fun i => ?_
    obtain ⟨h3, h4⟩ := eig_bounds hR (unit_inv_mul hR.isUnit) h1 h2 i
    have h5 := hR.eigenvalues_pos i
    have h6 := (Real.le_log_iff_exp_le h5).mpr h3
    have h7 := (Real.log_le_iff_le_exp h5).mpr h4
    rw [abs_le]
    constructor <;> linarith

end Roots

/-! ### The polar factor of a row after a cut -/

section Cut
variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
  {Nf : κ → Matrix n n ℂ} {K Ao G Gi P R : Matrix n n ℂ} {T δ Λ L₀ a : ℝ}

/-- **The comparison with the exact interior root.** The amplitude is `e^{-K/2} A_o G`, where the exterior
factor `A_o` commutes with `K` and with `P`. The matrices `N_a` act on the exterior as well. If the similarity
by `G` hardly moves the evolution of `P` under `K`, then the polar factor of the row `[N_a e^{-K/2} A_o G]_a`
nearly commutes with `P`. This is the last step in the proof of Eq. (285). -/
theorem polar_row_comm (h1 : ∑ i, Nf i * (Nf i)ᴴ = 1) (hK : K.IsHermitian) (hG : G * Gi = 1)
    (hAo : IsUnit Ao) (cNK : ∀ i, Commute (Nf i) K) (cAK : Commute Ao K) (hP : P ∈ unitary (Matrix n n ℂ))
    (cPN : ∀ i, Commute P (Nf i)) (cPA : Commute P Ao) (cPG : Commute P G) (hR : R.PosDef)
    (hRR : R * R = ∑ i, Nf i * ((gibbsRoot K * Ao * G) * (gibbsRoot K * Ao * G)ᴴ) * (Nf i)ᴴ)
    (hT : 1 ≤ T) (hΛ : 0 ≤ Λ) (hΛT : 4 * Λ ≤ Real.cosh T) (hδ : 0 < δ) (hδ2 : δ ≤ 2)
    (nG : ‖G‖ ≤ Real.exp Λ) (nGi : ‖Gi‖ ≤ Real.exp Λ) (ha : 0 ≤ a) (nA : ‖Ao‖ ≤ Real.exp a)
    (nAi : ‖Ao⁻¹‖ ≤ Real.exp a)
    (loc : ∀ t, |t| ≤ T → ‖Gi * evo K t P * G - evo K t P‖ ≤ δ / 2)
    (loc' : ∀ t, |t| ≤ T → ‖Gi * evo K t Pᴴ * G - evo K t Pᴴ‖ ≤ δ / 2)
    (hL : 1 ≤ L₀) (hL' : 4 * Real.exp (2 * Λ) * (‖K‖ + 2 * a) ≤ δ * Real.exp L₀) :
    ‖row fun i => P * (R⁻¹ * (Nf i * (gibbsRoot K * Ao * G))) -
      R⁻¹ * (Nf i * (gibbsRoot K * Ao * G)) * P‖ ≤
        polarConst * (δ * L₀ + 2 * Λ / Real.cosh T + Real.exp (-T)) := by
  have hP1 : ‖P‖ ≤ 1 := norm_unitary_le hP
  have cNK' : ∀ i, Commute (Nf i)ᴴ K := fun i => commute_star_left hK (cNK i)
  have cAK' : Commute Aoᴴ K := commute_star_left hK cAK
  have cPN' : ∀ i, Commute P (Nf i)ᴴ := fun i => commute_adj hP (cPN i)
  have cPA' := commute_adj hP cPA
  -- the polar decomposition of the exterior row
  obtain ⟨Rs, hRs, bRs, eRs, cRs⟩ := exists_root h1 (unit_mul_inv hAo)
  have h1' : ∑ i, ((Nf i)ᴴ)ᴴ * (Nf i)ᴴ = 1 := by simpa only [conjTranspose_conjTranspose] using h1
  obtain ⟨n1, n2⟩ := root_norm_le bRs h1'
  obtain ⟨Ks, hKs, eKs, nKs, cKs⟩ := exists_ham hRs (n1.trans nA) (n2.trans nAi) ha
  set Z : κ → Matrix n n ℂ := fun i => Rs⁻¹ * (Nf i * Ao) with hZ
  have hZ1 : ∑ i, Z i * (Z i)ᴴ = 1 := coisometry hRs eRs
  have cKRs : Commute K Rs := cRs K (fun i => ⟨(cNK i).symm, (cNK' i).symm⟩) cAK.symm cAK'.symm
  have cPRs : Commute P Rs := cRs P (fun i => ⟨cPN i, cPN' i⟩) cPA cPA'
  have cKKs : Commute K Ks := cKs K cKRs
  have cPKs : Commute P Ks := cKs P cPRs
  have cPZ : ∀ i, Commute P (Z i) := fun i => (commute_inv cPRs).mul_right ((cPN i).mul_right cPA)
  have cKZ : ∀ i, Commute K (Z i) := fun i =>
    (commute_inv cKRs).mul_right ((cNK i).symm.mul_right cAK.symm)
  -- the test
  obtain ⟨Rn, hRn, bRn, eRn, cRn⟩ := exists_root hZ1 hG
  have hZ1' : ∑ i, ((Z i)ᴴ)ᴴ * (Z i)ᴴ = 1 := by simpa only [conjTranspose_conjTranspose] using hZ1
  have cPRn : Commute P Rn := cRn P (fun i => ⟨cPZ i, commute_adj hP (cPZ i)⟩) cPG (commute_adj hP cPG)
  have hKt : (K + Ks).IsHermitian := hK.add hKs
  obtain ⟨J, hJ⟩ := exists_logTest hKt hRn
  set W := polarU J (K + Ks) Rn with hW
  have hWu : W ∈ unitary (Matrix n n ℂ) := hJ.polar_unitary
  have eS : gibbsRoot (K + Ks) = gibbsRoot K * Rs := by
    rw [← eKs]; exact ex_add_of_commute cKKs _
  -- the root `R` is `e^{J/2}`
  have eX : ∀ i, Nf i * (gibbsRoot K * Ao * G) = gibbsRoot (K + Ks) * (Z i * G) := fun i => by
    have c1 : Commute (Nf i) (gibbsRoot K) := commute_ex (cNK i) _
    calc Nf i * (gibbsRoot K * Ao * G) = (Nf i * gibbsRoot K) * Ao * G := by simp only [Matrix.mul_assoc]
      _ = gibbsRoot K * Nf i * Ao * G := by rw [c1.eq]
      _ = gibbsRoot K * (Rs * Rs⁻¹) * Nf i * Ao * G := by
          rw [unit_mul_inv hRs.isUnit, Matrix.mul_one]
      _ = _ := by rw [eS, hZ]; simp only [Matrix.mul_assoc]
  have hSh := gibbsRoot_conjTranspose hKt
  have eR : R = ex (1 / 2) J := by
    have hp : (ex (1 / 2) J).PosDef := by
      have h3 := posDef_gibbsRoot hJ.hermJ.neg
      have h4 : gibbsRoot (-J) = ex (1 / 2) J := by rw [gibbsRoot, ex, smul_neg, ← neg_smul, neg_neg]
      rwa [h4] at h3
    refine posSemidef_sqrt_unique hp.posSemidef hR.posSemidef ?_
    have h3 : ex (1 / 2) J * ex (1 / 2) J = NormedSpace.exp J := by
      rw [← ex_add]; norm_num [ex]
    rw [h3, hJ.rel, hRR, eRn, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    calc Nf i * ((gibbsRoot K * Ao * G) * (gibbsRoot K * Ao * G)ᴴ) * (Nf i)ᴴ
        = (Nf i * (gibbsRoot K * Ao * G)) * (Nf i * (gibbsRoot K * Ao * G))ᴴ := by
          rw [conjTranspose_mul (Nf i)]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [eX, conjTranspose_mul, conjTranspose_mul, hSh]; simp only [Matrix.mul_assoc]
  have eRi : R⁻¹ = ex (-(1 / 2)) J := by
    rw [eR]; exact inv_eq_right_inv (ex_mul_neg _ _)
  -- the polar factor of the row
  have eY : ∀ i, R⁻¹ * (Nf i * (gibbsRoot K * Ao * G)) = W * (Rn⁻¹ * (Z i * G)) := fun i => by
    have h3 : W * (Rn⁻¹ * (Z i * G)) = ex (-(1 / 2)) J * gibbsRoot (K + Ks) * (Rn * Rn⁻¹) * (Z i * G) := by
      rw [hW, polarU]; simp only [Matrix.mul_assoc]; rfl
    rw [h3, unit_mul_inv hRn.isUnit, Matrix.mul_one, eX, eRi]
    simp only [Matrix.mul_assoc]
  have hY1 : ‖row fun i => R⁻¹ * (Nf i * (gibbsRoot K * Ao * G))‖ ≤ 1 :=
    norm_row_le_one (coisometry hR hRR)
  -- Lemma 18
  have hev : ∀ (Q : Matrix n n ℂ) t, Commute Q Ks → evo (K + Ks) t Q = evo K t Q := fun Q t hQ =>
    evo_add_eq_left t cKKs.symm hQ.symm
  have hun : ∀ (Q : Matrix n n ℂ) t, (∀ i, Commute Q (Z i)ᴴ) → ∀ i, evo K t Q * (Z i)ᴴ = (Z i)ᴴ * evo K t Q :=
    fun Q t hQ i =>
      (commute_evo t (commute_star_left hK (cKZ i).symm) (hQ i).symm).symm.eq
  have cPaZ : ∀ i, Commute Pᴴ (Z i)ᴴ := fun i => commute_star (cPZ i)
  have test := bRn.polarTest hJ.hermJ hKt (by rw [hJ.rel, bRn.root]) cPRn.eq hP1 hT
    (by linarith : 0 ≤ 2 * Λ) hδ2 (by
      obtain ⟨m1, m2⟩ := root_norm_le bRn hZ1'
      rw [two_mul, Real.exp_add]
      exact mul_le_mul (m1.trans nG) (m2.trans nGi) (norm_nonneg _) (Real.exp_pos _).le)
    (O := fun t => evo K t P)
    (fun t _ => ⟨fun i => by rw [hev P t cPKs]; exact hun P t (fun i => commute_adj hP (cPZ i)) i,
      fun i => by
        rw [hev P t cPKs, ← evo_conjTranspose hK t]; exact hun Pᴴ t cPaZ i⟩)
    (fun t _ => (norm_evo hK t P).le.trans hP1) loc
    (fun t ht => by rw [← evo_conjTranspose hK t]; exact loc' t ht)
  have key := (polar_log_local test hδ (by linarith) hL (by
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hL'
    exact (norm_add_le _ _).trans (add_le_add le_rfl nKs))).1
  rw [← hW] at key
  -- the commutator
  have e : ∀ i, P * (R⁻¹ * (Nf i * (gibbsRoot K * Ao * G))) - R⁻¹ * (Nf i * (gibbsRoot K * Ao * G)) * P =
      (P - W * P * Wᴴ) * (R⁻¹ * (Nf i * (gibbsRoot K * Ao * G))) := fun i => by
    have c1 : Commute P (Rn⁻¹ * (Z i * G)) := (commute_inv cPRn).mul_right ((cPZ i).mul_right cPG)
    rw [eY, Matrix.sub_mul]
    congr 1
    calc W * (Rn⁻¹ * (Z i * G)) * P = W * ((Rn⁻¹ * (Z i * G)) * P) := Matrix.mul_assoc _ _ _
      _ = W * (P * (Rn⁻¹ * (Z i * G))) := by rw [c1.eq]
      _ = W * P * (Wᴴ * W) * (Rn⁻¹ * (Z i * G)) := by
          rw [unitary_adj_mul hWu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  simp only [e]
  refine (norm_mul_row_le _ _).trans ?_
  calc _ ≤ ‖P - W * P * Wᴴ‖ * 1 := mul_le_mul_of_nonneg_left hY1 (norm_nonneg _)
    _ = ‖W * P * Wᴴ - P‖ := by rw [mul_one, norm_sub_rev]
    _ ≤ _ := key


/-- **Removing the errors of a regular amplitude**, Eq. (287). A unitary on the left and a factor `1 + E` on
the right hardly change the commutator of `P` with the polar factor of the row, see Eq. (265). -/
theorem polar_row_move {X E U A D : Matrix n n ℂ} (h1 : ∑ i, Nf i * (Nf i)ᴴ = 1)
    (hU : U ∈ unitary (Matrix n n ℂ)) (cNU : ∀ i, Commute (Nf i) U) (hA : A = U * X * (1 + E))
    (hE : ‖E‖ ≤ 1 / 2) (hD : D.PosDef) (hDD : D * D = ∑ i, Nf i * (A * Aᴴ) * (Nf i)ᴴ) (hR : R.PosDef)
    (bR : BoundaryTest (fun i => (Nf i)ᴴ) X X⁻¹ R R⁻¹)
    (hRR : R * R = ∑ i, Nf i * (X * Xᴴ) * (Nf i)ᴴ) (hP1 : ‖P‖ ≤ 1) (ha : 0 ≤ a) (nX : ‖X‖ ≤ Real.exp a)
    (nXi : ‖X⁻¹‖ ≤ Real.exp a) :
    ‖row fun i => P * (D⁻¹ * (Nf i * A)) - D⁻¹ * (Nf i * A) * P‖ ≤ ‖P * U - U * P‖ +
      40 * (‖E‖ * (1 + 2 * a)) + ‖row fun i => P * (R⁻¹ * (Nf i * X)) - R⁻¹ * (Nf i * X) * P‖ := by
  have hU1 := unitary_adj_mul hU
  have hU2 := unitary_mul_adj hU
  have cNU' : ∀ i, Commute (Nf i)ᴴ U := fun i => by
    have h2 := commute_star (commute_adj_of_unitary hU (cNU i))
    rwa [conjTranspose_conjTranspose] at h2
  -- the root for the amplitude without the unitary
  set D' := Uᴴ * D * U with hD'
  have pD' : D'.PosDef := by
    have h2 := posDef_unitary_conj hD (unitary_adj hU)
    rwa [conjTranspose_conjTranspose] at h2
  have iD' : D'⁻¹ = Uᴴ * D⁻¹ * U := by
    refine inv_eq_right_inv ?_
    calc Uᴴ * D * U * (Uᴴ * D⁻¹ * U) = Uᴴ * D * (U * Uᴴ) * D⁻¹ * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (D * D⁻¹) * U := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [unit_mul_inv hD.isUnit, Matrix.mul_one, hU1]
  set M := row fun i => Nf i * X with hM
  set H : Matrix (κ × n) (κ × n) ℂ := (1 : Matrix κ κ ℂ) ⊗ₖ E with hH
  have eM : M * (1 + H) = row fun i => Nf i * X * (1 + E) := by
    rw [row_mul, kronecker_add, one_kronecker_one]
  have eDD' : D' * D' = M * (1 + H) * (M * (1 + H))ᴴ := by
    rw [eM, row_mul_adj]
    calc D' * D' = Uᴴ * (D * (U * Uᴴ) * D) * U := by rw [hD']; simp only [Matrix.mul_assoc]
      _ = ∑ i, Uᴴ * (Nf i * (A * Aᴴ) * (Nf i)ᴴ) * U := by
          rw [hU2, Matrix.mul_one, hDD, Matrix.mul_sum, Matrix.sum_mul]
      _ = _ := by
          refine sum_congr rfl fun i _ => ?_
          have c1 : Commute (Nf i) Uᴴ := commute_adj_of_unitary hU (cNU i)
          have c2 : Commute (Nf i)ᴴ U := cNU' i
          calc Uᴴ * (Nf i * (A * Aᴴ) * (Nf i)ᴴ) * U = (Uᴴ * Nf i) * (A * Aᴴ) * ((Nf i)ᴴ * U) := by
                simp only [Matrix.mul_assoc]
            _ = Nf i * (Uᴴ * U) * (X * (1 + E)) * ((1 + E)ᴴ * Xᴴ) * (Uᴴ * U) * (Nf i)ᴴ := by
                rw [← c1.eq, c2.eq, hA, conjTranspose_mul, conjTranspose_mul]
                simp only [Matrix.mul_assoc]
            _ = _ := by
                rw [hU1, Matrix.mul_one, Matrix.mul_one, conjTranspose_mul, conjTranspose_mul]
                simp only [Matrix.mul_assoc]
  have h1' : ∑ i, ((Nf i)ᴴ)ᴴ * (Nf i)ᴴ = 1 := by simpa only [conjTranspose_conjTranspose] using h1
  obtain ⟨n1, n2⟩ := root_norm_le bR h1'
  have he := eig_bounds hR bR.inv' (n1.trans nX) (n2.trans nXi)
  have nH : ‖H‖ ≤ ‖E‖ := norm_inn_le E
  have key := polar_stable (M := M) (H := H) hR.1 pD'.1 (Real.exp_pos (-a))
    (Real.exp_le_exp.mpr (by linarith)) (fun i => (he i).1) (fun i => (he i).2)
    (fun i => (pD'.eigenvalues_pos i).le) (by rw [hRR, row_mul_adj]; refine sum_congr rfl fun i _ => ?_
                                              rw [conjTranspose_mul]; simp only [Matrix.mul_assoc])
    eDD' (unit_mul_inv hR.isUnit) (unit_mul_inv pD'.isUnit) (nH.trans hE)
  have hlog : Real.log (Real.exp a / Real.exp (-a)) = 2 * a := by
    rw [← Real.exp_sub, Real.log_exp]; ring
  rw [hlog] at key
  -- the two polar factors
  set Y : κ → Matrix n n ℂ := fun i => R⁻¹ * (Nf i * X) with hY
  set Y' : κ → Matrix n n ℂ := fun i => D'⁻¹ * (Nf i * X * (1 + E)) with hY'
  have hdiff : ‖row Y' - row Y‖ ≤ 20 * (‖E‖ * (1 + 2 * a)) := by
    have e1 : row Y' - row Y = ((M * (1 + H))ᴴ * D'⁻¹ - Mᴴ * R⁻¹)ᴴ := by
      rw [conjTranspose_sub, conjTranspose_mul _ D'⁻¹, conjTranspose_mul _ R⁻¹,
        conjTranspose_conjTranspose, conjTranspose_conjTranspose, conjTranspose_nonsing_inv,
        conjTranspose_nonsing_inv, pD'.1.eq, hR.1.eq, eM, hM, mul_row, mul_row]
    rw [e1, l2_opNorm_conjTranspose]
    refine key.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact mul_le_mul_of_nonneg_right nH (by linarith)
  have hY'1 : ‖row Y'‖ ≤ 1 := by
    refine norm_row_le_one ?_
    have h2 := row_mul_adj Y' Y'
    rw [← h2]
    have e1 : row Y' = D'⁻¹ * (M * (1 + H)) := by rw [eM, mul_row]
    rw [e1, conjTranspose_mul, conjTranspose_nonsing_inv, pD'.1.eq]
    calc D'⁻¹ * (M * (1 + H)) * ((M * (1 + H))ᴴ * D'⁻¹) =
          D'⁻¹ * (M * (1 + H) * (M * (1 + H))ᴴ) * D'⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (D'⁻¹ * D') * (D' * D'⁻¹) := by rw [← eDD']; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [unit_inv_mul pD'.isUnit, unit_mul_inv pD'.isUnit, Matrix.one_mul]
  have eU : ∀ i, D⁻¹ * (Nf i * A) = U * Y' i := fun i => by
    have c1 := (cNU i).eq
    rw [hY']
    change _ = U * (D'⁻¹ * (Nf i * X * (1 + E)))
    rw [iD', hA]
    calc D⁻¹ * (Nf i * (U * X * (1 + E))) = D⁻¹ * (Nf i * U) * X * (1 + E) := by
          simp only [Matrix.mul_assoc]
      _ = (U * Uᴴ) * D⁻¹ * (U * Nf i) * X * (1 + E) := by rw [c1, hU2, Matrix.one_mul]
      _ = _ := by simp only [Matrix.mul_assoc]
  have e : (row fun i => P * (D⁻¹ * (Nf i * A)) - D⁻¹ * (Nf i * A) * P) =
      (row fun i => (P * U - U * P) * Y' i) + ((row fun i => (U * P) * (Y' - Y) i) -
        (row fun i => (U * (Y' - Y) i) * P) + row fun i => U * (P * Y i - Y i * P)) := by
    rw [← map_sub, ← map_add, ← map_add]
    congr 1
    funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [eU]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have nU : ‖U‖ ≤ 1 := norm_unitary_le hU
  have hdiff' : ‖row (Y' - Y)‖ ≤ 20 * (‖E‖ * (1 + 2 * a)) := by rw [map_sub]; exact hdiff
  have hq : 0 ≤ 20 * (‖E‖ * (1 + 2 * a)) := (norm_nonneg _).trans hdiff
  have b1 : ‖row fun i => (P * U - U * P) * Y' i‖ ≤ ‖P * U - U * P‖ :=
    (norm_mul_row_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hY'1)
  have b2 : ‖row fun i => (U * P) * (Y' - Y) i‖ ≤ 20 * (‖E‖ * (1 + 2 * a)) := by
    refine (norm_mul_row_le _ _).trans ?_
    have h2 : ‖U * P‖ ≤ 1 := (norm_mul_le _ _).trans (mul_le_one₀ nU (norm_nonneg _) hP1)
    exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans hdiff'
  have b3 : ‖row fun i => (U * (Y' - Y) i) * P‖ ≤ 20 * (‖E‖ * (1 + 2 * a)) := by
    refine (norm_row_mul_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) hP1).trans ((norm_mul_row_le _ _).trans ?_)
    exact (mul_le_of_le_one_left (norm_nonneg _) nU).trans hdiff'
  have b4 : ‖row fun i => U * (P * Y i - Y i * P)‖ ≤ ‖row fun i => P * Y i - Y i * P‖ :=
    (norm_mul_row_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) nU)
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add b1 ((norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add b2 b3)) b4))).trans (le_of_eq ?_))
  ring


theorem norm_gibbsRoot_le (hK : K.IsHermitian) : ‖gibbsRoot K‖ ≤ Real.exp (‖K‖ / 2) ∧
    ‖(gibbsRoot K)⁻¹‖ ≤ Real.exp (‖K‖ / 2) := by
  have h2 : |(-(1 / 2) : ℂ).re| = 1 / 2 := by norm_num
  have h3 : |(1 / 2 : ℂ).re| = 1 / 2 := by norm_num
  have h4 := norm_ex_le hK (-(1 / 2))
  have h5 := norm_ex_le hK (1 / 2)
  rw [h2] at h4
  rw [h3] at h5
  rw [gibbsRoot_inv]
  exact ⟨h4.trans_eq (by congr 1; ring), h5.trans_eq (by congr 1; ring)⟩

/-- **The polar comparison at one protected site.** The amplitude is `A = U e^{-K/2} A_o G (1 + E)` with a
unitary `U`, an exterior factor `A_o` and the ratio `G` of a cut. The matrices `N_a` form a unital map on the
exterior, for instance a normalized partial trace, and `D² = ∑ N_a A A† N_a†`. Then the polar factor of the
row `[N_a A]_a` nearly commutes with a unitary `P` at the site. -/
theorem one_site {E U A D : Matrix n n ℂ} (h1 : ∑ i, Nf i * (Nf i)ᴴ = 1) (hK : K.IsHermitian)
    (hU : U ∈ unitary (Matrix n n ℂ)) (hG : G * Gi = 1) (hAo : IsUnit Ao)
    (hA : A = U * (gibbsRoot K * Ao * G) * (1 + E)) (hD : D.PosDef)
    (hDD : D * D = ∑ i, Nf i * (A * Aᴴ) * (Nf i)ᴴ) (cNU : ∀ i, Commute (Nf i) U)
    (cNK : ∀ i, Commute (Nf i) K) (cAK : Commute Ao K) (hP : P ∈ unitary (Matrix n n ℂ))
    (cPN : ∀ i, Commute P (Nf i)) (cPA : Commute P Ao) (cPG : Commute P G) (hE : ‖E‖ ≤ 1 / 2)
    (hT : 1 ≤ T) (hΛ : 0 ≤ Λ) (hΛT : 4 * Λ ≤ Real.cosh T) (hδ : 0 < δ) (hδ2 : δ ≤ 2)
    (nG : ‖G‖ ≤ Real.exp Λ) (nGi : ‖Gi‖ ≤ Real.exp Λ) (ha : 0 ≤ a) (nA : ‖Ao‖ ≤ Real.exp a)
    (nAi : ‖Ao⁻¹‖ ≤ Real.exp a)
    (loc : ∀ t, |t| ≤ T → ‖Gi * evo K t P * G - evo K t P‖ ≤ δ / 2)
    (loc' : ∀ t, |t| ≤ T → ‖Gi * evo K t Pᴴ * G - evo K t Pᴴ‖ ≤ δ / 2)
    (hL : 1 ≤ L₀) (hL' : 4 * Real.exp (2 * Λ) * (‖K‖ + 2 * a) ≤ δ * Real.exp L₀) :
    ‖row fun i => P * (D⁻¹ * (Nf i * A)) - D⁻¹ * (Nf i * A) * P‖ ≤ ‖P * U - U * P‖ +
      40 * (‖E‖ * (1 + 2 * (‖K‖ / 2 + a + Λ))) +
        polarConst * (δ * L₀ + 2 * Λ / Real.cosh T + Real.exp (-T)) := by
  set X := gibbsRoot K * Ao * G with hX
  have hGi : Gi * G = 1 := mul_eq_one_comm.mp hG
  have hXi : X * (Gi * Ao⁻¹ * (gibbsRoot K)⁻¹) = 1 := by
    calc X * (Gi * Ao⁻¹ * (gibbsRoot K)⁻¹) = gibbsRoot K * Ao * (G * Gi) * Ao⁻¹ * (gibbsRoot K)⁻¹ := by
          rw [hX]; simp only [Matrix.mul_assoc]
      _ = gibbsRoot K * (Ao * Ao⁻¹) * (gibbsRoot K)⁻¹ := by
          rw [hG, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [unit_mul_inv hAo, Matrix.mul_one, unit_mul_inv (isUnit_gibbsRoot K)]
  have eXi : X⁻¹ = Gi * Ao⁻¹ * (gibbsRoot K)⁻¹ := inv_eq_right_inv hXi
  obtain ⟨s1, s2⟩ := norm_gibbsRoot_le hK
  have e3 : Real.exp (‖K‖ / 2 + a + Λ) = Real.exp (‖K‖ / 2) * Real.exp a * Real.exp Λ := by
    rw [Real.exp_add, Real.exp_add]
  have nX : ‖X‖ ≤ Real.exp (‖K‖ / 2 + a + Λ) := by
    rw [e3]
    exact (norm_mul_three_le _ _ _).trans (by gcongr)
  have nXi : ‖X⁻¹‖ ≤ Real.exp (‖K‖ / 2 + a + Λ) := by
    rw [e3, eXi]
    refine (norm_mul_three_le _ _ _).trans ?_
    calc ‖Gi‖ * ‖Ao⁻¹‖ * ‖(gibbsRoot K)⁻¹‖ ≤ Real.exp Λ * Real.exp a * Real.exp (‖K‖ / 2) := by gcongr
      _ = _ := by ring
  have hXu : IsUnit X := isUnit_of_mul hXi
  obtain ⟨R, hR, bR, hRR, -⟩ := exists_root h1 (unit_mul_inv hXu)
  have k1 := polar_row_move h1 hU cNU hA hE hD hDD hR bR hRR (norm_unitary_le hP)
    (by positivity : 0 ≤ ‖K‖ / 2 + a + Λ) nX nXi
  have k2 := polar_row_comm h1 hK hG hAo cNK cAK hP cPN cPA cPG hR hRR hT hΛ hΛT hδ hδ2 nG nGi ha nA nAi
    loc loc' hL hL'
  linarith

end Cut

/-! ### The recovery channel -/

section Petz
variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
  {Nf : κ → Matrix n n ℂ} {A S D : Matrix n n ℂ}

/-- **The Kraus matrices of the recovery channel**, Eq. (285), for a density `A A†`. Here `S = (A A†)^{1/2}`
and `D = (∑ N_a A A† N_a†)^{1/2}`. By Eq. (279) the matrix `S N_a† D⁻¹` is the product of two polar
factors. -/
def petz (Nf : κ → Matrix n n ℂ) (A S D : Matrix n n ℂ) (i : κ) : Matrix n n ℂ :=
  S⁻¹ * A * (D⁻¹ * (Nf i * A))ᴴ

theorem polar_unitary (hS : S.PosDef) (hSS : S * S = A * Aᴴ) : S⁻¹ * A ∈ unitary (Matrix n n ℂ) := by
  have h1 : (S⁻¹)ᴴ = S⁻¹ := by rw [conjTranspose_nonsing_inv, hS.1.eq]
  have h2 : S⁻¹ * A * (S⁻¹ * A)ᴴ = 1 := by
    rw [conjTranspose_mul, h1]
    calc S⁻¹ * A * (Aᴴ * S⁻¹) = S⁻¹ * (A * Aᴴ) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (S⁻¹ * S) * (S * S⁻¹) := by rw [← hSS]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [unit_inv_mul hS.isUnit, unit_mul_inv hS.isUnit, Matrix.one_mul]
  exact Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp h2, h2⟩

omit [Fintype κ] [DecidableEq κ] in
theorem petz_adj (i : κ) : (petz Nf A S D i)ᴴ = D⁻¹ * (Nf i * A) * (S⁻¹ * A)ᴴ := by
  rw [petz, conjTranspose_mul, conjTranspose_conjTranspose]

omit [DecidableEq κ] in
/-- The recovery map preserves the trace. -/
theorem petz_kraus (hS : S.PosDef) (hSS : S * S = A * Aᴴ) (hD : D.PosDef)
    (hDD : D * D = ∑ i, Nf i * (A * Aᴴ) * (Nf i)ᴴ) :
    ∑ i, (petz Nf A S D i)ᴴ * petz Nf A S D i = 1 := by
  rw [← coisometry hD hDD]
  refine sum_congr rfl fun i _ => ?_
  rw [petz_adj, petz]
  calc _ = D⁻¹ * (Nf i * A) * ((S⁻¹ * A)ᴴ * (S⁻¹ * A)) * (D⁻¹ * (Nf i * A))ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [unitary_adj_mul (polar_unitary hS hSS), Matrix.mul_one]

omit [DecidableEq κ] in
/-- The recovery map takes the reduction to the density. -/
theorem petz_recover (hN : ∑ i, (Nf i)ᴴ * Nf i = 1) (hS : S.PosDef) (hSS : S * S = A * Aᴴ) (hD : D.PosDef) :
    ∑ i, petz Nf A S D i * (D * D) * (petz Nf A S D i)ᴴ = A * Aᴴ := by
  have h1 : ∀ i, petz Nf A S D i * D = S * (Nf i)ᴴ := fun i => by
    have h2 : (D⁻¹)ᴴ = D⁻¹ := by rw [conjTranspose_nonsing_inv, hD.1.eq]
    rw [petz, conjTranspose_mul, conjTranspose_mul, h2]
    calc S⁻¹ * A * (Aᴴ * (Nf i)ᴴ * D⁻¹) * D = S⁻¹ * (A * Aᴴ) * (Nf i)ᴴ * (D⁻¹ * D) := by
          simp only [Matrix.mul_assoc]
      _ = (S⁻¹ * S) * S * (Nf i)ᴴ := by
          rw [unit_inv_mul hD.isUnit, Matrix.mul_one, ← hSS]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [unit_inv_mul hS.isUnit, Matrix.one_mul]
  have h3 : ∀ i, petz Nf A S D i * (D * D) * (petz Nf A S D i)ᴴ = S * ((Nf i)ᴴ * Nf i) * S := fun i => by
    calc _ = (petz Nf A S D i * D) * (petz Nf A S D i * D)ᴴ := by
          rw [conjTranspose_mul, hD.1.eq]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [h1, conjTranspose_mul, conjTranspose_conjTranspose, hS.1.eq]; simp only [Matrix.mul_assoc]
  simp only [h3]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hN, Matrix.mul_one, hSS]

/-- The commutators with the Kraus matrices. -/
theorem norm_petz_comm_le (hS : S.PosDef) (hSS : S * S = A * Aᴴ) (hD : D.PosDef)
    (hDD : D * D = ∑ i, Nf i * (A * Aᴴ) * (Nf i)ᴴ) (P : Matrix n n ℂ) :
    ‖row fun i => P * (petz Nf A S D i)ᴴ - (petz Nf A S D i)ᴴ * P‖ ≤
      ‖row fun i => P * (D⁻¹ * (Nf i * A)) - D⁻¹ * (Nf i * A) * P‖ +
        ‖Pᴴ * (S⁻¹ * A) - S⁻¹ * A * Pᴴ‖ := by
  set V := S⁻¹ * A with hV
  set Y : κ → Matrix n n ℂ := fun i => D⁻¹ * (Nf i * A) with hY
  have hVu : V ∈ unitary (Matrix n n ℂ) := polar_unitary hS hSS
  have e : (row fun i => P * (petz Nf A S D i)ᴴ - (petz Nf A S D i)ᴴ * P) =
      (row fun i => (P * Y i - Y i * P) * Vᴴ) + row fun i => Y i * (P * Vᴴ - Vᴴ * P) := by
    rw [← map_add]
    congr 1
    funext i
    rw [petz_adj, Pi.add_apply, ← hV]
    change P * (Y i * Vᴴ) - Y i * Vᴴ * P = _
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [e]
  have b1 : ‖Vᴴ‖ ≤ 1 := norm_adj_unitary_le hVu
  have b2 : ‖row Y‖ ≤ 1 := norm_row_le_one (coisometry hD hDD)
  have b3 : ‖P * Vᴴ - Vᴴ * P‖ = ‖Pᴴ * V - V * Pᴴ‖ := by
    have h1 : (P * Vᴴ - Vᴴ * P)ᴴ = -(Pᴴ * V - V * Pᴴ) := by
      rw [conjTranspose_sub, conjTranspose_mul P, conjTranspose_mul Vᴴ, conjTranspose_conjTranspose, neg_sub]
    rw [← l2_opNorm_conjTranspose, h1, norm_neg]
  refine (norm_add_le _ _).trans (add_le_add ((norm_row_mul_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) b1)) ((norm_row_mul_le _ _).trans ?_))
  rw [← b3]
  exact mul_le_of_le_one_left (norm_nonneg _) b2

end Petz

/-! ### From single sites to a region -/

section Region
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {X : κ → Op V q} {Z J : Finset V} {ε : ℝ}

omit [Fintype κ] [DecidableEq κ] in
/-- The average over the Weyl operators, for a row. -/
theorem row_expect [NeZero q] (Z : Finset V) (X : κ → Op V q) : (row fun i => expect Z (X i)) =
    ((q : ℂ) ^ (2 * #Z))⁻¹ • ∑ w : Z → Fin q × Fin q, row fun i => weyl w * X i * (weyl w)ᴴ := by
  rw [← map_sum, ← map_smul]
  congr 1
  funext i
  rw [Pi.smul_apply, Finset.sum_apply, average_weyl]

omit [Fintype V] in
theorem norm_average_le' [NeZero q] {m' n' : Type*} [Fintype m'] [DecidableEq m'] [Fintype n']
    [DecidableEq n'] (Z : Finset V) {f : (Z → Fin q × Fin q) → Matrix m' n' ℂ} (h : ∀ w, ‖f w‖ ≤ ε) :
    ‖((q : ℂ) ^ (2 * #Z))⁻¹ • ∑ w, f w‖ ≤ ε := by
  have hq : (0 : ℝ) < (q : ℝ) ^ (2 * #Z) := pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) _
  have hcard : Fintype.card (Z → Fin q × Fin q) = q ^ (2 * #Z) := by simp [pow_mul, sq]
  have h2 := norm_sum_le_of_le univ fun w _ => h w
  rw [sum_const, card_univ, hcard, nsmul_eq_mul, Nat.cast_pow] at h2
  rw [norm_smul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ hq]
  exact h2

/-- The partial trace is a contraction for the norm of rows. -/
theorem norm_row_expect_le [NeZero q] (Z : Finset V) (X : κ → Op V q) :
    ‖row fun i => expect Z (X i)‖ ≤ ‖row X‖ := by
  rw [row_expect]
  refine norm_average_le' Z fun w => ?_
  have hw := weyl_mem_unitary w
  refine (norm_row_mul_le (fun i => weyl w * X i) _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (norm_adj_unitary_le hw)).trans ?_
  exact (norm_mul_row_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_unitary_le hw))

/-- A row that nearly commutes with the unitaries on `Z` is close to its partial trace over `Z`. -/
theorem norm_row_sub_expect_le [NeZero q]
    (h : ∀ U ∈ unitary (Op V q), SupportedOn Z U → ‖row fun i => U * X i - X i * U‖ ≤ ε) :
    ‖row fun i => X i - expect Z (X i)‖ ≤ ε := by
  have hq : (q : ℂ) ^ (2 * #Z) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hcard : Fintype.card (Z → Fin q × Fin q) = q ^ (2 * #Z) := by simp [pow_mul, sq]
  have e : (row fun i => X i - expect Z (X i)) = ((q : ℂ) ^ (2 * #Z))⁻¹ •
      ∑ w : Z → Fin q × Fin q, row fun i => -((weyl w * X i - X i * weyl w) * (weyl w)ᴴ) := by
    have e1 : (row fun i => X i - expect Z (X i)) = row X - row fun i => expect Z (X i) := by
      rw [← map_sub]; rfl
    have e2 : row X = ((q : ℂ) ^ (2 * #Z))⁻¹ • ∑ _w : Z → Fin q × Fin q, row X := by
      rw [sum_const, card_univ, hcard, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, inv_smul_smul₀ hq]
    rw [e1, row_expect, e2, ← smul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun w _ => ?_
    rw [← map_sub]
    congr 1
    funext i
    rw [Pi.sub_apply, Matrix.sub_mul, Matrix.mul_assoc (X i), unitary_mul_adj (weyl_mem_unitary w),
      Matrix.mul_one, neg_sub]
  rw [e]
  refine norm_average_le' Z fun w => ?_
  have hw := weyl_mem_unitary w
  have e3 : (row fun i => -((weyl w * X i - X i * weyl w) * (weyl w)ᴴ)) =
      -row fun i => (weyl w * X i - X i * weyl w) * (weyl w)ᴴ := by
    rw [← map_neg]; rfl
  rw [e3, norm_neg]
  refine (norm_row_mul_le (fun i => weyl w * X i - X i * weyl w) _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_adj_unitary_le hw)).trans
    (h _ hw (supportedOn_weyl w))

/-- **All sites of a region.** If the row nearly commutes with the unitaries at every site of `J`, it is close
to its partial trace over `J`. -/
theorem norm_row_sub_expect_region_le [NeZero q]
    (h : ∀ x ∈ J, ∀ U ∈ unitary (Op V q), SupportedOn {x} U → ‖row fun i => U * X i - X i * U‖ ≤ ε) :
    ‖row fun i => X i - expect J (X i)‖ ≤ #J * ε := by
  induction J using Finset.induction_on with
  | empty =>
    have e : (row fun i => X i - expect ∅ (X i)) = 0 := by
      rw [← map_zero row]
      congr 1
      funext i
      rw [expect_eq_self (by rw [compl_empty]; exact SupportedOn.univ _), sub_self]; rfl
    rw [e, norm_zero, card_empty, Nat.cast_zero, zero_mul]
  | insert x J hx ih =>
    have h1 := ih fun y hy => h y (mem_insert_of_mem hy)
    have h2 := norm_row_sub_expect_le (h x (mem_insert_self x J))
    have e : (row fun i => X i - expect (insert x J) (X i)) = (row fun i => X i - expect {x} (X i)) +
        row fun i => expect {x} (X i - expect J (X i)) := by
      rw [← map_add]
      congr 1
      funext i
      rw [Pi.add_apply, map_sub, expect_expect, insert_eq]
      abel
    rw [e, card_insert_of_notMem hx]
    refine (norm_add_le _ _).trans ((add_le_add h2 ((norm_row_expect_le _ _).trans h1)).trans ?_)
    push_cast
    linarith

/-- **The channel nearly preserves the operators on `J`.** The Kraus matrices are the adjoints of the
coisometric row `X`. -/
theorem norm_heisenberg_sub_le [NeZero q] (hX : ∑ i, X i * (X i)ᴴ = 1)
    (h : ∀ x ∈ J, ∀ U ∈ unitary (Op V q), SupportedOn {x} U → ‖row fun i => U * X i - X i * U‖ ≤ ε)
    {O : Op V q} (hO : SupportedOn J O) : ‖∑ i, X i * O * (X i)ᴴ - O‖ ≤ 2 * (#J * ε) * ‖O‖ := by
  have h1 := norm_row_sub_expect_region_le h
  set X' : κ → Op V q := fun i => X i - expect J (X i) with hX'
  have c1 : ∀ i, X i * O - O * X i = X' i * O - O * X' i := fun i => by
    have h2 := (supportedOn_expect J (X i)).mul_comm hO disjoint_compl_left
    rw [hX']
    change _ = (X i - expect J (X i)) * O - O * (X i - expect J (X i))
    rw [Matrix.sub_mul, Matrix.mul_sub, h2]; abel
  have e : ∑ i, X i * O * (X i)ᴴ - O = ((row fun i => X' i * O) - row fun i => O * X' i) * (row X)ᴴ := by
    rw [← map_sub, row_mul_adj]
    calc _ = ∑ i, X i * O * (X i)ᴴ - O * ∑ i, X i * (X i)ᴴ := by rw [hX, Matrix.mul_one]
      _ = ∑ i, (X i * O - O * X i) * (X i)ᴴ := by
          rw [Matrix.mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun i _ => by rw [Matrix.sub_mul, Matrix.mul_assoc O]
      _ = _ := sum_congr rfl fun i _ => by rw [c1]; rfl
  have b1 : ‖(row X)ᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact norm_row_le_one hX
  have b2 : ‖(row fun i => X' i * O) - row fun i => O * X' i‖ ≤ 2 * (#J * ε) * ‖O‖ := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_row_mul_le X' O) (norm_mul_row_le O X')).trans ?_)
    have := mul_le_mul_of_nonneg_right h1 (norm_nonneg O)
    linarith
  rw [e]
  refine (l2_opNorm_mul _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) b1).trans b2

end Region

open Reg Registers GibbsMarkov FieldsToPressure

/-! ### Kraus matrices between regions -/

section Compress
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {κ : Type*} [Fintype κ] {C M J : Finset V}

/-- The configurations of the registers in a region. -/
abbrev Wd (A : Finset V) (q : ℕ) := Reg.Part (fun _ : V => Fin q) A

/-- **Kraus matrices from `M` to `C`** for a map with Kraus matrices `T_i` on all registers. The registers off
`M` start in the maximally mixed state, and the registers off `C` are traced out. -/
def compress (C M : Finset V) (T : κ → Op V q) (p : κ × (Wd Cᶜ q × Wd Mᶜ q)) :
    Matrix (Wd C q) (Wd M q) ℂ := fun a b =>
  (((√(Fintype.card (Wd Mᶜ q) : ℝ))⁻¹ : ℝ) : ℂ) *
    T p.1 (glue (R := fun _ : V => Fin q) C (a, p.2.1)) (glue (R := fun _ : V => Fin q) M (b, p.2.2))

omit [NeZero q] in
theorem sqrt_card_sq (M : Finset V) : (((√(Fintype.card (Wd Mᶜ q) : ℝ))⁻¹ : ℝ) : ℂ) *
    (((√(Fintype.card (Wd Mᶜ q) : ℝ))⁻¹ : ℝ) : ℂ) = (Fintype.card (Wd Mᶜ q) : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv,
    Complex.ofReal_natCast]

omit [NeZero q] in
/-- The map with the compressed Kraus matrices. -/
theorem sum_compress (T : κ → Op V q) (X : Op M q) :
    ∑ p, compress C M T p * X * (compress C M T p)ᴴ =
      marg (R := fun _ : V => Fin q) C (∑ i, T i * spread M X * (T i)ᴴ) := by
  ext a a'
  rw [marg_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [Matrix.sum_apply]
  rw [sum_comm (s := (univ : Finset (Wd Cᶜ q)))]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  -- the entry of the product on all registers
  have e1 : (T i * spread M X * (T i)ᴴ) (glue (R := fun _ : V => Fin q) C (a, u))
      (glue (R := fun _ : V => Fin q) C (a', u)) = ∑ v, ∑ b', ∑ b,
        (Fintype.card (Wd Mᶜ q) : ℂ)⁻¹ * (T i (glue (R := fun _ : V => Fin q) C (a, u))
          (glue (R := fun _ : V => Fin q) M (b, v)) * X b b' *
            star (T i (glue (R := fun _ : V => Fin q) C (a', u))
              (glue (R := fun _ : V => Fin q) M (b', v)))) := by
    rw [Matrix.mul_apply, ← (glue (R := fun _ : V => Fin q) M).sum_comp, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun v _ => sum_congr rfl fun b' _ => ?_
    rw [Matrix.mul_apply, ← (glue (R := fun _ : V => Fin q) M).sum_comp, Fintype.sum_prod_type_right,
      sum_mul, sum_eq_single v]
    · rw [sum_mul]
      refine sum_congr rfl fun b _ => ?_
      rw [spread, Matrix.smul_apply, place_glue_apply, if_pos rfl, conjTranspose_apply, smul_eq_mul]
      ring
    · intro v' _ hv
      rw [sum_mul]
      refine sum_eq_zero fun b _ => ?_
      rw [spread, Matrix.smul_apply, place_glue_apply, if_neg hv, smul_zero, mul_zero, zero_mul]
    · intro h; exact absurd (mem_univ v) h
  rw [e1]
  refine sum_congr rfl fun v _ => ?_
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun b' _ => ?_
  rw [Matrix.mul_apply, sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [conjTranspose_apply, compress, compress, star_mul', ← sqrt_card_sq, Complex.star_def,
    Complex.conj_ofReal]
  ring

omit [NeZero q] in
/-- The Gram matrix of the compressed Kraus matrices. -/
theorem sum_compress_gram (T : κ → Op V q) :
    ∑ p, (compress C M T p)ᴴ * compress C M T p = (Fintype.card (Wd Mᶜ q) : ℂ)⁻¹ •
      marg (R := fun _ : V => Fin q) M (∑ i, (T i)ᴴ * T i) := by
  ext b b'
  rw [Matrix.smul_apply, marg_apply, Matrix.sum_apply, Fintype.sum_prod_type, smul_eq_mul, mul_sum]
  simp only [Matrix.sum_apply, mul_sum]
  rw [sum_comm (s := (univ : Finset (Wd Mᶜ q)))]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [Matrix.mul_apply, ← (glue (R := fun _ : V => Fin q) C).sum_comp, Fintype.sum_prod_type_right, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [conjTranspose_apply, conjTranspose_apply, compress, compress, star_mul', ← sqrt_card_sq,
    Complex.star_def, Complex.conj_ofReal]
  ring

theorem compress_kraus {T : κ → Op V q} (h : ∑ i, (T i)ᴴ * T i = 1) :
    ∑ p, (compress C M T p)ᴴ * compress C M T p = 1 := by
  have hc : (Fintype.card (Wd Mᶜ q) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_compress_gram, h, marg_one, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **Preservation of the registers in `J`** for every input, from the estimate for the dual map. -/
theorem compress_keep (hJM : J ⊆ M) (hMC : M ⊆ C) {T : κ → Op V q} {ε : ℝ}
    (h : ∀ O ∈ unitary (Op V q), SupportedOn J O → ‖∑ i, (T i)ᴴ * O * T i - O‖ ≤ ε) {X : Op M q}
    (hX : IsDensity X) :
    trNorm (margSub (R := fun _ : V => Fin q) (hJM.trans hMC)
        (∑ p, compress C M T p * X * (compress C M T p)ᴴ) -
      margSub (R := fun _ : V => Fin q) hJM X) ≤ ε := by
  rw [sum_compress, margSub_marg]
  have e1 : margSub (R := fun _ : V => Fin q) hJM X =
      marg (R := fun _ : V => Fin q) J (spread M X) := by
    rw [← margSub_marg hJM, marg_spread_self]
  rw [e1, ← map_sub]
  refine trNorm_le_of_forall_unitary fun U hU => ?_
  set O := place (R := fun _ : V => Fin q) J U with hO
  have hOu : O ∈ unitary (Op V q) := Unitary.map_mem (place (R := fun _ : V => Fin q) J) hU
  have hOs : SupportedOn J O := supportedOn_place J U
  have hsp : IsDensity (spread M X) := isDensity_spread hX
  set S := spread M X
  have e3 : (∑ i, T i * S * (T i)ᴴ * O).trace = (∑ i, (T i)ᴴ * O * T i * S).trace := by
    rw [trace_sum, trace_sum]
    refine sum_congr rfl fun i _ => ?_
    calc trace (T i * S * (T i)ᴴ * O) = trace (T i * (S * ((T i)ᴴ * O))) := by
          simp only [Matrix.mul_assoc]
      _ = trace (S * ((T i)ᴴ * O) * T i) := trace_mul_comm _ _
      _ = trace (S * ((T i)ᴴ * O * T i)) := by simp only [Matrix.mul_assoc]
      _ = _ := trace_mul_comm _ _
  have e2 : (U * marg (R := fun _ : V => Fin q) J (∑ i, T i * S * (T i)ᴴ - S)).trace =
      ((∑ i, (T i)ᴴ * O * T i - O) * S).trace := by
    rw [trace_mul_comm, trace_marg_mul, ← hO, Matrix.sub_mul, Matrix.sub_mul, trace_sub, trace_sub,
      trace_mul_comm S O, Matrix.sum_mul, Matrix.sum_mul, e3]
  rw [e2]
  refine (norm_trace_mul_le_opNorm_mul_trNorm _ _).trans ?_
  rw [hsp.trNorm_eq, mul_one]
  exact h O hOu hOs

end Compress

/-! ### The Weyl operators as Kraus matrices of the partial trace -/

section Weyl
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {Z M C D₀ : Finset V}

/-- The normalized Weyl operators on `Z`, the Kraus matrices of `expect Z`. -/
def weylKr (Z : Finset V) (w : Z → Fin q × Fin q) : Op V q := ((q : ℂ) ^ #Z)⁻¹ • weyl w

omit [NeZero q] in
theorem supportedOn_weylKr (w : Z → Fin q × Fin q) : SupportedOn Z (weylKr Z w) :=
  (supportedOn_weyl w).smul _

omit [NeZero q] in
theorem weylKr_adj (w : Z → Fin q × Fin q) : (weylKr Z w)ᴴ = ((q : ℂ) ^ #Z)⁻¹ • (weyl w)ᴴ := by
  rw [weylKr, conjTranspose_smul]
  congr 1
  rw [Complex.star_def, map_inv₀, map_pow, Complex.conj_natCast]

omit [NeZero q] in
theorem sum_weylKr (Z : Finset V) (X : Op V q) : ∑ w, weylKr Z w * X * (weylKr Z w)ᴴ = expect Z X := by
  rw [← average_weyl, smul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [weylKr_adj, weylKr, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv, two_mul,
    pow_add]

omit [NeZero q] in
theorem sum_weylKr_one (Z : Finset V) : ∑ w, weylKr Z w * (weylKr (q := q) Z w)ᴴ = 1 := by
  have h := sum_weylKr Z (1 : Op V q)
  simp only [Matrix.mul_one] at h
  rw [h, expect_eq_self (SupportedOn.one _)]

theorem sum_weylKr_gram (Z : Finset V) : ∑ w, (weylKr Z w)ᴴ * weylKr (q := q) Z w = 1 := by
  have hq : (q : ℂ) ^ (2 * #Z) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hcard : Fintype.card (Z → Fin q × Fin q) = q ^ (2 * #Z) := by simp [pow_mul, sq]
  have h : ∀ w : Z → Fin q × Fin q, (weylKr Z w)ᴴ * weylKr Z w = ((q : ℂ) ^ (2 * #Z))⁻¹ • 1 := fun w => by
    rw [weylKr_adj, weylKr, Matrix.smul_mul, Matrix.mul_smul, smul_smul, unitary_adj_mul (weyl_mem_unitary w),
      ← mul_inv, two_mul, pow_add]
  rw [sum_congr rfl fun w _ => h w, sum_const, card_univ, hcard, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow,
    smul_smul, mul_inv_cancel₀ hq, one_smul]

omit [NeZero q] in
theorem weylKr_empty (w : (∅ : Finset V) → Fin q × Fin q) : weylKr ∅ w = 1 := by
  have h : weylAll w = (1 : Op (∅ : Finset V) q) := by
    rw [weylAll, ← productOp_one]
    congr 1
    funext x
    exact absurd x.2 (notMem_empty _)
  rw [weylKr, weyl, h, map_one, card_empty, pow_zero, inv_one, one_smul]

/-! ### Reductions and partial traces -/

theorem spread_marg (M : Finset V) (ρ : Op V q) :
    spread M (marg (R := fun _ : V => Fin q) M ρ) = expect Mᶜ ρ := by
  have hq : (q : ℂ) ^ #Mᶜ ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  rw [expect_compl, spread, marg_eq_smul_restrict, map_smul, smul_smul, card_word, Nat.cast_pow,
    inv_mul_cancel₀ hq, one_smul, place_eq_embed]

omit [NeZero q] in
theorem spread_smul (M : Finset V) (c : ℂ) (X : Op M q) : spread M (c • X) = c • spread M X := by
  rw [spread, spread, map_smul, smul_comm]

/-- The map `averageOut` of Eq. (286) on all registers. -/
theorem place_averageOut (X : Op M q) :
    place (R := fun _ : V => Fin q) M (averageOut (sdiff_subset : M \ D₀ ⊆ M) X) =
      expect D₀ (place (R := fun _ : V => Fin q) M X) := by
  set N := M \ D₀ with hN
  have hNM : N ⊆ M := sdiff_subset
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hs : SupportedOn (M \ D₀) (expect D₀ (place (R := fun _ : V => Fin q) M X)) :=
    (supportedOn_place M X).expect D₀
  have h1 : expect D₀ (place (R := fun _ : V => Fin q) M X) =
      expect Nᶜ (place (R := fun _ : V => Fin q) M X) := by
    rw [← expect_compl_eq_self hs, expect_expect, union_eq_left.mpr]
    intro x hx
    rw [mem_compl, mem_sdiff]
    exact fun h => h.2 hx
  have h2 : spread N (margSub (R := fun _ : V => Fin q) hNM X) = expect Nᶜ (spread M X) := by
    rw [← spread_marg, ← margSub_marg hNM, marg_spread_self]
  have h3 : #Nᶜ = #Mᶜ + #(M \ N) := by
    have h3 := card_compl_add_card N
    have h4 := card_compl_add_card M
    have h5 := card_sdiff_add_card_eq_card hNM
    omega
  rw [h1, averageOut, place_placeSub, map_smul]
  rw [spread, spread, map_smul, card_word, card_word, h3] at h2
  have h4 : ((q ^ #Mᶜ : ℕ) : ℂ) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hq
  have h5 := congrArg (fun Y => ((q ^ #Mᶜ : ℕ) : ℂ) • Y) h2
  dsimp only at h5
  rw [smul_smul, smul_smul, mul_inv_cancel₀ h4, one_smul] at h5
  rw [← h5, card_word]
  congr 1
  push_cast
  rw [pow_add, mul_inv, mul_inv_cancel_left₀ (pow_ne_zero _ hq)]

end Weyl

/-! ### Logarithms -/

section Log
variable {n : Type*} [Fintype n] [DecidableEq n] {A K Z E Ei G U : Matrix n n ℂ} {η ζ c : ℝ}

omit [Fintype n] in
theorem isHermitian_real_smul_one (c : ℝ) : ((c : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]

theorem exp_add_smul_one (G : Matrix n n ℂ) (c : ℝ) :
    NormedSpace.exp (G + (c : ℂ) • (1 : Matrix n n ℂ)) = ((Real.exp c : ℝ) : ℂ) • NormedSpace.exp G := by
  have h1 : Commute G ((c : ℂ) • (1 : Matrix n n ℂ)) := (Commute.one_right _).smul_right _
  have h2 := NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := Matrix n n ℂ) (c : ℂ)
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one] at h2
  rw [Matrix.exp_add_of_commute _ _ h1, ← h2, Matrix.mul_smul, Matrix.mul_one]

theorem exp_unitary_conj (hU : U ∈ unitary (Matrix n n ℂ)) (G : Matrix n n ℂ) :
    NormedSpace.exp (U * G * Uᴴ) = U * NormedSpace.exp G * Uᴴ := by
  have h1 : U⁻¹ = Uᴴ := inv_eq_right_inv (unitary_mul_adj hU)
  have h2 := Matrix.exp_conj U G (isUnit_of_unitary hU)
  rwa [h1] at h2

omit [DecidableEq n] in
theorem isHermitian_unitary_conj (hG : G.IsHermitian) (U : Matrix n n ℂ) : (U * G * Uᴴ).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hG.eq,
    Matrix.mul_assoc]

/-- The norm of a Hermitian matrix from two order bounds. -/
theorem norm_le_of_order (hG : G.IsHermitian) (hc : 0 ≤ c) (h1 : G ≤ (c : ℂ) • 1) (h2 : -G ≤ (c : ℂ) • 1) :
    ‖G‖ ≤ c := by
  refine norm_le_of_quad hG hc fun v => ?_
  have h3 := quad_nonneg (Matrix.le_iff.mp h1) v
  have h4 := quad_nonneg (Matrix.le_iff.mp h2) v
  rw [quad_sub, quad_real_smul, quad_one] at h3 h4
  have h5 : quad (-G) v = -quad G v := by
    have := quad_sub 0 G v
    rw [zero_sub] at this
    rw [this, quad, zero_mulVec, dotProduct_zero, Complex.zero_re, zero_sub]
  rw [h5] at h4
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Averaging a logarithm**, the last step in the proof of Eq. (286). If the density `e^G` changes at most
by a factor `e^c` in both directions under the conjugation by `U`, then `G` nearly commutes with `U`. -/
theorem norm_log_comm_le (hG : G.IsHermitian) (hU : U ∈ unitary (Matrix n n ℂ)) (hc : 0 ≤ c)
    (h1 : U * NormedSpace.exp G * Uᴴ ≤ ((Real.exp c : ℝ) : ℂ) • NormedSpace.exp G)
    (h2 : Uᴴ * NormedSpace.exp G * U ≤ ((Real.exp c : ℝ) : ℂ) • NormedSpace.exp G) :
    ‖G * U - U * G‖ ≤ c := by
  have hGc : (G + (c : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := hG.add (isHermitian_real_smul_one c)
  have k1 : U * G * Uᴴ ≤ G + (c : ℂ) • 1 := le_of_exp_le_exp (isHermitian_unitary_conj hG U) hGc (by
    rw [exp_unitary_conj hU, exp_add_smul_one]; exact h1)
  have k2 : Uᴴ * G * U ≤ G + (c : ℂ) • 1 := by
    have h3 := isHermitian_unitary_conj hG Uᴴ
    have h4 := exp_unitary_conj (unitary_adj hU) G
    rw [conjTranspose_conjTranspose] at h3 h4
    exact le_of_exp_le_exp h3 hGc (by rw [h4, exp_add_smul_one]; exact h2)
  have k3 : G ≤ U * G * Uᴴ + (c : ℂ) • 1 := by
    rw [Matrix.le_iff] at k2 ⊢
    have h3 := k2.mul_mul_conjTranspose_same U
    convert h3 using 1
    have e1 : U * (Uᴴ * G * U) * Uᴴ = G := by
      calc U * (Uᴴ * G * U) * Uᴴ = (U * Uᴴ) * G * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = G := by rw [unitary_mul_adj hU, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.sub_mul, e1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, unitary_mul_adj hU]
  have h3 : ‖G - U * G * Uᴴ‖ ≤ c := by
    refine norm_le_of_order (hG.sub (isHermitian_unitary_conj hG U)) hc ?_ ?_
    · rw [sub_le_iff_le_add']; exact k3
    · rw [neg_sub, sub_le_iff_le_add']; exact k1
  have e : G * U - U * G = (G - U * G * Uᴴ) * U := by
    rw [Matrix.sub_mul]
    congr 1
    calc U * G = U * G * (Uᴴ * U) := by rw [unitary_adj_mul hU, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (norm_unitary_le hU)).trans h3)

/-- **The logarithm of the density of a regular amplitude**, Eq. (276): for `A = Z e^{-K/2} E` with a unitary
`Z` near the identity and an invertible factor `E` near the identity. -/
theorem norm_log_density_le [Nonempty n] (hK : K.IsHermitian) (hA : A = Z * gibbsRoot K * E)
    (hZ : Z ∈ unitary (Matrix n n ℂ)) (hE : E * Ei = 1) (hη : 0 ≤ η) (nE : ‖E‖ ≤ Real.exp η)
    (nEi : ‖Ei‖ ≤ Real.exp η) (nZ : ‖Z - 1‖ ≤ ζ) {τ : Matrix n n ℂ}
    (hτ : τ = (((A * Aᴴ).trace.re⁻¹ : ℝ) : ℂ) • (A * Aᴴ)) (hτh : τ.IsHermitian) :
    ‖hermFn hτh Real.log + K + (Reg.pressure K : ℂ) • 1‖ ≤ 4 * η + 2 * ζ * ‖K‖ := by
  -- the exact density up to a relative error
  have h1 : ∑ _i : Unit, (1 : Matrix n n ℂ) * (1 : Matrix n n ℂ)ᴴ = 1 := by simp
  have hEE : (E * Eᴴ).PosDef :=
    (posSemidef_self_mul_conjTranspose E).posDef_iff_isUnit.mpr
      ((isUnit_of_mul hE).mul (isUnit_adj (isUnit_of_mul hE)))
  set R := hermFn hEE.1 Real.sqrt with hRdef
  have hRR : R * R = E * Eᴴ := hermFn_sqrt_sq hEE.posSemidef
  have hR : R.PosDef := hermFn_posDef hEE.1 fun i => Real.sqrt_pos.mpr (hEE.eigenvalues_pos i)
  have bR : BoundaryTest (fun _ : Unit => (1 : Matrix n n ℂ)) E Ei R R⁻¹ :=
    ⟨hE, by simp [unitalMap, hRR], hR.1, unit_mul_inv hR.isUnit⟩
  obtain ⟨n1, n2⟩ := root_norm_le bR (by simp)
  obtain ⟨J, hJ⟩ := exists_logTest hK hR
  have k1 := hJ.norm_correction_le (Real.one_le_exp hη) (n1.trans nE) (n2.trans nEi)
  rw [Real.log_exp] at k1
  have hS := gibbsRoot_conjTranspose hK
  have e1 : A * Aᴴ = Z * NormedSpace.exp J * Zᴴ := by
    rw [hJ.rel, hRR, hA, conjTranspose_mul, conjTranspose_mul, hS]
    simp only [Matrix.mul_assoc]
  have hZ' := unitary_adj_mul hZ
  have e2 : (A * Aᴴ).trace = (NormedSpace.exp J).trace := by
    rw [e1, trace_mul_comm, ← Matrix.mul_assoc, hZ', Matrix.one_mul]
  set t := (NormedSpace.exp J).trace.re with ht
  have ht0 : 0 < t := (Complex.lt_def.mp (posSemidef_exp hJ.hermJ).trace_pos).1
  have e3 : Reg.pressure (-J) = Real.log t := by
    have h2 : -(-J) = J := neg_neg J
    change Real.log (NormedSpace.exp (-(-J))).trace.re = _
    rw [h2]
  -- the logarithm
  have hL : (Z * J * Zᴴ + ((-Real.log t : ℝ) : ℂ) • (1 : Matrix n n ℂ)).IsHermitian :=
    (isHermitian_unitary_conj hJ.hermJ Z).add (isHermitian_real_smul_one _)
  have e4 : hermFn hτh Real.log = Z * J * Zᴴ + ((-Real.log t : ℝ) : ℂ) • 1 := by
    refine FieldsToPressure.hermFn_log_exp hL hτh ?_
    rw [exp_add_smul_one, exp_unitary_conj hZ, ← e1, hτ, e2, Real.exp_neg, Real.exp_log ht0]
  have k2 := Reg.abs_pressure_sub_le hK hJ.hermJ.neg
  rw [e3, sub_neg_eq_add, add_comm K J] at k2
  have e5 : hermFn hτh Real.log + K + (Reg.pressure K : ℂ) • 1 = Z * (J + K) * Zᴴ +
      ((K * (Z - 1) - (Z - 1) * K) * Zᴴ + ((Reg.pressure K - Real.log t : ℝ) : ℂ) • 1) := by
    have h2 : (K * (Z - 1) - (Z - 1) * K) * Zᴴ = K - Z * K * Zᴴ := by
      have h3 : K * (Z - 1) - (Z - 1) * K = K * Z - Z * K := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
      rw [h3, Matrix.sub_mul, Matrix.mul_assoc K, unitary_mul_adj hZ, Matrix.mul_one]
    rw [e4, h2, Matrix.mul_add, Matrix.add_mul]
    push_cast
    rw [sub_smul, neg_smul]
    abel
  have b0 : ‖Zᴴ‖ ≤ 1 := norm_adj_unitary_le hZ
  have b1 : ‖Z * (J + K) * Zᴴ‖ ≤ 2 * η := (norm_conj_unitary_le hZ _).trans k1
  have b2 : ‖(K * (Z - 1) - (Z - 1) * K) * Zᴴ‖ ≤ 2 * ζ * ‖K‖ := by
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) b0).trans ?_)
    refine (EvoAux.norm_commutator_le _ _).trans ?_
    calc 2 * ‖K‖ * ‖Z - 1‖ ≤ 2 * ‖K‖ * ζ := mul_le_mul_of_nonneg_left nZ (by positivity)
      _ = _ := by ring
  have b3 : ‖((Reg.pressure K - Real.log t : ℝ) : ℂ) • (1 : Matrix n n ℂ)‖ ≤ 2 * η := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) norm_one_matrix_le).trans (k2.trans k1)
  rw [e5]
  refine (norm_add_le _ _).trans ((add_le_add b1 ((norm_add_le _ _).trans (add_le_add b2 b3))).trans ?_)
  linarith

end Log

open LinkedCutAux

/-! ### The reference from an amplitude -/

section Amplitude
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {C M J D₀ B : Finset V}
  {A Z E Ei K S : Op V q} {η ζ ε₁ lam a : ℝ}

theorem restrict_eq_place {Kc : Op C q}
    (hKc : place (R := fun _ : V => Fin q) C Kc = K) : restrict C K = Kc := by
  rw [← hKc, restrict_place]

omit [NeZero q] in
theorem gibbsRoot_place (Kc : Op C q) : gibbsRoot (place (R := fun _ : V => Fin q) C Kc) =
    place (R := fun _ : V => Fin q) C (gibbsRoot Kc) := by
  rw [place_eq_embed, place_eq_embed, gibbsRoot, gibbsRoot, embed_exp, map_smul]

/-- The trace of a density with bounded condition. -/
theorem trace_root_bounds {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℂ} (hS : S.PosDef)
    (h1 : ‖S‖ ≤ Real.exp a) (h2 : ‖S⁻¹‖ ≤ Real.exp a) :
    Fintype.card n * Real.exp (-(2 * a)) ≤ (S * S).trace.re ∧
      (S * S).trace.re ≤ Fintype.card n * Real.exp (2 * a) := by
  have h3 : (S * S).trace.re = ∑ i, hS.1.eigenvalues i * hS.1.eigenvalues i := by
    conv_lhs => rw [← hermFn_eq_spectral hS.1, hermFn_mul, hermFn_trace]
    rw [Complex.re_sum]
    exact sum_congr rfl fun i _ => Complex.ofReal_re _
  have h4 := eig_bounds hS (unit_inv_mul hS.isUnit) h1 h2
  have e1 : Real.exp (-(2 * a)) = Real.exp (-a) * Real.exp (-a) := by rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (2 * a) = Real.exp a * Real.exp a := by rw [← Real.exp_add]; congr 1; ring
  rw [h3, ← card_univ, ← nsmul_eq_mul, ← nsmul_eq_mul]
  constructor
  · refine card_nsmul_le_sum _ _ _ fun i _ => ?_
    rw [e1]
    exact mul_le_mul (h4 i).1 (h4 i).1 (Real.exp_pos _).le (hS.eigenvalues_pos i).le
  · refine sum_le_card_nsmul _ _ _ fun i _ => ?_
    rw [e2]
    exact mul_le_mul (h4 i).2 (h4 i).2 (hS.eigenvalues_pos i).le (Real.exp_pos _).le

omit [NeZero q] in
/-- **The effect of a few sites**, Eq. (289). If `A⁻¹ P A` has norm at most `e^λ`, the partial trace of `A A†`
off the support of `P` changes at most by the factor `e^{2λ}` under the conjugation by `P`. -/
theorem expect_conj_le {P Ai : Op V q} (hi : A * Ai = 1) (hB : SupportedOn Bᶜ P)
    (h : ‖Ai * P * A‖ ≤ Real.exp lam) :
    P * expect B (A * Aᴴ) * Pᴴ ≤ ((Real.exp (2 * lam) : ℝ) : ℂ) • expect B (A * Aᴴ) := by
  have e1 : P * expect B (A * Aᴴ) * Pᴴ = expect B (P * (A * Aᴴ) * Pᴴ) :=
    (expect_mul_mul hB hB.conjTranspose _).symm
  rw [e1, ← map_smul, Matrix.le_iff, ← map_sub]
  refine expect_posSemidef B ?_
  set X := Ai * P * A with hX
  have e2 : P * (A * Aᴴ) * Pᴴ = A * (X * Xᴴ) * Aᴴ := by
    calc P * (A * Aᴴ) * Pᴴ = (A * Ai) * P * (A * Aᴴ) * Pᴴ * (A * Ai)ᴴ := by
          rw [hi, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by rw [hX]; simp only [conjTranspose_mul, Matrix.mul_assoc]
  have h2 : (((Real.exp (2 * lam) : ℝ) : ℂ) • (1 : Op V q) - X * Xᴴ).PosSemidef := by
    refine posSemidef_of_quad ((isHermitian_real_smul_one _).sub (isHermitian_mul_conjTranspose_self X))
      fun v => ?_
    have h3 : quad (X * Xᴴ) v = vnorm (Xᴴ *ᵥ v) ^ 2 := by
      have h4 := quad_gram Xᴴ v
      rwa [conjTranspose_conjTranspose] at h4
    rw [quad_sub, quad_real_smul, quad_one, h3, sub_nonneg]
    have h5 := (vnorm_mulVec_le Xᴴ v).trans
      (mul_le_mul_of_nonneg_right ((l2_opNorm_conjTranspose X).le.trans h) (vnorm_nonneg v))
    calc vnorm (Xᴴ *ᵥ v) ^ 2 ≤ (Real.exp lam * vnorm v) ^ 2 := pow_le_pow_left₀ (vnorm_nonneg _) h5 2
      _ = _ := by rw [mul_pow, two_mul, Real.exp_add, sq (Real.exp lam)]
  have h3 := h2.mul_mul_conjTranspose_same A
  rw [e2]
  convert h3 using 1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]


/-- The normalized reduction of `A A†` to a region. -/
def reduced (B : Finset V) (A : Op V q) : Op B q :=
  (((A * Aᴴ).trace.re⁻¹ : ℝ) : ℂ) • marg (R := fun _ : V => Fin q) B (A * Aᴴ)

omit [NeZero q] in
theorem margSub_reduced (h : M ⊆ C) (A : Op V q) :
    margSub (R := fun _ : V => Fin q) h (reduced C A) = reduced M A := by
  rw [reduced, reduced, map_smul, margSub_marg]

theorem posDef_gram {n : Type*} [Fintype n] [DecidableEq n] {A Ai : Matrix n n ℂ} (hi : A * Ai = 1) :
    (A * Aᴴ).PosDef :=
  (posSemidef_self_mul_conjTranspose A).posDef_iff_isUnit.mpr
    ((isUnit_of_mul hi).mul (isUnit_adj (isUnit_of_mul hi)))

theorem trace_gram_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {A Ai : Matrix n n ℂ}
    (hi : A * Ai = 1) : 0 < (A * Aᴴ).trace.re ∧ ((A * Aᴴ).trace.re : ℂ) = (A * Aᴴ).trace := by
  have h1 := (posDef_gram hi).trace_pos
  exact ⟨(Complex.lt_def.mp h1).1, Complex.ext rfl (Complex.lt_def.mp h1).2⟩

theorem trace_reduced {Ai : Op V q} (hi : A * Ai = 1) (B : Finset V) : (reduced B A).trace = 1 := by
  haveI : Nonempty (Word V q) := ⟨fun _ => 0⟩
  obtain ⟨h1, h2⟩ := trace_gram_pos hi
  rw [reduced, trace_smul, trace_marg, ← h2, smul_eq_mul, Complex.ofReal_re, ← Complex.ofReal_mul,
    inv_mul_cancel₀ h1.ne', Complex.ofReal_one]

/-- The reduction to a region that contains the support, as the density of the restricted amplitude. -/
theorem reduced_eq (sA : SupportedOn C A) : reduced C A =
    (((restrict C A * (restrict C A)ᴴ).trace.re⁻¹ : ℝ) : ℂ) • (restrict C A * (restrict C A)ᴴ) := by
  have hq : (q : ℝ) ^ #Cᶜ ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have h1 : restrict C (A * Aᴴ) = restrict C A * (restrict C A)ᴴ := by
    rw [restrict_mul sA, restrict_conjTranspose]
  have h2 : (A * Aᴴ).trace.re = (q : ℝ) ^ #Cᶜ * (restrict C A * (restrict C A)ᴴ).trace.re := by
    have h3 : (A * Aᴴ).trace = (((q : ℝ) ^ #Cᶜ : ℝ) : ℂ) * (restrict C A * (restrict C A)ᴴ).trace := by
      rw [← h1, ← trace_marg C (A * Aᴴ), marg_eq_smul_restrict, trace_smul, smul_eq_mul]
      push_cast
      rfl
    rw [h3, Complex.re_ofReal_mul]
  rw [reduced, marg_eq_smul_restrict, h1, smul_smul, h2]
  congr 1
  have h3 : (q : ℂ) ^ #Cᶜ = (((q : ℝ) ^ #Cᶜ : ℝ) : ℂ) := by push_cast; rfl
  rw [h3, ← Complex.ofReal_mul]
  congr 1
  rw [mul_inv]
  field_simp

theorem isUnit_restrict_of (sA : SupportedOn C A) {Ai : Op V q} (hi : A * Ai = 1) :
    restrict C A * restrict C Ai = 1 := by
  rw [← restrict_mul sA, hi, restrict_one]

theorem reduced_posDef (sA : SupportedOn C A) {Ai : Op V q} (hi : A * Ai = 1) : (reduced C A).PosDef := by
  have h1 := isUnit_restrict_of sA hi
  haveI : Nonempty (Word C q) := ⟨fun _ => 0⟩
  rw [reduced_eq sA]
  exact posDef_smul_real (posDef_gram h1) (inv_pos.mpr (trace_gram_pos h1).1)

/-- The reduction on all registers. -/
theorem place_reduced (sA : SupportedOn C A) (hMC : M ⊆ C) :
    place (R := fun _ : V => Fin q) M (reduced M A) =
      (((A * Aᴴ).trace.re⁻¹ * (q : ℝ) ^ #Mᶜ : ℝ) : ℂ) • expect (C \ M) (A * Aᴴ) := by
  have hq : (q : ℂ) ^ #Mᶜ ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have h1 : expect Mᶜ (A * Aᴴ) = expect (C \ M) (A * Aᴴ) := by
    have h2 : expect Cᶜ (A * Aᴴ) = A * Aᴴ := expect_compl_eq_self (sA.mul sA.conjTranspose)
    have h3 : C \ M ∪ Cᶜ = Mᶜ := by
      ext x
      rw [mem_compl, mem_union, mem_sdiff, mem_compl]
      have := @hMC x
      tauto
    conv_rhs => rw [← h2]
    rw [expect_expect, h3]
  have h2 := spread_marg M (A * Aᴴ)
  rw [spread, h1, card_word, Nat.cast_pow] at h2
  rw [reduced, map_smul, ← h2, smul_smul]
  congr 1
  push_cast
  rw [mul_assoc, mul_inv_cancel₀ hq, mul_one]


/-- The bounds for the reduction to `M`, in terms of the root `D` of the partial trace. -/
theorem norm_log_reduced_le (sA : SupportedOn C A) {Ai D : Op V q} (hi : A * Ai = 1) (hMC : M ⊆ C)
    (hS : S.PosDef) (hSS : S * S = A * Aᴴ) (hD : D.PosDef) (hDD : D * D = expect (C \ M) (A * Aᴴ))
    (nS : ‖S‖ ≤ Real.exp a) (nSi : ‖S⁻¹‖ ≤ Real.exp a) (nD : ‖D‖ ≤ Real.exp a) (nDi : ‖D⁻¹‖ ≤ Real.exp a)
    (hM : (reduced M A).PosDef) :
    ‖hermFn hM.1 Real.log‖ ≤ 4 * a + #M * Real.log q := by
  haveI : Nonempty (Word V q) := ⟨fun _ => 0⟩
  haveI : Nonempty (Wd M q) := ⟨fun _ => 0⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hq : (0 : ℝ) < q := by linarith
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq1
  set t := (A * Aᴴ).trace.re with ht
  have ht0 : 0 < t := (trace_gram_pos hi).1
  obtain ⟨t1, t2⟩ := trace_root_bounds hS nS nSi
  rw [hSS, ← ht] at t1 t2
  have hcard : (Fintype.card (Word V q) : ℝ) = (q : ℝ) ^ #M * (q : ℝ) ^ #Mᶜ := by
    rw [← pow_add, card_add_card_compl]; simp
  rw [hcard] at t1 t2
  have hQ : 0 < (q : ℝ) ^ #Mᶜ := pow_pos hq _
  have hQ' : (1 : ℝ) ≤ (q : ℝ) ^ #M := one_le_pow₀ hq1
  set c := t⁻¹ * (q : ℝ) ^ #Mᶜ with hc
  have hc0 : 0 < c := by positivity
  have eP : place (R := fun _ : V => Fin q) M (reduced M A) = (c : ℂ) • (D * D) := by
    rw [place_reduced sA hMC, hDD]
  have e2a : Real.exp (2 * a) = Real.exp a * Real.exp a := by rw [← Real.exp_add]; congr 1; ring
  have e4a : Real.exp (4 * a) = Real.exp (2 * a) * Real.exp (2 * a) := by
    rw [← Real.exp_add]; congr 1; ring
  have eM : Real.exp (4 * a + #M * Real.log q) = Real.exp (4 * a) * (q : ℝ) ^ #M := by
    rw [Real.exp_add, ← Real.exp_log hq, ← Real.exp_nat_mul, Real.exp_log hq]
  -- the upper bound
  have b1 : c ≤ Real.exp (2 * a) := by
    rw [hc, inv_mul_le_iff₀ ht0]
    have h1 : (q : ℝ) ^ #Mᶜ * Real.exp (-(2 * a)) ≤ t := by
      refine le_trans ?_ t1
      have : 0 ≤ (q : ℝ) ^ #Mᶜ * Real.exp (-(2 * a)) := by positivity
      nlinarith
    have h2 : Real.exp (-(2 * a)) * Real.exp (2 * a) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc (q : ℝ) ^ #Mᶜ = (q : ℝ) ^ #Mᶜ * (Real.exp (-(2 * a)) * Real.exp (2 * a)) := by rw [h2, mul_one]
      _ = (q : ℝ) ^ #Mᶜ * Real.exp (-(2 * a)) * Real.exp (2 * a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have b2 : c⁻¹ ≤ (q : ℝ) ^ #M * Real.exp (2 * a) := by
    rw [hc, mul_inv, inv_inv, ← div_eq_mul_inv, div_le_iff₀ hQ]
    linarith
  have n1 : ‖reduced M A‖ ≤ Real.exp (4 * a + #M * Real.log q) := by
    rw [← norm_place (A := M), eP, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc0.le, eM, e4a]
    calc c * ‖D * D‖ ≤ Real.exp (2 * a) * Real.exp (2 * a) := by
          refine mul_le_mul b1 ?_ (norm_nonneg _) (Real.exp_pos _).le
          rw [e2a]
          exact (norm_mul_le _ _).trans (mul_le_mul nD nD (norm_nonneg _) (Real.exp_pos _).le)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hQ'
  have n2 : ‖(reduced M A)⁻¹‖ ≤ Real.exp (4 * a + #M * Real.log q) := by
    have e1 : place (R := fun _ : V => Fin q) M (reduced M A)⁻¹ = ((c⁻¹ : ℝ) : ℂ) • (D⁻¹ * D⁻¹) := by
      have h1 : place (R := fun _ : V => Fin q) M (reduced M A) *
          place (R := fun _ : V => Fin q) M (reduced M A)⁻¹ = 1 := by
        rw [← map_mul, unit_mul_inv hM.isUnit, map_one]
      have h2 : place (R := fun _ : V => Fin q) M (reduced M A) * (((c⁻¹ : ℝ) : ℂ) • (D⁻¹ * D⁻¹)) = 1 := by
        rw [eP, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc0.ne',
          Complex.ofReal_one, one_smul]
        calc D * D * (D⁻¹ * D⁻¹) = D * (D * D⁻¹) * D⁻¹ := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [unit_mul_inv hD.isUnit, Matrix.mul_one, unit_mul_inv hD.isUnit]
      rw [← inv_eq_right_inv h1, inv_eq_right_inv h2]
    rw [← norm_place (A := M), e1, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hc0).le,
      eM, e4a]
    calc c⁻¹ * ‖D⁻¹ * D⁻¹‖ ≤ ((q : ℝ) ^ #M * Real.exp (2 * a)) * Real.exp (2 * a) := by
          refine mul_le_mul b2 ?_ (norm_nonneg _) (by positivity)
          rw [e2a]
          exact (norm_mul_le _ _).trans (mul_le_mul nDi nDi (norm_nonneg _) (Real.exp_pos _).le)
      _ = _ := by ring
  have ha : 0 ≤ a := by
    have h1 : (1 : ℝ) ≤ Real.exp a * Real.exp a := by
      have h2 : ‖(1 : Op V q)‖ = 1 := CStarRing.norm_one
      rw [← h2, ← unit_mul_inv hS.isUnit]
      exact (norm_mul_le _ _).trans (mul_le_mul nS nSi (norm_nonneg _) (Real.exp_pos _).le)
    rw [← Real.exp_add] at h1
    linarith [Real.one_le_exp_iff.mp h1]
  refine norm_hermFn_le hM.1 (by positivity) fun i => ?_
  obtain ⟨h3, h4⟩ := eig_bounds hM (unit_inv_mul hM.isUnit) n1 n2 i
  have h5 := hM.eigenvalues_pos i
  rw [abs_le]
  exact ⟨by linarith [(Real.le_log_iff_exp_le h5).mpr h3], (Real.log_le_iff_le_exp h5).mpr h4⟩

/-- **The dependence of the logarithm on a few sites**, Eq. (286). -/
theorem norm_log_sub_averageOut_le (sA : SupportedOn C A) {Ai : Op V q} (hi : A * Ai = 1) (hMC : M ⊆ C)
    (hD₀ : D₀ ⊆ M) (hlam : 0 ≤ lam)
    (cone : ∀ P ∈ unitary (Op V q), SupportedOn D₀ P → ‖Ai * P * A‖ ≤ Real.exp lam)
    (hM : (reduced M A).PosDef) :
    ‖hermFn hM.1 Real.log - averageOut (R := fun _ : V => Fin q) (sdiff_subset : M \ D₀ ⊆ M)
      (hermFn hM.1 Real.log)‖ ≤ 2 * lam := by
  haveI : Nonempty (Word V q) := ⟨fun _ => 0⟩
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have ht0 : 0 < (A * Aᴴ).trace.re := (trace_gram_pos hi).1
  set c := (A * Aᴴ).trace.re⁻¹ * (q : ℝ) ^ #Mᶜ with hc
  have hc0 : 0 ≤ c := by positivity
  set ℓ := hermFn hM.1 Real.log with hℓ
  set G := place (R := fun _ : V => Fin q) M ℓ with hG
  have hGh : G.IsHermitian := by
    rw [IsHermitian, hG, ← place_conjTranspose, (hermFn_isHermitian hM.1 _).eq]
  have eG : NormedSpace.exp G = (c : ℂ) • expect (C \ M) (A * Aᴴ) := by
    rw [hG, place_eq_embed, ← embed_exp, exp_hermFn_log hM, ← place_eq_embed, place_reduced sA hMC]
  have e1 : ‖ℓ - averageOut (R := fun _ : V => Fin q) (sdiff_subset : M \ D₀ ⊆ M) ℓ‖ =
      ‖G - expect D₀ G‖ := by
    rw [← norm_place (A := M), map_sub, place_averageOut]
  rw [e1]
  have hsub : D₀ ⊆ (C \ M)ᶜ := fun x hx => by
    rw [mem_compl, mem_sdiff]
    exact fun h => h.2 (hD₀ hx)
  have key : ∀ P ∈ unitary (Op V q), SupportedOn D₀ P →
      P * NormedSpace.exp G * Pᴴ ≤ ((Real.exp (2 * lam) : ℝ) : ℂ) • NormedSpace.exp G := by
    intro P hP sP
    have h1 := expect_conj_le hi (sP.mono hsub) (cone P hP sP)
    rw [Matrix.le_iff] at h1 ⊢
    have h2 := posSemidef_smul_nonneg h1 hc0
    convert h2 using 1
    rw [eG, smul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_comm]
  refine norm_sub_expect_le fun U hU sU => ?_
  have h2 := key Uᴴ (unitary_adj hU) sU.conjTranspose
  rw [conjTranspose_conjTranspose] at h2
  exact norm_log_comm_le hGh hU (by linarith) (key U hU sU) h2


/-- **The reference density from a regular amplitude** (Section 12.5). The amplitude `A = Z e^{-K/2} E` acts
on the sites in `C`, with a unitary `Z` and a factor `E` near the identity.

* `site` is the polar comparison (287) at the sites of `J`: the polar factors of `A` and of the row
  `[N_a A]_a`, for the partial trace over `C \ M`, nearly commute with the unitaries at one site of `J`.
* `cone` is Eq. (289) for the unitaries on `D₀`.

Then the density `τ = A A† / Tr A A†` on `C` and the Kraus matrices of its recovery channel satisfy
Eqs. (276), (285) and (286). The error in Eq. (276) does not involve `ε₁`. -/
theorem stripReference_of_amplitude (hMC : M ⊆ C) (hJM : J ⊆ M) (hD₀ : D₀ ⊆ M) (hK : K.IsHermitian)
    (hA : A = Z * gibbsRoot K * E) (hZ : Z ∈ unitary (Op V q)) (sA : SupportedOn C A)
    (sZ : SupportedOn C Z) (sE : SupportedOn C E) (hE : E * Ei = 1) (hη : 0 ≤ η)
    (nE : ‖E‖ ≤ Real.exp η) (nEi : ‖Ei‖ ≤ Real.exp η) (nZ : ‖Z - 1‖ ≤ ζ) {Ai : Op V q} (hi : A * Ai = 1)
    (nA : ‖A‖ ≤ Real.exp a) (nAi : ‖Ai‖ ≤ Real.exp a) (hε₁ : 0 ≤ ε₁)
    (site : ∀ x ∈ J, ∀ P ∈ unitary (Op V q), SupportedOn {x} P → ∀ B : Finset V, B = ∅ ∨ B = C \ M →
      ∀ D : Op V q, D.PosDef → D * D = expect B (A * Aᴴ) →
        ‖row fun w : B → Fin q × Fin q => P * (D⁻¹ * (weylKr B w * A)) - D⁻¹ * (weylKr B w * A) * P‖ ≤ ε₁)
    (hlam : 0 ≤ lam)
    (cone : ∀ P ∈ unitary (Op V q), SupportedOn D₀ P → ‖Ai * P * A‖ ≤ Real.exp lam)
    {Kc : Op C q} (hKc : place (R := fun _ : V => Fin q) C Kc = K) :
    ∃ (ℓ : Op C q) (ℓM : Op M q)
      (T : ((C \ M : Finset V) → Fin q × Fin q) × (Wd Cᶜ q × Wd Mᶜ q) → Matrix (Wd C q) (Wd M q) ℂ),
      StripReference (R := fun _ : V => Fin q) hMC hJM D₀ Kc ℓ ℓM T
        (4 * η + 2 * ζ * ‖K‖ + 4 * (#J * ε₁)) (4 * a + #M * Real.log q) (2 * lam + #D₀ * Real.log q) ∧
      ‖ℓ + Kc + (Reg.pressure Kc : ℂ) • 1‖ ≤ 4 * η + 2 * ζ * ‖K‖ := by
  haveI : Nonempty (Word V q) := ⟨fun _ => 0⟩
  haveI : Nonempty (Wd C q) := ⟨fun _ => 0⟩
  haveI : Nonempty (Word C q) := ⟨fun _ => 0⟩
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hζ : 0 ≤ ζ := (norm_nonneg _).trans nZ
  -- the two roots
  obtain ⟨S, hS, bS, eS, -⟩ := exists_root (sum_weylKr_one (q := q) (∅ : Finset V)) hi
  obtain ⟨D, hD, bD, eD, -⟩ := exists_root (sum_weylKr_one (q := q) (C \ M)) hi
  have hKr : ∀ B : Finset V, ∑ w, ((weylKr (q := q) B w)ᴴ)ᴴ * (weylKr B w)ᴴ = 1 := fun B => by
    simp only [conjTranspose_conjTranspose]; exact sum_weylKr_one B
  obtain ⟨m1, m2⟩ := root_norm_le bS (hKr ∅)
  obtain ⟨m3, m4⟩ := root_norm_le bD (hKr (C \ M))
  have hSS : S * S = A * Aᴴ := by
    rw [eS, sum_weylKr, expect_eq_self (by rw [compl_empty]; exact SupportedOn.univ _)]
  have hDD : D * D = expect (C \ M) (A * Aᴴ) := by rw [eD, sum_weylKr]
  set T' := petz (weylKr (C \ M)) A S D with hT'
  have hkr : ∑ i, (T' i)ᴴ * T' i = 1 := petz_kraus hS hSS hD eD
  -- the densities
  have hτ : (reduced C A).PosDef := reduced_posDef sA hi
  have hτM : (margSub (R := fun _ : V => Fin q) hMC (reduced C A)).PosDef :=
    Reg.posDef_margSub (R := fun _ : V => Fin q) hMC hτ
  have hM : (reduced M A).PosDef := by rw [← margSub_reduced hMC]; exact hτM
  have eℓM : hermFn hτM.1 Real.log = hermFn hM.1 Real.log := hermFn_congr _ _ (margSub_reduced hMC A) _
  -- Eq. (276)
  have hlog : ‖hermFn hτ.1 Real.log + Kc + (Reg.pressure Kc : ℂ) • 1‖ ≤ 4 * η + 2 * ζ * ‖K‖ := by
    have h1 : restrict C A = restrict C Z * gibbsRoot Kc * restrict C E := by
      have h2 : gibbsRoot K = place (R := fun _ : V => Fin q) C (gibbsRoot Kc) := by
        rw [← hKc, gibbsRoot_place]
      have h3 : SupportedOn C (gibbsRoot K) := by rw [h2]; exact supportedOn_place C _
      rw [hA, restrict_mul (sZ.mul h3), restrict_mul sZ, h2, restrict_place]
    have hKch : Kc.IsHermitian := by
      rw [← restrict_place Kc, hKc]; exact restrict_isHermitian C hK
    have h2 : restrict C Z ∈ unitary (Op C q) := restrict_unitary sZ hZ
    have h3 : ‖restrict C Z - 1‖ ≤ ζ := by
      rw [← restrict_one (q := q) C, ← map_sub]; exact (norm_restrict_le C _).trans nZ
    have h4 := norm_log_density_le (τ := reduced C A) hKch h1 h2 (isUnit_restrict_of sE hE) hη
      ((norm_restrict_le C E).trans nE) ((norm_restrict_le C Ei).trans nEi) h3 (reduced_eq sA) hτ.1
    have h5 : ‖Kc‖ = ‖K‖ := by rw [← hKc, norm_place]
    rwa [h5] at h4
  refine ⟨hermFn hτ.1 Real.log, hermFn hτM.1 Real.log, compress C M T', StripReference.of_posDef
    (R := fun _ : V => Fin q) (τ := reduced C A) hτ (trace_reduced hi C) hτM (hlog.trans ?_)
    (compress_kraus hkr) ?_ (fun X hX => ?_) ?_ ?_ ?_, hlog⟩
  · have : 0 ≤ 4 * (#J * ε₁) := mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hε₁)
    linarith
  · -- the recovery
    have h1 : spread M (margSub (R := fun _ : V => Fin q) hMC (reduced C A)) =
        (((A * Aᴴ).trace.re⁻¹ : ℝ) : ℂ) • (D * D) := by
      have hq : (q : ℂ) ^ #Mᶜ ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne q))
      rw [margSub_reduced, spread, place_reduced sA hMC, ← hDD, smul_smul, card_word]
      congr 1
      push_cast
      rw [mul_comm, mul_assoc, mul_inv_cancel₀ hq, mul_one]
    rw [sum_compress, h1]
    have h2 : ∑ i, T' i * ((((A * Aᴴ).trace.re⁻¹ : ℝ) : ℂ) • (D * D)) * (T' i)ᴴ =
        (((A * Aᴴ).trace.re⁻¹ : ℝ) : ℂ) • (A * Aᴴ) := by
      rw [← petz_recover (sum_weylKr_gram (q := q) (C \ M)) hS hSS hD, smul_sum]
      exact sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [h2, map_smul]
    rfl
  · -- Eq. (285)
    have hrow : ∑ i, (T' i)ᴴ * ((T' i)ᴴ)ᴴ = 1 := by simpa only [conjTranspose_conjTranspose] using hkr
    refine compress_keep hJM hMC (fun O hO sO => ?_) hX
    have h1 := norm_heisenberg_sub_le (X := fun i => (T' i)ᴴ) (J := J) (ε := 2 * ε₁) hrow
      (fun x hx U hU sU => ?_) sO
    · simp only [conjTranspose_conjTranspose] at h1
      refine h1.trans ?_
      have h2 : ‖O‖ ≤ 1 := norm_unitary_le hO
      have h3 : 0 ≤ 2 * (#J * (2 * ε₁)) :=
        mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two hε₁))
      have h4 : 0 ≤ 4 * η + 2 * ζ * ‖K‖ := by positivity
      have h5 := mul_le_mul_of_nonneg_left h2 h3
      linarith
    · refine (norm_petz_comm_le hS hSS hD eD U).trans ?_
      have h2 := site x hx U hU sU (C \ M) (Or.inr rfl) D hD hDD
      have h3 := site x hx Uᴴ (unitary_adj hU) sU.conjTranspose ∅ (Or.inl rfl) S hS (by
        rw [hSS, expect_eq_self (by rw [compl_empty]; exact SupportedOn.univ _)])
      have h4 := (norm_le_norm_row (fun w : (∅ : Finset V) → Fin q × Fin q =>
        Uᴴ * (S⁻¹ * (weylKr ∅ w * A)) - S⁻¹ * (weylKr ∅ w * A) * Uᴴ)
          (fun x => absurd x.2 (notMem_empty _))).trans h3
      simp only [weylKr_empty, Matrix.one_mul] at h4
      linarith
  · rw [eℓM]
    exact norm_log_reduced_le sA hi hMC hS hSS hD hDD (m1.trans nA) (m2.trans nAi) (m3.trans nA)
      (m4.trans nAi) hM
  · rw [eℓM]
    refine (norm_log_sub_averageOut_le sA hi hMC hD₀ hlam cone hM).trans ?_
    have : 0 ≤ #D₀ * Real.log q := mul_nonneg (Nat.cast_nonneg _) hlq
    linarith
  · rw [sum_const, nsmul_eq_mul, Fintype.card_fin]
    linarith

end Amplitude

end OrdinaryReference
end GibbsDepth
