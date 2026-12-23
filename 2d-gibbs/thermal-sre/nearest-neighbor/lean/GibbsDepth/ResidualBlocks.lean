import GibbsDepth.ResidualGenerator
import GibbsDepth.BlockRegistersAux

/-!
# Circuits for the coefficients of the residual generator

The Taylor coefficients of `ResidualGenerator.lean` have an explicit form. Every stage of the product
formula is a product of exponentials of local operators, and these are sums over eigenvalues. So the
series of one label is an exponential sum with a number of terms that depends only on `q`, on the number
of stages and on the number of sites in the cone.

* `ExpSum S n c M F`: the coefficients of the power series `F` are `(1 / m!) ∑_j z_j^m A_j` with at most
  `n` terms, `|z_j| ≤ M`, and operators `A_j` on `S` of norm at most `c`. This class is closed under sums
  and products.
* `Terms.exists_expSum_residCoeff`, `Terms.exists_expSum_frameCoeff`: the explicit form of the
  coefficients.
* `hasBlock_restrict`: every single coefficient has an exact block of constant cost.
* `hasBlock_table`: any table of scalars with an index of a few digits. `hasBlock_power`: powers of a number,
  with the exponent in a register of digits.
* `ExpSum.hasBlock`, `exists_block_residCoeff`, `exists_block_frameCoeff`: **uniform blocks.** The order
  `m` is given by `D` digits, and one circuit with these digits as inputs realizes the coefficients of all
  orders, divided by the common bound. Its cost is polynomial in `D`.
-/

noncomputable section
open Matrix Finset GibbsDepth.ProductFormula
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase GateBlocks

universe u v

namespace TermLabels

/-! ### Exponential sums -/

section Spectral
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The powers of a Hermitian matrix, in terms of its eigenvalues and of contractions. -/
theorem exists_spectral_sum {A : Matrix n n ℂ} (hA : A.IsHermitian) : ∃ (x : n → ℝ) (P : n → Matrix n n ℂ),
    (∀ i, |x i| ≤ ‖A‖) ∧ (∀ i, ‖P i‖ ≤ 1) ∧ ∀ m : ℕ, A ^ m = ∑ i, (x i : ℂ) ^ m • P i := by
  set φ := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hA.eigenvectorUnitary with hφ
  refine ⟨hA.eigenvalues, fun i => φ (single i i 1), fun i => ?_, fun i => ?_, fun m => ?_⟩
  · have h1 := abs_quad_le A (eigvec hA i)
    rwa [quad_eigvec, vnorm_eigvec, one_pow, mul_one] at h1
  · refine (norm_starAlgHom_le (φ : Matrix n n ℂ →⋆ₐ[ℂ] Matrix n n ℂ) _).trans ?_
    rw [← diagonal_single, l2_opNorm_diagonal, Pi.norm_single, norm_one]
  · have h1 : diagonal (fun i => (hA.eigenvalues i : ℂ) ^ m) =
        ∑ i, (hA.eigenvalues i : ℂ) ^ m • (single i i 1 : Matrix n n ℂ) := by
      ext i j
      rw [Matrix.sum_apply, diagonal_apply]
      simp only [Matrix.smul_apply, single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs with h
      · subst h
        simp
      · refine (sum_eq_zero fun x _ => if_neg fun hx => h (hx.1.symm.trans hx.2)).symm
    conv_lhs => rw [hA.spectral_theorem]
    rw [← map_pow, diagonal_pow, show (RCLike.ofReal ∘ hA.eigenvalues) ^ m =
      fun i => (hA.eigenvalues i : ℂ) ^ m from rfl, h1, map_sum]
    exact sum_congr rfl fun i _ => map_smul φ _ _

end Spectral

section ExpSum
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The coefficients of `F` come from an exponential sum with at most `n` terms, `F = ∑_j exp (s z_j) A_j`,
with rates `|z_j| ≤ M` and with operators `A_j` on `S` of norm at most `c`. -/
def ExpSum (S : Finset V) (n : ℕ) (c M : ℝ) (F : PowerSeries (Op V q)) : Prop :=
  ∃ n' ≤ n, ∃ (z : Fin n' → ℂ) (A : Fin n' → Op V q), (∀ j, ‖z j‖ ≤ M) ∧ (∀ j, ‖A j‖ ≤ c) ∧
    (∀ j, SupportedOn S (A j)) ∧ ∀ m, PowerSeries.coeff m F = ((m.factorial : ℂ)⁻¹) • ∑ j, z j ^ m • A j

namespace ExpSum
variable {S S' : Finset V} {n n' : ℕ} {c c' M M' : ℝ} {F F' : PowerSeries (Op V q)} {A : Op V q}

theorem of_fintype {J : Type*} [Fintype J] {z : J → ℂ} {A : J → Op V q} (hz : ∀ j, ‖z j‖ ≤ M)
    (hA : ∀ j, ‖A j‖ ≤ c) (hS : ∀ j, SupportedOn S (A j))
    (h : ∀ m, PowerSeries.coeff m F = ((m.factorial : ℂ)⁻¹) • ∑ j, z j ^ m • A j) :
    ExpSum S (Fintype.card J) c M F := by
  let e := (Fintype.equivFin J).symm
  refine ⟨_, le_rfl, fun j => z (e j), fun j => A (e j), fun j => hz _, fun j => hA _, fun j => hS _,
    fun m => ?_⟩
  rw [h m, ← e.sum_comp]

theorem mono (h : ExpSum S n c M F) (hS : S ⊆ S') (hn : n ≤ n') (hc : c ≤ c') (hM : M ≤ M') :
    ExpSum S' n' c' M' F := by
  obtain ⟨k, hk, z, A, h1, h2, h3, h4⟩ := h
  exact ⟨k, hk.trans hn, z, A, fun j => (h1 j).trans hM, fun j => (h2 j).trans hc,
    fun j => (h3 j).mono hS, h4⟩

theorem mul (h : ExpSum S n c M F) (h' : ExpSum S n' c' M' F') :
    ExpSum S (n * n') (c * c') (M + M') (F * F') := by
  obtain ⟨k, hk, z, A, h1, h2, h3, h4⟩ := h
  obtain ⟨k', hk', z', A', h1', h2', h3', h4'⟩ := h'
  have hc (hk0 : 0 < k) : 0 ≤ c := (norm_nonneg _).trans (h2 ⟨0, hk0⟩)
  refine (of_fintype (J := Fin k × Fin k') (z := fun j => z j.1 + z' j.2) (A := fun j => A j.1 * A' j.2)
    (fun j => (norm_add_le _ _).trans (add_le_add (h1 _) (h1' _)))
    (fun j => (norm_mul_le _ _).trans (mul_le_mul (h2 _) (h2' _) (norm_nonneg _)
      ((norm_nonneg _).trans (h2 j.1)))) (fun j => (h3 _).mul (h3' _)) fun m => ?_).mono
        Subset.rfl ?_ le_rfl le_rfl
  · have e1 : ∀ j : Fin k × Fin k', (z j.1 + z' j.2) ^ m • (A j.1 * A' j.2) =
        ∑ x ∈ antidiagonal m, ((m.choose x.1 : ℂ) * (z j.1 ^ x.1 * z' j.2 ^ x.2)) •
          (A j.1 * A' j.2) := fun j => by
      rw [(Commute.all _ _).add_pow', sum_smul]
      exact sum_congr rfl fun x _ => by rw [nsmul_eq_mul]
    rw [PowerSeries.coeff_mul, sum_congr rfl fun j _ => e1 j, sum_comm, smul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [mem_antidiagonal] at hx
    rw [h4, h4', smul_mul_smul_comm, ← inv_factorial_mul_choose hx, sum_mul_sum, ← sum_product', smul_sum,
      smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, smul_smul, smul_smul, mul_assoc]
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul hk hk'

theorem add (h : ExpSum S n c M F) (h' : ExpSum S n' c M F') : ExpSum S (n + n') c M (F + F') := by
  obtain ⟨k, hk, z, A, h1, h2, h3, h4⟩ := h
  obtain ⟨k', hk', z', A', h1', h2', h3', h4'⟩ := h'
  refine (of_fintype (J := Fin k ⊕ Fin k') (z := Sum.elim z z') (A := Sum.elim A A') ?_ ?_ ?_
    fun m => ?_).mono Subset.rfl ?_ le_rfl le_rfl
  · rintro (j | j); exacts [h1 j, h1' j]
  · rintro (j | j); exacts [h2 j, h2' j]
  · rintro (j | j); exacts [h3 j, h3' j]
  · rw [map_add, h4, h4', Fintype.sum_sum_type, ← smul_add]
    rfl
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact Nat.add_le_add hk hk'

theorem smul (h : ExpSum S n c M F) (w : ℂ) : ExpSum S n (‖w‖ * c) M (w • F) := by
  obtain ⟨k, hk, z, A, h1, h2, h3, h4⟩ := h
  refine ⟨k, hk, z, fun j => w • A j, h1, fun j => ?_, fun j => (h3 j).smul w, fun m => ?_⟩
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (h2 j) (norm_nonneg w)
  · rw [PowerSeries.coeff_smul, h4, smul_comm, smul_sum]
    exact congrArg _ (sum_congr rfl fun j _ => smul_comm _ _ _)

theorem zero (S : Finset V) (c M : ℝ) : ExpSum S 0 c M (0 : PowerSeries (Op V q)) :=
  ⟨0, le_rfl, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun m => by simp⟩

theorem const (hS : SupportedOn S A) (hM : 0 ≤ M) : ExpSum S 1 ‖A‖ M (PowerSeries.C A) := by
  refine ⟨1, le_rfl, fun _ => 0, fun _ => A, fun _ => by rwa [norm_zero], fun _ => le_rfl, fun _ => hS,
    fun m => ?_⟩
  rw [PowerSeries.coeff_C]
  split_ifs with h
  · subst h; simp
  · simp [h]

/-- **The exponential of a local Hermitian operator** has at most `q ^ #S` terms. -/
theorem expS (hS : SupportedOn S A) (hA : A.IsHermitian) (w : ℂ) :
    ExpSum S (q ^ #S) 1 (‖w‖ * ‖A‖) (expS (w • A)) := by
  have hM : (restrict S A).IsHermitian := by
    ext i j
    rw [conjTranspose_apply, restrict_apply, restrict_apply, star_mul', star_sum]
    congr 1
    · simp
    · exact sum_congr rfl fun x _ => hA.apply _ _
  obtain ⟨x, P, h1, h2, h3⟩ := exists_spectral_sum hM
  refine (of_fintype (z := fun i => w * x i) (A := fun i => embed S (P i)) (fun i => ?_)
    (fun i => (norm_embed_le _).trans (h2 i)) (fun i => supportedOn_embed S _) fun m => ?_).mono Subset.rfl
    (by simp) le_rfl le_rfl
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((h1 i).trans (norm_restrict_le S A)) (norm_nonneg w)
  · rw [coeff_expS]
    congr 1
    rw [smul_pow]
    conv_lhs => rw [← embed_restrict hS]
    rw [← map_pow, h3, map_sum, smul_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_smul, mul_pow]

theorem sub (h : ExpSum S n c M F) (h' : ExpSum S n' c M F') : ExpSum S (n + n') c M (F - F') := by
  have h1 := h'.smul (-1)
  rw [norm_neg, norm_one, one_mul, neg_one_smul] at h1
  rw [sub_eq_add_neg]
  exact h.add h1

end ExpSum
end ExpSum

/-! ### The explicit form of the coefficients -/

section Explicit
variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {q Λ : ℕ} {G : TermLabels V ι Λ}
  {h : ι → Op V q} {b : ℝ} {l : Stages Λ} {Z : Finset V} {A : Op V q} {i : ι} {n N : ℕ} {c M : ℝ}
  {F : PowerSeries (Op V q)}

theorem Terms.expSum_conjS (hh : G.Terms h b) (hb : 0 ≤ b) (hq : 1 ≤ q) (hF : ExpSum Z n c M F)
    (hN : #(G.reach l Z) ≤ N) :
    ExpSum (G.reach l Z) (n * q ^ (2 * N * l.length)) c (M + 2 * l.total * N * b) (G.conjS h l Z F) := by
  induction l generalizing Z F M n with
  | nil => simpa [conjS] using hF
  | cons f l ih =>
    have hw : ‖Complex.I * f.2‖ = |f.2| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h0 : #(G.grow f.1 Z) ≤ N := (card_le_card (subset_reach l _)).trans hN
    have h1 : ‖G.layerAt h f.1 Z‖ ≤ N * b := (hh.norm_layerAt_le f.1 Z).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card (subset_grow f.1 Z)).trans h0) hb)
    have h2 (w : ℂ) (hw : ‖w‖ = |f.2|) :
        ExpSum (G.grow f.1 Z) (q ^ N) 1 (|f.2| * (N * b)) (expS (w • G.layerAt h f.1 Z)) := by
      refine (ExpSum.expS (hh.supportedOn_layerAt f.1 Z) (hh.isHermitian_layerAt f.1 Z) w).mono Subset.rfl
        (Nat.pow_le_pow_right hq h0) le_rfl ?_
      rw [hw]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h3 := ((h2 (-(Complex.I * f.2)) ((norm_neg _).trans hw)).mul
      (hF.mono (subset_grow f.1 Z) le_rfl le_rfl le_rfl)).mul (h2 _ hw)
    rw [one_mul, mul_one, neg_smul] at h3
    refine (ih h3 hN).mono Subset.rfl (le_of_eq ?_) le_rfl (le_of_eq ?_)
    · rw [List.length_cons]
      ring
    · rw [Stages.total_cons]
      ring

theorem Terms.expSum_stageS (hh : G.Terms h b) (hb : 0 ≤ b) (hq : 1 ≤ q) (hN : #(G.reach l (G.supp i)) ≤ N) :
    ExpSum (G.reach l (G.supp i)) (l.length * q ^ (2 * N * l.length)) (l.total * ‖h i‖) (2 * l.total * N * b)
      (G.stageS h l i) := by
  induction l with
  | nil => simpa [stageS] using ExpSum.zero (q := q) (G.supp i) 0 0
  | cons f l ih =>
    have h1 : #(G.reach l (G.supp i)) ≤ N := (card_le_card (reach_subset_reach_cons f l _)).trans hN
    have ht := Stages.total_nonneg l
    have hf := abs_nonneg f.2
    have h2 : 2 * Stages.total l * N * b ≤ 2 * Stages.total (f :: l) * N * b := by
      rw [Stages.total_cons]
      gcongr
      linarith
    have h3 : q ^ (2 * N * l.length) ≤ q ^ (2 * N * (f :: l).length) :=
      Nat.pow_le_pow_right hq (Nat.mul_le_mul_left _ (by rw [List.length_cons]; omega))
    have h4 := (ih h1).mono (reach_subset_reach_cons f l _) (Nat.mul_le_mul_left _ h3)
      (c' := Stages.total (f :: l) * ‖h i‖) (by
        rw [Stages.total_cons]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) h2
    have h5 : ExpSum (G.reach (f :: l) (G.supp i)) (q ^ (2 * N * (f :: l).length))
        (Stages.total (f :: l) * ‖h i‖) (2 * Stages.total (f :: l) * N * b)
        (if G.color i = f.1 then (f.2 : ℂ) • G.conjS h l (G.supp i) (PowerSeries.C (h i)) else 0) := by
      split_ifs
      · refine ((hh.expSum_conjS hb hq (ExpSum.const (hh.support i) le_rfl) h1).smul (f.2 : ℂ)).mono
          (reach_subset_reach_cons f l _) (by rwa [one_mul]) ?_ (by rwa [zero_add])
        rw [Complex.norm_real, Real.norm_eq_abs, Stages.total_cons]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      · exact (ExpSum.zero _ _ _).mono Subset.rfl (Nat.zero_le _) le_rfl le_rfl
    refine (h5.add h4).mono Subset.rfl (le_of_eq ?_) le_rfl le_rfl
    rw [List.length_cons]
    ring

theorem Terms.expSum_resid (hh : G.Terms h b) (hb : 0 ≤ b) (hq : 1 ≤ q) (hN : #(G.reach l (G.supp i)) ≤ N) :
    ExpSum (G.reach l (G.supp i)) ((l.length + 1) * q ^ (2 * N * l.length)) (‖h i‖ * (1 + l.total))
      (2 * l.total * N * b) (G.conjS h l (G.supp i) (PowerSeries.C (h i)) - G.stageS h l i) := by
  have ht := l.total_nonneg
  have hn := norm_nonneg (h i)
  have h1 := (hh.expSum_conjS hb hq (ExpSum.const (hh.support i) le_rfl) hN).mono Subset.rfl le_rfl
    (c' := ‖h i‖ * (1 + l.total)) (by nlinarith) (le_of_eq (zero_add _))
  have h2 := (hh.expSum_stageS hb hq hN).mono Subset.rfl le_rfl
    (c' := ‖h i‖ * (1 + l.total)) (by nlinarith) le_rfl
  refine (h1.sub h2).mono Subset.rfl (le_of_eq ?_) le_rfl le_rfl
  ring

/-- **The explicit form of the residual generator.** The coefficients come from an exponential sum with a
bounded number of terms, `R_i^[m] = (1 / m!) ∑_j z_j^m A_j`. The local operators `A_j` do not depend on the
order `m`. -/
theorem Terms.exists_expSum_residCoeff (hh : G.Terms h b) (hb : 0 ≤ b) (hq : 1 ≤ q) (l : Stages Λ) (i : ι)
    (hN : #(G.reach l (G.supp i)) ≤ N) :
    ∃ n ≤ (l.length + 1) * q ^ (2 * N * l.length), ∃ (z : Fin n → ℂ) (A : Fin n → Op V q),
      (∀ j, ‖z j‖ ≤ 2 * l.total * N * b) ∧ (∀ j, ‖A j‖ ≤ ‖h i‖ * (1 + l.total)) ∧
      (∀ j, SupportedOn (G.reach l (G.supp i)) (A j)) ∧
      ∀ m, G.residCoeff h l i m = ((m.factorial : ℂ)⁻¹) • ∑ j, z j ^ m • A j :=
  hh.expSum_resid hb hq hN

/-- The explicit form of the Taylor coefficients of `S(s)† A S(s)`. -/
theorem Terms.exists_expSum_frameCoeff (hh : G.Terms h b) (hb : 0 ≤ b) (hq : 1 ≤ q) (l : Stages Λ)
    (hA : SupportedOn Z A) (hN : #(G.reach l Z) ≤ N) :
    ∃ n ≤ q ^ (2 * N * l.length), ∃ (z : Fin n → ℂ) (B : Fin n → Op V q),
      (∀ j, ‖z j‖ ≤ 2 * l.total * N * b) ∧ (∀ j, ‖B j‖ ≤ ‖A‖) ∧ (∀ j, SupportedOn (G.reach l Z) (B j)) ∧
      ∀ m, G.frameCoeff h l Z A m = ((m.factorial : ℂ)⁻¹) • ∑ j, z j ^ m • B j :=
  (hh.expSum_conjS hb hq (ExpSum.const hA le_rfl) hN).mono Subset.rfl (le_of_eq (one_mul _)) le_rfl
    (le_of_eq (zero_add _))

end Explicit

/-! ### Uniform blocks -/

section Blocks
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- An operator on few spins has an exact block at the scale of its norm, as an operator on any larger
region. -/
theorem hasBlock_restrict (hq : 2 ≤ q) {S₀ S : Finset V} (hS : S₀ ⊆ S) {A : Op V q} (hA : SupportedOn S₀ A)
    {N : ℕ} (hN : #S₀ ≤ N) {α : ℝ} (hα : 0 < α) (h : ‖A‖ ≤ α) :
    HasBlock (synthDepth q (N + 1)) 1 α (restrict S A) := by
  have h1 := HasBlock.of_norm_le hq (SupportedOn.univ (restrict S₀ A)) hα ((norm_restrict_le S₀ A).trans h)
  rw [card_univ, Fintype.card_coe] at h1
  rw [restrict_of_subset hS hA]
  exact (h1.mono (synthDepth_mono (Nat.add_le_add_right hN 1)) le_rfl).extend _

omit [NeZero q] in
/-- Scalars that are chosen by a register. -/
theorem choice_smul_one {B : Type*} [Fintype B] [DecidableEq B] (f : Word B q → ℂ) :
    (choice fun b => f b • (1 : Op V q)) = extendOp (Function.Embedding.inr : B ↪ V ⊕ B) (diagonal f) := by
  refine (choice_ext fun x x' b b' => ?_).symm
  rw [extendOp_apply, diagonal_apply, Matrix.smul_apply, one_apply]
  have e : AgreeOff (univ.map (Function.Embedding.inr : B ↪ V ⊕ B))
      (Sum.elim x b : Word (V ⊕ B) q) (Sum.elim x' b') ↔ x = x' := by
    refine ⟨fun h => funext fun y => h (Sum.inl y) (by simp), fun h y hy => ?_⟩
    rcases y with y | y
    · exact congrFun h y
    · exact absurd (mem_map_of_mem _ (mem_univ y)) hy
  by_cases h : x = x'
  · rw [if_pos (e.mpr h), if_pos h, smul_eq_mul, mul_one]
    rfl
  · rw [if_neg (fun hx => h (e.mp hx)), if_neg h, smul_zero, ite_self]

/-- **Tables.** Any scalar of modulus at most one that depends only on the digits `e` of a register has an
exact block. The cost is a power of the number of the entries of the table. The size of the register does not
enter. -/
theorem hasBlock_table (hq : 2 ≤ q) {B B' : Type*} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    (e : B' ↪ B) {f : Word B' q → ℂ} (hf : ∀ a, ‖f a‖ ≤ 1) : HasBlock (synthDepth q (Fintype.card B' + 1)) 1 1
      (choice fun b : Word B q => f (fun x => b (e x)) • (1 : Op V q)) := by
  have h1 := HasBlock.of_norm_le hq (SupportedOn.univ (diagonal f : Op B' q)) one_pos (by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hf)
  rw [card_univ] at h1
  have h2 := (h1.extend (Function.Embedding.inr : B' ↪ V ⊕ B')).extend
    ((Function.Embedding.refl V).sumMap e)
  rwa [← choice_smul_one, ← choice_comp] at h2

/-- The scalar `z ^ v(b_t)` that is chosen by the digit `t`. -/
theorem hasBlock_digit (hq : 2 ≤ q) {D : ℕ} (t : Fin D) (v : Fin q → ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasBlock (synthDepth q 2) 1 1 (choice fun b : Word (Fin D) q => z ^ v (b t) • (1 : Op V q)) :=
  hasBlock_table (V := V) hq (⟨fun _ => t, fun _ _ _ => rfl⟩ : Unit ↪ Fin D) (f := fun a => z ^ v (a ()))
    fun a => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg z) hz

/-- **Powers with the exponent in a register.** The exponent is the sum of the values of `D` digits. -/
theorem hasBlock_power (hq : 2 ≤ q) {D : ℕ} (v : Fin D → Fin q → ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasBlock (D * synthDepth q 2) D 1
      (choice fun b : Word (Fin D) q => z ^ (∑ t, v t (b t)) • (1 : Op V q)) := by
  have h1 := HasBlock.list_prod (l := List.finRange D) (D := fun _ => synthDepth q 2) (W := fun _ => 1)
    (β := fun _ => 1) fun t _ => hasBlock_digit (V := V) hq t (v t) hz
  have h2 (l : List (Fin D)) :
      (l.map fun t => choice fun b : Word (Fin D) q => z ^ v t (b t) • (1 : Op V q)).prod =
      choice fun b : Word (Fin D) q => z ^ (l.map fun t => v t (b t)).sum • (1 : Op V q) := by
    induction l with
    | nil => simp [choice_one]
    | cons t l ih =>
      rw [List.map_cons, List.prod_cons, ih, choice_mul]
      congr 1
      funext b
      rw [List.map_cons, List.sum_cons, pow_add, smul_mul_smul_comm, Matrix.one_mul]
  rw [h2] at h1
  simp only [← Fin.sum_univ_def, List.map_const', List.prod_replicate, List.sum_replicate,
    List.length_finRange, one_pow, smul_eq_mul, mul_one] at h1
  exact h1

/-- The cost of the uniform block for an exponential sum with `n` terms on `N` spins, for one digit. -/
def expSumCost (q n N : ℕ) : ℕ := 2 * synthDepth q (n + 2) +
  n * (synthDepth q (N + 1) + synthDepth q 2) * ((N + 2) * synthDepth q (n + 4)) + (n + 3)

omit [NeZero q] in
theorem expSumCost_bounds {k n N N₀ D : ℕ} (hk : k ≤ n) (hN : N₀ ≤ N) :
    sumDepth q (n + 2) (N₀ + D + (1 + D)) (k * (synthDepth q (N + 1) + D * synthDepth q 2)) ≤
      expSumCost q n N * (D + 1) ^ 2 ∧ 1 + D + (n + 2) ≤ expSumCost q n N * (D + 1) := by
  constructor
  · rw [sumDepth, expSumCost]
    set s₁ := synthDepth q (n + 2)
    set s₂ := synthDepth q (N + 1)
    set s₃ := synthDepth q 2
    set s₄ := synthDepth q (n + 4) with h4
    have h1 : k * (s₂ + D * s₃) ≤ n * (s₂ + s₃) * (D + 1) := by
      rw [mul_assoc]
      refine Nat.mul_le_mul hk ?_
      calc s₂ + D * s₃ ≤ s₂ + D * s₃ + (D * s₂ + s₃) := Nat.le_add_right _ _
        _ = _ := by ring
    have h2 : N₀ + D + (1 + D) + 1 ≤ (N + 2) * (D + 1) := by nlinarith
    have h3 : 1 ≤ (D + 1) ^ 2 := Nat.one_le_pow _ _ D.succ_pos
    calc 2 * s₁ + k * (s₂ + D * s₃) * ((N₀ + D + (1 + D) + 1) * s₄)
        ≤ 2 * s₁ * (D + 1) ^ 2 + n * (s₂ + s₃) * (D + 1) * ((N + 2) * (D + 1) * s₄) :=
          Nat.add_le_add (Nat.le_mul_of_pos_right _ h3) (Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h2))
      _ = (2 * s₁ + n * (s₂ + s₃) * ((N + 2) * s₄)) * (D + 1) ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · calc 1 + D + (n + 2) ≤ (n + 3) * (D + 1) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

/-- **Uniform blocks for the coefficients of an exponential sum.** The order `m` is the sum of the values of
`D` digits. One circuit on the spins of `S` and on these digits has the matrix elements `m! / (C₀ C₁ ^ m)`
times the coefficient of order `m`, for all values of the digits. Its cost is polynomial in the number of the
digits. -/
theorem ExpSum.hasBlock (hq : 2 ≤ q) {S₀ S : Finset V} {n N : ℕ} {c M C₀ C₁ : ℝ} {F : PowerSeries (Op V q)}
    (h : ExpSum S₀ n c M F) (hS : S₀ ⊆ S) (hN : #S₀ ≤ N) (hC₀ : 0 < C₀) (hc : (n + 1) * c ≤ C₀) (hC₁ : 0 < C₁)
    (hM : M ≤ C₁) {D : ℕ} (v : Fin D → Fin q → ℕ) :
    HasBlock (expSumCost q n N * (D + 1) ^ 2) (expSumCost q n N * (D + 1)) 1
      (choice fun a : Word (Fin D) q =>
        (((∑ t, v t (a t)).factorial : ℂ) / ((C₀ : ℂ) * (C₁ : ℂ) ^ (∑ t, v t (a t)))) •
          restrict S (PowerSeries.coeff (∑ t, v t (a t)) F)) := by
  obtain ⟨k, hk, z, A, h1, h2, h3, h4⟩ := h
  have hC₀' : (C₀ : ℂ) ≠ 0 := by exact_mod_cast hC₀.ne'
  have hC₁' : (C₁ : ℂ) ≠ 0 := by exact_mod_cast hC₁.ne'
  have hn : (0 : ℝ) < n + 1 := by positivity
  set B : Fin k → Op S₀ q := fun j => (C₀ : ℂ)⁻¹ • restrict S₀ (A j) with hB
  have hB1 (j : Fin k) : ‖B j‖ ≤ ((n : ℝ) + 1)⁻¹ := by
    rw [hB, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hC₀.le, inv_mul_le_iff₀ hC₀]
    refine ((norm_restrict_le S₀ (A j)).trans (h2 j)).trans ?_
    rw [le_mul_inv_iff₀ hn, mul_comm]
    exact hc
  have hz (j : Fin k) : ‖z j / C₁‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hC₁.le, div_le_one hC₁]
    exact (h1 j).trans hM
  have hT (j : Fin k) : HasBlock (synthDepth q (N + 1) + D * synthDepth q 2) (1 + D) ((n : ℝ) + 1)⁻¹
      ((choice fun _ : Word (Fin D) q => B j) *
        choice fun a : Word (Fin D) q => (z j / C₁) ^ (∑ t, v t (a t)) • (1 : Op S₀ q)) := by
    have h5 := HasBlock.of_norm_le hq (SupportedOn.univ (B j)) (inv_pos.mpr hn) (hB1 j)
    rw [card_univ, Fintype.card_coe] at h5
    have h6 := ((h5.mono (synthDepth_mono (Nat.add_le_add_right hN 1)) le_rfl).extend
      (Function.Embedding.inl : S₀ ↪ S₀ ⊕ Fin D)).mul (hasBlock_power (V := S₀) hq v (hz j))
    rwa [mul_one, ← choice_const] at h6
  have hsum := HasBlock.sum hq hT (c := fun _ => 1) one_pos (by
    rw [sum_const, card_univ, Fintype.card_fin, norm_one, one_mul, nsmul_eq_mul, ← div_eq_mul_inv,
      div_le_one hn]
    exact_mod_cast hk.trans (Nat.le_succ n)) (m := n + 2) (by
      rw [Fintype.card_fin]
      exact (Nat.add_le_add_right hk 2).trans Nat.lt_two_pow_self.le)
  have hval : ∑ j, (1 : ℂ) • ((choice fun _ : Word (Fin D) q => B j) *
      choice fun a : Word (Fin D) q => (z j / C₁) ^ (∑ t, v t (a t)) • (1 : Op S₀ q)) =
      choice fun a : Word (Fin D) q =>
        (((∑ t, v t (a t)).factorial : ℂ) / ((C₀ : ℂ) * (C₁ : ℂ) ^ (∑ t, v t (a t)))) •
          restrict S₀ (PowerSeries.coeff (∑ t, v t (a t)) F) := by
    simp only [one_smul, choice_mul]
    rw [choice_sum]
    congr 1
    funext a
    set m := ∑ t, v t (a t)
    have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    rw [h4 m, map_smul, map_sum, smul_smul, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [hB, Matrix.mul_smul, Matrix.mul_one, map_smul, smul_smul, smul_smul, div_pow]
    congr 1
    field_simp
  rw [hval] at hsum
  have hsup (m : ℕ) : SupportedOn S₀ (PowerSeries.coeff m F) := by
    rw [h4]
    exact (SupportedOn.sum fun j _ => (h3 j).smul _).smul _
  have hext := hsum.extend ((incl hS).sumMap (Function.Embedding.refl (Fin D)))
  rw [← choice_extendOp] at hext
  simp only [map_smul, ← restrict_of_subset hS (hsup _)] at hext
  have hcost := expSumCost_bounds (q := q) (D := D) hk hN
  refine hext.mono ?_ hcost.2
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Fintype.card_sum, Fintype.card_coe,
    Fintype.card_fin]
  exact hcost.1

/-! ### Circuits for the coefficients -/

/-- **Uniform blocks for the residual generator.** The constant `C` depends only on `q`, on the number of
colours, on the order and on the bound `N` for the number of sites in the cones. For every label `i` one
circuit on the spins of `S` and on `D` digits has the matrix elements `m! / (α ρ ^ m)` times `R_i^[m]`, where
`m` is the sum of the values of the digits. Any normalization `α, ρ ≥ C (1 + b)` is possible, and the cost is
polynomial in the number of the digits. For `m ≥ 2 k + 2` the operator is `resid`, see `resid_of_le`. -/
theorem exists_block_residCoeff (q : ℕ) [NeZero q] (hq : 2 ≤ q) (Λ k N : ℕ) : ∃ C : ℕ, 1 ≤ C ∧
    ∀ {V : Type u} {ι : Type v} [Fintype V] [DecidableEq V] [Fintype ι] (G : TermLabels V ι Λ)
      {h : ι → Op V q} {b : ℝ}, G.Terms h b → 0 ≤ b →
    ∀ i, #(G.reach (suzuki Λ k) (G.supp i)) ≤ N → ∀ S, G.reach (suzuki Λ k) (G.supp i) ⊆ S →
    ∀ α ρ : ℝ, C * (1 + b) ≤ α → C * (1 + b) ≤ ρ → ∀ (D : ℕ) (v : Fin D → Fin q → ℕ),
    HasBlock (C * (D + 1) ^ 2) (C * (D + 1)) 1 (choice fun a : Word (Fin D) q =>
      (((∑ t, v t (a t)).factorial : ℂ) / ((α : ℂ) * (ρ : ℂ) ^ (∑ t, v t (a t)))) •
        restrict S (G.residCoeff h (suzuki Λ k) i (∑ t, v t (a t)))) := by
  set l := suzuki Λ k with hl
  set n := (l.length + 1) * q ^ (2 * N * l.length) with hn
  have ht := l.total_nonneg
  refine ⟨expSumCost q n N + ⌈((n : ℝ) + 1) * (1 + l.total)⌉₊ + ⌈2 * l.total * N⌉₊, ?_, ?_⟩
  · have : 1 ≤ expSumCost q n N := by rw [expSumCost]; omega
    omega
  intro V ι _ _ _ G h b hh hb i hN S hS α ρ hα hρ D v
  have h1 : ExpSum (G.reach l (G.supp i)) n (b * (1 + l.total)) (2 * l.total * N * b)
      (G.conjS h l (G.supp i) (PowerSeries.C (h i)) - G.stageS h l i) := by
    rcases (G.supp i).eq_empty_or_nonempty with h0 | h0
    · have h2 : G.conjS h l (G.supp i) (PowerSeries.C (h i)) - G.stageS h l i = 0 := by
        ext1 m
        rw [map_zero]
        exact residCoeff_of_supp_empty h0 k m
      rw [h2]
      exact (ExpSum.zero _ _ _).mono Subset.rfl (Nat.zero_le _) le_rfl le_rfl
    · exact (hh.expSum_resid hb (NeZero.one_le) hN).mono Subset.rfl le_rfl
        (mul_le_mul_of_nonneg_right (hh.norm_le h0) (by positivity)) le_rfl
  have hc1 := Nat.le_ceil (((n : ℝ) + 1) * (1 + l.total))
  have hc2 := Nat.le_ceil (2 * l.total * N)
  have hc0 : (1 : ℝ) ≤ expSumCost q n N := by
    exact_mod_cast (by rw [expSumCost]; omega : 1 ≤ expSumCost q n N)
  push_cast at hα hρ
  have hb1 : 0 ≤ 1 + b := by linarith
  have hx1 : (0 : ℝ) ≤ ⌈((n : ℝ) + 1) * (1 + l.total)⌉₊ := Nat.cast_nonneg _
  have hx2 : (0 : ℝ) ≤ ⌈2 * l.total * N⌉₊ := Nat.cast_nonneg _
  have hα0 : 0 < α := lt_of_lt_of_le (by nlinarith) hα
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by nlinarith) hρ
  have h2 := h1.hasBlock hq hS hN hα0 ?_ hρ0 ?_ v
  · exact h2.mono (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
  · refine le_trans ?_ hα
    calc ((n : ℝ) + 1) * (b * (1 + l.total)) = ((n : ℝ) + 1) * (1 + l.total) * b := by ring
      _ ≤ ⌈((n : ℝ) + 1) * (1 + l.total)⌉₊ * (1 + b) := mul_le_mul hc1 (by linarith) hb hx1
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hb1
  · refine le_trans ?_ hρ
    calc 2 * l.total * N * b ≤ ⌈2 * l.total * N⌉₊ * (1 + b) := mul_le_mul hc2 (by linarith) hb hx2
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hb1

/-- **Uniform blocks for the Taylor coefficients of `S(s)† A S(s)`**, for an operator `A` on `Z`. The
normalization is `m! / (α ρ ^ m)` with any `α ≥ C ‖A‖` and `ρ ≥ C (1 + b)`. -/
theorem exists_block_frameCoeff (q : ℕ) [NeZero q] (hq : 2 ≤ q) (Λ k N : ℕ) : ∃ C : ℕ, 1 ≤ C ∧
    ∀ {V : Type u} {ι : Type v} [Fintype V] [DecidableEq V] [Fintype ι] (G : TermLabels V ι Λ)
      {h : ι → Op V q} {b : ℝ}, G.Terms h b → 0 ≤ b →
    ∀ (Z : Finset V) (A : Op V q), SupportedOn Z A → #(G.reach (suzuki Λ k) Z) ≤ N →
    ∀ S, G.reach (suzuki Λ k) Z ⊆ S →
    ∀ α ρ : ℝ, 0 < α → C * ‖A‖ ≤ α → C * (1 + b) ≤ ρ → ∀ (D : ℕ) (v : Fin D → Fin q → ℕ),
    HasBlock (C * (D + 1) ^ 2) (C * (D + 1)) 1 (choice fun a : Word (Fin D) q =>
      (((∑ t, v t (a t)).factorial : ℂ) / ((α : ℂ) * (ρ : ℂ) ^ (∑ t, v t (a t)))) •
        restrict S (G.frameCoeff h (suzuki Λ k) Z A (∑ t, v t (a t)))) := by
  set l := suzuki Λ k with hl
  set n := q ^ (2 * N * l.length) with hn
  have ht := l.total_nonneg
  refine ⟨expSumCost q n N + ⌈2 * l.total * N⌉₊, ?_, ?_⟩
  · have : 1 ≤ expSumCost q n N := by rw [expSumCost]; omega
    omega
  intro V ι _ _ _ G h b hh hb Z A hA hN S hS α ρ hα0 hα hρ D v
  have h1 : ExpSum (G.reach l Z) n ‖A‖ (2 * l.total * N * b) (G.conjS h l Z (PowerSeries.C A)) :=
    (hh.expSum_conjS hb NeZero.one_le (ExpSum.const hA le_rfl) hN).mono Subset.rfl (le_of_eq (one_mul _))
      le_rfl (le_of_eq (zero_add _))
  have hc2 := Nat.le_ceil (2 * l.total * N)
  have hc0 : (n : ℝ) + 1 ≤ expSumCost q n N := by
    exact_mod_cast (by rw [expSumCost]; omega : n + 1 ≤ expSumCost q n N)
  push_cast at hα hρ
  have hb1 : 0 ≤ 1 + b := by linarith
  have hx2 : (0 : ℝ) ≤ ⌈2 * l.total * N⌉₊ := Nat.cast_nonneg _
  have hx0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by nlinarith) hρ
  have h2 := h1.hasBlock hq hS hN hα0 ?_ hρ0 ?_ v
  · exact h2.mono (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg A)) hα
  · refine le_trans ?_ hρ
    calc 2 * l.total * N * b ≤ ⌈2 * l.total * N⌉₊ * (1 + b) := mul_le_mul hc2 (by linarith) hb hx2
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hb1

end Blocks

end TermLabels

end GibbsDepth
