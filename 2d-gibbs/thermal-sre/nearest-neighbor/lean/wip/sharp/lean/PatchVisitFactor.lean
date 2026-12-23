import GibbsDepth.PatchVisitDelta
import GibbsDepth.PatchVisitBlocksAux

/-!
# One visit on a patch: the factors `B` and `W`

Lemma 23 and Lemma 33 with blocks (`GramBlocksStatement`) for the graded operators `L` and `M` of a visit.

* `exists_fac_exponent`: one exponent for the costs of the factors, with a depth that is linear in `F` and a
  work that grows like the logarithm of the accuracy.
* `exists_fac_numbers`, `delta_scale_le`, `acc_le_scale`, `acc_mul_le`: the scale of the Gram difference is
  `e^{-c X log X}`, and the accuracy of the pieces is chosen below it.
* `exists_visit_factor`: **the factors of a visit.** `M 1 = B W L 1` with a unitary `W` and an operator `B`
  close to one, both on the patch, with a block of `B - 1` at the small scale and circuits for `W` for every
  accuracy.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset Asymptotics Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder ComplexConjugate

namespace GibbsDepth
namespace PatchVisit
open Blocks WordPhase

/-! ### The costs of the factors -/

section Costs

/-- The accuracy of the pieces for the accuracy `2 ^ (-N)` of the factors. -/
def accN (K₀ X N : ℕ) : ℕ := N + (X ^ 2 + K₀)

/-- The common depth and work of the blocks given to `GramBlocksStatement`. -/
def preDepth (q Q K₀ s X N F : ℕ) : ℕ :=
  deltaDepth q s (accN K₀ X N) (visitDepth Q X F (accN K₀ X N)) (visitWork Q X (accN K₀ X N)) +
    visitDepth Q X F (accN K₀ X N)

def preWork (Q K₀ X N : ℕ) : ℕ := deltaWork (accN K₀ X N) (visitWork Q X (accN K₀ X N))

/-- The depth of the blocks and circuits of the factors, for a register of `r` spins and a patch of `v`. -/
def facDepth (CG q Q K₀ r v X N F : ℕ) : ℕ :=
  CG * (preWork Q K₀ X N + accN K₀ X N + (r + v) + 1) ^ CG * (preDepth q Q K₀ (r + v) X N F + 1) + 1

/-- The work of the blocks and circuits of the factors. -/
def facWork (CG Q K₀ r X N : ℕ) : ℕ :=
  r + CG * (preWork Q K₀ X N + r + Nat.log 2 (accN K₀ X N + 2) + 1) + 1

/-- A polynomial in a size that is a polynomial in `y`. -/
theorem exists_of_size (C K A B : ℕ) : ∃ P : ℕ, ∀ s y : ℕ, s + 1 ≤ A * (y + 1) ^ B →
    C * (s + 1) ^ K ≤ P * (y + 1) ^ P := by
  refine ⟨C * A ^ K + B * K, fun s y h => ?_⟩
  calc C * (s + 1) ^ K ≤ C * (A * (y + 1) ^ B) ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h K)
    _ = C * A ^ K * (y + 1) ^ (B * K) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

/-- **One exponent for the costs of the factors.** The depth is linear in `F` and polynomial in `X` and `N`,
the work is polynomial in `X` and grows like the logarithm of `N`. -/
theorem exists_fac_exponent (CG q Q K₀ A B : ℕ) : ∃ P' : ℕ, ∀ r v X N F : ℕ, 1 ≤ F → r + v ≤ A * (X + 1) ^ B →
    facDepth CG q Q K₀ r v X N F ≤ F * (P' * (X + N + 1) ^ P') ∧
      facWork CG Q K₀ r X N ≤ P' * (X + 1) ^ P' * (Nat.log 2 (N + 2) + 1) := by
  -- the depth
  let ι := ℕ × ℕ × ℕ
  let s : ι → ℕ := fun p => p.1 + p.2.1 + p.2.2
  have hc := fun c => PolyBound.const (s := s) c
  have hz : PolyBound s fun p => p.1 := .of_le fun p => by simp only [s]; omega
  have hX : PolyBound s fun p => p.2.1 := .of_le fun p => by simp only [s]; omega
  have hN : PolyBound s fun p => p.2.2 := .of_le fun p => by simp only [s]; omega
  have hA : PolyBound s fun p => accN K₀ p.2.1 p.2.2 := hN.add ((hX.pow 2).add (hc K₀))
  have hlog : PolyBound s fun p => Nat.log 2 (accN K₀ p.2.1 p.2.2 + 2) :=
    (hA.add (hc 2)).mono fun p => Nat.log_le_self _ _
  have hw : PolyBound s fun p => visitWork Q p.2.1 (accN K₀ p.2.1 p.2.2) :=
    ((hc Q).mul ((hX.add (hc 1)).pow Q)).mul (hlog.add (hc 1))
  have hd : FBound s fun p F => visitDepth Q p.2.1 F (accN K₀ p.2.1 p.2.2) :=
    .base ((hc Q).mul (((hX.add hA).add (hc 1)).pow Q))
  have hdw : PolyBound s fun p => preWork Q K₀ p.2.1 p.2.2 := ((hw.add hw).add (hc 2)).add hA.indexSize
  have hdd : FBound s fun p F => preDepth q Q K₀ p.1 p.2.1 p.2.2 F :=
    (FBound.sumDepth q hA (hz.add ((hw.add hw).add (hc 2)))
      ((FBound.sumDepth_two q (hz.add (hw.add hw)) ((hd.add hd).add (hd.add hd))).poly_mul hA)).add hd
  have hall : FBound s fun p F => CG * (preWork Q K₀ p.2.1 p.2.2 + accN K₀ p.2.1 p.2.2 + p.1 + 1) ^ CG *
      (preDepth q Q K₀ p.1 p.2.1 p.2.2 F + 1) + 1 :=
    ((hdd.add (.of_poly (hc 1))).poly_mul ((hc CG).mul ((((hdw.add hA).add hz).add (hc 1)).pow CG))).add
      (.of_poly (hc 1))
  obtain ⟨C₁, K₁, h1⟩ := hall
  obtain ⟨P₁, hP₁⟩ := exists_of_size C₁ K₁ (A + 1) (B + 1)
  -- the work
  let s' : ℕ × ℕ → ℕ := fun p => p.1 + p.2
  have hc' := fun c => PolyBound.const (s := s') c
  have hr' : PolyBound s' fun p => p.1 := .of_le fun p => by simp only [s']; omega
  have hX' : PolyBound s' fun p => p.2 := .of_le fun p => by simp only [s']; omega
  let c : ℕ × ℕ → ℕ := fun p => p.2 ^ 2 + K₀
  have hcc : PolyBound s' c := (hX'.pow 2).add (hc' K₀)
  let g : ℕ × ℕ → ℕ := fun p => p.1 + CG * (2 * (Q * (p.2 + 1) ^ Q * (c p + 2)) + 2 + (c p + 1) + p.1 +
    (c p + 2)) + 1
  have hg : PolyBound s' g := (hr'.add ((hc' CG).mul
    (((((((hc' 2).mul (((hc' Q).mul ((hX'.add (hc' 1)).pow Q)).mul
    (hcc.add (hc' 2)))).add (hc' 2)).add (hcc.add (hc' 1))).add hr').add (hcc.add (hc' 2)))))).add (hc' 1)
  obtain ⟨C₂, K₂, h2⟩ := hg
  obtain ⟨P₂, hP₂⟩ := exists_of_size C₂ K₂ (A + 1) (B + 1)
  refine ⟨P₁ + P₂, fun r v X N F hF hrv => ⟨?_, ?_⟩⟩
  · have h3 := h1 (r + v, X, N) F hF
    have h4 : s (r + v, X, N) + 1 ≤ (A + 1) * (X + N + 1) ^ (B + 1) := by
      have h5 : (X + 1) ^ B ≤ (X + N + 1) ^ (B + 1) :=
        (Nat.pow_le_pow_left (by omega) B).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have h6 : X + N + 1 ≤ (X + N + 1) ^ (B + 1) := by
        calc X + N + 1 = (X + N + 1) ^ 1 := (pow_one _).symm
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
      have h7 := hrv.trans (Nat.mul_le_mul_left A h5)
      simp only [s]
      nlinarith
    refine h3.trans (Nat.mul_le_mul_left F ((hP₁ _ (X + N) h4).trans ?_))
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  · have h3 := h2 (r, X)
    have h4 : s' (r, X) + 1 ≤ (A + 1) * (X + 1) ^ (B + 1) := by
      have h5 : (X + 1) ^ B ≤ (X + 1) ^ (B + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h6 : X + 1 ≤ (X + 1) ^ (B + 1) := by
        calc X + 1 = (X + 1) ^ 1 := (pow_one _).symm
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
      have h7 := hrv.trans (Nat.mul_le_mul_left A h5)
      simp only [s']
      nlinarith
    set T := Nat.log 2 (N + 2) + 1 with hT
    have hT1 : 1 ≤ T := Nat.succ_pos _
    have h5 : indexSize (accN K₀ X N) ≤ (c (r, X) + 1) * T := indexSize_add_le N (X ^ 2 + K₀)
    have h6 : Nat.log 2 (accN K₀ X N + 2) + 1 ≤ (c (r, X) + 2) * T := by
      have h7 : Nat.log 2 (accN K₀ X N + 2) ≤ indexSize (accN K₀ X N) := Nat.log_le_clog _ _
      nlinarith
    have h8 : visitWork Q X (accN K₀ X N) ≤ Q * (X + 1) ^ Q * (c (r, X) + 2) * T := by
      rw [visitWork, mul_assoc (Q * (X + 1) ^ Q)]
      exact Nat.mul_le_mul_left _ h6
    have h9 : facWork CG Q K₀ r X N ≤ g (r, X) * T := by
      have h10 : preWork Q K₀ X N + r + Nat.log 2 (accN K₀ X N + 2) + 1 ≤
          (2 * (Q * (X + 1) ^ Q * (c (r, X) + 2)) + 2 + (c (r, X) + 1) + r + (c (r, X) + 2)) * T := by
        rw [preWork, deltaWork]
        nlinarith
      have h11 := Nat.mul_le_mul_left CG h10
      rw [facWork]
      simp only [g]
      nlinarith
    refine h9.trans (Nat.mul_le_mul_right T (h3.trans ((hP₂ _ X h4).trans ?_)))
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

end Costs

/-! ### The numbers of the factors -/

section Numbers

/-- The numbers for the factors of a visit. The order of the Gram difference is at least `b X / 2`, and the
blocks exist on the disc of radius `X ^ μ`. -/
theorem exists_fac_numbers (CG : ℕ) {μ b : ℝ} (hμ : 0 < μ) (hb : 0 < b) : ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    4 ≤ (X : ℝ) ^ μ ∧ (X : ℝ) ^ (μ / 2) ≤ (X : ℝ) ^ μ / 2 ∧ (CG : ℝ) * (X : ℝ) ^ (-μ) ≤ 1 ∧
      16 * (CG : ℝ) ≤ Real.exp (μ * b / 8 * (X * Real.log X)) := by
  have h1 : ∀ᶠ x : ℝ in atTop, max 4 (CG : ℝ) ≤ x ^ μ := (tendsto_rpow_atTop hμ).eventually_ge_atTop _
  have h2 : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ (μ / 2) := (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop _
  have h3 : ∀ᶠ x : ℝ in atTop, 16 * (CG : ℝ) ≤ μ * b / 8 * x := by
    filter_upwards [eventually_ge_atTop (16 * (CG : ℝ) / (μ * b / 8))] with x hx
    have h := (div_le_iff₀ (by positivity)).mp hx
    linarith
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp ((hN.eventually h1).and ((hN.eventually h2).and (hN.eventually h3)))
  refine ⟨max 3 X₀, le_max_left _ _, fun X hX => ?_⟩
  obtain ⟨h4, h5, h6⟩ := hX₀ X ((le_max_right _ _).trans hX)
  have hX3 : (3 : ℝ) ≤ X := by exact_mod_cast (le_max_left 3 X₀).trans hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hlog : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    linarith [Real.exp_one_lt_d9]
  have h7 : (X : ℝ) ^ μ = (X : ℝ) ^ (μ / 2) * (X : ℝ) ^ (μ / 2) := by rw [← Real.rpow_add hX0]; ring_nf
  have h8 : 0 < (X : ℝ) ^ (μ / 2) := Real.rpow_pos_of_pos hX0 _
  have h9 : 0 < (X : ℝ) ^ μ := Real.rpow_pos_of_pos hX0 _
  refine ⟨(le_max_left _ _).trans h4, ?_, ?_, ?_⟩
  · rw [h7, le_div_iff₀ two_pos]
    nlinarith
  · rw [Real.rpow_neg hX0.le, mul_inv_le_iff₀ h9, one_mul]
    exact (le_max_right _ _).trans h4
  · refine h6.trans (le_trans ?_ (Real.add_one_le_exp _))
    have h10 : (X : ℝ) ≤ X * Real.log X := le_mul_of_one_le_right hX0.le hlog
    have h11 := mul_le_mul_of_nonneg_left h10 (by positivity : 0 ≤ μ * b / 8)
    linarith

/-- The scale of the Gram difference is exponentially small. -/
theorem delta_scale_le {X n₀ : ℕ} {μ b : ℝ} (hμ : 0 < μ) (hX : 3 ≤ X)
    (h : (X : ℝ) ^ (μ / 2) ≤ (X : ℝ) ^ μ / 2) (hn : b * X / 2 ≤ n₀) :
    (((X : ℝ) ^ μ / 2) ^ n₀)⁻¹ ≤ Real.exp (-(μ * b / 4 * (X * Real.log X))) := by
  have hX3 : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have h1 : Real.exp (μ * b / 4 * (X * Real.log X)) ≤ ((X : ℝ) ^ μ / 2) ^ n₀ := by
    have h2 : (X : ℝ) ^ (μ / 2) = Real.exp (Real.log X * (μ / 2)) := Real.rpow_def_of_pos hX0 _
    refine le_trans ?_ (pow_le_pow_left₀ (Real.rpow_nonneg hX0.le _) h n₀)
    rw [h2, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have h3 := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ Real.log X * (μ / 2))
    calc μ * b / 4 * (X * Real.log X) = b * X / 2 * (Real.log X * (μ / 2)) := by ring
      _ ≤ _ := h3
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) h1

/-- The accuracy of the pieces is below the scale of the Gram difference. -/
theorem acc_le_scale {X n₀ N K₀ : ℕ} {μ : ℝ} (hX : 3 ≤ X) (hμ1 : μ ≤ 1) (hn : n₀ ≤ X) (hK₀ : 2 ≤ K₀)
    (h2 : 2 ≤ (X : ℝ) ^ μ / 2) :
    36 * (1 / 2 : ℝ) ^ accN K₀ X N ≤ 16 * (((X : ℝ) ^ μ / 2) ^ n₀)⁻¹ := by
  have hX3 : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have h1 : ((X : ℝ) ^ μ / 2) ^ n₀ ≤ 2 ^ (X ^ 2) := by
    have h3 : (X : ℝ) ^ μ / 2 ≤ 2 ^ X := by
      have h4 : (X : ℝ) ^ μ ≤ X := by
        calc (X : ℝ) ^ μ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hμ1
          _ = X := Real.rpow_one _
      have h5 : (X : ℝ) ≤ 2 ^ X := by exact_mod_cast (Nat.lt_two_pow_self (n := X)).le
      linarith
    calc ((X : ℝ) ^ μ / 2) ^ n₀ ≤ ((X : ℝ) ^ μ / 2) ^ X := pow_le_pow_right₀ (by linarith) hn
      _ ≤ (2 ^ X) ^ X := pow_le_pow_left₀ (by linarith) h3 X
      _ = 2 ^ (X ^ 2) := by rw [← pow_mul, sq]
  have h6 : (1 / 2 : ℝ) ^ accN K₀ X N ≤ (1 / 2) ^ (X ^ 2) * (1 / 4) := by
    calc (1 / 2 : ℝ) ^ accN K₀ X N ≤ (1 / 2) ^ (X ^ 2 + 2) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by rw [accN]; omega)
      _ = _ := by rw [pow_add]; norm_num
  have h7 : (1 / 2 : ℝ) ^ (X ^ 2) ≤ (((X : ℝ) ^ μ / 2) ^ n₀)⁻¹ := by
    rw [one_div, inv_pow]
    exact inv_anti₀ (pow_pos (by linarith) _) h1
  have h8 : 0 ≤ (1 / 2 : ℝ) ^ (X ^ 2) := by positivity
  linarith

/-- The error of the pieces is small enough for the accuracy of the factors. -/
theorem acc_mul_le {CG K₀ X N : ℕ} (hK₀ : 37 * CG ≤ 2 ^ K₀) :
    (CG : ℝ) * (36 * (1 / 2) ^ accN K₀ X N + (1 / 2) ^ accN K₀ X N) ≤ (1 / 2) ^ N := by
  have h1 : (1 / 2 : ℝ) ^ accN K₀ X N ≤ (1 / 2) ^ N * (1 / 2) ^ K₀ := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by rw [accN]; omega)
  have h2 : (37 * (CG : ℝ)) * (1 / 2) ^ K₀ ≤ 1 := by
    rw [one_div, inv_pow, mul_inv_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hK₀
  have h3 : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
  have h4 : (0 : ℝ) ≤ CG := Nat.cast_nonneg _
  calc (CG : ℝ) * (36 * (1 / 2) ^ accN K₀ X N + (1 / 2) ^ accN K₀ X N) =
        37 * CG * (1 / 2) ^ accN K₀ X N := by ring
    _ ≤ 37 * CG * ((1 / 2) ^ N * (1 / 2) ^ K₀) := by gcongr
    _ = (1 / 2) ^ N * (37 * CG * (1 / 2) ^ K₀) := by ring
    _ ≤ (1 / 2) ^ N * 1 := by gcongr
    _ = _ := mul_one _

end Numbers

/-! ### The factors of a visit -/

section Factor
variable {q : ℕ} [NeZero q]

theorem SeriesBlocks.norm_le {W : Type*} [Fintype W] [DecidableEq W] {Q X F : ℕ} {α : ℝ} {A : Op W q}
    (h : SeriesBlocks Q X F α A) : ‖A‖ ≤ α := by
  have h1 : ∀ N : ℕ, ‖A‖ ≤ α + (1 / 2) ^ N := fun N => by
    obtain ⟨A', h2, h3⟩ := h N
    have h4 := norm_sub_le A' (A' - A)
    rw [sub_sub_cancel] at h4
    linarith [h2.norm_le]
  have h2 : Tendsto (fun N : ℕ => α + (1 / 2 : ℝ) ^ N) atTop (𝓝 (α + 0)) :=
    tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [add_zero] at h2
  exact ge_of_tendsto' h2 h1

theorem visitDepth_mono {Q X F N N' : ℕ} (h : N ≤ N') : visitDepth Q X F N ≤ visitDepth Q X F N' :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

theorem visitWork_mono {Q X N N' : ℕ} (h : N ≤ N') : visitWork Q X N ≤ visitWork Q X N' :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)

/-- **The factors of a visit.** Let `L` and `M` be the graded operators of a visit on the register `R` and the
patch `V`, with the properties of `ColumnBlocksStatement`, and let their Gram matrices agree up to the order
`n₀ ≥ b X / 2`. Then `M 1 = B W L 1` with a unitary `W` and an operator `B` on the patch that is exponentially
close to one. For every accuracy there are a block of `B - 1` at this small scale and a circuit for `W`. -/
theorem exists_visit_factor (hq : 2 ≤ q) (hG : GramBlocksStatement q) {C μ b : ℝ} (hC : 1 ≤ C) (hμ : 0 < μ)
    (hμ1 : μ ≤ 1) (hb : 0 < b) (Q : ℕ) : ∃ X₀ P' : ℕ, ∀ {V R : Type} [Fintype V] [DecidableEq V] [Fintype R]
      [DecidableEq R] {X F n₀ : ℕ} {I : Finset V} {L M : ℂ → Op (R ⊕ V) q}, X₀ ≤ X → 1 ≤ F →
      (Fintype.card V : ℝ) ≤ C * X ^ 4 → (Fintype.card R : ℝ) ≤ C * X ^ 4 → b * X / 2 ≤ n₀ → n₀ ≤ X →
      -- the blank registers
      (∀ t, L t = letterProj (univ.map Function.Embedding.inl) 0 * L t *
        letterProj (I.map Function.Embedding.inr) 0) →
      (∀ t, M t = letterProj (univ.map Function.Embedding.inl) 0 * M t *
        letterProj (I.map Function.Embedding.inr) 0) →
      -- the properties of the columns
      (∀ t : ℂ, ‖t‖ ≤ (X : ℝ) ^ μ → DifferentiableAt ℂ L t ∧ DifferentiableAt ℂ M t ∧
        SeriesBlocks Q X F 2 (L t) ∧ SeriesBlocks Q X F 2 (M t)) →
      (L 0)ᴴ * L 0 = letterProj (I.map Function.Embedding.inr) 0 →
      (M 0)ᴴ * M 0 = letterProj (I.map Function.Embedding.inr) 0 →
      HasBlock (visitDepth Q X F 0) (visitWork Q X 0) 1 (L 0) →
      HasBlock (visitDepth Q X F 0) (visitWork Q X 0) 1 (M 0) →
      (∃ Cf : Op (R ⊕ V) q, HasBlock (visitDepth Q X F 0) (visitWork Q X 0) 1 Cf ∧
        Cf = letterProj (univ.map Function.Embedding.inl) 0 * Cf *
          letterProj (I.map Function.Embedding.inr) 0 ∧
        Cfᴴ * Cf = letterProj (I.map Function.Embedding.inr) 0 ∧ Cfᴴ * L 0 = 0 ∧ Cfᴴ * M 0 = 0) →
      SeriesBlocks Q X F ((X : ℝ) ^ (-μ)) (L 1 - L 0) → SeriesBlocks Q X F ((X : ℝ) ^ (-μ)) (M 1 - M 0) →
      -- the order of the Gram difference
      ((fun t => (L (conj t))ᴴ * L t - (M (conj t))ᴴ * M t) =O[𝓝 0] fun t => t ^ n₀) →
      ∃ B Bi W : Op V q, W ∈ unitary (Op V q) ∧ B * Bi = 1 ∧
        M 1 = extendOp (Function.Embedding.inr : V ↪ R ⊕ V) B *
          extendOp (Function.Embedding.inr : V ↪ R ⊕ V) W *
          L 1 ∧
        ‖B - 1‖ + ‖Bi - 1‖ ≤ Real.exp (-(μ * b / 8 * (X * Real.log X))) ∧
        (∀ N : ℕ, ∃ β : Op V q, HasBlock (F * (P' * (X + N + 1) ^ P'))
          (P' * (X + 1) ^ P' * (Nat.log 2 (N + 2) + 1)) (Real.exp (-(μ * b / 8 * (X * Real.log X)))) β ∧
            ‖β - (B - 1)‖ ≤ (1 / 2) ^ N) ∧
        ∀ N : ℕ, ApproxOn (F * (P' * (X + N + 1) ^ P')) (P' * (X + 1) ^ P' * (Nat.log 2 (N + 2) + 1))
          ((1 / 2) ^ N) W := by
  obtain ⟨CG, hCG1, hGB⟩ := hG
  set K₀ : ℕ := 37 * CG + 2 with hK₀def
  have hK₀ : 37 * CG ≤ 2 ^ K₀ := (by omega : 37 * CG ≤ K₀).trans (Nat.lt_two_pow_self).le
  obtain ⟨X₁, hX₁3, hnum⟩ := exists_fac_numbers CG hμ hb
  obtain ⟨P', hP'⟩ := exists_fac_exponent CG q Q K₀ (2 * ⌈C⌉₊) 4
  refine ⟨X₁, P', ?_⟩
  intro V R _ _ _ _ X F n₀ I L M hX hF hV hR hn₀ hn₀X hLb hMb hdisc hL0 hM0 hL0b hM0b hCf hEL hEM hord
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hnum X hX
  obtain ⟨Cf, hCfb, hCfp, hCf1, hCfL, hCfM⟩ := hCf
  have hX3 : 3 ≤ X := hX₁3.trans hX
  have hCG0 : (0 : ℝ) < CG := by exact_mod_cast hCG1
  set c' : ℝ := μ * b / 8 * (X * Real.log X) with hc'
  set ζ : ℝ := 16 * (((X : ℝ) ^ μ / 2) ^ n₀)⁻¹ with hζ
  have hT2 : 2 ≤ (X : ℝ) ^ μ / 2 := by linarith
  have hζ0 : 0 < ζ := by have := pow_pos (by linarith : 0 < (X : ℝ) ^ μ / 2) n₀; positivity
  -- the scale of the Gram difference
  have hscale : (CG : ℝ) * ζ ≤ Real.exp (-c') := by
    have h1 := delta_scale_le hμ hX3 hn2 hn₀
    have h2 : Real.exp (-(μ * b / 4 * (X * Real.log X))) = Real.exp (-c') * Real.exp (-c') := by
      rw [← Real.exp_add, hc']; ring_nf
    have h3 : 16 * (CG : ℝ) * Real.exp (-c') ≤ 1 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]; exact hn4
    have h4 := Real.exp_pos (-c')
    calc (CG : ℝ) * ζ ≤ CG * (16 * (Real.exp (-c') * Real.exp (-c'))) := by rw [hζ, ← h2]; gcongr
      _ = 16 * CG * Real.exp (-c') * Real.exp (-c') := by ring
      _ ≤ 1 * Real.exp (-c') := by gcongr
      _ = _ := one_mul _
  have hc'0 : 0 ≤ c' := by
    have : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    rw [hc']; positivity
  have hCζ : (CG : ℝ) * ζ ≤ 1 := hscale.trans (Real.exp_le_one_iff.mpr (by linarith))
  -- the block of the Gram difference, for every accuracy
  have hΔ : ∀ N : ℕ, ∃ D : Op (R ⊕ V) q, HasBlock (deltaDepth q (Fintype.card (R ⊕ V)) (accN K₀ X N)
      (visitDepth Q X F (accN K₀ X N)) (visitWork Q X (accN K₀ X N)))
      (deltaWork (accN K₀ X N) (visitWork Q X (accN K₀ X N))) ζ D ∧
      ‖D - ((L 1)ᴴ * L 1 - (M 1)ᴴ * M 1)‖ ≤ 36 * (1 / 2) ^ accN K₀ X N := fun N => by
    have hε : (1 / 2 : ℝ) ^ accN K₀ X N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨D, hD, hD'⟩ := exists_delta_block hq hn1 (n₀ := n₀)
      (fun t ht => ⟨(hdisc t ht).1, (hdisc t ht).2.1⟩)
      (fun t ht => ⟨(hdisc t ht).2.2.1.norm_le, (hdisc t ht).2.2.2.norm_le⟩) hord (ε := (1 / 2) ^ accN K₀ X N)
      (by positivity) hε (fun t ht => ⟨(hdisc t ht).2.2.1 _, (hdisc t ht).2.2.2 _⟩) (K := accN K₀ X N)
      (by rw [accN]; omega)
    exact ⟨D, hD, hD'.trans_eq (by ring)⟩
  have hΔn : ‖(L 1)ᴴ * L 1 - (M 1)ᴴ * M 1‖ ≤ ζ := by
    have h1 : ∀ N : ℕ, ‖(L 1)ᴴ * L 1 - (M 1)ᴴ * M 1‖ ≤ ζ + 36 * (1 / 2) ^ N := fun N => by
      obtain ⟨D, hD, hD'⟩ := hΔ N
      have h2 := norm_sub_le D (D - ((L 1)ᴴ * L 1 - (M 1)ᴴ * M 1))
      rw [sub_sub_cancel] at h2
      have h3 : (1 / 2 : ℝ) ^ accN K₀ X N ≤ (1 / 2) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by rw [accN]; omega)
      linarith [hD.norm_le]
    have h2 : Tendsto (fun N : ℕ => ζ + 36 * (1 / 2 : ℝ) ^ N) atTop (𝓝 (ζ + 36 * 0)) :=
      tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _)
    rw [mul_zero, add_zero] at h2
    exact ge_of_tendsto' h2 h1
  -- Lemma 23 and Lemma 33
  have hdisj : Disjoint (I.map (Function.Embedding.inr : V ↪ R ⊕ V)) (univ.map Function.Embedding.inl) := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨y, -, rfl⟩ := mem_map.mp hx
    obtain ⟨z, -, hz⟩ := mem_map.mp hx'
    cases hz
  have hsubb : ∀ {A A' : Op (R ⊕ V) q}, A = letterProj (univ.map Function.Embedding.inl) 0 * A *
        letterProj (I.map Function.Embedding.inr) 0 →
      A' = letterProj (univ.map Function.Embedding.inl) 0 * A' *
        letterProj (I.map Function.Embedding.inr) 0 →
      A - A' = letterProj (univ.map Function.Embedding.inl) 0 *
        (A - A') * letterProj (I.map Function.Embedding.inr) 0 := fun {A A'} h h' => by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← h, ← h']
  obtain ⟨B, Bi, W, hBs, hBis, hWs, hWu, hBB, hfac, hnorm, hblk⟩ := hGB (I.map Function.Embedding.inr)
    (univ.map Function.Embedding.inl) (L 0) (M 0) (L 1 - L 0) (M 1 - M 0) Cf hdisj (hLb 0) (hMb 0)
    (hsubb (hLb 1) (hLb 0)) (hsubb (hMb 1) (hMb 0)) hCfp hL0 hM0 hCf1 hCfL hCfM
    ((mul_le_mul_of_nonneg_left hEL.norm_le hCG0.le).trans hn3)
    ((mul_le_mul_of_nonneg_left hEM.norm_le hCG0.le).trans hn3)
    (by rw [add_sub_cancel, add_sub_cancel]; exact (mul_le_mul_of_nonneg_left hΔn hCG0.le).trans hCζ)
  simp only [add_sub_cancel] at hfac hnorm hblk
  obtain ⟨B₀, hB₀⟩ := exists_patch hBs
  obtain ⟨Bi₀, hBi₀⟩ := exists_patch hBis
  obtain ⟨W₀, hW₀⟩ := exists_patch hWs
  -- the blocks for every accuracy
  have hblk' : ∀ N : ℕ, (∃ B' : Op (R ⊕ V) q, HasBlock (CG * (preWork Q K₀ X N + accN K₀ X N +
        (Fintype.card R + Fintype.card V) + 1) ^ CG *
          (preDepth q Q K₀ (Fintype.card R + Fintype.card V) X N F + 1))
        (CG * (preWork Q K₀ X N + Fintype.card R + Nat.log 2 (accN K₀ X N + 2) + 1)) (CG * ζ) B' ∧
        ‖B' - (B - 1)‖ ≤ (1 / 2) ^ N) ∧
      ApproxOn (CG * (preWork Q K₀ X N + accN K₀ X N + (Fintype.card R + Fintype.card V) + 1) ^ CG *
        (preDepth q Q K₀ (Fintype.card R + Fintype.card V) X N F + 1))
        (CG * (preWork Q K₀ X N + Fintype.card R + Nat.log 2 (accN K₀ X N + 2) + 1)) ((1 / 2) ^ N) W :=
          fun N => by
    set A := accN K₀ X N with hA
    obtain ⟨D, hD, hD'⟩ := hΔ N
    obtain ⟨EL', hEL', hELe⟩ := hEL A
    obtain ⟨EM', hEM', hEMe⟩ := hEM A
    rw [Fintype.card_sum] at hD
    have hd0 : visitDepth Q X F 0 ≤ preDepth q Q K₀ (Fintype.card R + Fintype.card V) X N F :=
      (visitDepth_mono (Nat.zero_le _)).trans (Nat.le_add_left _ _)
    have hdA : visitDepth Q X F A ≤ preDepth q Q K₀ (Fintype.card R + Fintype.card V) X N F :=
      Nat.le_add_left _ _
    have hwA : visitWork Q X A ≤ preWork Q K₀ X N := by rw [preWork, deltaWork, ← hA]; omega
    have hw0 : visitWork Q X 0 ≤ preWork Q K₀ X N := (visitWork_mono (Nat.zero_le _)).trans hwA
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ A := by positivity
    have h1 := hblk (d := preDepth q Q K₀ (Fintype.card R + Fintype.card V) X N F) (w := preWork Q K₀ X N)
      (ε := (X : ℝ) ^ (-μ)) (ζ := ζ) (δ := 36 * (1 / 2) ^ A) EL' EM' D (hL0b.mono hd0 hw0) (hM0b.mono hd0 hw0)
      (hCfb.mono hd0 hw0) (hEL'.mono hdA hwA) (hELe.trans (by linarith)) (hEM'.mono hdA hwA)
      (hEMe.trans (by linarith)) (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < X)) _) hn3
      (hD.mono (Nat.le_add_right _ _) le_rfl) hD' hCζ (by positivity)
      (acc_le_scale hX3 hμ1 hn₀X (by omega) hT2) A
    have hSout : #(univ.map (Function.Embedding.inl : R ↪ R ⊕ V)) = Fintype.card R := by
      rw [card_map, card_univ]
    rw [hSout, Fintype.card_sum] at h1
    have h2 := acc_mul_le (X := X) (N := N) hK₀
    exact ⟨⟨h1.1.choose, h1.1.choose_spec.1, h1.1.choose_spec.2.trans h2⟩, h1.2.mono le_rfl le_rfl h2⟩
  have hrv : Fintype.card R + Fintype.card V ≤ 2 * ⌈C⌉₊ * (X + 1) ^ 4 := by
    have h1 : ((Fintype.card R + Fintype.card V : ℕ) : ℝ) ≤ ((2 * ⌈C⌉₊ * (X + 1) ^ 4 : ℕ) : ℝ) := by
      push_cast
      have h2 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
      have h3 : (X : ℝ) ^ 4 ≤ ((X : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 4
      have h4 : C * (X : ℝ) ^ 4 ≤ ⌈C⌉₊ * ((X : ℝ) + 1) ^ 4 := mul_le_mul h2 h3 (by positivity) (by positivity)
      linarith
    exact_mod_cast h1
  have hext1 : extendOp (Function.Embedding.inr : V ↪ R ⊕ V) (B₀ - 1) = B - 1 := by rw [map_sub, map_one, hB₀]
  have hext2 : extendOp (Function.Embedding.inr : V ↪ R ⊕ V) (Bi₀ - 1) = Bi - 1 := by
    rw [map_sub, map_one, hBi₀]
  refine ⟨B₀, Bi₀, W₀, ?_, ?_, ?_, ?_, fun N => ?_, fun N => ?_⟩
  · rw [← hW₀] at hWu
    exact (extendOp_mem_unitary_iff _).mp hWu
  · refine extendOp_injective (Function.Embedding.inr : V ↪ R ⊕ V) ?_
    rw [map_mul, map_one, hB₀, hBi₀, hBB]
  · rw [hB₀, hW₀]; exact hfac
  · rw [← norm_extendOp (Function.Embedding.inr : V ↪ R ⊕ V) (B₀ - 1),
      ← norm_extendOp (Function.Embedding.inr : V ↪ R ⊕ V) (Bi₀ - 1), hext1, hext2]
    exact hnorm.trans ((mul_le_mul_of_nonneg_left hΔn hCG0.le).trans hscale)
  · obtain ⟨B', hB', hBe⟩ := (hblk' N).1
    obtain ⟨h1, h2⟩ := hP' (Fintype.card R) (Fintype.card V) X N F hF hrv
    refine ⟨_, ((hasBlock_patch hB').mono_scale hq hscale).mono h1 h2, ?_⟩
    refine (norm_patch_sub_le B' (B₀ - 1)).trans ?_
    rw [hext1]
    exact hBe
  · obtain ⟨h1, h2⟩ := hP' (Fintype.card R) (Fintype.card V) X N F hF hrv
    have h3 := (hblk' N).2
    rw [← hW₀] at h3
    exact (approxOn_patch h3).mono ((Nat.le_succ _).trans h1) ((Nat.le_succ _).trans h2) le_rfl

end Factor

end PatchVisit
end GibbsDepth
