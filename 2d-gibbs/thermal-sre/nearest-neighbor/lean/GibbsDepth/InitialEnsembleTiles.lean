import GibbsDepth.BlockEnsemble
import GibbsDepth.TwoRingPressure

/-!
# Theorem 2 with one mixed spin in every tile

`initialEnsemble_three` differs from Theorem 2 of the paper in two points. It says that every ball of radius
`m ^ c₁` contains a mixed spin, but not that there is only one in every tile. The power `c₃` in the condition
`m ^ c₃ ≤ L` may depend on the other constants. This file proves the statement of the paper.

**The statement.** For `y = 1 + β J` there are a cell size `s` and a mesh spacing `m` with
`e^{B y} ≤ s ≤ m ≤ e^{C y³}`, Eq. (12), and `a log m ≤ s log s`.
* `InitialEnsembleTiles q r₀ e` is Theorem 2 for the factor `V` of the thermal list, with the exponent `e` in
  Eq. (12). The bound `k` for the number of layers is fixed first. Then `a` and `B` are arbitrary. Let
  `L ≥ m`. For every tiling of the torus by rectangles with sides between `m` and `2 m` the operator `V Vᴴ`
  has a finite sum as in Eq. (13). The gates have diameter at most `m`, and the weak changes have size at most
  `m ^ (-a)`. The inputs are products of basis letters, except for exactly one maximally mixed spin in every
  tile.
* `initialEnsembleTiles_three` proves this with `e = 3`, for spins of dimension `q ≥ 2`.
* `initialEnsemble_gibbs` is the same for the operator `e^{-β H}` and without the internal objects. It
  includes Eq. (10) for `V`, with corrections that obey Eq. (11).

In the paper the gates have diameter at most `m ^ c₁`, and the torus has side at least `m ^ c₃`. Here both
powers are `1`, since Eq. (12) allows a fixed power of `m` in place of `m`. The paper takes `B` sufficiently
large. Here `B` is arbitrary.

**The proof.**
1. `InitialTiles.exists_resolution` is `initialEnsemble_of_passes` with the power `c₃` fixed first.
2. Let `m₀` be the pitch in this result. The new mesh spacing is `m = 3 m₀ ^ d` with a fixed
   `d > max c₁ c₃`. A rectangle with sides at least `m` contains a ball of radius `m₀ ^ c₁`, so it contains a
   mixed spin of every branch.
3. `BranchSum.tileSum`: keep one mixed spin in every tile. A maximally mixed spin is the average of the basis
   letters, so all other mixed spins can be resolved, `InitialTiles.inputDens_eq_sum_of_subset`.

`InitialEnsembleTiles.initialEnsemble` shows that the new statement implies the old one.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### Tilings -/

/-- A tiling of the torus by rectangles whose sides are between `m` and `2 m`. -/
structure IsTiling {L : ℕ} (m : ℕ) (𝒯 : Finset (Finset (Site L))) : Prop where
  rect : ∀ T ∈ 𝒯, ∃ (a b : ZMod L) (n₁ n₂ : ℕ), (m ≤ n₁ ∧ n₁ ≤ 2 * m ∧ n₁ ≤ L) ∧
    (m ≤ n₂ ∧ n₂ ≤ 2 * m ∧ n₂ ≤ L) ∧ T = box a b n₁ n₂
  disjoint : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, T ≠ T' → Disjoint T T'
  cover : ∀ x, ∃ T ∈ 𝒯, x ∈ T

/-- An exact positive resolution as in Eq. (13), for a tiling `𝒯`. Each branch has at most `k` layers of
unitaries and weak changes of size at most `η`, on supports of diameter at most `r`. The input is a product of
basis letters, except for exactly one maximally mixed spin in every tile. -/
def TileSum {L q : ℕ} [NeZero L] (k r : ℕ) (η : ℝ) (𝒯 : Finset (Finset (Site L)))
    (A : Op (Site L) q) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (c : Z → ℝ) (G : Z → List (List (Gate (Site L) q)))
    (w : Z → Word (Site L) q) (R : Z → Finset (Site L)),
    (∀ z, 0 ≤ c z) ∧ (∀ z, IsBranch k r η (G z)) ∧ (∀ z, ∀ T ∈ 𝒯, #(R z ∩ T) = 1) ∧
    A = ∑ z, (c z : ℂ) • (gprod (G z).flatten * inputDens (w z) (R z) * (gprod (G z).flatten)ᴴ)

namespace InitialTiles

section Tiles
variable {L : ℕ} [NeZero L]

/-- Tilings exist if the torus is not smaller than one tile. -/
theorem exists_isTiling {m : ℕ} (hm : 1 ≤ m) (hL : m ≤ L) : ∃ 𝒯 : Finset (Finset (Site L)), IsTiling m 𝒯 := by
  obtain ⟨n, hn, -, h₁, h₂⟩ := exists_arc_number hm hL
  have side : ∀ k < n, m ≤ arcLen L n k ∧ arcLen L n k ≤ 2 * m ∧ arcLen L n k ≤ L := fun k hk =>
    ⟨h₁.trans (le_arcLen L n k), (arcLen_le hn L k).trans h₂, arcLen_le_self hn hk⟩
  refine ⟨(tileIndices n).image (tile L n), fun T hT => ?_, fun T hT T' hT' hne => ?_, fun x => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := mem_image.mp hT
    obtain ⟨hk₁, hk₂⟩ := mem_tileIndices.mp hk
    exact ⟨_, _, _, _, side _ hk₁, side _ hk₂, tile_eq_box hn hk⟩
  · obtain ⟨k, -, rfl⟩ := mem_image.mp hT
    obtain ⟨k', -, rfl⟩ := mem_image.mp hT'
    exact disjoint_tile fun h => hne (by rw [h])
  · exact ⟨_, mem_image_of_mem _ (tileIdx_mem hn x), mem_tile_self n x⟩

omit [NeZero L] in
/-- A rectangle with sides at least `2 r + 1` contains a ball of radius `r`. -/
theorem exists_mem_box {R : Finset (Site L)} {r : ℕ} (hR : ∀ x, ∃ y ∈ R, Site.dist x y ≤ r) (a b : ZMod L)
    {n₁ n₂ : ℕ} (h₁ : 2 * r + 1 ≤ n₁) (h₂ : 2 * r + 1 ≤ n₂) : ∃ y ∈ R, y ∈ box a b n₁ n₂ := by
  obtain ⟨y, hy, hd⟩ := hR (a + (r : ZMod L), b + (r : ZMod L))
  refine ⟨y, hy, ?_⟩
  have h := (mem_box_enlarge (a := a + (r : ZMod L)) (b := b + (r : ZMod L)) (r := r) one_pos one_pos
    (z := y)).mpr ⟨(a + (r : ZMod L), b + (r : ZMod L)), mem_box.mpr ⟨0, one_pos, 0, one_pos, by simp⟩, by
      rw [Site.dist_comm] at hd; exact (supDist_le_dist _ _).trans hd⟩
  rw [add_sub_cancel_right, add_sub_cancel_right] at h
  exact box_mono (by omega) (by omega) h

end Tiles

section Resolve
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

omit [NeZero q] in
/-- **Resolving a part of the mixed spins.** A maximally mixed spin is the average of the basis letters. So an
input with the mixed spins `R` is a mixture of inputs with the mixed spins `R' ⊆ R`. -/
theorem inputDens_eq_sum_of_subset (w : Word V q) {R R' : Finset V} (h : R' ⊆ R) :
    ∃ p : Word V q → ℝ, (∀ v, 0 ≤ p v) ∧ inputDens w R = ∑ v, (p v : ℂ) • inputDens v R' := by
  classical
  -- the weight of the letter `l` at the site `x`
  let γ : V → Fin q → ℝ := fun x l => if x ∈ R \ R' then (q : ℝ)⁻¹ else if l = w x then 1 else 0
  refine ⟨fun v => ∏ x, γ x (v x), fun v => prod_nonneg fun x _ => ?_, ?_⟩
  · simp only [γ]; split_ifs <;> positivity
  · ext i j
    rw [Matrix.sum_apply, inputDens, productOp_apply]
    have e : ∀ x, (if x ∈ R then (q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ) else
        Matrix.single (w x) (w x) 1) (i x) (j x) = ∑ l : Fin q, (γ x l : ℂ) *
          (if x ∈ R' then (q : ℂ)⁻¹ • (1 : Matrix (Fin q) (Fin q) ℂ) else
            Matrix.single l l 1) (i x) (j x) := by
      intro x
      by_cases hR' : x ∈ R'
      · simp only [γ, h hR', hR', if_true, if_false, mem_sdiff, not_true_eq_false, and_false]
        rw [sum_eq_single (w x)]
        · simp
        · intro l _ hl; simp [hl]
        · intro hl; exact absurd (mem_univ _) hl
      · by_cases hR : x ∈ R
        · simp only [γ, hR, hR', if_true, if_false, mem_sdiff, not_false_eq_true, and_self, Matrix.smul_apply,
            smul_eq_mul, Matrix.single_apply, ← mul_sum]
          congr 1
          · push_cast; rfl
          · by_cases hij : i x = j x
            · simp [hij, one_apply]
            · rw [one_apply_ne hij, sum_eq_zero]
              intro l _
              exact if_neg fun hl => hij (hl.1.symm.trans hl.2)
        · simp only [γ, hR, hR', if_false, mem_sdiff, false_and]
          rw [sum_eq_single (w x)]
          · simp
          · intro l _ hl; simp [hl]
          · intro hl; exact absurd (mem_univ _) hl
    rw [prod_congr rfl fun x _ => e x, prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun v _ => ?_
    rw [Matrix.smul_apply, inputDens, productOp_apply, prod_mul_distrib, smul_eq_mul]
    push_cast
    rfl

end Resolve

end InitialTiles

open InitialTiles in
/-- **Exactly one mixed spin in every tile.** If every ball of radius `r` contains a mixed spin, every tile
with sides at least `2 r + 1` contains one. Keep one of them in every tile and resolve all others into basis
letters. -/
theorem BranchSum.tileSum {L q : ℕ} [NeZero L] [NeZero q] {k r m : ℕ} {η : ℝ} {A : Op (Site L) q}
    (h : BranchSum k r η A) (hr : 2 * r + 1 ≤ m) {𝒯 : Finset (Finset (Site L))} (h𝒯 : IsTiling m 𝒯) :
    TileSum k r η 𝒯 A := by
  classical
  obtain ⟨Z, _, c, G, w, R, hc, hG, hR, hA⟩ := h
  have hmem : ∀ z, ∀ T ∈ 𝒯, ∃ y ∈ R z, y ∈ T := fun z T hT => by
    obtain ⟨a, b, n₁, n₂, h₁, h₂, rfl⟩ := h𝒯.rect T hT
    exact exists_mem_box (hR z) a b (hr.trans h₁.1) (hr.trans h₂.1)
  choose! f hf hfT using hmem
  have hsub : ∀ z, 𝒯.image (f z) ⊆ R z := fun z x hx => by
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hx
    exact hf z T hT
  choose p hp hsum using fun z => inputDens_eq_sum_of_subset (w z) (hsub z)
  refine ⟨Z × Word (Site L) q, inferInstance, fun a => c a.1 * p a.1 a.2, fun a => G a.1, fun a => a.2,
    fun a => 𝒯.image (f a.1), fun a => mul_nonneg (hc _) (hp _ _), fun a => hG _, fun a T hT => ?_, ?_⟩
  · rw [card_eq_one]
    refine ⟨f a.1 T, ?_⟩
    ext x
    rw [mem_inter, mem_image, mem_singleton]
    constructor
    · rintro ⟨⟨T', hT', rfl⟩, hx⟩
      by_contra hne
      have hTT : T' ≠ T := fun h => hne (by rw [h])
      exact disjoint_left.mp (h𝒯.disjoint T' hT' T hT hTT) (hfT a.1 T' hT') hx
    · rintro rfl
      exact ⟨⟨T, hT, rfl⟩, hfT a.1 T hT⟩
  · rw [hA, Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => ?_
    simp only [hsum z, Matrix.mul_sum, Matrix.sum_mul, smul_sum, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    refine sum_congr rfl fun v _ => ?_
    push_cast
    rfl

theorem TileSum.mono {L q : ℕ} [NeZero L] {k k' r r' : ℕ} {η η' : ℝ} {𝒯 : Finset (Finset (Site L))}
    {A : Op (Site L) q} (h : TileSum k r η 𝒯 A) (hk : k ≤ k') (hr : r ≤ r') (hη : η ≤ η') :
    TileSum k' r' η' 𝒯 A := by
  obtain ⟨Z, i, c, G, w, R, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨Z, i, c, G, w, R, h₁, fun z => (h₂ z).mono hk hr hη, h₃, h₄⟩

/-! ### A threshold for the torus that is fixed first -/

open InitialFromPasses in
/-- **The resolution of Theorem 2 with the threshold fixed first.** This is `initialEnsemble_of_passes`, but
the power `c₃` in the condition `m ^ c₃ ≤ L` does not depend on `a` and `C₀`. -/
theorem InitialTiles.exists_resolution {q r₀ e : ℕ} [NeZero q] (h : MeshPasses q r₀ e) :
    ∃ k₀ c₁ c₃ : ℕ, ∀ (a : ℕ) (C₀ : ℝ), ∃ (C₂ : ℝ) (m s : ℝ → ℕ),
      (∀ y : ℝ, 1 ≤ y → C₀ * y ≤ Real.log (s y) ∧ s y ≤ m y ∧ a ≤ m y ∧
        (m y : ℝ) ≤ Real.exp (C₂ * y ^ (2 + e)) ∧ a * Real.log (m y) ≤ s y * Real.log (s y)) ∧
      ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = 10000 →
        G.s = s (1 + b) → m (1 + b) ^ c₃ ≤ L →
        BranchSum k₀ (m (1 + b) ^ c₁) (((m (1 + b) : ℝ) ^ a)⁻¹)
          (gprod (G.initLayers H).flatten * (gprod (G.initLayers H).flatten)ᴴ) := by
  obtain ⟨F, h₁, h₂, c₁, c₂, C₁, hP⟩ := h
  obtain ⟨C₄, C₅, c, hC₄, hc, base⟩ := oriented_base r₀ 10000
  refine ⟨256 + (c₁ + c₂ + 8), h₁ + h₂ + 4, h₁ + 4, fun a C₀ => ?_⟩
  obtain ⟨C, s, key⟩ := exists_sizes F a (|C₀| + |C₁| + C₄ + C₅ + a) hc
  have hB : ∀ y, 1 ≤ y → ∀ D ≤ |C₀| + |C₁| + C₄ + C₅ + a, D * y ≤ Real.log (s y) := fun y hy D hD =>
    (mul_le_mul_of_nonneg_right hD (by linarith)).trans (key y hy).2.1
  have a0 := le_abs_self C₀
  have a0' := abs_nonneg C₀
  have a1 := le_abs_self C₁
  have a1' := abs_nonneg C₁
  have a5 : (0 : ℝ) ≤ C₅ := Nat.cast_nonneg _
  have a6 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  refine ⟨C, fun y => 10 ^ 8 * F.radius y (s y), s, fun y hy => ?_, ?_⟩
  · obtain ⟨g, -, h2, h3, h4⟩ := key y hy
    have hC₀ := F.one_le_C₀
    have hlog : 1 ≤ Real.log (s y) := le_trans (by nlinarith) g
    have hs1 : 1 < s y := by
      by_contra h
      have h5 : (s y : ℝ) ≤ 1 := by exact_mod_cast not_lt.mp h
      have h6 := Real.log_nonpos (Nat.cast_nonneg _) h5
      linarith
    have hs0 : (0 : ℝ) < s y := by exact_mod_cast zero_lt_one.trans hs1
    have hs2 : s y ≤ 10 ^ 8 * F.radius y (s y) := by omega
    refine ⟨hB y hy _ (by linarith), hs2, ?_, ?_, ?_⟩
    · have h5 := hB y hy a (by linarith)
      have h6 := Real.log_le_sub_one_of_pos hs0
      have h7 : (a : ℝ) ≤ a * y := le_mul_of_one_le_right a6 hy
      have h8 : (a : ℝ) ≤ s y := by linarith
      exact (by exact_mod_cast h8 : a ≤ s y).trans hs2
    · refine (Real.log_le_iff_le_exp ?_).mp h3
      exact_mod_cast (zero_lt_one.trans hs1).trans_le hs2
    · have h5 := hlog
      have h6 : min c 1 * Real.exp (Real.log (s y) / 8) ≤ 1 * s y := by
        refine mul_le_mul (min_le_right _ _) ?_ (Real.exp_pos _).le zero_le_one
        calc Real.exp (Real.log (s y) / 8) ≤ Real.exp (Real.log (s y)) := Real.exp_le_exp.mpr (by linarith)
          _ = s y := Real.exp_log hs0
      have h7 : (s y : ℝ) * 1 ≤ s y * Real.log (s y) := mul_le_mul_of_nonneg_left h5 hs0.le
      refine le_trans ?_ ((h6.trans_eq (one_mul _)).trans ((mul_one _).symm.le.trans h7))
      exact (le_add_of_nonneg_right (by norm_num)).trans h4
  · intro L _ b H G hM hs hL
    have hb := H.strength_nonneg
    have hy1 : 1 ≤ 1 + b := by linarith
    obtain ⟨g, -, h2, -, h4⟩ := key (1 + b) hy1
    have hB' := hB (1 + b) hy1
    clear key hB
    beta_reduce at hL ⊢
    rw [← hs] at g h2 h4 hB' hL ⊢
    set y := 1 + b with hy
    have hs0 : (0 : ℝ) < G.s := by exact_mod_cast G.s_pos
    have hL1 : 10 ^ 8 * F.radius y G.s ≤ L := (Nat.le_self_pow (by omega) _).trans hL
    obtain ⟨A, hA, hA1, hA2⟩ := F.exists_meshData y G hy1 g hM hL1
    set m := 10 ^ 8 * F.radius y G.s with hm
    have hM10 : 10 ^ 10 ≤ A.m := by have := G.s_pos; omega
    have hMs : G.s ≤ A.m := by omega
    have hpow : A.m ^ 2 ≤ m ^ (h₁ + h₂ + 4) := calc
      A.m ^ 2 ≤ A.m ^ (h₁ + h₂ + 4) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := Nat.pow_le_pow_left hA2 _
    obtain ⟨D, hD, hC⟩ := hP H G A hy1 g hM (le_trans (Nat.mul_le_mul_right _ (by norm_num)) hL1)
      (hB' _ (by linarith)) hA hA2 (m ^ (h₁ + h₂ + 4))
      (le_trans (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)) hpow)
    -- the final error
    have hm0 : (0 : ℝ) < (m : ℕ) := by exact_mod_cast (by omega : 0 < m)
    have hη : (((m : ℕ) : ℝ) ^ a)⁻¹ = Real.exp (-(a * Real.log (m : ℕ))) := by
      rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
    have e8 : Real.exp (Real.log G.s / 8) = (G.s : ℝ) ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hs0]; congr 1; ring
    have h8 : a * Real.log (m : ℕ) + 3 ≤ (G.s : ℝ) ^ (1 / 8 : ℝ) := by
      refine h4.trans ?_
      rw [e8]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hs0.le _) (min_le_right _ _)
    have h9 : a * Real.log (m : ℕ) + 3 ≤ c * (G.s * Real.log G.s) := by
      have hx1 : 1 ≤ Real.log G.s := le_trans (by nlinarith [F.one_le_C₀]) g
      have h5 : Real.exp (Real.log G.s / 8) ≤ G.s := by
        calc _ ≤ Real.exp (Real.log G.s) := Real.exp_le_exp.mpr (by linarith)
          _ = G.s := Real.exp_log hs0
      calc _ ≤ c * G.s := h4.trans (mul_le_mul (min_le_left _ _) h5 (Real.exp_pos _).le hc.le)
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hs0.le hx1) hc.le
    have h10 : (G.s : ℝ) ^ (1 / 8 : ℝ) ≤ A.m := by
      have h5 : (1 : ℝ) ≤ G.s := by exact_mod_cast G.s_pos
      calc (G.s : ℝ) ^ (1 / 8 : ℝ) ≤ (G.s : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h5 (by norm_num)
        _ = G.s := Real.rpow_one _
        _ ≤ A.m := by exact_mod_cast hMs
    rw [hη]
    have hbranch := branch_of_passes A (E := a * Real.log (m : ℕ)) hM10 D hC (Nat.pow_le_pow_left hA2 _)
      ((Nat.pow_le_pow_left hA2 _).trans hL) (by linarith) (by
        have h5 : (6 : ℝ) ≤ Real.exp 3 := by
          have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)
          linarith
        calc 6 * Real.exp (-(G.s : ℝ) ^ (1 / 8 : ℝ)) ≤ Real.exp 3 * Real.exp (-(G.s : ℝ) ^ (1 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
          _ = Real.exp (3 + -(G.s : ℝ) ^ (1 / 8 : ℝ)) := (Real.exp_add _ _).symm
          _ ≤ _ := Real.exp_le_exp.mpr (by linarith))
    obtain ⟨-, ⟨b1, b2⟩, -, b3⟩ := base H G hM (hB' _ (by linarith))
    rw [b3, ← hD]
    refine BranchSum.conj (b1.mono le_rfl ?_) (fun g hg => Or.inr ((b2 g hg).trans ?_)) hbranch
    · have h5 := hB' C₅ (by linarith)
      have h6 := Real.log_le_sub_one_of_pos hs0
      have h7 : (C₅ : ℝ) ≤ C₅ * y := le_mul_of_one_le_right a5 hy1
      have h11 : (C₅ : ℝ) ≤ G.s := by linarith
      have h12 : C₅ ≤ G.s := by exact_mod_cast h11
      exact (Nat.mul_le_mul (h12.trans hMs) hMs).trans ((sq A.m).symm.le.trans hpow)
    · exact Real.exp_le_exp.mpr (by linarith)

/-! ### Theorem 2 -/

/-- **Theorem 2 (Initial ensemble)** for the factor `V` of the thermal list, with the exponent `e` in Eq.
(12). The number `b` is `β J`. The bound `k` for the number of layers depends only on `q` and `r₀`. For every
power `a` and every `B` there are a cell size `s` and a mesh spacing `m`, as functions of `1 + b`, with
`e^{B (1 + b)} ≤ s ≤ m ≤ e^{C (1 + b)^e}`. Let `L ≥ m`, and take any tiling by rectangles with sides between
`m` and `2 m`. Then `V Vᴴ` is an exact positive sum as in Eq. (13). The gates have diameter at most `m`, the
weak changes have size at most `m ^ (-a)`, and every input consists of basis letters, except for exactly one
maximally mixed spin in every tile. -/
def InitialEnsembleTiles (q r₀ : ℕ) [NeZero q] (e : ℕ := 3) : Prop :=
  ∃ k : ℕ, ∀ (a : ℕ) (B : ℝ), ∃ (C : ℝ) (s m : ℝ → ℕ),
    (∀ y : ℝ, 1 ≤ y → Real.exp (B * y) ≤ s y ∧ s y ≤ m y ∧ (m y : ℝ) ≤ Real.exp (C * y ^ e) ∧
      a * Real.log (m y) ≤ s y * Real.log (s y)) ∧
    ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = 10000 →
      G.s = s (1 + b) → m (1 + b) ≤ L → ∀ 𝒯, IsTiling (m (1 + b)) 𝒯 →
        TileSum k (m (1 + b)) (((m (1 + b) : ℝ) ^ a)⁻¹) 𝒯
          (gprod (G.initLayers H).flatten * (gprod (G.initLayers H).flatten)ᴴ)

/-- **Theorem 2 from the two passes.** Let `m₀` be the pitch in `exists_resolution`. The mesh spacing here is
`m = 3 m₀ ^ d` for a fixed power `d`. Then a tile with sides at least `m` contains a mixed spin of every
branch, the gates have diameter at most `m`, and the condition on the torus is `m ≤ L`. -/
theorem initialEnsembleTiles_of_passes {q r₀ e : ℕ} [NeZero q] (h : MeshPasses q r₀ e) :
    InitialEnsembleTiles q r₀ (2 + e) := by
  obtain ⟨k, c₁, c₃, h⟩ := InitialTiles.exists_resolution h
  refine ⟨k, fun a B => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, d = max c₁ c₃ + 1 := ⟨_, rfl⟩
  obtain ⟨C, m, s, h₁, h₂⟩ := h ((d + 1) * a + 3) (|B| + 1)
  have hB := le_abs_self B
  have hB0 := abs_nonneg B
  -- the new mesh spacing is at most a power of the pitch
  have pow : ∀ y, 1 ≤ y → 3 ≤ m y ∧ m y ≤ m y ^ d ∧ 3 * m y ^ d ≤ m y ^ (d + 1) := fun y hy => by
    have h3 : 3 ≤ m y := by have := (h₁ y hy).2.2.1; omega
    exact ⟨h3, Nat.le_self_pow (by omega) _, by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ h3⟩
  refine ⟨2 + d * |C|, s, fun y => 3 * m y ^ d, fun y hy => ?_, fun {L} _ {b} H G hM hs hL 𝒯 h𝒯 => ?_⟩
  · obtain ⟨g₁, g₂, -, g₄, g₅⟩ := h₁ y hy
    obtain ⟨p₁, p₂, p₃⟩ := pow y hy
    have hlog : 1 ≤ Real.log (s y) := le_trans (by nlinarith) g₁
    have hs0 : (0 : ℝ) < s y := by
      rcases Nat.eq_zero_or_pos (s y) with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero] at hlog; linarith
      · exact_mod_cast h0
    have hm0 : (0 : ℝ) < m y := by exact_mod_cast (by omega : 0 < m y)
    beta_reduce
    refine ⟨?_, by omega, ?_, ?_⟩
    · refine (Real.le_log_iff_exp_le hs0).mp (le_trans ?_ g₁)
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · have hy' : 1 ≤ y ^ (2 + e) := one_le_pow₀ hy
      have e₁ : (3 : ℝ) ≤ Real.exp (2 * y ^ (2 + e)) :=
        le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_le_exp.mpr (by linarith : (2 : ℝ) ≤ _))
      have e₂ : (m y : ℝ) ^ d ≤ Real.exp (d * |C| * y ^ (2 + e)) := by
        refine (pow_le_pow_left₀ hm0.le g₄ d).trans ?_
        rw [← Real.exp_nat_mul, mul_assoc]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)) (Nat.cast_nonneg _))
      push_cast
      rw [add_mul, Real.exp_add]
      exact mul_le_mul e₁ e₂ (by positivity) (Real.exp_pos _).le
    · have e₁ : Real.log ((3 * m y ^ d : ℕ) : ℝ) ≤ (d + 1) * Real.log (m y) := by
        have := Real.log_le_log (by exact_mod_cast (by positivity : 0 < 3 * m y ^ d))
          (by exact_mod_cast p₃ : ((3 * m y ^ d : ℕ) : ℝ) ≤ ((m y ^ (d + 1) : ℕ) : ℝ))
        rwa [Nat.cast_pow, Real.log_pow, Nat.cast_succ] at this
      have e₂ : 0 ≤ Real.log (m y) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m y))
      refine le_trans ?_ g₅
      push_cast at e₁ ⊢
      calc _ ≤ (a : ℝ) * ((d + 1) * Real.log (m y)) := mul_le_mul_of_nonneg_left e₁ (Nat.cast_nonneg _)
        _ ≤ _ := by linarith
  · have hy : 1 ≤ 1 + b := by linarith [H.strength_nonneg]
    obtain ⟨p₁, p₂, p₃⟩ := pow _ hy
    have h₃ := h₂ H G hM hs
    beta_reduce at hL h𝒯 ⊢
    generalize m (1 + b) = M at p₁ p₂ p₃ h₃ hL h𝒯 ⊢
    have hM1 : 1 ≤ M := by omega
    have q₁ : M ^ c₁ ≤ M ^ d := Nat.pow_le_pow_right hM1 (by omega)
    have q₃ : M ^ c₃ ≤ M ^ d := Nat.pow_le_pow_right hM1 (by omega)
    refine ((h₃ (by omega)).tileSum (m := 3 * M ^ d) (by omega) h𝒯).mono le_rfl (by omega) ?_
    refine inv_anti₀ (by positivity) ?_
    calc (((3 * M ^ d : ℕ) : ℝ)) ^ a ≤ (((M ^ (d + 1) : ℕ) : ℝ)) ^ a :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast p₃) a
      _ = (M : ℝ) ^ ((d + 1) * a) := by push_cast; rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast hM1) (by omega)

/-- **Theorem 2 (Initial ensemble)** with the exponent `3`, for spins of dimension `q ≥ 2`. -/
theorem initialEnsembleTiles_three (q r₀ : ℕ) [NeZero q] (hq : 2 ≤ q) : InitialEnsembleTiles q r₀ := by
  have h : InitialEnsembleTiles q r₀ (2 + 1) := initialEnsembleTiles_of_passes (meshPasses_two q r₀ hq)
  rwa [show 2 + 1 = 3 from rfl] at h

/-- **The new form implies the old one.** A ball of radius `4 m ≤ m ^ 3` contains a tile, so it contains a
mixed spin. The threshold is `m ≤ L`. -/
theorem InitialEnsembleTiles.initialEnsemble {q r₀ e : ℕ} [NeZero q] (h : InitialEnsembleTiles q r₀ e) :
    InitialEnsemble q r₀ e := by
  obtain ⟨k, h⟩ := h
  refine ⟨k, 3, fun a C₀ => ?_⟩
  obtain ⟨C, s, m, h₁, h₂⟩ := h a (|C₀| + a + 1)
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hC₀ := abs_nonneg C₀
  -- the cells are large
  have big : ∀ y, 1 ≤ y → (a : ℝ) + 2 ≤ s y := fun y hy => by
    have g₁ := (h₁ y hy).1
    have g₂ := Real.add_one_le_exp ((|C₀| + a + 1) * y)
    have g₃ : |C₀| + a + 1 ≤ (|C₀| + a + 1) * y := le_mul_of_one_le_right (by linarith) hy
    linarith
  refine ⟨1, C, m, s, fun y hy => ?_, fun {L} _ {b} H G hM hs hL => ?_⟩
  · obtain ⟨g₁, g₂, g₃, g₄⟩ := h₁ y hy
    have g₅ := big y hy
    have g₆ : a ≤ s y := by
      have : (a : ℝ) ≤ s y := by linarith
      exact_mod_cast this
    refine ⟨?_, g₂, g₆.trans g₂, g₃, g₄⟩
    refine le_trans ?_ ((Real.le_log_iff_exp_le (by linarith)).mpr g₁)
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₀]) (by linarith)
  · have hy : 1 ≤ 1 + b := by linarith [H.strength_nonneg]
    have h₃ := h₂ H G hM hs
    have hm : 2 ≤ m (1 + b) := by
      have : (2 : ℝ) ≤ s (1 + b) := by linarith [big _ hy]
      exact (by exact_mod_cast this : 2 ≤ s (1 + b)).trans (h₁ _ hy).2.1
    rw [pow_one] at hL
    generalize m (1 + b) = M at h₃ hm hL ⊢
    obtain ⟨𝒯, h𝒯⟩ := InitialTiles.exists_isTiling (by omega : 1 ≤ M) hL
    obtain ⟨Z, i, c, B, w, R, r₁, r₂, r₃, r₄⟩ := h₃ hL 𝒯 h𝒯
    have hM3 : 4 * M ≤ M ^ 3 + 2 := by nlinarith [sq_nonneg (M - 2 : ℤ)]
    refine ⟨Z, i, c, B, w, R, r₁, fun z => (r₂ z).mono le_rfl (Nat.le_self_pow (by omega) _) le_rfl,
      fun z x => ?_, r₄⟩
    obtain ⟨T, hT, hx⟩ := h𝒯.cover x
    obtain ⟨y, hy⟩ := card_pos.mp ((r₃ z T hT).symm ▸ one_pos : 0 < #(R z ∩ T))
    obtain ⟨hy₁, hy₂⟩ := mem_inter.mp hy
    obtain ⟨a', b', n₁, n₂, hn₁, hn₂, rfl⟩ := h𝒯.rect T hT
    exact ⟨y, hy₁, (box_diamLE a' b' n₁ n₂ x hx y hy₂).trans (by omega)⟩

/-! ### The Gibbs operator -/

/-- The interaction `β H`, of strength `β J`. -/
def Interaction.times {L q r₀ : ℕ} [NeZero L] {J : ℝ} (H : Interaction L q r₀ J) {β : ℝ} (hβ : 0 ≤ β) :
    Interaction L q r₀ (β * J) where
  term Z := (β : ℂ) • H.term Z
  hermitian Z := by
    rw [IsHermitian, conjTranspose_smul, (H.hermitian Z).eq, Complex.star_def, Complex.conj_ofReal]
  support Z := (H.support Z).smul _
  range Z h := H.range Z fun h0 => h (by rw [h0, smul_zero])
  strength i := by
    have e : ∀ Z, ‖(β : ℂ) • H.term Z‖ = β * ‖H.term Z‖ := fun Z => by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ]
    rw [sum_congr rfl fun Z _ => e Z, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (H.strength i) hβ

theorem Interaction.times_energy {L q r₀ : ℕ} [NeZero L] {J : ℝ} (H : Interaction L q r₀ J) {β : ℝ}
    (hβ : 0 ≤ β) : (H.times hβ).energy = (β : ℂ) • H.energy := by
  rw [Interaction.energy, Interaction.energy, smul_sum]
  rfl

/-- **Theorem 2 (Initial ensemble)** for the operator `e^{-β H}`, with Eqs. (10)-(13). The constants `k`, `K`
and `κ` depend only on `q` and `r₀`. The matrix `V` is a product of at most `256` layers of gates of diameter
at most `K s`, and `e^{-β H} = (D_N ⋯ D_1) V Vᴴ (D_N ⋯ D_1)ᴴ`, Eq. (10). The lengths of the corrections are
`10000 ^ j s` for `j < N`, and `ThermalLayers` contains the bounds (11) for their diameters, sizes and
numbers. For `V Vᴴ` see `InitialEnsembleTiles`. -/
theorem initialEnsemble_gibbs (q r₀ : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ∃ (k K : ℕ) (κ : ℝ), 0 < κ ∧ ∀ (a : ℕ) (B : ℝ), ∃ (C : ℝ) (s m : ℝ → ℕ),
      (∀ y : ℝ, 1 ≤ y → Real.exp (B * y) ≤ s y ∧ s y ≤ m y ∧ (m y : ℝ) ≤ Real.exp (C * y ^ 3) ∧
        a * Real.log (m y) ≤ s y * Real.log (s y)) ∧
      ∀ (L : ℕ) [NeZero L] (J β : ℝ) (H : Interaction L q r₀ J), 0 ≤ β → m (1 + β * J) ≤ L →
        ∃ (N : ℕ) (V : List (List (Gate (Site L) q))) (D : ℕ → List (List (Gate (Site L) q))),
          Layered 256 (K * s (1 + β * J)) V ∧ ThermalLayers K κ 10000 (s (1 + β * J)) N D ∧
          NormedSpace.exp (-((β : ℂ) • H.energy)) =
            thermalProd N D * (gprod V.flatten * (gprod V.flatten)ᴴ) * (thermalProd N D)ᴴ ∧
          ∀ 𝒯, IsTiling (m (1 + β * J)) 𝒯 → TileSum k (m (1 + β * J)) (((m (1 + β * J) : ℝ) ^ a)⁻¹) 𝒯
            (gprod V.flatten * (gprod V.flatten)ᴴ) := by
  obtain ⟨k, h⟩ := initialEnsembleTiles_three q r₀ hq
  obtain ⟨C₀, K, κ, hC₀, hκ, hT⟩ := thermal_list_of_scales r₀ 10000
  refine ⟨k, K, κ, hκ, fun a B => ?_⟩
  have hr₀ : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  obtain ⟨B', hB', hB''⟩ : ∃ B', B ≤ B' ∧ C₀ + 1000 * (r₀ + 1) ≤ B' := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C, s, m, h₁, h₂⟩ := h a B'
  refine ⟨C, s, m, fun y hy => ⟨?_, (h₁ y hy).2⟩, fun L _ J β H hβ hL => ?_⟩
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hB' (by linarith))).trans (h₁ y hy).1
  obtain ⟨b, hb⟩ : ∃ b, b = β * J := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; exact mul_nonneg hβ H.strength_nonneg
  rw [← hb] at hL ⊢
  obtain ⟨g₁, g₂, -, -⟩ := h₁ (1 + b) (by linarith)
  have hs0 : (0 : ℝ) < s (1 + b) := (Real.exp_pos _).trans_le g₁
  have hlog : B' * (1 + b) ≤ Real.log (s (1 + b)) := (Real.le_log_iff_exp_le hs0).mpr g₁
  have hlog' : ∀ c ≤ B', c * (1 + b) ≤ Real.log (s (1 + b)) := fun c hc =>
    (mul_le_mul_of_nonneg_right hc (by linarith)).trans hlog
  have hs : 1000 * (r₀ + 1) ≤ s (1 + b) :=
    Restoration.le_of_log (C₀ := 1000 * (r₀ + 1)) le_rfl hb0 (hlog' _ (by linarith))
  subst hb
  set S := s (1 + β * J) with hS
  let G : Scales L r₀ := Scales.ofSize le_rfl hs (g₂.trans hL)
  obtain ⟨⟨t₁, -, -⟩, t₂, t₃⟩ := hT (H.times hβ) G rfl (hlog' _ (by linarith))
  have hlen : ∀ j, G.len j = 10000 ^ j * S := fun j => rfl
  refine ⟨G.p, G.initLayers (H.times hβ), G.lengthLayers (H.times hβ), t₁, ⟨fun j hj => ?_,
    fun j hj g hg => ?_, fun j hj A d hA => ?_⟩, ?_, fun 𝒯 h𝒯 => h₂ (H.times hβ) G rfl rfl hL 𝒯 h𝒯⟩
  · rw [← hlen, ← Nat.cast_mul, Nat.ceil_natCast]
    exact (t₂ j hj).1
  · exact (t₂ j hj).2.1 g hg
  · have u₁ := (t₂ j hj).2.2.2 A d hA
    have u₂ : ((d / G.len j : ℕ) : ℝ) ≤ (d : ℝ) / (G.len j : ℕ) := Nat.cast_div_le
    refine (Nat.cast_le (α := ℝ)).mpr u₁ |>.trans ?_
    rw [← hlen]
    push_cast
    gcongr
  · rw [← H.times_energy hβ]
    exact t₃

end GibbsDepth
