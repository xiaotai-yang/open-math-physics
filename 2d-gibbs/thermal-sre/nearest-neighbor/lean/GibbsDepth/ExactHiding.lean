import GibbsDepth.ExactCodes

/-!
# Codes that hide arbitrary densities exactly

The theorems of `ExactCodes.lean` in the form of `HidingCode.lean`, for arbitrary one-site densities off the
storage sites. The densities at the storage sites `U` are exactly maximally mixed. Then the codes hide the
densities exactly on `k` sites (`Hides k 0`), and the average over the ensemble is exactly the product
density.

* `exists_isFrame`: every one-site density has a frame. It uses one letter.
* `exists_exact_hiding`: the version of `HidingCode.exists_hiding_code` without error.
* `exists_exact_hiding_tiles`: independent codes on several tiles.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace ExactCodes
open HidingCode

/-- **Every one-site density has a frame.** The columns of a matrix `Φ` with unit columns and `Φ Φ† = q ρ`. -/
theorem exists_isFrame {q : ℕ} [NeZero q] {ρ : Matrix (Fin q) (Fin q) ℂ} (h : ρ.PosSemidef)
    (htr : trace ρ = 1) (J : ℕ) :
    ∃ f : Word (Fin (J + 1)) q → Fin q → ℂ, IsFrame f ρ := by
  obtain ⟨Φ, hρ, hΦ⟩ := exists_unit_columns h htr
  refine ⟨fun u i => Φ i (u 0), fun u => ?_, ?_⟩
  · refine (pow_left_inj₀ (vnorm_nonneg _) zero_le_one two_ne_zero).mp ?_
    have h1 := hΦ (u 0)
    rw [mul_apply] at h1
    have h2 : ((∑ i, ‖Φ i (u 0)‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h1]
      push_cast
      refine sum_congr rfl fun i _ => ?_
      rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul']
    rw [vnorm_sq, one_pow]
    exact_mod_cast h2
  · -- the other letters are not used
    have h1 : ∑ u : Word (Fin (J + 1)) q, ket (fun i => Φ i (u 0)) = ((q ^ J : ℕ) : ℂ) • ∑ a,
      ket (fun i => Φ i a) := by
      rw [← (Fin.consEquiv fun _ : Fin (J + 1) => Fin q).sum_comp, Fintype.sum_prod_type, smul_sum]
      refine sum_congr rfl fun a _ => ?_
      have h2 : ∀ u : Fin J → Fin q,
        ket (fun i => Φ i ((Fin.consEquiv fun _ : Fin (J + 1) => Fin q) (a, u) 0)) =
          ket fun i => Φ i a := fun u => rfl
      rw [sum_congr rfl fun u _ => h2 u, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ]
    have h2 : ∑ a, ket (fun i => Φ i a) = Φ * Φᴴ := by
      ext i j
      simp [Matrix.sum_apply, ket, vecMulVec_apply, mul_apply]
    rw [h1, h2, hρ, smul_smul]
    push_cast
    rw [pow_succ]

/-- **Hiding codes without error.** The densities of the messages `L ∈ M` are exactly maximally mixed on the
storage sites `U`, and arbitrary at the other sites. If `k log (|Λ| + 1) + log |M| ≤ c₀ |U|`, there is a
finite ensemble of codes `v e` with weights `p e`. Every code hides the densities exactly on `k` sites, and
the average of the projectors on the vectors of a message is exactly its product density. -/
theorem exists_exact_hiding (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ {Λ M : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [Fintype M] [DecidableEq M] [Nonempty M]
      (U : Finset Λ) (k : ℕ) (ξ : M → Λ → Matrix (Fin q) (Fin q) ℂ), 1 ≤ k →
      (∀ L x, (ξ L x).PosSemidef ∧ trace (ξ L x) = 1) → (∀ L, ∀ x ∈ U, ξ L x = (q : ℂ)⁻¹ • 1) →
      k * Real.log (Fintype.card Λ + 1) + Real.log (Fintype.card M) ≤ c₀ * #U →
      ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (p : E → ℝ) (v : E → M → Word Λ q → ℂ),
        (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1 ∧ (∀ e, Hides k 0 ξ (v e)) ∧
        ∀ L, ∑ e, (p e : ℂ) • vecMulVec (v e L) (star (v e L)) = productOp (ξ L) := by
  obtain ⟨c, ρ, dd, hc, hρ, -, hcode⟩ := exists_code q hq 0
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hLq : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq2
  have hLq0 : 0 < Real.log q := hL2.trans_le hLq
  set B := Real.log q / Real.log 2 with hB
  have hB0 : 0 < B := div_pos hLq0 hL2
  have hBL : B * Real.log 2 = Real.log q := div_mul_cancel₀ _ hL2.ne'
  refine ⟨min (c / (1 + B)) (ρ * Real.log 2), lt_min (by positivity) (by positivity), ?_⟩
  intro Λ M _ _ _ _ _ _ U k ξ hk hξ hU hrate
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hΛ : (1 : ℝ) ≤ Fintype.card Λ := by exact_mod_cast Fintype.card_pos (α := Λ)
  have hM : (1 : ℝ) ≤ Fintype.card M := by exact_mod_cast Fintype.card_pos (α := M)
  have hlogM := Real.log_nonneg hM
  have hlog : Real.log 2 ≤ Real.log (Fintype.card Λ + 1) := Real.log_le_log (by norm_num) (by linarith)
  set x := (k : ℝ) * Real.log (Fintype.card Λ + 1) with hx
  have hx2 : k * Real.log 2 ≤ x := mul_le_mul_of_nonneg_left hlog (by linarith)
  have hx1 : Real.log 2 ≤ x := by nlinarith
  have hu0 : (0 : ℝ) ≤ #U := Nat.cast_nonneg _
  have h1 : x + Real.log (Fintype.card M) ≤ c / (1 + B) * #U :=
    hrate.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hu0)
  have h2 : x + Real.log (Fintype.card M) ≤ ρ * Real.log 2 * #U :=
    hrate.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hu0)
  -- the digits of the messages
  let n := Nat.clog q (Fintype.card M)
  have hn : (n : ℝ) * Real.log q ≤ Real.log (Fintype.card M) + Real.log q := by
    rcases Nat.lt_or_ge 1 (Fintype.card M) with h | h
    · have h3 := Nat.pow_pred_clog_lt_self (b := q) (by omega) h
      have h4 : 0 < n := Nat.clog_pos (by omega) h
      have h5 : ((n - 1 : ℕ) : ℝ) * Real.log q ≤ Real.log (Fintype.card M) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) (by exact_mod_cast h3.le)
      rw [Nat.cast_sub h4, Nat.cast_one] at h5
      linarith
    · have h3 : n = 0 := Nat.clog_of_right_le_one h q
      rw [h3, Nat.cast_zero, zero_mul]
      linarith
  have hrate' : (k : ℝ) * Real.log (((Fintype.card Λ : ℕ) : ℝ) + 1) + Fintype.card (Fin n) *
      Real.log q ≤ c * #U := by
    rw [Fintype.card_fin]
    have h3 : Real.log q ≤ B * x := by rw [← hBL]; exact mul_le_mul_of_nonneg_left hx1 hB0.le
    calc x + n * Real.log q ≤ x + Real.log (Fintype.card M) + B * (x + Real.log (Fintype.card M)) := by
          nlinarith [mul_nonneg hB0.le hlogM]
      _ = (1 + B) * (x + Real.log (Fintype.card M)) := by ring
      _ ≤ (1 + B) * (c / (1 + B) * #U) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = c * #U := by field_simp
  obtain ⟨-, ⟨C⟩⟩ := hcode (Y := Fin n) U k (Fintype.card Λ) le_rfl (by exact_mod_cast hΛ) hk hrate'
  have hkU : k ≤ ⌊ρ * #U⌋₊ := by
    refine Nat.le_floor ?_
    have h3 : k * Real.log 2 ≤ ρ * #U * Real.log 2 := by nlinarith
    exact le_of_mul_le_mul_right h3 hL2
  have hgood : ∀ T : Finset Λ, #T ≤ k → FewSites U ⌊ρ * #U⌋₊ k T := fun T hT =>
    ⟨(card_le_card inter_subset_left).trans (hT.trans hkU), (card_le_card sdiff_subset).trans hT⟩
  -- the messages as words, and the frames
  obtain ⟨ι⟩ : Nonempty (M ↪ Word (Fin n) q) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.le_pow_clog (by omega) _)
  have hinv : ∀ L, Function.invFun ι (ι L) = L := Function.leftInverse_invFun ι.injective
  have hframe : ∀ L x, ∃ f : Word (Fin (0 + 1)) q → Fin q → ℂ, IsFrame f (ξ L x) ∧ (x ∈ U → f = store) :=
      fun L x => by
    by_cases hx : x ∈ U
    · exact ⟨store, by rw [hU L x hx]; exact isFrame_store 0 q, fun _ => rfl⟩
    · obtain ⟨f, hf⟩ := exists_isFrame (hξ L x).1 (hξ L x).2 0
      exact ⟨f, hf, fun h => absurd h hx⟩
  choose f hf hfU using hframe
  let E := Word (Fin (dd #U (Fintype.card Λ) k)) q × (Λ × Fin (0 + 1) → ZMod q)
  have hN : (0 : ℝ) < ((q ^ (Fintype.card (Fin (dd #U (Fintype.card Λ) k)) + Fintype.card Λ * (0 + 1)) : ℕ) :
      ℝ) := by
    exact_mod_cast Nat.pow_pos (by omega)
  have hE : (Fintype.card E : ℝ) =
      ((q ^ (Fintype.card (Fin (dd #U (Fintype.card Λ) k)) + Fintype.card Λ * (0 + 1)) : ℕ) : ℝ) := by
    simp only [E, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_add]
  refine ⟨E, inferInstance, inferInstance, fun _ => ((Fintype.card E : ℕ) : ℝ)⁻¹,
    fun e L => C.vec e.1 e.2 (fun y => f (Function.invFun ι y)) (ι L),
      fun _ => by positivity, ?_, fun e => ?_, fun L => ?_⟩
  · rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by rw [hE]; exact hN.ne')]
  · have h3 := (C.hides e.1 e.2 (ξ := fun y => ξ (Function.invFun ι y)) (f := fun y =>
      f (Function.invFun ι y))
      (fun y x => hf _ x) (fun y x hx => hfU _ x hx) fun T hT =>
        ⟨by rw [inter_assoc, inter_self]; exact hT.1, by
          rw [inter_sdiff_assoc, Finset.sdiff_self, inter_empty, card_empty]; exact Nat.zero_le _⟩).hides
            hgood
    intro T hT W hW L L'
    have h4 := h3 T hT W hW (ι L) (ι L')
    simp only [hinv, ι.injective.eq_iff] at h4
    exact h4
  · have h3 := C.average (ξ := fun y => ξ (Function.invFun ι y)) (f := fun y => f (Function.invFun ι y))
      (fun y x => hf _ x) (ι L)
    rw [hinv] at h3
    rw [Fintype.sum_prod_type]
    simp only [← smul_sum]
    have h4 : ∑ p, ∑ r, vecMulVec (C.vec p r (fun y => f (Function.invFun ι y)) (ι L))
        (star (C.vec p r (fun y => f (Function.invFun ι y)) (ι L))) = _ := h3
    rw [h4, smul_smul, hE]
    have h5 : ((q ^ (Fintype.card (Fin (dd #U (Fintype.card Λ) k)) + Fintype.card Λ * (0 + 1)) : ℕ) : ℂ) ≠
      0 := by
      exact_mod_cast hN.ne'
    push_cast at h5 ⊢
    rw [inv_mul_cancel₀ h5, one_smul]

/-- **Hiding codes without error on several tiles.** Independent codes on the tiles with labels in `A`. -/
theorem exists_exact_hiding_tiles (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ {Λ 𝓑 : Type} [Fintype Λ] [DecidableEq Λ] [DecidableEq 𝓑] (π : Λ → 𝓑) (A : Finset 𝓑)
      [∀ b : A, Nonempty {x // π x = b}] {M : A → Type} [∀ b, Fintype (M b)] [∀ b, DecidableEq (M b)]
      [∀ b, Nonempty (M b)] (U : ∀ b : A, Finset {x // π x = b}) (k : ℕ)
      (ξ : ∀ b : A, M b → {x // π x = b} → Matrix (Fin q) (Fin q) ℂ), 1 ≤ k →
      (∀ b L x, (ξ b L x).PosSemidef ∧ trace (ξ b L x) = 1) → (∀ b L, ∀ x ∈ U b, ξ b L x = (q : ℂ)⁻¹ • 1) →
      (∀ b : A, k * Real.log (Fintype.card {x // π x = b} + 1) + Real.log (Fintype.card (M b)) ≤ c₀ * #(U b))
        →
      ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (p : E → ℝ) (v : E → (∀ b, M b) → Word (tileSites π A) q →
        ℂ),
        (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1 ∧
        (∀ e, Hides k 0 (fun (L : ∀ b, M b) (x : tileSites π A) => ξ ⟨π x, (mem_tileSites π).mp x.2⟩
            (L ⟨π x, (mem_tileSites π).mp x.2⟩) ⟨x, rfl⟩) (v e)) ∧
        ∀ L : ∀ b, M b, ∑ e, (p e : ℂ) • vecMulVec (v e L) (star (v e L)) =
          productOp fun x : tileSites π A => ξ ⟨π x, (mem_tileSites π).mp x.2⟩
            (L ⟨π x, (mem_tileSites π).mp x.2⟩) ⟨x, rfl⟩ := by
  obtain ⟨c₀, hc, h⟩ := exists_exact_hiding q hq
  refine ⟨c₀, hc, ?_⟩
  intro Λ 𝓑 _ _ _ π A _ M _ _ _ U k ξ hk hξ hU hrate
  choose E _ _ p v hp0 hp1 hv hav using fun b : A => h (U b) k (ξ b) hk (hξ b) (hU b) (hrate b)
  refine ⟨∀ b, E b, inferInstance, inferInstance, fun e => ∏ b, p b (e b),
    fun e L => fiberVecOn π A fun b => v b (e b) (L b), fun e => prod_nonneg fun b _ => hp0 b (e b), ?_,
    fun e => ?_, fun L => ?_⟩
  · rw [← Fintype.prod_sum fun b e => p b e, prod_congr rfl fun b _ => hp1 b, prod_const_one]
  · have h2 := hides_fiberVecOn π hξ le_rfl zero_le_one (fun _ => le_rfl) fun b => hv b (e b)
    rw [mul_zero] at h2
    exact h2
  · push_cast
    rw [average_fiberVecOn π (fun b a => (p b a : ℂ)) fun b a => v b a (L b)]
    simp only [hav]
    exact fiberOpSub_productOp π fun b => ξ b (L b)

end ExactCodes
end GibbsDepth
