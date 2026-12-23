import GibbsDepth.GramBlocks
import GibbsDepth.PatchVisitAverage
import GibbsDepth.PatchVisitBlocks
import GibbsDepth.PatchVisitData
import GibbsDepth.PatchVisitFactor

/-!
# One visit of the change of scale on a patch, with circuits

`patchVisit`: the statement `CircuitVisits.PatchVisitStatement`, the circuit version of the local replacement
of Section 18.5, from Lemma 23 with blocks (`GramBlocksStatement`) and the graded transport
(`GradedTransport.GradedTransportStatement`).

**The proof.** The gates and the noise of the codes depend on a formal parameter `t`. The operators `L t` (the
new code, then the product without the marked gates) and `M t` (the old code, collected over the old seed with
a character and with the amplitudes `√C_t` of the transport, then all gates) act on the register of the new
message and the patch.
* Their Gram matrices agree up to `O(t ^ n₀)`, `n₀ = ⌊b X⌋` (`isBigO_visit`): the codes hide the message from
  words of small degree, the average over the old seed is exact below `n₀`, and the transport moves the marked
  gates into the densities.
* They have blocks of bounded scale for `|t| ≤ X ^ μ` (`columnBlocks`), so the Gram difference at `t = 1` has
  a block at the scale `e^{-c' X log X}` (`exists_delta_block`).
* Lemma 23 and Lemma 33 with blocks give the factors `B` and `W` (`exists_visit_factor`).
* The average over the new letters, the shifts and the characters is exact
  (`VisitAverage.exists_exact_average`).
-/

noncomputable section
open Matrix Finset Asymptotics Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder ComplexConjugate

namespace GibbsDepth
namespace PatchVisit
open Transport ProductLaws LocalReplacement ExactCodes GradedTransport GradedGram CircuitVisits CodeBlocks
  WordPhase QuantumCode

/-! ### Preparations -/

section Prepare
variable {q : ℕ} [NeZero q]

omit [NeZero q] in
/-- At `t = 1` the graded product is the product of the gates. -/
theorem gopT_one {V : Type*} [Fintype V] [DecidableEq V] {E : Type*} (gate : E → Gate V q) (len : E → ℕ)
    (X : ℕ) (l : List E) : gopT gate len X l 1 = gprod (l.map gate) := by
  rw [gopT, gprod, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  rw [one_pow, one_smul, add_sub_cancel]
  rfl

/-- One exponent for the costs of the gates and of the coordinates. -/
theorem exists_input_exponent (P K : ℕ) : ∃ P₁ : ℕ, ∀ X : ℕ, P * (X + 1) ^ P ≤ P₁ * (X + 1) ^ P₁ ∧
    K * (X + P * (X + 1) ^ P + 1) ^ K ≤ P₁ * (X + 1) ^ P₁ := by
  refine ⟨P + K * (P + 1) ^ K + (P + 1) * K, fun X => ⟨?_, ?_⟩⟩
  · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  · have h1 : X + P * (X + 1) ^ P + 1 ≤ (P + 1) * (X + 1) ^ (P + 1) := by
      have h2 : (X + 1) ^ P ≤ (X + 1) ^ (P + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : X + 1 ≤ (X + 1) ^ (P + 1) := by
        calc X + 1 = (X + 1) ^ 1 := (pow_one _).symm
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith [Nat.mul_le_mul_left P h2]
    calc K * (X + P * (X + 1) ^ P + 1) ^ K ≤ K * ((P + 1) * (X + 1) ^ (P + 1)) ^ K :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 K)
      _ = K * (P + 1) ^ K * (X + 1) ^ ((P + 1) * K) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

/-- The numbers for the order `⌊b X⌋` of the Gram difference. -/
theorem exists_visit_numbers {C κ₀ b : ℝ} (hb : 0 < b) : ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    8 * C ^ 2 / κ₀ ≤ (X : ℝ) ^ (3 / 4 : ℝ) ∧ 72 / κ₀ ≤ (X : ℝ) ^ (1 / 2 : ℝ) ∧ b * X / 2 ≤ ⌊b * X⌋₊ := by
  have h1 : ∀ᶠ x : ℝ in atTop, 8 * C ^ 2 / κ₀ ≤ x ^ (3 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have h2 : ∀ᶠ x : ℝ in atTop, 72 / κ₀ ≤ x ^ (1 / 2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have h3 : ∀ᶠ x : ℝ in atTop, 2 / b ≤ x := eventually_ge_atTop _
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp ((hN.eventually h1).and ((hN.eventually h2).and (hN.eventually h3)))
  refine ⟨max 1 X₀, le_max_left _ _, fun X hX => ?_⟩
  obtain ⟨h4, h5, h6⟩ := hX₀ X ((le_max_right _ _).trans hX)
  refine ⟨h4, h5, ?_⟩
  have h7 := Nat.lt_floor_add_one (b * (X : ℝ))
  have h8 := (div_le_iff₀ hb).mp h6
  linarith

end Prepare

/-! ### One visit -/

set_option maxHeartbeats 1000000 in
/-- **One visit on a patch, with exact codes and circuits.** The statement is `PatchVisitStatement`. The
hypotheses are Lemma 23 with explicit blocks and the graded form of the transport (Lemma 26). -/
theorem patchVisit (q : ℕ) [NeZero q] (hq : 2 ≤ q) (hG : GramBlocksStatement q)
    (hT : GradedTransportStatement q) : PatchVisitStatement q := by
  intro C c κ₀ P hC hc hκ₀
  obtain ⟨X₁, aG, lamG, KG, haG, hlamG, HG⟩ := hT hq C c hC hc
  obtain ⟨P₁, hP₁⟩ := exists_input_exponent P KG
  set lam : ℝ := min lamG 1 with hlam
  have hlam0 : 0 < lam := lt_min hlamG one_pos
  obtain ⟨X₂, Q, μ, hμ, hμlam, HC⟩ := columnBlocks q hq C c lam P₁ hC hc hlam0
  -- the order
  set b : ℝ := min (min aG 1) (√κ₀ / (3 * C)) with hb
  have hC0 : 0 < C := by linarith
  have hb0 : 0 < b := lt_min (lt_min haG one_pos) (div_pos (Real.sqrt_pos.mpr hκ₀) (by linarith))
  have hb1 : b ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hbG : b ≤ aG := (min_le_left _ _).trans (min_le_left _ _)
  have hbC : 9 * C ^ 2 * b ^ 2 ≤ κ₀ := by
    have h1 : b * (3 * C) ≤ √κ₀ := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [Real.sq_sqrt hκ₀.le] at h2
    calc 9 * C ^ 2 * b ^ 2 = (b * (3 * C)) ^ 2 := by ring
      _ ≤ κ₀ := h2
  obtain ⟨X₃, P', HF⟩ := exists_visit_factor (q := q) hq hG (C := C) hC hμ (hμlam.trans (min_le_right _ _))
    hb0 Q
  obtain ⟨X₄, HA⟩ := VisitAverage.exists_exact_average q C
  obtain ⟨X₅, hX₅1, HN⟩ := exists_visit_numbers (C := C) (κ₀ := κ₀) hb0
  refine ⟨max (max (max X₁ X₂) (max X₃ X₄)) (max X₅ (2 * q ^ 3)), 2, P', μ * b / 8, by positivity, ?_⟩
  intro V _ _ E dist X F gate len l mark _ D I hX hF tri grow H hmark hD hDI hIC hV hgate m y₀ κ k₁ S Y' D₁ D₂
    _ _ _ _ _ _ _ _ U good₁ good₂ c₁ c₂ p₁ r₁ p₂ r₂ Mg a s w δ c₀ σ σ' hUne hrim hsparse hy₀ hy₀X hκκ hk₁
      hgood
    hm3 hm5 hMg hc₀ hδ hσ hlσ hσ' hσσ' hlσ'
  have hX1 : X₁ ≤ X := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hX
  have hX2 : X₂ ≤ X := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hX
  have hX3 : X₃ ≤ X := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hX
  have hX4 : X₄ ≤ X := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hX
  have hX5 : X₅ ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX6 : 2 * q ^ 3 ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hXone : 1 ≤ X := hX₅1.trans hX5
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hXone
  obtain ⟨hn1, hn2, hn3⟩ := HN X hX5
  set l' := l.filter fun e => ¬ mark e with hl'
  have hσ1 : σ ≤ 1 := VisitData.spread_le_one hXone hUne hδ
  -- the data on the patch and the graded transport
  obtain ⟨U', v, cV, τV, hU'I, hU', hext, hnear, hτV, hcV, hresO, hresN⟩ :=
    VisitData.exists_patch_data (X := X) (m := m) (a := a) hq hc₀ hδ hσ
  have hrim' : ∀ x ∈ U', x ∈ near dist D ((X : ℝ) / 8) ∨ x ∉ near dist D X := fun x hx =>
    hrim ⟨x, hU'I hx⟩ ((hU' ⟨x, hU'I hx⟩).mp hx)
  obtain ⟨N₀, Ωc, Cc, 𝒜, _, Sα, bα, Wα, hΩ, htr, hS, hbα, hW, hcoord, hreal, hfew, hCc0, hdb⟩ :=
    HG hX1 hF tri grow H hmark hD hDI hV hrim' hgate hnear hτV hcV hσ hσ1 hlσ hσ' hσσ' hm3 hm5
  -- the weights
  obtain ⟨g, hg0, hg⟩ := HA hX4 hU' (fun x _ => ⟨(hext x).2.1, (hext x).2.2⟩) hIC hm3 hc₀ hδ hσ hσ1 hσ' hσσ'
    hlσ' hS hbα hW hcoord hreal hfew
  -- the coordinates are close to one
  have hCn : ∀ (t : ℂ), ‖t‖ ≤ (X : ℝ) ^ lamG → ∀ z w', ‖evalP N₀ (Cc z w') t - 1‖ ≤ 1 / 100 :=
    fun t ht z w' =>
    norm_evalP_sub_one_le (hdb t ht) z w'
  have hN₀ : 1 ≤ N₀ := by
    by_contra h0
    have h1 : N₀ = 0 := by omega
    have h2 := hCn 0 (by rw [norm_zero]; positivity) (fun _ => (0, 0)) (fun _ => (0, 0))
    rw [h1, evalP, range_zero, sum_empty, zero_sub, norm_neg, norm_one] at h2
    norm_num at h2
  -- the graded vectors
  have hlamX : (X : ℝ) ^ lam ≤ X := by
    calc (X : ℝ) ^ lam ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hXr (min_le_right _ _)
      _ = X := Real.rpow_one _
  have hlamp : 0 < (X : ℝ) ^ lam := by positivity
  obtain ⟨hGo, hGn, hη⟩ := VisitData.gradedData_visit (w := w) (m := m) (a := a) hq hX6 hlamp.le hlamX hc₀ hδ
    hσ
    hσ' hσσ'
  -- the blocks for the columns
  have hgate' : ∀ e ∈ l, HasBlock (F * (P₁ * (X + 1) ^ P₁)) (P₁ * (X + 1) ^ P₁) (sizeBound c X (len e))
      (restrict (gate e).supp ((gate e).op - 1)) := fun e he =>
    (hgate e he).mono (Nat.mul_le_mul_left _ (hP₁ X).1) (hP₁ X).1
  have hdb' : ∀ t : ℂ, ‖t‖ ≤ (X : ℝ) ^ lam → HasBlock (F * (P₁ * (X + 1) ^ P₁)) (P₁ * (X + 1) ^ P₁) (1 / 100)
      (diagonal fun r : Word ((I × Fin 2) ⊕ (I × Fin 2)) q =>
        evalP N₀ (Cc (lab fun i => r (Sum.inl i)) (lab fun i => r (Sum.inr i))) t - 1) := fun t ht =>
    (hdb t (ht.trans (Real.rpow_le_rpow_of_exponent_le hXr (min_le_left _ _)))).mono
      (Nat.mul_le_mul_left _ (hP₁ X).2) (hP₁ X).2
  -- the numbers for the order
  set n₀ : ℕ := ⌊b * X⌋₊ with hn₀
  have hn₀b : (n₀ : ℝ) ≤ b * X := Nat.floor_le (by positivity)
  have hn₀X : n₀ ≤ X := by
    have : (n₀ : ℝ) ≤ X := hn₀b.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hb1)
    exact_mod_cast this
  have hrX : ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ ≤ X := by
    refine Nat.floor_le_of_le ?_
    calc (X : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hXr (by norm_num)
      _ = X := Real.rpow_one _
  have hgood' := fun (w₁ w₂ : List E) (hw₁ : ∀ e ∈ w₁, e ∈ l) (hw₂ : ∀ e ∈ w₂, e ∈ l) =>
    good_words (n₀ := n₀) hC H hsparse hκ₀ hb0.le hb1 hbC hy₀ hy₀X hn1 hn2 hκκ hn₀b
      (hn₀X.trans ((by omega : X ≤ 2 * X).trans hk₁)) (good := fun T => good₁ T ∧ good₂ T) hgood hw₁ hw₂
  have hfew' : ∀ z (n : ℕ), ∃ (ι : Type) (_ : Fintype ι) (Tl : ι → Finset I)
      (f : ι → (I → Fin q × Fin q) → ℂ),
      (∀ i, #(Tl i) ≤ n + ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ ∧ ∀ w w', (∀ x ∈ Tl i, w x = w' x) → f i w = f i w') ∧
        ∀ w, Cc z w n = ∑ i, f i w := fun z n => by
    obtain ⟨ι, hι, Tl, f, h1, h2⟩ := hfew z n
    refine ⟨ι, hι, Tl, f, fun i => ⟨?_, (h1 i).2.2⟩, h2⟩
    have h3 := Nat.le_floor (h1 i).1
    rwa [add_comm, Nat.floor_add_natCast (by positivity), add_comm] at h3
  have hR : (Fintype.card (S ⊕ Y') : ℝ) ≤ C * X ^ 4 := by
    refine le_trans ?_ hV
    have h1 := (Nat.le_add_left _ _).trans (card_digits_le hq c₂)
    have h2 : #U ≤ Fintype.card V :=
      (card_le_univ U).trans (Fintype.card_le_of_injective _ Subtype.val_injective)
    exact_mod_cast h1.trans h2
  -- the factors for one choice of letters, shifts and characters
  have hfactor : ∀ (a' : I → Fin q × Fin q) (s' : I → Fin (m + 2) → ZMod q) (k : Word S q),
      ∃ B Bi W : Op V q, W ∈ unitary (Op V q) ∧ B * Bi = 1 ∧
        gprod (l.map gate) * cols I (charCol I (labelVecs c₁ p₁ r₁ Mg a s (labelFrame U w δ c₀ σ))
          (rootAmp N₀ Cc Mg a' a s' s 1) k) = B * W * (gprod (l'.map gate) *
            cols I (labelVecs c₂ p₂ r₂ Mg a' s' (labelFrame U w δ (nextCenter m c₀ σ a) σ'))) ∧
        ‖B - 1‖ + ‖Bi - 1‖ ≤ Real.exp (-(μ * b / 8 * (X * Real.log X))) ∧
        (∀ N : ℕ, ∃ β : Op V q, HasBlock (F * (P' * (X + N + 1) ^ P'))
          (P' * (X + 1) ^ P' * (Nat.log 2 (N + 2) + 1)) (Real.exp (-(μ * b / 8 * (X * Real.log X)))) β ∧
            ‖β - (B - 1)‖ ≤ (1 / 2) ^ N) ∧
        ∀ N : ℕ, ApproxOn (F * (P' * (X + N + 1) ^ P')) (P' * (X + 1) ^ P' * (Nat.log 2 (N + 2) + 1))
          ((1 / 2) ^ N) W := by
    intro a' s' k
    obtain ⟨hdisc, hL0, hM0, hL0b, hM0b, hCf, hEL, hEM⟩ := HC hX2 hF hV H.length_le H.len_pos
      (List.filter_sublist (p := fun e => ¬ mark e)) hgate' c₁ c₂ p₁ r₁ p₂ r₂ Mg a a' s s' k hm5 hGo hGn hη
        hUne
      hCc0 hdb' _ _ rfl rfl
    have hord := isBigO_visit (l' := l') hq c₁ c₂ p₁ r₁ p₂ r₂ hMg a a' s s' hlamp hGo hGn k (n₀ := n₀)
      (fun e he => List.mem_of_mem_filter he) hgood' hN₀ hCc0 hreal hfew'
      (by omega) (Ω := fun z t => evalP N₀ (Ωc z) t) (Ξ := fun z t => gdens U' I (newOne v τV σ') z t)
      (fun z t => SupportedOn.sum fun n _ => ((hΩ z n).1).smul _) (fun z t => supportedOn_prodDens I _)
      (fun z t => by
        dsimp only
        rw [← hcoord z t, map_sum]
        simp only [map_smul, hresO])
      (fun z t => hresN σ' z t) (fun z => by
        obtain ⟨N', R, hR0, hRt⟩ := htr z
        refine (isBigO_evalP (n₀ := n₀) fun n hn => hR0 n (hn.trans_le (Nat.floor_le_floor ?_))).congr_left
          fun t => (hRt t).symm
        gcongr) rfl rfl
    obtain ⟨B, Bi, W, hWu, hBB, hfac, hnorm, hblk, hcirc⟩ := HF hX3 hF hV hR hn3 hn₀X
      (fun t => stepOp_blank I gate len X l' _ t) (fun t => stepOp_blank I gate len X l _ t) hdisc hL0 hM0
        hL0b
      hM0b hCf hEL hEM hord
    refine ⟨B, Bi, W, hWu, hBB, ?_, hnorm, hblk, hcirc⟩
    have h1 := factor_cols I gate len X l hfac
    rwa [gradedFrame_old, gradedFrame_new, gopT_one, gopT_one] at h1
  choose B Bi W hWu hBB hfac hnorm hblk hcirc using hfactor
  refine ⟨(I → Fin q × Fin q) × (I → Fin (m + 2) → ZMod q) × Word S q, inferInstance,
    fun e => g e.1 / (Fintype.card (I → Fin (m + 2) → ZMod q) * Fintype.card (Word S q)), fun e => e.1,
    fun e => e.2.1, fun e => B e.1 e.2.1 e.2.2, fun e => Bi e.1 e.2.1 e.2.2, fun e => W e.1 e.2.1 e.2.2,
    fun e => div_nonneg (hg0 _) (by positivity), fun e => hWu _ _ _, fun e => hBB _ _ _, fun e => hnorm _ _ _,
    fun e N => hblk _ _ _ N, fun e N => hcirc _ _ _ N, fun ω hω => ?_⟩
  exact hg Mg s _ (fun a' s' => labelVecs c₂ p₂ r₂ Mg a' s' (labelFrame U w δ (nextCenter m c₀ σ a) σ'))
    (fun a' s' => rootAmp N₀ Cc Mg a' a s' s 1)
    (fun a' s' l y => norm_rootAmp_sq hreal Mg a' a s' s
      (hCn 1 (by rw [norm_one]; exact Real.one_le_rpow hXr hlamG.le)) l y) hfac ω hω

/-- One visit on a patch, with Lemma 23 supplied by `gramBlocks`. The graded transport is the only
hypothesis. -/
theorem patchVisit_of_transport (q : ℕ) [NeZero q] (hq : 2 ≤ q) (hT : GradedTransportStatement q) :
    PatchVisitStatement q := patchVisit q hq (gramBlocks q hq) hT

end PatchVisit
end GibbsDepth
