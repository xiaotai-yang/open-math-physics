import GibbsDepth.CircuitStages
import GibbsDepth.ExactRoomAux
import GibbsDepth.BlockEnsemble

/-!
# Tools for one change of scale with circuits

The steps between the parts of `CircuitStep.lean`. After the stages a branch is `W V₀` applied to an input
`ν`, with weak gates `W = gprod ws` that are conjugated by the unitaries (`exists_separated_layers`), and
`V₀` a product of ideal unitary layers.

* `exists_rounded_push`: **rounding of a conjugated weak change.** If the unitaries have approximate
  circuits and `g - 1` has an approximate block, then `U g U⁻¹` is close to a gate with the same support and
  with exact data at the same scale. Only the gates in the cone of `g` matter.
* `exists_series_block`: **exact blocks from exact data.** The truncated series for `y (1 + r)⁻¹` has an
  exact block.
* `exists_change`: **the change `D = W̃ ds W⁻¹`** from the weak gates `W` to their rounded versions `W̃`,
  with defects `ds` in between, as a product of tiny local gates (`WeakProduct`).
* `exists_rounded_branch`, `exists_rounded_list`: the rounding of all weak gates of a branch after the
  stages, and of a list in weak form before the visits, with the change `D`.
* `mul_inputDens_congr`: operators that agree on all words that differ from `w` only on `R` agree on the
  input.
* `inputDens_of_state`: the final inputs of the stages, one maximally mixed spin in every tile.
* `card_filter_points_le`: a set with one point in every tile is sparse, as in `PhysicalFramesStatement`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open Blocks WordPhase GateBlocks ExactRoom DataRepair

namespace CircuitStep

/-! ### Rounding of conjugated weak changes -/

section Rounding
variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {S : Finset V} {F T : ℕ} {α ζ ε : ℝ}
  {A : Op V q}

theorem exOn_conjTranspose (h : ExOn S F T α A) : ExOn S F T α Aᴴ := by
  obtain ⟨B, h1, rfl⟩ := h
  exact ⟨Bᴴ, h1.conjTranspose, map_star (embed S) B⟩

/-- The gate `1 + B` for a small matrix `B` on the spins of `S`. A block of `B` is a block of its change. -/
theorem exists_gate_of_norm (S : Finset V) (B : Op S q) (hB : ‖B‖ ≤ ζ) (hζ : ζ ≤ 1 / 2) :
    ∃ g : Gate V q, g.supp = S ∧ g.op = 1 + embed S B ∧ g.size ≤ 3 * ζ ∧
      ∀ {d w : ℕ} {α : ℝ}, HasBlock d w α B → HasBlock d w α (restrict g.supp (g.op - 1)) := by
  have hB1 : ‖B‖ ≤ 1 / 2 := hB.trans hζ
  have hop := oneAddGate_op S B (by linarith)
  refine ⟨oneAddGate S B (by linarith), rfl, hop, ?_, fun {d w α} h => ?_⟩
  · have h1 : ‖(oneAddGate S B (by linarith)).op - 1‖ ≤ ζ := by
      rw [hop, add_sub_cancel_left, norm_embed]
      exact hB
    have h2 : (oneAddGate S B (by linarith)).inv - 1 =
        (oneAddGate S B (by linarith)).inv * (1 - (oneAddGate S B (by linarith)).op) := by
      rw [Matrix.mul_sub, Matrix.mul_one, (oneAddGate S B (by linarith)).inv_op]
    have h3 : ‖(oneAddGate S B (by linarith)).inv - 1‖ ≤ 2 * ζ := by
      rw [h2]
      refine (norm_mul_le _ _).trans (mul_le_mul (norm_oneAddGate_inv_le S B hB1) ?_ (norm_nonneg _)
        (by norm_num))
      rw [norm_sub_rev]; exact h1
    rw [Gate.size]
    linarith
  · rw [hop, add_sub_cancel_left]
    change HasBlock d w α (restrict S (embed S B))
    rwa [restrict_embed]

/-- The gate `1 + A` for an operator with an exact block at a scale of at most `1/2`. -/
theorem exists_gate_of_exOn (hq : 2 ≤ q) (hF : synthDepth q 1 ≤ F) (hT : 1 ≤ T) (h : ExOn S F T ζ A)
    (hζ : ζ ≤ 1 / 2) :
    ∃ g : Gate V q, g.supp = S ∧ g.op = 1 + A ∧ ExactData F T ζ g ∧ g.size ≤ 3 * ζ := by
  have h0 := h.pos
  have hY := h
  obtain ⟨B, hB, rfl⟩ := h
  obtain ⟨g, rfl, h2, h3, -⟩ := exists_gate_of_norm S B hB.norm_le hζ
  have hZ : ExOn g.supp F T ζ (0 : Op V q) :=
    ((ExOn.of_norm_le (S := (∅ : Finset V)) hq (supportedOn_zero _) (by simpa using hF) le_rfl h0
      (by rw [norm_zero]; exact h0.le)).mono_region (empty_subset _)).mono hT
  refine ⟨g, rfl, h2, exactData_of hY hZ (by linarith) ?_, h3⟩
  rw [h2, add_sub_cancel_left, add_zero, inv_one, Matrix.mul_one]

omit [NeZero q] in
/-- Products of contractions: the errors add. -/
theorem norm_list_prod_sub_le_mul {ι : Type*} {f g : ι → Op V q} {l : List ι} (hf : ∀ i ∈ l, ‖f i‖ ≤ 1)
    (hg : ∀ i ∈ l, ‖g i‖ ≤ 1) (hfg : ∀ i ∈ l, ‖f i - g i‖ ≤ ε) :
    ‖(l.map f).prod‖ ≤ 1 ∧ ‖(l.map g).prod‖ ≤ 1 ∧ ‖(l.map f).prod - (l.map g).prod‖ ≤ l.length * ε := by
  induction l with
  | nil => exact ⟨GateCalculus.norm_one_le, GateCalculus.norm_one_le, by simp⟩
  | cons i l ih =>
    rw [List.forall_mem_cons] at hf hg hfg
    obtain ⟨h1, h2, h3⟩ := ih hf.2 hg.2 hfg.2
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    refine ⟨(norm_mul_le _ _).trans (mul_le_one₀ hf.1 (norm_nonneg _) h1),
      (norm_mul_le _ _).trans (mul_le_one₀ hg.1 (norm_nonneg _) h2), ?_⟩
    have e : f i * (l.map f).prod - g i * (l.map g).prod =
        (f i - g i) * (l.map f).prod + g i * ((l.map f).prod - (l.map g).prod) := by
      rw [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [e]
    push_cast
    calc _ ≤ ‖f i - g i‖ * ‖(l.map f).prod‖ + ‖g i‖ * ‖(l.map f).prod - (l.map g).prod‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ε * 1 + 1 * (l.length * ε) := add_le_add
          (mul_le_mul hfg.1 h1 (norm_nonneg _) ((norm_nonneg _).trans hfg.1))
          (mul_le_mul hg.1 h3 (norm_nonneg _) zero_le_one)
      _ = _ := by ring

/-- Conjugation by nearly equal contractions. -/
theorem norm_conj_sub_conj_le {n : Type*} [Fintype n] [DecidableEq n] {P V b c : Matrix n n ℂ} {a : ℝ}
    (hP : ‖P‖ ≤ 1) (hV : ‖V‖ ≤ 1) (hPV : ‖P - V‖ ≤ a) (hb : ‖b‖ ≤ ζ) (hbc : ‖b - c‖ ≤ ε) (hζ : ζ ≤ 1 / 2) :
    ‖P * b * Pᴴ - V * c * Vᴴ‖ ≤ a + ε := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hPV
  have hζ0 : 0 ≤ ζ := (norm_nonneg _).trans hb
  have hP' : ‖Pᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  have hV' : ‖Vᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  have hPV' : ‖(P - V)ᴴ‖ ≤ a := by rwa [l2_opNorm_conjTranspose]
  have key : ∀ {A B C : Matrix n n ℂ} {x y z : ℝ}, ‖A‖ ≤ x → ‖B‖ ≤ y → ‖C‖ ≤ z → ‖A * B * C‖ ≤ x * y * z :=
    fun {A B C x y z} hA hB hC => (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA))) hC
      (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hA) ((norm_nonneg _).trans hB)))
  have e : P * b * Pᴴ - V * c * Vᴴ = (P - V) * b * Pᴴ + V * b * (P - V)ᴴ + V * (b - c) * Vᴴ := by
    rw [conjTranspose_sub]
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [e]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (key hPV hb hP') (key hV hb hPV'))) (key hV hbc hV'))).trans ?_
  nlinarith

/-- **Rounding of a conjugated weak change.** All gates of `U` are unitary with approximate circuits of
depth `F T`, work `T` and error `ε`, and `g - 1` has a block at the scale `ζ ≤ 1/2` up to `ε`. If at most
`m` gates of `U` are in the cone of `g`, then `U g U⁻¹` is within `(2 m + 1) ε` of a gate on the same cone
with exact data at the same scale. -/
theorem exists_rounded_push (hq : 2 ≤ q) {m : ℕ} {U : List (Gate V q)} {g : Gate V q}
    (hF : synthDepth q 1 ≤ F) (hT : 1 ≤ T) (hε : 0 ≤ ε) (hζ : ζ ≤ 1 / 2)
    (hU : ∀ u ∈ U, u.IsUnitary ∧ ApproxOn (F * T) T ε (restrict u.supp u.op))
    (hg : ∃ b : Op g.supp q, HasBlock (F * T) T ζ b ∧ ‖b - restrict g.supp (g.op - 1)‖ ≤ ε)
    (hm : (hit U.reverse g.supp).length ≤ m) :
    ∃ g' : Gate V q, g'.supp = (Gate.push U g).supp ∧ ExactData F ((2 * m + 1) * T) ζ g' ∧ g'.size ≤ 3 * ζ ∧
      ‖g'.op - (Gate.push U g).op‖ ≤ (2 * m + 1) * ε := by
  obtain ⟨b, hb, hbg⟩ := hg
  have hζ0 := hb.pos
  -- exact blocks close to the unitaries
  have hA : ∀ u : Gate V q, ∃ A : Op V q, u ∈ U → ExOn u.supp F T 1 A ∧ ‖A - u.op‖ ≤ ε := fun u => by
    by_cases hu : u ∈ U
    · obtain ⟨A, h1, h2⟩ := (hU u hu).2.exists_block
      refine ⟨embed u.supp A, fun _ => ⟨⟨A, h1, rfl⟩, ?_⟩⟩
      rwa [← embed_restrict u.supp_op, ← map_sub, norm_embed]
    · exact ⟨0, fun h => absurd h hu⟩
  choose A hA using hA
  set h := (hit U.reverse g.supp).reverse with hh
  set C := cone U.reverse g.supp with hC
  have hmem : ∀ u ∈ h, u ∈ U ∧ u.supp ⊆ C := fun u hu => by
    have h1 := List.mem_reverse.mp hu
    exact ⟨List.mem_reverse.mp (mem_of_mem_hit h1), supp_subset_cone h1⟩
  have hlen : h.length ≤ m := by rwa [hh, List.length_reverse]
  have hun : ∀ u ∈ h, u.IsUnitary := fun u hu => (hU u (hmem u hu).1).1
  obtain ⟨hP1, hV1, hPV⟩ := norm_list_prod_sub_le_mul (f := A) (g := Gate.op) (l := h) (ε := ε)
    (fun u hu => (hA u (hmem u hu).1).1.norm_le) (fun u hu => LocalProjection.norm_unitary_le_one (hun u hu))
    fun u hu => (hA u (hmem u hu).1).2
  set P := (h.map A).prod with hP
  have eV : (h.map Gate.op).prod = gprod h := rfl
  rw [eV] at hV1 hPV
  have hPm : ‖P - gprod h‖ ≤ m * ε := hPV.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hε)
  have hPE : ExOn C F (m * T) 1 P := by
    have h1 := ExOn.list_prod (S := C) (F := F) (l := h) (B := A) (Tf := fun _ => T) (β := fun _ => 1)
      fun u hu => (hA u (hmem u hu).1).1.mono_region (hmem u hu).2
    simp only [List.map_const', List.sum_replicate, List.prod_replicate, one_pow, smul_eq_mul] at h1
    exact h1.mono (Nat.mul_le_mul_right T hlen)
  have hb' : ExOn C F T ζ (embed g.supp b) :=
    ExOn.mono_region ⟨b, hb, rfl⟩ (subset_cone U.reverse g.supp)
  have hB := (hPE.mul hb').mul (exOn_conjTranspose hPE)
  rw [one_mul, mul_one] at hB
  obtain ⟨g', h1, h2, h3, h4⟩ := exists_gate_of_exOn hq hF (T := (2 * m + 1) * T)
    (hT.trans (Nat.le_mul_of_pos_left T (by omega))) (hB.mono (le_of_eq (by ring))) hζ
  refine ⟨g', h1, h3, h4, ?_⟩
  -- the error
  have e1 : (Gate.push U g).op - 1 = gprod h * (g.op - 1) * (gprod h)ᴴ := by
    rw [Gate.push_op_sub_one, conj_eq_hit_reverse U (g.supp_op.sub (SupportedOn.one _)), ← hh,
      ginv_eq_conjTranspose hun]
  have hbn : ‖embed g.supp b‖ ≤ ζ := by rw [norm_embed]; exact hb.norm_le
  have hbg' : ‖embed g.supp b - (g.op - 1)‖ ≤ ε := by
    rwa [← embed_restrict (g.supp_op.sub (SupportedOn.one _)), ← map_sub, norm_embed]
  have e2 : g'.op - (Gate.push U g).op =
      P * embed g.supp b * Pᴴ - gprod h * (g.op - 1) * (gprod h)ᴴ := by rw [h2, ← e1]; abel
  rw [e2]
  refine (norm_conj_sub_conj_le hP1 hV1 hPm hbn hbg' hζ).trans ?_
  have hm0 : (0 : ℝ) ≤ m * ε := by positivity
  linarith

/-- **Exact blocks from exact data.** For `g - 1 = y (1 + r)⁻¹` the truncated series `y ∑_{i < N} (-r)ⁱ` has
an exact block at twice the scale. The factor `F` stays in the depth, and the work grows only by the
logarithm of `N`. -/
theorem exists_series_block (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ {V : Type} [Fintype V]
    [DecidableEq V] {F T : ℕ} {a : ℝ} {g : Gate V q}, 1 ≤ F → a ≤ 1 / 2 → ExactData F T a g → ∀ N : ℕ,
    ∃ B : Op g.supp q,
      HasBlock (F * (C * (#g.supp + T + N + 1) ^ K)) (2 * T + 2 * indexSize N) (2 * a) B ∧
        ‖B - restrict g.supp (g.op - 1)‖ ≤ (1 / 2) ^ N := by
  let s : ℕ × ℕ × ℕ → ℕ := fun p => p.1 + p.2.1 + p.2.2
  have key : PolyBound s fun p => p.2.1 + sumDepth q (indexSize p.2.2)
      (p.1 + (p.2.1 + indexSize p.2.2)) (p.2.2 * prodDepth p.2.1 (indexSize p.2.2) (p.2.2 * p.2.1)) := by
    have h1 : PolyBound s fun p => p.1 := .of_le fun p => by simp only [s]; omega
    have h2 : PolyBound s fun p => p.2.1 := .of_le fun p => by simp only [s]; omega
    have h3 : PolyBound s fun p => p.2.2 := .of_le fun p => by simp only [s]; omega
    exact h2.add (h3.sumDepth q (h1.add (h2.add h3.indexSize)) (h3.mul (h2.prodDepth h3 (h3.mul h2))))
  obtain ⟨C, K, key⟩ := key
  refine ⟨C, K, fun {V} _ _ {F T a g} hF ha ⟨y, r, hy, hr, hu, he⟩ N => ?_⟩
  have ha0 := hy.pos
  have hr1 : ‖r‖ ≤ 1 / 2 := hr.norm_le.trans ha
  have hN : N ≤ 2 ^ indexSize N := (Nat.le_add_right N 2).trans (indexSize_spec N)
  have hS := hr.powerSum hq hN (indexSize_spec N) (fun i => (-1) ^ i) (β := 2) two_pos (by
    refine (sum_le_sum fun i _ => ?_).trans (sum_geometric_two_le N)
    rw [norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact pow_le_pow_left₀ ha0.le ha i)
  set S := ∑ i ∈ range N, ((-1 : ℂ) ^ i) • r ^ i with hSdef
  refine ⟨y * S, ?_, ?_⟩
  · have h1 := hy.mul hS
    rw [mul_comm a 2] at h1
    refine h1.mono ?_ (by omega)
    have h2 := key (#g.supp, T, N)
    simp only [s] at h2
    refine le_trans ?_ (Nat.mul_le_mul_left F h2)
    rw [Fintype.card_coe, mul_add]
    refine Nat.add_le_add_left ?_ _
    refine le_trans (SlowBlocks.sumDepth_mono le_rfl ?_) (SlowBlocks.sumDepth_mul_le hF _ _ _ _)
    calc N * prodDepth T (indexSize N) (N * (F * T)) = N * prodDepth T (indexSize N) (F * (N * T)) := by
          rw [mul_left_comm]
      _ ≤ N * (F * prodDepth T (indexSize N) (N * T)) :=
          Nat.mul_le_mul_left _ (SlowBlocks.prodDepth_mul_le hF _ _ _)
      _ = _ := by ring
  · have h1 : (1 + r) * S = 1 - (-r) ^ N := by
      have h2 := mul_neg_geom_sum (-r) N
      rw [sub_neg_eq_add] at h2
      rw [← h2, hSdef]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [neg_pow r, ← map_one (algebraMap ℂ (Op g.supp q)), ← map_neg, ← map_pow, ← Algebra.smul_def]
    have hdet : IsUnit (1 + r).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
    have h3 : y * S - y * (1 + r)⁻¹ = -(y * ((1 + r)⁻¹ * (-r) ^ N)) := by
      have h4 : S = (1 + r)⁻¹ * (1 - (-r) ^ N) := by
        rw [← h1, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      rw [h4, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub]
      abel
    have h5 : ‖(1 + r)⁻¹‖ ≤ 2 := by
      refine (norm_inv_one_add_le (by linarith)).trans ?_
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h6 : ‖(-r) ^ N‖ ≤ (1 / 2) ^ N := by
      rcases N.eq_zero_or_pos with rfl | hN0
      · rw [pow_zero, pow_zero]; exact GateCalculus.norm_one_le
      · refine (norm_pow_le' _ hN0).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ N)
        rwa [norm_neg]
    rw [he, h3, norm_neg]
    calc ‖y * ((1 + r)⁻¹ * (-r) ^ N)‖ ≤ ‖y‖ * (‖(1 + r)⁻¹‖ * ‖(-r) ^ N‖) :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ a * (2 * (1 / 2) ^ N) := mul_le_mul hy.norm_le (mul_le_mul h5 h6 (norm_nonneg _) (by norm_num))
          (by positivity) ha0.le
      _ ≤ (1 / 2) ^ N := by
          have h7 : (0 : ℝ) < (1 / 2) ^ N := by positivity
          nlinarith

end Rounding

/-! ### The change of the weak gates -/

section Change
variable {L q : ℕ} [NeZero L] {ρ ρ' N N' : ℕ} {ε δ : ℝ} {l' ds : List (Gate (Site L) q)}

/-- A site in the cone of a set that is moved twice. -/
theorem not_disjoint_ball {Z Z' : Finset (Site L)} {x : Site L} {r : ℕ} (h : Z' ⊆ nbhd Z r) (hx : x ∈ Z') :
    ¬ Disjoint Z (nbhd {x} r) := by
  rw [← disjoint_nbhd_comm]
  exact fun hd => disjoint_left.mp hd (h hx) (mem_singleton_self x)

/-- **The change `D = W̃ ds W⁻¹`.** Let `W` be the product of weak gates `G i`, let `R i` be close to `G i`
with the same support, and let `ds` be a product of defects. Then `D W = W̃ ds`, with `W̃` the product of
the gates `R i`, for a product `D` of local gates: the relative changes `(G i)⁻¹ (R i)` and the defects,
moved through `W`. All conjugations stay in cones of radius `ρ ≤ ρ'`. -/
theorem exists_change {ι : Type*} {G R : ι → Gate (Site L) q} {l : List ι}
    (hl : CommonAmplitude ρ N 1 (l.map G))
    (hR : ∀ i ∈ l, (R i).supp = (G i).supp ∧ (R i).CostLE 1 ∧ ‖(R i).op - (G i).op‖ ≤ ε) (hε : 0 ≤ ε)
    (hδ : 0 ≤ δ) (hds : WeakProduct ρ' N' δ ds) (hρ : ρ ≤ ρ') :
    ∃ D : List (Gate (Site L) q), gprod D * gprod (l.map G) = gprod (l.map R) * gprod ds ∧
      WeakProduct (5 * ρ') ((4 * ρ + 1) ^ 2 * N + (2 * ρ + 1) ^ 2 * N')
        ((6 * ε + δ) * Real.exp (4 * ((6 * ρ' + 1) ^ 2 * N : ℕ))) D := by
  classical
  set Q := ratioList G R l with hQ
  have hprod : gprod (l.map R) = gprod (l.map G) * gprod Q := gprod_ratioList G R l
  have hexp : ∀ {x : ℕ}, x ≤ 4 * ((6 * ρ' + 1) ^ 2 * N) →
      Real.exp (x : ℝ) ≤ Real.exp (4 * ((6 * ρ' + 1) ^ 2 * N : ℕ)) := fun {x} hx => by
    rw [Real.exp_le_exp]; exact_mod_cast hx
  have hl₂ : ∀ l₁ i l₂, l = l₁ ++ i :: l₂ → CommonAmplitude ρ N 1 (l₂.map G) := fun l₁ i l₂ e =>
    hl.sublist (by rw [e]; exact ((List.sublist_cons_self i l₂).trans (List.sublist_append_right l₁ _)).map G)
  have hs : ∀ i ∈ l, ((G i).symm.mul (R i)).supp = (G i).supp := fun i hi => by
    change (G i).supp ∪ (R i).supp = _
    rw [(hR i hi).1, union_self]
  have hcone : ∀ l₁ i l₂, l = l₁ ++ i :: l₂ →
      (Gate.conj (l₂.map G) ((G i).symm.mul (R i))).supp ⊆ nbhd (G i).supp ρ := fun l₁ i l₂ e => by
    rw [Gate.conj_supp, hs i (by rw [e]; simp)]
    exact (hl₂ l₁ i l₂ e).cone_subset _
  -- the factors of the ratio
  have hQ1 : ∀ g ∈ Q, ∃ i ∈ l, g.supp ⊆ nbhd (G i).supp ρ ∧
      g.size ≤ 6 * ε * Real.exp (2 * ((4 * ρ + 1) ^ 2 * N : ℕ)) := by
    intro g hg
    obtain ⟨l₁, i, l₂, e, rfl⟩ := mem_ratioList.mp hg
    have hi : i ∈ l := by rw [e]; simp
    obtain ⟨x, hx⟩ := exists_ball (hl.diam (List.mem_map_of_mem hi))
    refine ⟨i, hi, hcone l₁ i l₂ e, ?_⟩
    refine ((hl₂ l₁ i l₂ e).size_conj_le zero_le_one (r := ρ) (x := x) (by rw [hs i hi]; exact hx)).trans ?_
    rw [show 2 * (ρ + ρ) + 1 = 4 * ρ + 1 by ring, mul_one]
    refine mul_le_mul_of_nonneg_right ((Gate.size_symm_mul_le _ _).trans ?_) (Real.exp_pos _).le
    have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    calc ‖(R i).op - (G i).op‖ * (‖(G i).inv‖ + ‖(R i).inv‖) ≤ ε * (3 + 3) :=
          mul_le_mul (hR i hi).2.2 (add_le_add ((hl.cost _ (List.mem_map_of_mem hi)).2.trans he)
            ((hR i hi).2.1.2.trans he)) (by positivity) hε
      _ = 6 * ε := by ring
  refine ⟨(Q ++ ds).map (Gate.push (l.map G)), ?_, ?_, ?_, ?_⟩
  · rw [gprod_map_push, gprod_append, mul_ginv_mul_gprod, hprod]
    simp only [Matrix.mul_assoc]
  · -- the diameters
    intro g' hg'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨i, hi, h1, -⟩ := hQ1 g hg
      have h2 : (Gate.push (l.map G) g).supp ⊆ nbhd (G i).supp (ρ + ρ) := by
        rw [← nbhd_nbhd]
        exact (hl.cone_reverse_subset _).trans (nbhd_mono h1 le_rfl)
      exact GateCalculus.diamLE_mono ((hl.diam (List.mem_map_of_mem hi)).nbhd (ρ + ρ)) h2 (by omega)
    · exact GateCalculus.diamLE_mono ((hds.diam g hg).nbhd ρ) (hl.cone_reverse_subset _) (by omega)
  · -- the number of gates at a site
    intro x
    rw [List.countP_map, List.countP_append]
    have hcount : ∀ x, l.countP (fun i => x ∈ (G i).supp) ≤ N := fun x => by
      have h := hl.count x
      rwa [List.countP_map] at h
    refine add_le_add ?_ ?_
    · refine le_trans (countP_ratioList_le (P := (fun g => x ∈ g.supp) ∘ Gate.push (l.map G))
        (Q := fun i => ¬ Disjoint (G i).supp (nbhd {x} (ρ + ρ))) fun l₁ i l₂ e hg => ?_)
        ((countP_meet_le hcount _).trans (Nat.mul_le_mul_right _ ?_))
      · refine not_disjoint_ball
          (Z' := (Gate.push (l.map G) (Gate.conj (l₂.map G) ((G i).symm.mul (R i)))).supp) ?_ hg
        rw [← nbhd_nbhd]
        exact (hl.cone_reverse_subset _).trans (nbhd_mono (hcone l₁ i l₂ e) le_rfl)
      · exact (card_nbhd_singleton_le x _).trans_eq (by ring)
    · refine (List.countP_mono_left (q := fun g => ¬ Disjoint g.supp (nbhd {x} ρ)) fun g _ hg => ?_).trans
        ((countP_meet_le hds.count _).trans (Nat.mul_le_mul_right _ (card_nbhd_singleton_le x _)))
      simp only [Function.comp_apply, decide_eq_true_eq] at hg ⊢
      exact not_disjoint_ball (hl.cone_reverse_subset _) hg
  · -- the sizes
    intro g' hg'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨i, hi, h1, h2⟩ := hQ1 g hg
      obtain ⟨x, hx⟩ := exists_ball (hl.diam (List.mem_map_of_mem hi))
      refine (hl.size_push_le zero_le_one (h1.trans (nbhd_ball hx))).trans ?_
      rw [mul_one, show 2 * (ρ + ρ + ρ) + 1 = 6 * ρ + 1 by ring]
      calc g.size * Real.exp (2 * ((6 * ρ + 1) ^ 2 * N : ℕ)) ≤
          6 * ε * Real.exp (2 * ((4 * ρ + 1) ^ 2 * N : ℕ)) * Real.exp (2 * ((6 * ρ + 1) ^ 2 * N : ℕ)) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = 6 * ε * Real.exp ((2 * ((4 * ρ + 1) ^ 2 * N) + 2 * ((6 * ρ + 1) ^ 2 * N) : ℕ) : ℝ) := by
            rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf
        _ ≤ (6 * ε + δ) * Real.exp (4 * ((6 * ρ' + 1) ^ 2 * N : ℕ)) := by
            refine mul_le_mul (by linarith) (hexp ?_) (Real.exp_pos _).le (by positivity)
            have h3 : (4 * ρ + 1) ^ 2 * N ≤ (6 * ρ' + 1) ^ 2 * N :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
            have h4 : (6 * ρ + 1) ^ 2 * N ≤ (6 * ρ' + 1) ^ 2 * N :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
            omega
    · obtain ⟨x, hx⟩ := exists_ball (hds.diam g hg)
      refine (hl.size_push_le zero_le_one hx).trans ?_
      rw [mul_one]
      calc g.size * Real.exp (2 * ((2 * (ρ' + ρ) + 1) ^ 2 * N : ℕ)) ≤
          δ * Real.exp ((2 * ((2 * (ρ' + ρ) + 1) ^ 2 * N) : ℕ) : ℝ) := by
            push_cast
            exact mul_le_mul_of_nonneg_right (hds.size g hg) (Real.exp_pos _).le
        _ ≤ (6 * ε + δ) * Real.exp (4 * ((6 * ρ' + 1) ^ 2 * N : ℕ)) := by
            refine mul_le_mul (by linarith) (hexp ?_) (Real.exp_pos _).le (by positivity)
            have h3 : (2 * (ρ' + ρ) + 1) ^ 2 * N ≤ (6 * ρ' + 1) ^ 2 * N :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
            omega

/-! ### Weak products -/

theorem weakProduct_nil (r N : ℕ) (ε : ℝ) : WeakProduct r N ε ([] : List (Gate (Site L) q)) :=
  ⟨by simp, by simp, by simp⟩

theorem weakProduct_mono {r r' : ℕ} {ε' : ℝ} (h : WeakProduct r N ε l') (hr : r ≤ r') (hN : N ≤ N')
    (hε : ε ≤ ε') : WeakProduct r' N' ε' l' :=
  ⟨fun g hg => (h.diam g hg).mono hr, fun x => (h.count x).trans hN, fun g hg => (h.size g hg).trans hε⟩

theorem weakProduct_append {r : ℕ} (h : WeakProduct r N ε l') (h' : WeakProduct r N' ε ds) :
    WeakProduct r (N + N') ε (l' ++ ds) :=
  ⟨fun g hg => (List.mem_append.mp hg).elim (h.diam g) (h'.diam g),
    fun x => by rw [List.countP_append]; exact add_le_add (h.count x) (h'.count x),
    fun g hg => (List.mem_append.mp hg).elim (h.size g) (h'.size g)⟩

/-- Layers of small gates are a weak product. -/
theorem weakProduct_layered {k r : ℕ} {ls : List (List (Gate (Site L) q))} (h : Layered k r ls)
    (hs : ∀ g ∈ ls.flatten, g.size ≤ ε) : WeakProduct r k ε ls.flatten :=
  ⟨fun _ hg => h.diamLE hg, (CommonAmplitude.of_layers (K := ε) h.totalDiamLE h.1
    fun g hg => g.costLE_size.mono (hs g hg)).count, hs⟩

/-- **Conjugation of a weak product by unitary gates** whose cones have radius at most `R₀`. -/
theorem weakProduct_push {r R₀ : ℕ} {U : List (Gate (Site L) q)} (h : WeakProduct r N ε l')
    (hU : ∀ u ∈ U, u.IsUnitary) (hc : ∀ Z, cone U.reverse Z ⊆ nbhd Z R₀) :
    WeakProduct (r + 2 * R₀) ((2 * R₀ + 1) ^ 2 * N) ε (l'.map (Gate.push U)) := by
  refine ⟨fun g' hg' => ?_, fun x => ?_, fun g' hg' => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    exact GateCalculus.diamLE_mono ((h.diam g hg).nbhd R₀) (hc _) le_rfl
  · rw [List.countP_map]
    refine (List.countP_mono_left (q := fun g => ¬ Disjoint g.supp (nbhd {x} R₀)) fun g _ hg => ?_).trans
      ((countP_meet_le h.count _).trans (Nat.mul_le_mul_right _ (card_nbhd_singleton_le x _)))
    simp only [Function.comp_apply, decide_eq_true_eq] at hg ⊢
    exact not_disjoint_ball (hc _) hg
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    rw [Gate.size_push_of_isUnitary hU]
    exact h.size g hg

/-- **A list in weak form as a common amplitude.** The cones have radius at most `C (C X + 1)`, up to
rounding, at most `X ^ 4` gates act on a site, and the costs are at most one. -/
theorem commonAmplitude_of_preWeakForm {C c : ℝ} {X r : ℕ} {l : List (WGate L q)} (h : PreWeakForm C c X l)
    (hC : 1 ≤ C) (hc : 0 ≤ c) (hX : 1 ≤ X) (hr : C * (C * X + 1) ≤ r) :
    CommonAmplitude r (X ^ 4) 1 (l.map WGate.gate) := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hw1 : 1 ≤ ⌈C * X⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
  have hlen : ∀ e ∈ l, e.len ≤ ⌈C * X⌉₊ := fun e he => by
    exact_mod_cast (h.len_le e he).trans (Nat.le_ceil _)
  have hmax : C * max ((X : ℝ) ^ (1 / 8 : ℝ)) (⌈C * X⌉₊ : ℕ) ≤ r := by
    refine le_trans (mul_le_mul_of_nonneg_left (max_le ?_ (Nat.ceil_lt_add_one (by positivity)).le)
      (by linarith)) hr
    calc (X : ℝ) ^ (1 / 8 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = X := Real.rpow_one _
      _ ≤ C * X + 1 := by nlinarith
  have hnear : ∀ Z : Finset (Site L), Transport.near Site.dist Z
      (C * max ((X : ℝ) ^ (1 / 8 : ℝ)) (⌈C * X⌉₊ : ℕ)) ⊆ nbhd Z r := fun Z y hy => by
    obtain ⟨x, hx, hxy⟩ := Transport.mem_near.mp hy
    exact mem_nbhd.mpr ⟨x, hx, by exact_mod_cast hxy.trans hmax⟩
  refine ⟨fun Z => (h.cone_subset _ hw1 l (List.Sublist.refl l) hlen Z).trans (hnear Z),
    fun Z => (h.cone_reverse_subset _ hw1 l (List.Sublist.refl l) hlen Z).trans (hnear Z), fun x => ?_,
    fun g hg => ?_⟩
  · have h1 := h.count {x} (GateCalculus.diamLE_singleton x _)
    rw [List.countP_map, List.countP_eq_length_filter]
    refine le_trans (le_of_eq (congrArg List.length (List.filter_congr fun e _ => ?_))) h1
    simp
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    refine e.gate.costLE_size.mono ?_
    rcases lt_or_ge (e.len : ℝ) ((X : ℝ) ^ (1 / 8 : ℝ)) with h1 | h1
    · exact (h.size_short e he h1).trans (Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num))
    · refine (h.size_long e he h1).trans (Real.exp_le_one_iff.mpr ?_)
      have := Real.log_nonneg hX1
      have h2 : 0 ≤ c * e.len * Real.log X := by positivity
      linarith

end Change

/-! ### Rounding of a branch and of a list -/

section Lists
variable {L q : ℕ} [NeZero L]

/-- Replace the gates of a layered list by gates with the same supports. -/
theorem layered_map {k r : ℕ} {ls : List (List (Gate (Site L) q))} (h : Layered k r ls)
    {f : Gate (Site L) q → Gate (Site L) q} (hf : ∀ g ∈ ls.flatten, (f g).supp = g.supp) :
    Layered k r (ls.map (List.map f)) := by
  refine ⟨by rw [List.length_map]; exact h.1, fun m' hm' => ?_⟩
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm'
  have hf' : ∀ g ∈ m, (f g).supp = g.supp := fun g hg => hf g (List.mem_flatten.mpr ⟨m, hm, hg⟩)
  refine ⟨List.pairwise_map.mpr ((h.2 m hm).1.imp_of_mem fun hg hg' hd => by
    rw [hf' _ hg, hf' _ hg']; exact hd), fun g' hg' => ?_⟩
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
  rw [hf' g hg]
  exact (h.2 m hm).2 g hg

/-- **The weak gates of a branch, rounded.** Every gate of `ws` is a weak change `g` with an approximate
block, conjugated by unitaries with approximate circuits. The rounded gates `wt` have exact data at the same
scale, and `D ws = wt ds` for a product `D` of tiny local gates, where `ds` are the defects of the physical
circuits. -/
theorem exists_rounded_branch [NeZero q] (hq : 2 ≤ q) {F d m kw dw kd ρ' : ℕ} {ε ζ δ : ℝ}
    {ws ds : List (List (Gate (Site L) q))} (hF : synthDepth q 1 ≤ F) (hd : 1 ≤ d) (hε : 0 ≤ ε)
    (hζ : ζ ≤ 1 / 3) (hδ : 0 ≤ δ) (hws : Layered kw dw ws) (hcost : ∀ g ∈ ws.flatten, g.CostLE 1)
    (hpush : ∀ w ∈ ws.flatten, ∃ (U : List (Gate (Site L) q)) (g : Gate (Site L) q),
      (∀ u ∈ U, u.IsUnitary ∧ ApproxOn (F * d) d ε (restrict u.supp u.op)) ∧
      (∃ b : Op g.supp q, HasBlock (F * d) d ζ b ∧ ‖b - restrict g.supp (g.op - 1)‖ ≤ ε) ∧
      (hit U.reverse g.supp).length ≤ m ∧ w = Gate.push U g)
    (hds : WeakProduct ρ' kd δ ds.flatten) (hρ : kw * dw ≤ ρ') :
    ∃ (wt : List (List (Gate (Site L) q))) (D : List (Gate (Site L) q)),
      gprod D * gprod ws.flatten = gprod wt.flatten * gprod ds.flatten ∧ Layered kw dw wt ∧
      (∀ g ∈ wt.flatten, g.size ≤ 3 * ζ ∧ ExactData F ((2 * m + 1) * d) ζ g) ∧
      WeakProduct (5 * ρ') ((4 * (kw * dw) + 1) ^ 2 * kw + (2 * (kw * dw) + 1) ^ 2 * kd)
        ((6 * ((2 * m + 1) * ε) + δ) * Real.exp (4 * ((6 * ρ' + 1) ^ 2 * kw : ℕ))) D := by
  have hR : ∀ w : Gate (Site L) q, ∃ w' : Gate (Site L) q, w ∈ ws.flatten → w'.supp = w.supp ∧
      ExactData F ((2 * m + 1) * d) ζ w' ∧ w'.size ≤ 3 * ζ ∧ ‖w'.op - w.op‖ ≤ (2 * m + 1) * ε := fun w => by
    by_cases hw : w ∈ ws.flatten
    · obtain ⟨U, g, h1, h2, h3, rfl⟩ := hpush w hw
      obtain ⟨g', h4⟩ := exists_rounded_push hq hF hd hε (by linarith) h1 h2 h3
      exact ⟨g', fun _ => h4⟩
    · exact ⟨w, fun h => absurd h hw⟩
  choose R hR using hR
  have hl : CommonAmplitude (kw * dw) kw 1 (ws.flatten.map id) := by
    rw [List.map_id]
    exact CommonAmplitude.of_layers hws.totalDiamLE hws.1 hcost
  obtain ⟨D, h1, h2⟩ := exists_change (G := id) (R := R) hl (fun w hw => ⟨(hR w hw).1,
    (R w).costLE_size.mono ((hR w hw).2.2.1.trans (by linarith)), (hR w hw).2.2.2⟩) (by positivity) hδ hds hρ
  rw [List.map_id] at h1
  refine ⟨ws.map (List.map R), D, by rw [← List.map_flatten]; exact h1,
    layered_map hws fun w hw => (hR w hw).1, fun g hg => ?_, h2⟩
  rw [← List.map_flatten] at hg
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
  exact ⟨(hR w hw).2.2.1, (hR w hw).2.1⟩

/-- The size bound is at most one. -/
theorem sizeBound_le_one {c : ℝ} {X : ℕ} (hc : 0 ≤ c) (hX : 1 ≤ X) (len : ℕ) : sizeBound c X len ≤ 1 := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  unfold sizeBound
  split_ifs
  · exact Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)
  · rw [Real.exp_le_one_iff]
    have := Real.log_nonneg hX1
    have h2 : 0 ≤ c * len * Real.log X := by positivity
    linarith

theorem sizeBound_pos {c : ℝ} {X : ℕ} (hX : 1 ≤ X) (len : ℕ) : 0 < sizeBound c X len := by
  have hX1 : (0 : ℝ) < X := by exact_mod_cast hX
  unfold sizeBound
  split_ifs
  · exact Real.rpow_pos_of_pos hX1 _
  · exact Real.exp_pos _

/-- Replace the gates of a list in weak form by gates with the same supports, within the size bound. -/
theorem preWeakForm_map {C c : ℝ} {X : ℕ} {l : List (WGate L q)} (h : PreWeakForm C c X l)
    {f : WGate L q → WGate L q} (hf : ∀ e ∈ l, (f e).len = e.len ∧ (f e).center = e.center ∧
      (f e).gate.supp = e.gate.supp ∧ (f e).gate.size ≤ sizeBound c X e.len) :
    PreWeakForm C c X (l.map f) := by
  have hcone : ∀ {l₀ : List (WGate L q)}, l₀.Sublist l →
      ((l₀.map f).map WGate.gate).map Gate.supp = (l₀.map WGate.gate).map Gate.supp := fun {l₀} hl₀ => by
    rw [List.map_map, List.map_map, List.map_map]
    exact List.map_congr_left fun e he => (hf e (hl₀.subset he)).2.2.1
  have hlen : ∀ {l₀ : List (WGate L q)} {w : ℕ}, l₀.Sublist l → (∀ e ∈ l₀.map f, e.len ≤ w) →
      ∀ e ∈ l₀, e.len ≤ w := fun {l₀ w} hl₀ h e he => by
    rw [← (hf e (hl₀.subset he)).1]
    exact h _ (List.mem_map_of_mem he)
  refine ⟨fun e' he' => ?_, fun e' he' => ?_, fun e' he' x hx => ?_, fun e' he' h1 => ?_, fun e' he' h1 => ?_,
    fun w hw l' hl' hlw Z => ?_, fun w hw l' hl' hlw Z => ?_, fun A hA => ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    rw [(hf e he).1]; exact h.len_pos e he
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    rw [(hf e he).1]; exact h.len_le e he
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    rw [(hf e he).1, (hf e he).2.1]
    exact h.near e he x (by rwa [← (hf e he).2.2.1])
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    rw [(hf e he).1] at h1
    refine (hf e he).2.2.2.trans (le_of_eq ?_)
    rw [sizeBound, if_pos h1]
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    rw [(hf e he).1] at h1 ⊢
    refine (hf e he).2.2.2.trans (le_of_eq ?_)
    rw [sizeBound, if_neg (not_lt.mpr h1)]
  · obtain ⟨l₀, hl₀, rfl⟩ := List.sublist_map_iff.mp hl'
    rw [cone_congr (hcone hl₀)]
    exact h.cone_subset w hw l₀ hl₀ (hlen hl₀ hlw) Z
  · obtain ⟨l₀, hl₀, rfl⟩ := List.sublist_map_iff.mp hl'
    rw [cone_congr (l' := (l₀.map WGate.gate).reverse) (by
      rw [List.map_reverse, List.map_reverse, hcone hl₀])]
    exact h.cone_reverse_subset w hw l₀ hl₀ (hlen hl₀ hlw) Z
  · rw [List.filter_map, List.length_map]
    refine le_trans (le_of_eq (congrArg List.length (List.filter_congr fun e he => ?_))) (h.count A hA)
    simp only [Function.comp_apply, (hf e he).2.2.1]

/-- **The rounding of weak lists to exact blocks**, with the constants `Cs`, `Ks` in the depth. The gates `y
(1 + r)⁻¹` are replaced by truncated series. The list stays in weak form with the same lengths, centers and
supports, and `D (wprod l) = wprod l'` for a product `D` of local gates of size `2^(-N)` up to a factor from
the cones. The work grows only by the logarithm of `N`. -/
def RoundsLists (q Cs Ks : ℕ) [NeZero q] : Prop :=
  ∀ {L : ℕ} [NeZero L] {C c : ℝ} {X F T r : ℕ} {l : List (WGate L q)}, PreWeakForm C c X l → 1 ≤ C → 0 ≤ c →
    1 ≤ X → 1 ≤ F → C * (C * X + 1) ≤ r →
    (∀ e ∈ l, ExactData F T (sizeBound c X e.len / 8) e.gate) → ∀ N : ℕ,
    ∃ (l' : List (WGate L q)) (D : List (Gate (Site L) q)), PreWeakForm C c X l' ∧
      ((∀ e ∈ l, e.gate.supp.Nonempty) → ∀ e ∈ l', e.gate.supp.Nonempty) ∧
      (∀ e ∈ l', HasBlock (F * (Cs * ((2 * r + 1) ^ 2 + T + N + 1) ^ Ks + 1)) (2 * T + 2 * indexSize N + 1)
        (sizeBound c X e.len) (restrict e.gate.supp (e.gate.op - 1))) ∧
      gprod D * wprod l = wprod l' ∧
      WeakProduct (5 * r) ((4 * r + 1) ^ 2 * X ^ 4)
        (6 * (1 / 2) ^ N * Real.exp (4 * ((6 * r + 1) ^ 2 * X ^ 4 : ℕ))) D

theorem exists_rounded_list (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ Cs Ks : ℕ, RoundsLists q Cs Ks := by
  obtain ⟨Cs, Ks, hs⟩ := exists_series_block q hq
  refine ⟨Cs, Ks, fun {L} _ {C c X F T r l} hl hC hc hX hF hr hdata N => ?_⟩
  have hf : ∀ e : WGate L q, ∃ e' : WGate L q, e ∈ l → (e'.len = e.len ∧ e'.center = e.center ∧
      e'.gate.supp = e.gate.supp ∧ e'.gate.size ≤ sizeBound c X e.len) ∧
      ‖e'.gate.op - e.gate.op‖ ≤ (1 / 2) ^ N ∧
      HasBlock (F * (Cs * ((2 * r + 1) ^ 2 + T + N + 1) ^ Ks + 1)) (2 * T + 2 * indexSize N + 1)
        (sizeBound c X e.len) (restrict e'.gate.supp (e'.gate.op - 1)) := fun e => by
    by_cases he : e ∈ l
    · have h1 := sizeBound_le_one hc hX e.len
      have h0 := sizeBound_pos (c := c) hX e.len
      obtain ⟨B, hB, hBg⟩ := hs hF (by linarith) (hdata e he) N
      obtain ⟨g, h2, h3, h4, h5⟩ := exists_gate_of_norm e.gate.supp B hB.norm_le (by linarith)
      refine ⟨⟨g, e.len, e.center⟩, fun _ => ⟨⟨rfl, rfl, h2, by change g.size ≤ _; linarith⟩, ?_, ?_⟩⟩
      · change ‖g.op - e.gate.op‖ ≤ _
        have h6 : g.op - e.gate.op = embed e.gate.supp (B - restrict e.gate.supp (e.gate.op - 1)) := by
          rw [h3, map_sub, embed_restrict (e.gate.supp_op.sub (SupportedOn.one _))]
          abel
        rw [h6, norm_embed]
        exact hBg
      · refine ((h5 hB).mono_scale hq (by linarith : _ ≤ sizeBound c X e.len)).mono ?_ le_rfl
        have hcard : #e.gate.supp ≤ (2 * r + 1) ^ 2 := by
          refine (card_le_card fun x hx => mem_nbhd_singleton.mpr ?_).trans
            (card_nbhd_singleton_le e.center r)
          have h7 := hl.near e he x hx
          have h8 := hl.len_le e he
          have h9 : (Site.dist e.center x : ℝ) ≤ r := by nlinarith
          exact_mod_cast h9
        have h8 : Cs * (#e.gate.supp + T + N + 1) ^ Ks ≤ Cs * ((2 * r + 1) ^ 2 + T + N + 1) ^ Ks :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        calc F * (Cs * (#e.gate.supp + T + N + 1) ^ Ks) + 1 ≤
            F * (Cs * ((2 * r + 1) ^ 2 + T + N + 1) ^ Ks) + F * 1 :=
              add_le_add (Nat.mul_le_mul_left _ h8) (by omega)
          _ = _ := by ring
    · exact ⟨e, fun h => absurd h he⟩
  choose f hf using hf
  have hcost : ∀ e ∈ l, (f e).gate.CostLE 1 := fun e he =>
    (f e).gate.costLE_size.mono ((hf e he).1.2.2.2.trans (sizeBound_le_one hc hX e.len))
  obtain ⟨D, h1, h2⟩ := exists_change (G := WGate.gate) (R := fun e => (f e).gate) (l := l) (ds := [])
    (ρ' := r) (N' := 0) (δ := 0) (commonAmplitude_of_preWeakForm hl hC hc hX hr)
    (fun e he => ⟨(hf e he).1.2.2.1, hcost e he, (hf e he).2.1⟩) (by positivity) le_rfl
    (weakProduct_nil _ _ _) le_rfl
  refine ⟨l.map f, D, preWeakForm_map hl fun e he => (hf e he).1, fun hne e' he' => ?_, fun e' he' => ?_,
    ?_, ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    rw [(hf e he).1.2.2.1]
    exact hne e he
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    rw [(hf e he).1.1]
    exact (hf e he).2.2
  · rw [gprod_nil, Matrix.mul_one] at h1
    rw [wprod, h1, wprod, List.map_map]
    rfl
  · refine weakProduct_mono h2 le_rfl (by rw [Nat.mul_zero, Nat.add_zero]) (le_of_eq (by rw [add_zero]))

end Lists

/-! ### Inputs -/

section Inputs

/-- **Operators that agree on the words of the input.** The input is a mixture of the words that differ from
`w` only on `R`. -/
theorem mul_inputDens_congr {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {A B : Op V q}
    {w : Word V q} {R : Finset V}
    (h : ∀ w' : Word V q, (∀ x, x ∉ R → w' x = w x) → A *ᵥ Pi.single w' 1 = B *ᵥ Pi.single w' 1) :
    A * inputDens w R = B * inputDens w R := by
  rw [BlockEnsemble.inputDens_eq_sum, Matrix.mul_sum, Matrix.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : ∀ x, x ∉ R → v x = w x
  · have key : ∀ M : Op V q, M * wordState v = vecMulVec (M *ᵥ Pi.single v 1) (Pi.single v 1) := fun M => by
      ext i j
      rw [wordState, vecMulVec_apply, mulVec_single_one, col_apply]
      by_cases hj : j = v
      · subst hj; simp
      · simp [hj]
    rw [Matrix.mul_smul, Matrix.mul_smul, key, key, h v hv]
  · rw [if_neg hv, Complex.ofReal_zero, zero_smul, Matrix.mul_zero, Matrix.mul_zero]

open Visits Blocks ChangeOfScale TorusGeometry

variable {L n : ℕ} [NeZero L] {hn : 1 ≤ n} (x₀ : ∀ b : Fin n × Fin n, {x : Site L // cell hn x = b})

/-- One site in every tile. -/
def points : Finset (Site L) := univ.image fun b => (x₀ b : Site L)

theorem mem_points {x : Site L} : x ∈ points x₀ ↔ (x₀ (cell hn x) : Site L) = x := by
  rw [points, mem_image]
  constructor
  · rintro ⟨b, -, rfl⟩
    exact congrArg (fun b => (x₀ b : Site L)) (x₀ b).2
  · exact fun h => ⟨_, mem_univ _, h⟩

/-- Every ball of radius `2 (L / n + 1)` contains one of the points. -/
theorem exists_mem_points (x : Site L) : ∃ y ∈ points x₀, Site.dist x y ≤ 2 * (L / n + 1) := by
  refine ⟨x₀ (cell hn x), mem_image_of_mem _ (mem_univ _), ?_⟩
  have h := diamLE_patchOf (L := L) hn 0 (cell hn x) x ((mem_patchOf_zero hn).mpr rfl) (x₀ (cell hn x))
    ((mem_patchOf_zero hn).mpr (x₀ (cell hn x)).2)
  simpa using h

/-- **The final inputs of the stages**: one maximally mixed spin in every tile, and the letter `0`
elsewhere. -/
theorem inputDens_of_state {q : ℕ} [NeZero q] {A : Op (Site L) q}
    (hA : State (cell hn) (fun b ρ => ρ = TileCodes.pointDens (x₀ b)) [] A) :
    A = inputDens (fun _ => 0) (points x₀) := by
  obtain ⟨ρ, hρ, rfl⟩ := hA
  obtain rfl : ρ = fun b => TileCodes.pointDens (x₀ b) := funext hρ
  rw [wprod, List.map_nil, gprod_nil, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
  unfold TileCodes.pointDens
  rw [fiberOp_productOp, inputDens]
  congr 1
  funext x
  have h : ((⟨x, rfl⟩ : {y // cell hn y = cell hn x}) = x₀ (cell hn x)) ↔ x ∈ points x₀ := by
    rw [mem_points, Subtype.ext_iff, eq_comm]
  by_cases hx : x ∈ points x₀
  · rw [if_pos (h.mpr hx), if_pos hx]
  · rw [if_neg fun h' => hx (h.mp h'), if_neg hx]

/-- Labels that are pairwise neighbors: at most two in a ring of at least four. -/
theorem card_le_two_of_arcDist {T : Finset (Fin n)} (hn4 : 4 ≤ n) (h : ∀ a ∈ T, ∀ b ∈ T, arcDist n a b ≤ 1) :
    #T ≤ 2 := by
  by_contra hT
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.mp (not_le.mp hT)
  have h1 := (arcDist_le_one_iff a.2 b.2).mp (h a ha b hb)
  have h2 := (arcDist_le_one_iff a.2 c.2).mp (h a ha c hc)
  have h3 := (arcDist_le_one_iff b.2 c.2).mp (h b hb c hc)
  have h4 : (a : ℕ) ≠ b := fun e => hab (Fin.ext e)
  have h5 : (a : ℕ) ≠ c := fun e => hac (Fin.ext e)
  have h6 : (b : ℕ) ≠ c := fun e => hbc (Fin.ext e)
  have := a.2; have := b.2; have := c.2
  omega

/-- **One point in every tile is a sparse set**, in the form that `PhysicalFramesStatement` needs: a ball of
radius `r` contains at most `(r / m + 2)²` of the points, if the tiles have side at least `4 m`. -/
theorem card_filter_points_le (hn4 : 4 ≤ n) {m : ℕ} (hm : 1 ≤ m) (hL : 4 * m ≤ L / n) (x : Site L) (r : ℕ) :
    #((points x₀).filter fun y => Site.dist x y ≤ r) ≤ (r / m + 2) ^ 2 := by
  let T : Finset (Fin n × Fin n) := univ.filter fun b => Site.dist x (x₀ b) ≤ r
  have h1 : #((points x₀).filter fun y => Site.dist x y ≤ r) ≤ #T := by
    refine (card_le_card fun y hy => ?_).trans (card_image_le (s := T) (f := fun b => (x₀ b : Site L)))
    obtain ⟨h2, h3⟩ := mem_filter.mp hy
    have h4 := (mem_points x₀).mp h2
    exact mem_image.mpr ⟨cell hn y, mem_filter.mpr ⟨mem_univ _, by rwa [h4]⟩, h4⟩
  refine h1.trans ?_
  have hT : ∀ b ∈ T, Site.dist x (x₀ b) ≤ r := fun b hb => (mem_filter.mp hb).2
  rcases lt_or_ge r m with hr | hr
  · -- a small ball meets at most two tiles in each direction
    have h2 : ∀ b ∈ T, ∀ b' ∈ T, Close 1 b b' := fun b hb b' hb' => by
      have h3 := close_cell_of_dist_le (L := L) hn (i := 1) (x := x₀ b) (y := x₀ b') (by
        have h4 := Site.dist_triangle (x₀ b : Site L) x (x₀ b')
        have h5 := hT b hb
        have h6 := hT b' hb'
        rw [Site.dist_comm] at h5
        omega)
      rwa [(x₀ b).2, (x₀ b').2] at h3
    have h3 : #T ≤ #(T.image Prod.fst) * #(T.image Prod.snd) := by
      rw [← card_product]
      exact card_le_card fun b hb => mem_product.mpr ⟨mem_image_of_mem _ hb, mem_image_of_mem _ hb⟩
    have h4 : #(T.image Prod.fst) ≤ 2 := card_le_two_of_arcDist hn4 fun a ha b hb => by
      obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
      exact (h2 a' ha' b' hb').1
    have h5 : #(T.image Prod.snd) ≤ 2 := card_le_two_of_arcDist hn4 fun a ha b hb => by
      obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
      exact (h2 a' ha' b' hb').2
    calc #T ≤ 2 * 2 := h3.trans (Nat.mul_le_mul h4 h5)
      _ = (0 + 2) ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.zero_le _) 2) 2
  · have hs : 0 < L / n := by omega
    have h2 : T ⊆ around (r / (L / n) + 1) (cell hn x) := fun b hb => by
      have h3 := close_cell_of_dist_le (L := L) hn (i := r / (L / n) + 1) (x := x₀ b) (y := x) (by
        rw [Site.dist_comm]
        refine (hT b hb).trans ?_
        have := (Nat.lt_div_mul_add (a := r) hs).le
        rwa [add_mul, one_mul])
      rw [(x₀ b).2] at h3
      exact mem_around.mpr h3
    refine ((card_le_card h2).trans (CircuitStages.card_around_le_sq _ _)).trans (Nat.pow_le_pow_left ?_ 2)
    have h3 : r / (L / n) ≤ r / m / 4 := by
      rw [Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_left (by rwa [mul_comm]) (by omega)
    have h4 : 1 ≤ r / m := (Nat.one_le_div_iff (by omega)).mpr hr
    omega

end Inputs

/-! ### Lists of weak gates -/

theorem preWeakForm_sublist {L q : ℕ} [NeZero L] {C c : ℝ} {X : ℕ} {l l' : List (WGate L q)}
    (h : PreWeakForm C c X l) (hl : l'.Sublist l) : PreWeakForm C c X l' :=
  ⟨fun e he => h.len_pos e (hl.subset he), fun e he => h.len_le e (hl.subset he),
    fun e he => h.near e (hl.subset he), fun e he => h.size_short e (hl.subset he),
    fun e he => h.size_long e (hl.subset he), fun w hw l'' hl'' => h.cone_subset w hw l'' (hl''.trans hl),
    fun w hw l'' hl'' => h.cone_reverse_subset w hw l'' (hl''.trans hl),
    fun A hA => ((hl.filter _).length_le).trans (h.count A hA)⟩

end CircuitStep
end GibbsDepth
