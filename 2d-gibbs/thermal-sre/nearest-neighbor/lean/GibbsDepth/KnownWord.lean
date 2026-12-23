import GibbsDepth.GateBlocks

/-!
# Local operators on a state with a known circuit

Let `U` be a circuit of depth `d` and `M` an operator on a small set `Q` of sites. Then `M U |0⟩ = U (U†
M U) |0⟩`, and `U† M U` acts on the ball of radius `d` about `Q` only. If `M` has a block at a scale `α`
with `‖M U |0⟩‖ ≥ α / 2`, one angle prepares the direction of `(U† M U) |0⟩` from the word of zeros,
exactly (Section 4.1). So `M U |0⟩` is a multiple of `U S |0⟩`, where the circuit `S` acts first. The
work sites of the block lie outside of the ball. They hold the letter zero before `S` acts, and also
after it.

Many operators `M T` can be treated at the same time if their balls are disjoint and their work sites lie
outside of all balls. The circuits `S T` then commute with the operators `U† M T' U` of the other tiles.
They run in parallel for tiles whose boxes are disjoint, and one after the other for a few colours of
tiles.

**Main results**
* `HasDepth.exists_cone`: the part of a circuit in the cone of a set.
* `exists_box_phase`: exact phases about words in a box of side `N`, of depth `C N`, with one blank site.
* `known_word`: blocks given by nearest-neighbor circuits in boxes (`BoxBlock`). The depth of `S` is the
  number of colours times `3 (d₁ + 2 d) + 2 C N`, for blocks of depth `d₁` in boxes of side `N`.
  `known_word_of_cones`: the same for any circuit with disjoint cones.
* `known_word_free`: free blocks on the sets `Q T`, for operators of diameter `D` in the vicinity of
  enough free sites. `CircuitState.tiles_poly`: the depth is polynomial, with a constant that depends
  only on `q`.
* `CircuitState d ψ`: the vector `ψ` is a multiple of the output of a circuit of depth `d`.
  `CircuitState.of_product`: product vectors. `CircuitState.tiles`, `CircuitState.free_tiles`: the main
  results for such vectors.

**Limits.** The balls have to be disjoint. After one family of tiles the new circuit `U S` connects all
sites of a box, so a second family is possible only if no two of its tiles are near the same box. In
particular a product of weak gates that covers the torus cannot be applied in this way: the resulting
vector has correlations at all distances in general, and a circuit state has none beyond twice its depth.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open Synth WordPhase

namespace KnownWord

/-! ### The part of a circuit in a cone -/

section Cone
variable {L q : ℕ} [NeZero L] {Q : Finset (Site L)} {d : ℕ} {U : Op (Site L) q}

theorem elementary_subset_nbhd {Z : Finset (Site L)} (hZ : Elementary Z) (h : ¬ Disjoint Z Q) :
    Z ⊆ nbhd Q 1 := by
  refine DiamLE.subset_nbhd ?_ h
  rcases hZ with ⟨x, rfl⟩ | ⟨x, y, hxy, rfl⟩
  · intro a ha b hb
    rw [mem_singleton.mp ha, mem_singleton.mp hb, CircAux.dist_self]
    exact Nat.zero_le 1
  · intro a ha b hb
    have h1 : a = x ∨ a = y := by simpa using ha
    have h2 : b = x ∨ b = y := by simpa using hb
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2]
    · rw [CircAux.dist_self]; exact Nat.zero_le 1
    · exact hxy.le
    · rw [CircAux.dist_comm]; exact hxy.le
    · rw [CircAux.dist_self]; exact Nat.zero_le 1

/-- The gates of a layer that do not meet `Q` cancel in the conjugation of an operator on `Q`. -/
theorem layer_conj {gates : List (Finset (Site L) × Op (Site L) q)}
    (hp : gates.Pairwise fun g h => Disjoint g.1 h.1)
    (hg : ∀ g ∈ gates, SupportedOn g.1 g.2 ∧ g.2 ∈ unitary (Op (Site L) q)) {M : Op (Site L) q}
    (hM : SupportedOn Q M) :
    ((gates.map Prod.snd).prod)ᴴ * M * (gates.map Prod.snd).prod =
      (((gates.filter fun g => ¬ Disjoint g.1 Q).map Prod.snd).prod)ᴴ * M *
        ((gates.filter fun g => ¬ Disjoint g.1 Q).map Prod.snd).prod := by
  classical
  induction gates with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    have ih := ih h2 fun g' hg' => hg g' (List.mem_cons_of_mem g hg')
    obtain ⟨hs, hu⟩ := hg g List.mem_cons_self
    -- the gate commutes with the other gates
    have hc (l : List (Finset (Site L) × Op (Site L) q)) (hl : ∀ g' ∈ l, g' ∈ gs) :
        g.2 * (l.map Prod.snd).prod = (l.map Prod.snd).prod * g.2 := by
      refine Commute.list_prod_right _ _ fun A hA => ?_
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hA
      exact CircAux.comm hs (hg g' (List.mem_cons_of_mem g (hl g' hg'))).1 (h1 g' (hl g' hg'))
    have hcg := hc gs fun g' hg' => hg'
    have hcf := hc (gs.filter fun g => ¬ Disjoint g.1 Q) fun g' hg' => (List.mem_filter.mp hg').1
    by_cases h : Disjoint g.1 Q
    · rw [List.filter_cons_of_neg (by simpa using h), ← ih, List.map_cons, List.prod_cons, conjTranspose_mul]
      have h3 : g.2ᴴ * M * g.2 = M := by
        rw [Matrix.mul_assoc, ← CircAux.comm hs hM h, ← Matrix.mul_assoc,
          show g.2ᴴ * g.2 = 1 from (Unitary.mem_iff.mp hu).1, Matrix.one_mul]
      calc _ = ((gs.map Prod.snd).prod)ᴴ * (g.2ᴴ * M * g.2) * (gs.map Prod.snd).prod := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h3]
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.prod_cons, List.map_cons,
        List.prod_cons, hcg, hcf, conjTranspose_mul, conjTranspose_mul]
      calc _ = g.2ᴴ * (((gs.map Prod.snd).prod)ᴴ * M * (gs.map Prod.snd).prod) * g.2 := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [ih]; simp only [Matrix.mul_assoc]

theorem exists_layer_cone (h : IsLayer U) (Q : Finset (Site L)) :
    ∃ W : Op (Site L) q, IsLayerOn (nbhd Q 1) W ∧ ∀ M, SupportedOn Q M → Uᴴ * M * U = Wᴴ * M * W := by
  obtain ⟨gates, hp, hg, hU⟩ := h
  have h1 : IsLayerOn (nbhd Q 1) (((gates.filter fun g => ¬ Disjoint g.1 Q).map Prod.snd).prod) := by
    refine ⟨_, hp.sublist List.filter_sublist, fun g hm => ?_, rfl⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hm
    have h3 := hg g h1
    exact ⟨elementary_subset_nbhd h3.1 (by simpa using h2), h3⟩
  refine ⟨_, h1, fun M hM => ?_⟩
  rw [hU]
  exact layer_conj hp (fun g hm => (hg g hm).2) hM

/-- **The part of a circuit in the cone of `Q`.** For operators on `Q` the circuit can be replaced by its
gates in the ball of radius `d` about `Q`. -/
theorem _root_.GibbsDepth.HasDepth.exists_cone (h : HasDepth d U) (Q : Finset (Site L)) :
    ∃ W : Op (Site L) q, DepthOn (nbhd Q d) d W ∧ ∀ M, SupportedOn Q M → Uᴴ * M * U = Wᴴ * M * W := by
  replace h := depthOn_univ.mpr h
  induction d generalizing U Q with
  | zero => exact ⟨1, .one _ 0, fun M _ => by rw [DepthOn.zero_iff.mp h]⟩
  | succ d ih =>
    obtain ⟨A, U', hA, hU', rfl⟩ := DepthOn.succ_iff.mp h
    obtain ⟨A', hA', h1⟩ := exists_layer_cone hA.isLayer Q
    obtain ⟨W, hW, h2⟩ := ih (nbhd Q 1) hU'
    rw [nbhd_nbhd] at hW
    refine ⟨A' * W, ?_, fun M hM => ?_⟩
    · rw [add_comm d 1]
      exact (DepthOn.layer (hA'.mono (nbhd_mono Subset.rfl (Nat.le_add_right 1 d)))).mul hW
    · have hs : SupportedOn (nbhd Q 1) (A'ᴴ * M * A') :=
        ((hA'.supportedOn.conjTranspose).mul (hM.mono (subset_nbhd Q 1))).mul hA'.supportedOn
      rw [conjTranspose_mul, conjTranspose_mul]
      calc U'ᴴ * Aᴴ * M * (A * U') = U'ᴴ * (Aᴴ * M * A) * U' := by simp only [Matrix.mul_assoc]
        _ = Wᴴ * (A'ᴴ * M * A') * W := by rw [h1 M hM, h2 _ hs]
        _ = _ := by simp only [Matrix.mul_assoc]

end Cone

/-! ### Exact phases with one blank site -/

section Phase
variable {L q : ℕ} [NeZero L] [NeZero q] {a b : ZMod L} {N : ℕ} {x : Site L} {S : Finset (Site L)}

/-- **Exact phases about words in a box.** With one blank site `x` of the box off `S`, the phase `z` on the
words with the letters of `c` on `S` has an exact nearest-neighbor circuit of depth `ctlConst q * N`. -/
theorem _root_.GibbsDepth.exists_box_phase (hq : 2 ≤ q) (h1 : 1 ≤ N) (hN : N ≤ L) (hx : x ∈ box a b N N)
    (hS : S ⊆ box a b N N) (hxS : x ∉ S) (c : Word (Site L) q) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ G : Op (Site L) q, DepthOn (box a b N N) (ctlConst q * N) G ∧ SupportedOn (insert x S) G ∧
      ∀ ψ, Blank {x} ψ → G *ᵥ ψ = phase (letterProj S c) z *ᵥ ψ := by
  have h01 : (0 : Fin q) ≠ 1 := (one_ne_zero_letter hq).symm
  refine ⟨ctl x S c (duo true 0 1 z.arg), WordPhase.depthOn_ctl_duo hq N h1 hN true h01 z.arg hx hS hxS c, ?_,
    fun ψ hψ => ?_⟩
  · exact ctl_supportedOn
  · have hexp : Complex.exp (z.arg * Complex.I) = z := by
      have := Complex.norm_mul_exp_arg_mul_I z
      rwa [hz, Complex.ofReal_one, one_mul] at this
    have hd : duo true (0 : Fin q) 1 z.arg = diagonal fun k => if k = 0 then z
        else if k = 1 then Complex.exp (-(z.arg * Complex.I)) else 1 := by
      change two 0 1 (turn z.arg) = _
      rw [turn, two_diagonal h01, hexp]
    rw [hd, WordPhase.ctl_diagonal hxS, phase_letterProj]
    funext v
    rw [mulVec_diagonal, mulVec_diagonal]
    by_cases hv : ψ v = 0
    · rw [hv, mul_zero, mul_zero]
    · rw [hψ v hv x (mem_singleton_self x), if_pos rfl]

end Phase

/-! ### One tile -/

section Tile
variable {L q : ℕ} [NeZero L] [NeZero q] {a b : ZMod L} {N d d₁ : ℕ} {x : Site L} {J A Λ : Finset (Site L)}
  {α : ℝ} {W V M : Op (Site L) q}

/-- The phase about the word of zeros on all sites is local on vectors that are blank elsewhere. -/
theorem phase_blank {ψ : Word (Site L) q → ℂ} (h : Blank Λᶜ ψ) (z : ℂ) :
    phase (letterProj Λ 0) z *ᵥ ψ = phase (ket (Pi.single 0 1)) z *ᵥ ψ := by
  rw [Blocks.ket_single, phase_letterProj, phase_letterProj]
  funext v
  rw [mulVec_diagonal, mulVec_diagonal]
  by_cases hv : ψ v = 0
  · rw [hv, mul_zero, mul_zero]
  · congr 1
    refine if_congr ⟨fun H s _ => ?_, fun H s _ => H s (mem_univ s)⟩ rfl rfl
    by_cases hs : s ∈ Λ
    · exact H s hs
    · exact h v hv s (mem_compl.mpr hs)

theorem letterProj_mulVec_blank {ψ : Word (Site L) q → ℂ} (h : Blank A ψ) : letterProj A 0 *ᵥ ψ = ψ := by
  funext v
  rw [letterProj, mulVec_diagonal]
  by_cases hv : ψ v = 0
  · rw [hv, mul_zero]
  · rw [if_pos (show AgreeOn A v 0 from fun s hs => h v hv s hs), one_mul]

theorem blank_single (B : Finset (Site L)) :
    Blank B (Pi.single 0 1 : Word (Site L) q → ℂ) := fun v hv y _ => by
  by_contra h
  exact hv (Pi.single_eq_of_ne (fun e => h (by rw [e]; rfl)) 1)

/-- A block after a change of the frame that does not touch the work. -/
theorem block_conj {n : Type*} [Fintype n] {P V W M : Matrix n n ℂ} {c : ℂ} (h1 : P * V = V * P)
    (h2 : P * Vᴴ = Vᴴ * P) (h : P * W * P = c • (M * P)) :
    P * (Vᴴ * W * V) * P = c • (Vᴴ * M * V * P) := by
  calc P * (Vᴴ * W * V) * P = P * Vᴴ * W * (V * P) := by simp only [Matrix.mul_assoc]
    _ = Vᴴ * (P * W * P) * V := by rw [h2, ← h1]; simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [h, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      rw [Matrix.mul_assoc _ V P, ← h1]
      simp only [Matrix.mul_assoc]

/-- **One tile.** `W` is a nearest-neighbor circuit of depth `d₁` in a box that contains a block of `M` at the
scale `α`, with the work sites `A`. `V` is a circuit of depth `d` in the same box, away from the work. If
`‖V† M V |0⟩‖ ≥ α / 2`, then the direction of the vector `V† M V |0⟩` is prepared exactly by a circuit in the
box. The site `x` is one more blank site of the box, for the two exact phases. -/
theorem exists_tile_circuit (hq : 2 ≤ q) (hN : N ≤ L) (hA : A ⊆ Λ) (hΛ : Λ ⊆ box a b N N)
    (hx : x ∈ box a b N N) (hxΛ : x ∉ Λ) (hWd : DepthOn (box a b N N) d₁ W) (hWs : SupportedOn Λ W)
    (hW : letterProj A 0 * W * letterProj A 0 = (α : ℂ)⁻¹ • (M * letterProj A 0))
    (hVd : DepthOn (box a b N N) d V) (hVs : SupportedOn J V) (hJ : J ⊆ Λ) (hJA : Disjoint J A) (hα : 0 < α)
    (hn : α / 2 ≤ vnorm ((Vᴴ * M * V) *ᵥ Pi.single 0 1)) :
    ∃ (S : Op (Site L) q) (c : ℂ), DepthOn (box a b N N) (3 * (d₁ + 2 * d) + 2 * (ctlConst q * N)) S ∧
      SupportedOn (insert x Λ) S ∧ c ≠ 0 ∧ S *ᵥ Pi.single 0 1 = c • ((Vᴴ * M * V) *ᵥ Pi.single 0 1) := by
  set e₀ : Word (Site L) q → ℂ := Pi.single 0 1 with he₀
  set G : Op (Site L) q := Vᴴ * M * V with hG
  set P : Op (Site L) q := letterProj A 0 with hP
  have h1N : 1 ≤ N := by
    obtain ⟨i, hi, -⟩ := mem_box.mp hx
    omega
  -- the block after the change of the frame
  set W' : Op (Site L) q := Vᴴ * W * V with hW'
  have hWd' : DepthOn (box a b N N) (d₁ + 2 * d) W' :=
    ((hVd.conjTranspose.mul hWd).mul hVd).mono_depth (by omega)
  have hWs' : SupportedOn Λ W' := ((hVs.conjTranspose.mono hJ).mul hWs).mul (hVs.mono hJ)
  have hPs : SupportedOn A P := FreeCircuits.supportedOn_letterProj A 0
  have hP0 : P *ᵥ e₀ = e₀ := letterProj_mulVec_blank (blank_single A)
  have hPV : P * V = V * P := CircAux.comm hPs hVs hJA.symm
  have hPV' : P * Vᴴ = Vᴴ * P := CircAux.comm hPs hVs.conjTranspose hJA.symm
  have hPW : P *ᵥ (W' *ᵥ e₀) = (α : ℂ)⁻¹ • (G *ᵥ e₀) := by
    have h1 : P * W' * P = (α : ℂ)⁻¹ • (G * P) := block_conj hPV hPV' hW
    calc P *ᵥ (W' *ᵥ e₀) = P *ᵥ (W' *ᵥ (P *ᵥ e₀)) := by rw [hP0]
      _ = (P * W' * P) *ᵥ e₀ := by rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
      _ = _ := by rw [h1, smul_mulVec, ← mulVec_mulVec, hP0]
  -- the angle
  set c := vnorm (G *ᵥ e₀) with hc
  have hc0 : 0 < c := lt_of_lt_of_le (by linarith) hn
  have hnorm : vnorm (P *ᵥ (W' *ᵥ e₀)) = c / α := by
    rw [hPW, vnorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα.le]
    ring
  have hc' : 1 / 2 ≤ c / α := by rw [le_div_iff₀ hα]; linarith
  obtain ⟨z, hz, hz1⟩ := exists_angle hc'
  have hne : P *ᵥ (W' *ᵥ e₀) ≠ 0 := fun h => by
    rw [h, vnorm_zero] at hnorm
    linarith
  have hcirc := one_angle_circuit hWd'.unitary (letterProj_isProj A 0) (LocalUpdates.vnorm_single 0) hz hne
    (by rw [hnorm]; exact hz1)
  -- the exact phases
  have hAb := hA.trans hΛ
  have hxA : x ∉ A := fun h => hxΛ (hA h)
  obtain ⟨G₁, hG₁, hG₁s, hG₁'⟩ := exists_box_phase hq h1N hN hx hΛ hxΛ 0 hz
  obtain ⟨G₂, hG₂, hG₂s, hG₂'⟩ := exists_box_phase hq h1N hN hx hAb hxA 0 hz
  have hb1 : Blank Λᶜ (W' *ᵥ e₀) := (blank_single Λᶜ).mulVec hWs' disjoint_compl_right
  have hb2 : Blank Λᶜ (W'ᴴ *ᵥ (phase P z *ᵥ (W' *ᵥ e₀))) :=
    (hb1.mulVec (supportedOn_phase (hPs.mono hA) z) disjoint_compl_right).mulVec
      hWs'.conjTranspose disjoint_compl_right
  have hbx {ψ : Word (Site L) q → ℂ} (h : Blank Λᶜ ψ) : Blank {x} ψ := fun v hv y hy => by
    rw [mem_singleton.mp hy]
    exact h v hv x (mem_compl.mpr hxΛ)
  refine ⟨W' * G₁ * W'ᴴ * G₂ * W', (z - 1) * (α : ℂ)⁻¹, ?_, ?_, ?_, ?_⟩
  · exact ((((hWd'.mul hG₁).mul hWd'.conjTranspose).mul hG₂).mul hWd').mono_depth (by omega)
  · have hΛx : Λ ⊆ insert x Λ := subset_insert x Λ
    exact ((((hWs'.mono hΛx).mul hG₁s).mul (hWs'.conjTranspose.mono hΛx)).mul
      (hG₂s.mono (insert_subset_insert x hA))).mul (hWs'.mono hΛx)
  · refine mul_ne_zero (fun h => ?_) (inv_ne_zero (by exact_mod_cast hα.ne'))
    rw [h, norm_zero] at hz1
    have : 0 < 1 / (c / α) := by positivity
    linarith
  · simp only [← mulVec_mulVec]
    rw [hG₂' _ (hbx hb1), hG₁' _ (hbx hb2), phase_blank hb2]
    simp only [← mulVec_mulVec] at hcirc
    rw [hcirc, hPW, smul_smul]

end Tile

/-! ### Many tiles -/

section Lists
variable {τ : Type*}

/-- The colour classes of a list, one after the other, are a permutation of the list. -/
theorem flatMap_filter_perm {k : ℕ} (color : τ → Fin k) (l : List τ) :
    ((List.finRange k).flatMap fun i => l.filter fun T => color T = i).Perm l := by
  classical
  rw [List.perm_iff_count]
  intro T
  rw [List.count_flatMap]
  have h (i : Fin k) : List.count T (l.filter fun T => color T = i) =
      if color T = i then List.count T l else 0 := by
    by_cases hi : color T = i
    · rw [if_pos hi, List.count_filter (by simpa using hi)]
    · rw [if_neg hi]
      exact List.count_eq_zero_of_not_mem fun hm => hi (by simpa using (List.mem_filter.mp hm).2)
  have e : (List.count T ∘ fun i => l.filter fun T => color T = i) =
      fun i => if color T = i then List.count T l else 0 := funext h
  rw [e, ← Fin.sum_univ_def, sum_ite_eq, if_pos (mem_univ _)]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `S T` prepares the direction of `G T e` from the vector `e`, and the operators of different tiles
commute, then the product of all `S T` prepares the direction of the product of all `G T`. -/
theorem prod_mulVec {l : List τ} {S G : τ → Matrix n n ℂ} {e : n → ℂ}
    (h : ∀ T ∈ l, ∃ c : ℂ, c ≠ 0 ∧ S T *ᵥ e = c • (G T *ᵥ e))
    (hp : l.Pairwise fun T T' => Commute (S T) (G T') ∧ Commute (G T) (G T')) :
    ∃ c : ℂ, c ≠ 0 ∧ (l.map S).prod *ᵥ e = c • ((l.map G).prod *ᵥ e) := by
  induction l with
  | nil => exact ⟨1, one_ne_zero, by simp⟩
  | cons T l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    obtain ⟨c, hc, h3⟩ := ih (fun T' hT' => h T' (List.mem_cons_of_mem T hT')) h2
    obtain ⟨c', hc', h4⟩ := h T List.mem_cons_self
    have hS : Commute (S T) (l.map G).prod := Commute.list_prod_right _ _ fun A hA => by
      obtain ⟨T', hT', rfl⟩ := List.mem_map.mp hA
      exact (h1 T' hT').1
    have hG : Commute (G T) (l.map G).prod := Commute.list_prod_right _ _ fun A hA => by
      obtain ⟨T', hT', rfl⟩ := List.mem_map.mp hA
      exact (h1 T' hT').2
    refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← mulVec_mulVec, h3, mulVec_smul,
      mulVec_mulVec, hS.eq, ← mulVec_mulVec, h4, mulVec_smul, mulVec_mulVec, ← hG.eq, smul_smul]

/-- Products of conjugated operators. -/
theorem prod_conj {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) (M : τ → Matrix n n ℂ) (l : List τ) :
    (l.map M).prod * U = U * (l.map fun T => Uᴴ * M T * U).prod := by
  have hUU : U * Uᴴ = 1 := (Unitary.mem_iff.mp hU).2
  induction l with
  | nil => simp
  | cons T l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Matrix.mul_assoc, ih]
    calc M T * (U * (l.map fun T => Uᴴ * M T * U).prod) =
          1 * M T * U * (l.map fun T => Uᴴ * M T * U).prod := by rw [Matrix.one_mul, Matrix.mul_assoc]
      _ = _ := by rw [← hUU]; simp only [Matrix.mul_assoc]

end Lists

section Rounds
variable {L q : ℕ} [NeZero L] {τ : Type*} {l : List τ} {D k : ℕ} {R : τ → Finset (Site L)}
  {S : τ → Op (Site L) q}

/-- **Rounds.** The circuits of one colour act on disjoint regions and run at the same time. -/
theorem exists_rounds (color : τ → Fin k) (hS : ∀ T ∈ l, DepthOn (R T) D (S T))
    (hR : l.Pairwise fun T T' => color T = color T' → Disjoint (R T) (R T')) :
    ∃ m : List τ, m.Perm l ∧ HasDepth (k * D) (m.map S).prod := by
  refine ⟨_, flatMap_filter_perm color l, ?_⟩
  rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
  have h := DepthOn.list_prod (Λ := univ) (d := D)
    (l := (List.finRange k).map (List.prod ∘ fun i => (l.filter fun T => color T = i).map S)) fun W hW => ?_
  · rw [List.length_map, List.length_finRange] at h
    exact h.hasDepth
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hW
    have h2 := DepthOn.parallel (Λ := univ) (d := D)
      (l := (l.filter fun T => color T = i).map fun T => (R T, S T)) ?_ (fun g _ => subset_univ _) ?_
    · rw [List.map_map] at h2
      exact h2
    · rw [List.pairwise_map]
      have h3 := (hR.sublist (List.filter_sublist (p := fun T => color T = i)))
      refine h3.imp_of_mem fun {T T'} hT hT' h => h ?_
      have e1 : color T = i := by simpa using (List.mem_filter.mp hT).2
      have e2 : color T' = i := by simpa using (List.mem_filter.mp hT').2
      rw [e1, e2]
    · intro g hg
      obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hg
      exact hS T (List.mem_filter.mp hT).1

end Rounds

end KnownWord

open KnownWord

/-! ### Blocks in a box of the lattice -/

section BoxBlock
variable {L q : ℕ} [NeZero L] [NeZero q]

/-- **A block in the lattice.** A nearest-neighbor circuit of depth `d₁` in the box of side `N` at `(a, b)`,
which acts on the sites of `Λ` only, contains `α⁻¹ M` between the letters zero at the work sites `A`. The
other sites of the box may be used as wires. -/
structure BoxBlock (a b : ZMod L) (N d₁ : ℕ) (α : ℝ) (Λ A : Finset (Site L)) (M : Op (Site L) q) : Prop where
  pos : 0 < α
  work : A ⊆ Λ
  region : Λ ⊆ box a b N N
  circuit : ∃ W : Op (Site L) q, DepthOn (box a b N N) d₁ W ∧ SupportedOn Λ W ∧
    letterProj A 0 * W * letterProj A 0 = (α : ℂ)⁻¹ • (M * letterProj A 0)

variable {τ : Type*} {l : List τ} {U : Op (Site L) q} {d d₁ N k : ℕ} {α : τ → ℝ}
  {Q J Λ A : τ → Finset (Site L)} {x : τ → Site L} {a b : τ → ZMod L} {M : τ → Op (Site L) q}

/-- **Local operators on a state with a known circuit, exactly**, in terms of the cones `J T`. The
conditions of `known_word` are used with the sets `J T` in place of the balls about `Q T`: the operator
`U† M_T U` acts on `J T` only, and it is given by a circuit `V` of depth `d` on `J T`, the part of `U` in the
cone. The cones of different tiles have to be disjoint. -/
theorem known_word_of_cones (hq : 2 ≤ q) (hUu : U ∈ unitary (Op (Site L) q)) (hN : N ≤ L) (color : τ → Fin k)
    (hM : ∀ T ∈ l, SupportedOn (J T) (M T))
    (hV : ∀ T ∈ l, ∃ V : Op (Site L) q, DepthOn (box (a T) (b T) N N) d V ∧ SupportedOn (J T) V ∧
      Uᴴ * M T * U = Vᴴ * M T * V)
    (hblock : ∀ T ∈ l, BoxBlock (a T) (b T) N d₁ (α T) (Λ T) (A T) (M T))
    (hcone : ∀ T ∈ l, J T ⊆ Λ T) (hwork : ∀ T ∈ l, Disjoint (J T) (A T))
    (hx : ∀ T ∈ l, x T ∈ box (a T) (b T) N N ∧ x T ∉ Λ T)
    (hfar : l.Pairwise fun T T' => Disjoint (insert (x T) (Λ T)) (J T') ∧
      Disjoint (insert (x T') (Λ T')) (J T))
    (hcolor : l.Pairwise fun T T' => color T = color T' →
      Disjoint (box (a T) (b T) N N) (box (a T') (b T') N N))
    (hnorm : ∀ T ∈ l, α T / 2 ≤ vnorm (M T *ᵥ (U *ᵥ Pi.single 0 1))) :
    ∃ (S : Op (Site L) q) (ν : ℂ), HasDepth (k * (3 * (d₁ + 2 * d) + 2 * (ctlConst q * N))) S ∧ ν ≠ 0 ∧
      (l.map M).prod *ᵥ (U *ᵥ Pi.single 0 1) = ν • ((U * S) *ᵥ Pi.single 0 1) := by
  set e₀ : Word (Site L) q → ℂ := Pi.single 0 1 with he₀
  let G : τ → Op (Site L) q := fun T => Uᴴ * M T * U
  -- the circuits of all tiles
  have key : ∀ T : τ, ∃ S : Op (Site L) q, T ∈ l →
      DepthOn (box (a T) (b T) N N) (3 * (d₁ + 2 * d) + 2 * (ctlConst q * N)) S ∧
        SupportedOn (insert (x T) (Λ T)) S ∧ SupportedOn (J T) (G T) ∧
          ∃ c : ℂ, c ≠ 0 ∧ S *ᵥ e₀ = c • (G T *ᵥ e₀) := fun T => by
    by_cases hT : T ∈ l
    · obtain ⟨V, hVd, hVs, hG⟩ := hV T hT
      obtain ⟨hα, hA, hΛ, W, hWd, hWs, hW⟩ := hblock T hT
      replace hG : G T = Vᴴ * M T * V := hG
      have hGs : SupportedOn (J T) (G T) := by
        rw [hG]
        exact (hVs.conjTranspose.mul (hM T hT)).mul hVs
      have hn : α T / 2 ≤ vnorm ((Vᴴ * M T * V) *ᵥ e₀) := by
        rw [← hG]
        have e : G T *ᵥ e₀ = Uᴴ *ᵥ (M T *ᵥ (U *ᵥ e₀)) := by
          simp only [G, mulVec_mulVec, Matrix.mul_assoc]
        rw [e, vnorm_unitary_mulVec (U := Uᴴ) (Unitary.star_mem hUu)]
        exact hnorm T hT
      obtain ⟨S, c, h1, h2, h3, h4⟩ := exists_tile_circuit hq hN hA hΛ (hx T hT).1 (hx T hT).2 hWd hWs hW
        hVd hVs (hcone T hT) (hwork T hT) hα hn
      exact ⟨S, fun _ => ⟨h1, h2, hGs, c, h3, by rw [hG]; exact h4⟩⟩
    · exact ⟨1, fun h => absurd h hT⟩
  choose S hS using key
  obtain ⟨m, hm, hd⟩ := exists_rounds color (fun T hT => (hS T hT).1) hcolor
  -- the operators of different tiles commute
  have hc : l.Pairwise fun T T' => (Commute (S T) (G T') ∧ Commute (S T') (G T)) ∧ Commute (G T) (G T') := by
    refine hfar.imp_of_mem fun {T T'} hT hT' h => ⟨⟨?_, ?_⟩, ?_⟩
    · exact CircAux.comm (hS T hT).2.1 (hS T' hT').2.2.1 h.1
    · exact CircAux.comm (hS T' hT').2.1 (hS T hT).2.2.1 h.2
    · exact CircAux.comm (hS T hT).2.2.1 (hS T' hT').2.2.1
        (disjoint_of_subset_left ((hcone T hT).trans (subset_insert _ _)) h.1)
  have hcm := (hm.pairwise_iff (fun {T T'} h => ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩)).mpr hc
  obtain ⟨c, hc0, h5⟩ := prod_mulVec (e := e₀) (l := m) (S := S) (G := G)
    (fun T hT => (hS T (hm.mem_iff.mp hT)).2.2.2) (hcm.imp fun h => ⟨h.1.1, h.2⟩)
  have h6 : (m.map G).prod = (l.map G).prod := (hm.map G).prod_eq' (by
    rw [List.pairwise_map]
    exact hcm.imp fun h => h.2)
  refine ⟨_, c⁻¹, hd, inv_ne_zero hc0, ?_⟩
  rw [mulVec_mulVec, prod_conj hUu, ← mulVec_mulVec, ← mulVec_mulVec, h5, h6, mulVec_smul, smul_smul,
    inv_mul_cancel₀ hc0, one_smul]

/-- **Local operators on a state with a known circuit, exactly.** The operators `M T`, for `T` in the
list `l`, act on the sets `Q T`, and the balls of radius `d` about these sets are disjoint. Then the product
of the `M T` maps the state `U |0⟩` of a circuit of depth `d` to a multiple of the circuit state `U S |0⟩`.
The circuit `S` acts first, on the known word of zeros.

Every operator has a block in a box, a circuit of depth `d₁` with the work sites `A T`. The work and one more
site `x T`, for exact phases, lie outside of all balls, where the letters are zero before `S` acts. Boxes of
one colour are disjoint, and their updates run in parallel. So the depth of `S` is the number of colours times
`3 (d₁ + 2 d) + 2 C N`, with a constant that depends only on `q`. -/
theorem known_word (hq : 2 ≤ q) (hU : HasDepth d U) (hN : N ≤ L) (color : τ → Fin k)
    (hM : ∀ T ∈ l, SupportedOn (Q T) (M T))
    (hblock : ∀ T ∈ l, BoxBlock (a T) (b T) N d₁ (α T) (Λ T) (A T) (M T))
    (hcone : ∀ T ∈ l, nbhd (Q T) d ⊆ Λ T) (hwork : ∀ T ∈ l, Disjoint (nbhd (Q T) d) (A T))
    (hx : ∀ T ∈ l, x T ∈ box (a T) (b T) N N ∧ x T ∉ Λ T)
    (hfar : l.Pairwise fun T T' => Disjoint (insert (x T) (Λ T)) (nbhd (Q T') d) ∧
      Disjoint (insert (x T') (Λ T')) (nbhd (Q T) d))
    (hcolor : l.Pairwise fun T T' => color T = color T' →
      Disjoint (box (a T) (b T) N N) (box (a T') (b T') N N))
    (hnorm : ∀ T ∈ l, α T / 2 ≤ vnorm (M T *ᵥ (U *ᵥ Pi.single 0 1))) :
    ∃ (S : Op (Site L) q) (ν : ℂ), HasDepth (k * (3 * (d₁ + 2 * d) + 2 * (ctlConst q * N))) S ∧ ν ≠ 0 ∧
      (l.map M).prod *ᵥ (U *ᵥ Pi.single 0 1) = ν • ((U * S) *ᵥ Pi.single 0 1) := by
  refine known_word_of_cones (J := fun T => nbhd (Q T) d) hq (depthOn_univ.mpr hU).unitary hN color
    (fun T hT => (hM T hT).mono (subset_nbhd _ _)) (fun T hT => ?_) hblock hcone hwork hx hfar hcolor hnorm
  obtain ⟨V, hV, hV'⟩ := hU.exists_cone (Q T)
  exact ⟨V, hV.mono_region ((hcone T hT).trans (hblock T hT).region), hV.supportedOn, hV' (M T) (hM T hT)⟩

end BoxBlock

/-! ### Free blocks -/

section Free
variable {L q : ℕ} [NeZero L] [NeZero q]

/-- A free block becomes a block in the lattice when its spins and its work spins are placed on sites of a
box. -/
theorem HasBlock.boxBlock {V : Type*} [Fintype V] [DecidableEq V] {d w N : ℕ} {α : ℝ} {A : Op V q}
    {a b : ZMod L} (h : HasBlock d w α A) (hN : N ≤ L) (h0 : 0 < N) (e : V ⊕ Fin w ↪ Site L)
    {Λ : Finset (Site L)} (he : ∀ y, e y ∈ Λ) (hΛ : Λ ⊆ box a b N N) :
    BoxBlock a b N (d * (4 * (N + N) + 2)) α Λ (univ.map (Function.Embedding.inr.trans e))
      (extendOp (Function.Embedding.inl.trans e) A) := by
  obtain ⟨hα, S, hS, h⟩ := h
  refine ⟨hα, fun y hy => ?_, hΛ, extendOp e S,
    FreeDepthOn.depthOn_box_along hN hN h0 h0 e (fun y => hΛ (he y)) hS,
    (supportedOn_extendOp e (SupportedOn.univ S)).mono fun y hy => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_map.mp hy
    exact he _
  · obtain ⟨i, -, rfl⟩ := mem_map.mp hy
    exact he _
  · have h1 : extendOp Function.Embedding.inl A * blankIn w = blankIn w * A := extendOp_mul_addWord _ 0 A
    rw [Blocks.work_eq, extendOp_trans, ← map_mul, ← map_mul, ← map_mul, ← map_smul]
    congr 1
    generalize (blankIn w : Matrix (Word (V ⊕ Fin w) q) (Word V q) ℂ) = E at h h1 ⊢
    calc E * Eᴴ * S * (E * Eᴴ) = E * (Eᴴ * S * E) * Eᴴ := by simp only [Matrix.mul_assoc]
      _ = (α : ℂ)⁻¹ • (E * A * Eᴴ) := by rw [h, Matrix.mul_smul, Matrix.smul_mul]
      _ = (α : ℂ)⁻¹ • (extendOp Function.Embedding.inl A * (E * Eᴴ)) := by rw [← h1, Matrix.mul_assoc]

/-- A tile with a free block, placed in a box with free sites. The free sites `F` hold the work and the
helper. -/
theorem KnownWord.exists_place {Q J F : Finset (Site L)} {M : Op (Site L) q} {a b : ZMod L} {d w N : ℕ}
    {α : ℝ} (hM : SupportedOn Q M) (h : HasBlock d w α (restrict Q M)) (hN : N ≤ L) (h0 : 0 < N) (hQ : Q ⊆ J)
    (hJ : J ⊆ box a b N N) (hF : F ⊆ box a b N N) (hJF : Disjoint J F) (hw : w + 1 ≤ #F) :
    ∃ (Λ A : Finset (Site L)) (x : Site L), BoxBlock a b N (d * (4 * (N + N) + 2)) α Λ A M ∧ J ⊆ Λ ∧
      Disjoint J A ∧ x ∈ box a b N N ∧ x ∉ Λ ∧ insert x Λ ⊆ J ∪ F := by
  obtain ⟨f⟩ : Nonempty (Fin (w + 1) ↪ F) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, Fintype.card_coe]; exact hw)
  have hfF (i : Fin (w + 1)) : (f i : Site L) ∈ F := (f i).2
  have hfJ (i : Fin (w + 1)) : (f i : Site L) ∉ J := fun h => Finset.disjoint_left.mp hJF h (hfF i)
  have hfi {i j : Fin (w + 1)} (h : (f i : Site L) = f j) : i = j := f.injective (Subtype.ext h)
  -- the spins of the block and the work
  let e : Q ⊕ Fin w ↪ Site L := ⟨Sum.elim Subtype.val fun i => f i.castSucc, by
    rintro (y | i) (y' | i') h
    · exact congrArg Sum.inl (Subtype.ext h)
    · have h' : (y : Site L) = f i'.castSucc := h
      exact absurd (h' ▸ hQ y.2) (hfJ _)
    · have h' : (f i.castSucc : Site L) = y' := h
      exact absurd (h'.symm ▸ hQ y'.2) (hfJ _)
    · exact congrArg Sum.inr (Fin.castSucc_injective w (hfi h))⟩
  set A : Finset (Site L) := univ.map (Function.Embedding.inr.trans e) with hA
  have hAm {y : Site L} (hy : y ∈ A) : ∃ i : Fin w, y = f i.castSucc := by
    obtain ⟨i, -, rfl⟩ := mem_map.mp hy
    exact ⟨i, rfl⟩
  have hAF : A ⊆ F := fun y hy => by
    obtain ⟨i, rfl⟩ := hAm hy
    exact hfF _
  have hb := h.boxBlock (a := a) (b := b) hN h0 e (Λ := J ∪ A) (fun y => by
    rcases y with y | i
    · exact mem_union_left _ (hQ y.2)
    · exact mem_union_right _ (mem_map.mpr ⟨i, mem_univ i, rfl⟩)) (union_subset hJ (hAF.trans hF))
  have hMe : extendOp (Function.Embedding.inl.trans e) (restrict Q M) = M := by
    rw [show (Function.Embedding.inl.trans e) = Function.Embedding.subtype (· ∈ Q) from rfl,
      GateBlocks.extendOp_subtype, embed_restrict hM]
  rw [hMe] at hb
  have hx : (f (Fin.last w) : Site L) ∉ J ∪ A := fun h => by
    rcases mem_union.mp h with h | h
    · exact hfJ _ h
    · obtain ⟨i, hi⟩ := hAm h
      exact absurd (hfi hi) (Fin.castSucc_lt_last i).ne'
  exact ⟨J ∪ A, A, f (Fin.last w), hb, subset_union_left, disjoint_of_subset_right hAF hJF, hF (hfF _), hx,
    insert_subset (mem_union_right _ (hfF _)) (union_subset_union_right hAF)⟩

end Free

section FreeTiles
variable {L q : ℕ} [NeZero L] [NeZero q] {τ : Type*} {l : List τ} {U : Op (Site L) q} {d D d₁ w r : ℕ}
  {α : τ → ℝ} {Q : τ → Finset (Site L)} {M : τ → Op (Site L) q}

/-- The depth of the circuit in `known_word_free`: `(8 r + 1)²` rounds in boxes of side `2 r + 1`. -/
def freeTileDepth (q d d₁ r : ℕ) : ℕ :=
  (8 * r + 1) ^ 2 * (3 * (d₁ * (16 * r + 10) + 2 * d) + 2 * (ctlConst q * (2 * r + 1)))

theorem KnownWord.known_word_free_aux (hq : 2 ≤ q) (hU : HasDepth d U) (hr : D + d ≤ r) (hL : 2 * r + 1 ≤ L)
    (hne : ∀ T ∈ l, (Q T).Nonempty) (hM : ∀ T ∈ l, SupportedOn (Q T) (M T)) (hD : ∀ T ∈ l, DiamLE (Q T) D)
    (hblock : ∀ T ∈ l, HasBlock d₁ w (α T) (restrict (Q T) (M T)))
    (hsep : l.Pairwise fun T T' => Disjoint (nbhd (Q T) d) (nbhd (Q T') d))
    (hfree : ∀ a b : ZMod L, w + 1 ≤ #{y ∈ box a b (2 * r + 1) (2 * r + 1) | ∀ T ∈ l, y ∉ nbhd (Q T) d})
    (hnorm : ∀ T ∈ l, α T / 2 ≤ vnorm (M T *ᵥ (U *ᵥ Pi.single 0 1))) :
    ∃ (S : Op (Site L) q) (ν : ℂ), HasDepth (freeTileDepth q d d₁ r) S ∧ ν ≠ 0 ∧
      (l.map M).prod *ᵥ (U *ᵥ Pi.single 0 1) = ν • ((U * S) *ᵥ Pi.single 0 1) := by
  classical
  -- the box, the work and the helper of a tile
  have key : ∀ T : τ, ∃ (a b : ZMod L) (Λ A : Finset (Site L)) (x y : Site L), T ∈ l →
      y ∈ Q T ∧ box a b (2 * r + 1) (2 * r + 1) ⊆ nbhd {y} (2 * r) ∧
        BoxBlock a b (2 * r + 1) (d₁ * (16 * r + 10)) (α T) Λ A (M T) ∧ nbhd (Q T) d ⊆ Λ ∧
          Disjoint (nbhd (Q T) d) A ∧ (x ∈ box a b (2 * r + 1) (2 * r + 1) ∧ x ∉ Λ) ∧
            ∀ z ∈ insert x Λ, z ∈ nbhd (Q T) d ∨ ∀ T' ∈ l, z ∉ nbhd (Q T') d := fun T => by
    by_cases hT : T ∈ l
    · obtain ⟨y, hy⟩ := hne T hT
      obtain ⟨a, b, h1, h2⟩ := LocalUpdates.exists_box_around y r
      have hJ : nbhd (Q T) d ⊆ box a b (2 * r + 1) (2 * r + 1) := by
        refine Subset.trans ?_ h1
        calc nbhd (Q T) d ⊆ nbhd (nbhd {y} D) d := nbhd_mono ((hD T hT).subset_nbhd_singleton hy) le_rfl
          _ = nbhd {y} (D + d) := nbhd_nbhd _ _ _
          _ ⊆ nbhd {y} r := nbhd_mono Subset.rfl hr
      obtain ⟨Λ, A, x, h3, h4, h5, h6, h7, h8⟩ := exists_place (hM T hT) (hblock T hT) hL (Nat.succ_pos _)
        (subset_nbhd (Q T) d) hJ (F := {y ∈ box a b (2 * r + 1) (2 * r + 1) | ∀ T ∈ l, y ∉ nbhd (Q T) d})
        (filter_subset _ _) (Finset.disjoint_left.mpr fun z hz hz' => (mem_filter.mp hz').2 T hT hz)
        (hfree a b)
      refine ⟨a, b, Λ, A, x, y, fun _ => ⟨hy, h2, ?_, h4, h5, ⟨h6, h7⟩, fun z hz => ?_⟩⟩
      · rwa [show 4 * (2 * r + 1 + (2 * r + 1)) + 2 = 16 * r + 10 by ring] at h3
      · exact (mem_union.mp (h8 hz)).imp_right fun h => (mem_filter.mp h).2
    · exact ⟨0, 0, ∅, ∅, 0, 0, fun h => absurd h hT⟩
  choose a b Λ A x y hy hbox hB hcone hwork hx hout using key
  obtain ⟨c, hc⟩ := LocalUpdates.exists_site_coloring L (2 * r)
  have h := known_word (α := α) (Q := Q) (Λ := Λ) (A := A) (x := x) (a := a) (b := b) (M := M) (l := l)
    hq hU hL (fun T => c (y T)) hM hB hcone hwork hx ?_ ?_ hnorm
  · rwa [show 4 * (2 * r) + 1 = 8 * r + 1 by ring] at h
  · have hd {T T' : τ} (hT : T ∈ l) (hT' : T' ∈ l) (hTT : Disjoint (nbhd (Q T) d) (nbhd (Q T') d)) :
        Disjoint (insert (x T) (Λ T)) (nbhd (Q T') d) := Finset.disjoint_left.mpr fun z hz hz' =>
      (hout T hT z hz).elim (fun h => Finset.disjoint_left.mp hTT h hz') fun h => h T' hT' hz'
    exact hsep.imp_of_mem fun hT hT' h => ⟨hd hT hT' h, hd hT' hT h.symm⟩
  · refine hsep.imp_of_mem fun {T T'} hT hT' h hcT => ?_
    refine disjoint_of_subset_left (hbox T hT)
      (disjoint_of_subset_right (hbox T' hT') (hc _ _ (fun e => ?_) hcT))
    exact Finset.disjoint_left.mp h (subset_nbhd _ _ (hy T hT)) (e ▸ subset_nbhd _ _ (hy T' hT'))

theorem KnownWord.exists_smul_one {M : Op (Site L) q} (h : SupportedOn ∅ M) : ∃ c : ℂ, M = c • 1 := by
  refine ⟨M 0 0, ?_⟩
  ext i j
  rw [Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with hij
  · subst hij
    exact h.same _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ h => absurd h (notMem_empty _))
      fun _ h => absurd h (notMem_empty _)
  · exact h.zero i j fun h' => hij (funext fun x => h' x (notMem_empty x))

/-- Operators without spins are numbers. -/
theorem KnownWord.exists_filter_nonempty (hM : ∀ T ∈ l, SupportedOn (Q T) (M T)) (hM0 : ∀ T ∈ l, M T ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (l.map M).prod = c • ((l.filter fun T => (Q T).Nonempty).map M).prod := by
  induction l with
  | nil => exact ⟨1, one_ne_zero, by simp⟩
  | cons T l ih =>
    obtain ⟨c, hc, h⟩ := ih (fun T' hT' => hM T' (List.mem_cons_of_mem T hT')) fun T' hT' =>
      hM0 T' (List.mem_cons_of_mem T hT')
    by_cases hQ : (Q T).Nonempty
    · refine ⟨c, hc, ?_⟩
      rw [List.filter_cons_of_pos (by simpa using hQ), List.map_cons, List.prod_cons, List.map_cons,
        List.prod_cons, h, Matrix.mul_smul]
    · obtain ⟨c', hc'⟩ := exists_smul_one (M := M T) (by
        have := hM T List.mem_cons_self
        rwa [not_nonempty_iff_eq_empty.mp hQ] at this)
      refine ⟨c' * c, mul_ne_zero (fun h0 => hM0 T List.mem_cons_self (by rw [hc', h0, zero_smul])) hc, ?_⟩
      rw [List.filter_cons_of_neg (by simpa using hQ), List.map_cons, List.prod_cons, h, hc', Matrix.smul_mul,
        Matrix.one_mul, smul_smul]

/-- **Local operators on a state with a known circuit, with free blocks.** The operators `M T` act on sets of
diameter at most `D`, and they have free blocks of depth `d₁` with `w` work spins on these sets. Every box of
side `2 r + 1`, with `r ≥ D + d`, contains `w + 1` sites outside of the balls of radius `d` about all sets.
They serve as the work. The tiles are treated in `(8 r + 1)²` rounds. -/
theorem known_word_free (hq : 2 ≤ q) (hU : HasDepth d U) (hr : D + d ≤ r) (hL : 2 * r + 1 ≤ L)
    (hM : ∀ T ∈ l, SupportedOn (Q T) (M T)) (hD : ∀ T ∈ l, DiamLE (Q T) D)
    (hblock : ∀ T ∈ l, HasBlock d₁ w (α T) (restrict (Q T) (M T)))
    (hsep : l.Pairwise fun T T' => Disjoint (nbhd (Q T) d) (nbhd (Q T') d))
    (hfree : ∀ a b : ZMod L, w + 1 ≤ #{y ∈ box a b (2 * r + 1) (2 * r + 1) | ∀ T ∈ l, y ∉ nbhd (Q T) d})
    (hnorm : ∀ T ∈ l, α T / 2 ≤ vnorm (M T *ᵥ (U *ᵥ Pi.single 0 1))) :
    ∃ (S : Op (Site L) q) (ν : ℂ), HasDepth (freeTileDepth q d d₁ r) S ∧ ν ≠ 0 ∧
      (l.map M).prod *ᵥ (U *ᵥ Pi.single 0 1) = ν • ((U * S) *ᵥ Pi.single 0 1) := by
  have hM0 : ∀ T ∈ l, M T ≠ 0 := fun T hT h => by
    have h1 := hnorm T hT
    rw [h, zero_mulVec, vnorm_zero] at h1
    linarith [(hblock T hT).pos]
  obtain ⟨c, hc, h1⟩ := exists_filter_nonempty hM hM0
  have hsub : ∀ T ∈ l.filter fun T => (Q T).Nonempty, T ∈ l := fun T hT => (List.mem_filter.mp hT).1
  obtain ⟨S, ν, hS, hν, h2⟩ := known_word_free_aux (l := l.filter fun T => (Q T).Nonempty) (Q := Q) (M := M)
    (α := α) hq hU hr hL (fun T hT => by simpa using (List.mem_filter.mp hT).2) (fun T hT => hM T (hsub T hT))
    (fun T hT => hD T (hsub T hT)) (fun T hT => hblock T (hsub T hT)) (hsep.sublist List.filter_sublist)
    (fun a b => (hfree a b).trans (card_le_card fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,
      fun T hT => (mem_filter.mp hy).2 T (hsub T hT)⟩))
    fun T hT => hnorm T (hsub T hT)
  exact ⟨S, c * ν, hS, mul_ne_zero hc hν, by rw [h1, smul_mulVec, h2, smul_smul]⟩

end FreeTiles

/-! ### States of circuits -/

section CircuitState
variable {L q : ℕ} [NeZero L] [NeZero q] {d d' : ℕ} {ψ : Word (Site L) q → ℂ}

/-- The vector `ψ` is a multiple of the output of a nearest-neighbor circuit of depth `d` on the word of
zeros. -/
def CircuitState (d : ℕ) (ψ : Word (Site L) q → ℂ) : Prop :=
  ∃ (U : Op (Site L) q) (ν : ℂ), HasDepth d U ∧ ψ = ν • (U *ᵥ Pi.single 0 1)

namespace CircuitState

theorem mono (h : CircuitState d ψ) (hd : d ≤ d') : CircuitState d' ψ := by
  obtain ⟨U, ν, hU, h⟩ := h
  exact ⟨U, ν, ((depthOn_univ.mpr hU).mono_depth hd).hasDepth, h⟩

theorem smul (h : CircuitState d ψ) (c : ℂ) : CircuitState d (c • ψ) := by
  obtain ⟨U, ν, hU, h⟩ := h
  exact ⟨U, c * ν, hU, by rw [h, smul_smul]⟩

theorem circuit_mulVec {V : Op (Site L) q} (hV : HasDepth d' V) (h : CircuitState d ψ) :
    CircuitState (d' + d) (V *ᵥ ψ) := by
  obtain ⟨U, ν, hU, h⟩ := h
  exact ⟨V * U, ν, ((depthOn_univ.mpr hV).mul (depthOn_univ.mpr hU)).hasDepth, by
    rw [h, mulVec_smul, mulVec_mulVec]⟩

/-- Product vectors are prepared by one layer. -/
theorem of_product {b : Site L → Fin q → ℂ} (hb : ∀ x, vnorm (b x) = 1) :
    CircuitState 1 fun w : Word (Site L) q => ∏ x, b x (w x) := by
  have h1 (x : Site L) : ∑ i, ‖b x i‖ ^ 2 = 1 := by
    have := vnorm_sq (b x)
    rw [hb x, one_pow] at this
    exact this.symm
  choose B hB hBb using fun x => Blocks.exists_unitary_col (0 : Fin q) (h1 x)
  refine ⟨productOp B, 1, (LocalUpdates.depthOn_productOp hB).hasDepth, ?_⟩
  funext w
  rw [one_smul, mulVec_single_one, col_apply, productOp_apply]
  exact prod_congr rfl fun x _ => (hBb x (w x)).symm

end CircuitState

/-- An operator near the identity does not shorten a unit vector too much. -/
theorem KnownWord.half_le_vnorm {M U : Op (Site L) q} {α : ℝ} (hU : U ∈ unitary (Op (Site L) q))
    (hM : ‖M - 1‖ ≤ 1 - α / 2) : α / 2 ≤ vnorm (M *ᵥ (U *ᵥ Pi.single 0 1)) := by
  set φ := U *ᵥ (Pi.single 0 1 : Word (Site L) q → ℂ) with hφ
  have h1 : vnorm φ = 1 := by rw [hφ, vnorm_unitary_mulVec hU, LocalUpdates.vnorm_single]
  have h2 : φ = M *ᵥ φ - (M - 1) *ᵥ φ := by rw [sub_mulVec, one_mulVec, sub_sub_cancel]
  have h3 : vnorm φ ≤ vnorm (M *ᵥ φ) + vnorm ((M - 1) *ᵥ φ) := by
    conv_lhs => rw [h2]
    exact vnorm_sub_le _ _
  have h4 := vnorm_mulVec_le (M - 1) φ
  rw [h1, mul_one] at h4
  linarith

variable {τ : Type*} {l : List τ} {D d₁ N k w r : ℕ} {α : τ → ℝ}
  {Q Λ A : τ → Finset (Site L)} {x : τ → Site L} {a b : τ → ZMod L} {M : τ → Op (Site L) q}

/-- **One family of tiles, with blocks in boxes.** The statement of `known_word` for the states of circuits of
depth `d`. The operators are within `1 - α / 2` of the identity, for example within `3 / 8` if the scale is at
most `5 / 4`. -/
theorem CircuitState.tiles (hq : 2 ≤ q) (hψ : CircuitState d ψ) (hN : N ≤ L) (color : τ → Fin k)
    (hM : ∀ T ∈ l, SupportedOn (Q T) (M T)) (hnear : ∀ T ∈ l, ‖M T - 1‖ ≤ 1 - α T / 2)
    (hblock : ∀ T ∈ l, BoxBlock (a T) (b T) N d₁ (α T) (Λ T) (A T) (M T))
    (hcone : ∀ T ∈ l, nbhd (Q T) d ⊆ Λ T) (hwork : ∀ T ∈ l, Disjoint (nbhd (Q T) d) (A T))
    (hx : ∀ T ∈ l, x T ∈ box (a T) (b T) N N ∧ x T ∉ Λ T)
    (hfar : l.Pairwise fun T T' => Disjoint (insert (x T) (Λ T)) (nbhd (Q T') d) ∧
      Disjoint (insert (x T') (Λ T')) (nbhd (Q T) d))
    (hcolor : l.Pairwise fun T T' => color T = color T' →
      Disjoint (box (a T) (b T) N N) (box (a T') (b T') N N)) :
    CircuitState (d + k * (3 * (d₁ + 2 * d) + 2 * (ctlConst q * N))) ((l.map M).prod *ᵥ ψ) := by
  obtain ⟨U, ν, hU, rfl⟩ := hψ
  have hUu := (depthOn_univ.mpr hU).unitary
  obtain ⟨S, ν', hS, -, h⟩ := known_word hq hU hN color hM hblock hcone hwork hx hfar hcolor
    fun T hT => half_le_vnorm hUu (hnear T hT)
  exact ⟨U * S, ν * ν', ((depthOn_univ.mpr hU).mul (depthOn_univ.mpr hS)).hasDepth, by
    rw [mulVec_smul, h, smul_smul]⟩

/-- **One family of tiles, with free blocks.** The statement of `known_word_free` for the states of circuits
of depth `d`. -/
theorem CircuitState.free_tiles (hq : 2 ≤ q) (hψ : CircuitState d ψ) (hr : D + d ≤ r) (hL : 2 * r + 1 ≤ L)
    (hM : ∀ T ∈ l, SupportedOn (Q T) (M T)) (hnear : ∀ T ∈ l, ‖M T - 1‖ ≤ 1 - α T / 2)
    (hD : ∀ T ∈ l, DiamLE (Q T) D) (hblock : ∀ T ∈ l, HasBlock d₁ w (α T) (restrict (Q T) (M T)))
    (hsep : l.Pairwise fun T T' => Disjoint (nbhd (Q T) d) (nbhd (Q T') d))
    (hfree : ∀ a b : ZMod L, w + 1 ≤ #{y ∈ box a b (2 * r + 1) (2 * r + 1) | ∀ T ∈ l, y ∉ nbhd (Q T) d}) :
    CircuitState (d + freeTileDepth q d d₁ r) ((l.map M).prod *ᵥ ψ) := by
  obtain ⟨U, ν, hU, rfl⟩ := hψ
  have hUu := (depthOn_univ.mpr hU).unitary
  obtain ⟨S, ν', hS, -, h⟩ := known_word_free hq hU hr hL hM hD hblock hsep hfree
    fun T hT => half_le_vnorm hUu (hnear T hT)
  exact ⟨U * S, ν * ν', ((depthOn_univ.mpr hU).mul (depthOn_univ.mpr hS)).hasDepth, by
    rw [mulVec_smul, h, smul_smul]⟩

theorem KnownWord.freeTileDepth_le {q d d₁ r X : ℕ} (hX : 1 ≤ X) (hd : d ≤ X) (hd₁ : d₁ ≤ X) (hr : r ≤ X) :
    d + freeTileDepth q d d₁ r ≤ 81 * (85 + 6 * ctlConst q) * X ^ 4 := by
  have h1 : (8 * r + 1) ^ 2 ≤ 81 * X ^ 2 := by
    calc (8 * r + 1) ^ 2 ≤ (9 * X) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 81 * X ^ 2 := by ring
  have h2 : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) X
  have h3 : d₁ * (16 * r + 10) ≤ 26 * X ^ 2 := by
    calc d₁ * (16 * r + 10) ≤ X * (26 * X) := Nat.mul_le_mul hd₁ (by omega)
      _ = 26 * X ^ 2 := by ring
  have h4 : ctlConst q * (2 * r + 1) ≤ ctlConst q * (3 * X ^ 2) := Nat.mul_le_mul_left _ (by omega)
  have h5 : 3 * (d₁ * (16 * r + 10) + 2 * d) + 2 * (ctlConst q * (2 * r + 1)) ≤
      (84 + 6 * ctlConst q) * X ^ 2 := by
    calc _ ≤ 3 * (26 * X ^ 2 + 2 * X ^ 2) + 2 * (ctlConst q * (3 * X ^ 2)) := by omega
      _ = (84 + 6 * ctlConst q) * X ^ 2 := by ring
  have h6 : X ≤ X ^ 4 := Nat.le_self_pow (by norm_num) X
  calc d + freeTileDepth q d d₁ r ≤ X ^ 4 + 81 * X ^ 2 * ((84 + 6 * ctlConst q) * X ^ 2) :=
        Nat.add_le_add (hd.trans h6) (Nat.mul_le_mul h1 h5)
    _ ≤ 81 * X ^ 4 + 81 * X ^ 2 * ((84 + 6 * ctlConst q) * X ^ 2) := by omega
    _ = _ := by ring

/-- **One family of tiles, with polynomial cost.** The operators `M T` act on sets of diameter at most `D`,
whose balls of radius `d` are disjoint, and they have exact blocks of depth `d₁` with `w` work spins. In every
box of side at least `n₀` a fraction `1 / m` of the sites lies outside of all these balls. Then the product of
the `M T` maps states of circuits of depth `d` to states of circuits of polynomial depth. The constant depends
only on `q`. -/
theorem CircuitState.tiles_poly (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C : ℕ, ∀ (L : ℕ) [NeZero L]
    (ψ : Word (Site L) q → ℂ) {τ : Type*} (l : List τ) (Q : τ → Finset (Site L)) (M : τ → Op (Site L) q)
    (α : τ → ℝ) (d D d₁ w m n₀ : ℕ), CircuitState d ψ → 2 * (d + D + m * (w + 1) + n₀) + 1 ≤ L →
    (∀ T ∈ l, SupportedOn (Q T) (M T) ∧ DiamLE (Q T) D ∧ ‖M T - 1‖ ≤ 1 - α T / 2 ∧
      HasBlock d₁ w (α T) (restrict (Q T) (M T))) →
    (l.Pairwise fun T T' => Disjoint (nbhd (Q T) d) (nbhd (Q T') d)) →
    (∀ (a b : ZMod L) (n : ℕ), n₀ ≤ n → n ≤ L →
      n * n ≤ m * #{y ∈ box a b n n | ∀ T ∈ l, y ∉ nbhd (Q T) d}) →
    CircuitState (C * (d + D + d₁ + m * (w + 1) + n₀ + 1) ^ 4) ((l.map M).prod *ᵥ ψ) := by
  refine ⟨81 * (85 + 6 * ctlConst q), fun L _ ψ τ l Q M α d D d₁ w m n₀ hψ hL h hsep hfree => ?_⟩
  set r := d + D + m * (w + 1) + n₀ with hr
  refine (hψ.free_tiles (r := r) hq (by omega) hL (fun T hT => (h T hT).1) (fun T hT => (h T hT).2.2.1)
    (fun T hT => (h T hT).2.1) (fun T hT => (h T hT).2.2.2) hsep fun a b => ?_).mono
      (freeTileDepth_le (by omega) (by omega) (by omega) (by omega))
  have h1 := hfree a b (2 * r + 1) (by omega) hL
  by_contra h2
  have h3 : m * #{y ∈ box a b (2 * r + 1) (2 * r + 1) | ∀ T ∈ l, y ∉ nbhd (Q T) d} ≤ m * (w + 1) :=
    Nat.mul_le_mul_left m (by omega)
  have h4 : 2 * r + 1 ≤ (2 * r + 1) * (2 * r + 1) := Nat.le_mul_self _
  omega

end CircuitState

end GibbsDepth
