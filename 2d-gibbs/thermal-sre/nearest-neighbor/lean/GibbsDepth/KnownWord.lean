import GibbsDepth.Absorption
import GibbsDepth.GateBlocks
import GibbsDepth.Statement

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

If the balls leave no free sites, for example for one operator on the whole torus, the work has to be freed
inside of the tile. This is the task of a further circuit `C`, and the rest is the same: a word on a set of
sites is selected with probability at least `1 / 4`, and one angle removes the other outcomes. Only the phase
about the word of zeros on all sites needs a new argument, since no site is left for it.

**Main results for tiles with free sites**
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

**Main results without free sites, for one tile that may be the whole torus**
* `exists_selection`: if the output of a circuit has a given word on a set `Y` of sites with probability at
  least `1 / 4`, then the normalized component with this word is the output of a circuit, exactly.
  `exists_selection_approx`: the same at linear depth with the error `C e^{-κ |Y|}`.
* `CircuitState.update`: one update of a circuit state, exactly, with depth `C L³` for the two phases.
  `CircuitState.update_linear`, `CircuitState.update_spare`: exactly and with depth `C L` for the phases, if
  one blank site is left. `exists_update_approx`: with depth `C L` for the phases and with errors, in the form
  of the condition in `ExactEnsemble`.
  `CircuitState.block`: an operator with a block, on a state that is blank at the work sites.
* `known_word_select`: one family of tiles in disjoint boxes, with the work inside of the tiles.
* `CircuitSum.update`, `exists_global_update`: one update of a mixture of circuit states. The result is a
  mixture of circuit states, or an exact ensemble with approximate circuits in the sense of Eq. (23).

**The phases with no free site.** The phase `z` on one word of all `n` sites has the determinant `z`, and the
determinant of a gate on two sites is a power with the exponent `q ^ (n - 2)`. So gates of determinant one are
not enough for an exact circuit. `depthOn_box_phase` uses angles that depend on `n`: it divides the angle by
`q` at every site, and has depth `C N` for each of them. `exists_prepared_phase` has depth `C L` in total. It
acts on vectors that are blank at one site `x`, and it uses a site `y` outside of the cone of the region where
the frame was changed. A gate of determinant one gives the phase `z` to the correct word and `z⁻¹` to one
wrong word, which differs at `y`. The letter at `y` is first added to the letter at `x`, and then the wrong
word does not occur.

**Limits.** The balls have to be disjoint. After one family of tiles the new circuit `U S` connects all
sites of a box, so a second family is possible only if no two of its tiles are near the same box. In
particular a product of weak gates that covers the torus cannot be applied in this way: the resulting
vector has correlations at all distances in general, and a circuit state has none beyond twice its depth.
As one operator on the whole torus it can be applied, since the depth is then at least of the order of `L`.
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

omit [NeZero L] in
/-- The gate with the phases `z` and `z⁻¹` on the letters `0` and `1`. -/
theorem duo_diagonal (h01 : (0 : Fin q) ≠ 1) {z : ℂ} (hz : ‖z‖ = 1) :
    duo true (0 : Fin q) 1 z.arg = diagonal fun k => if k = 0 then z
      else if k = 1 then Complex.exp (-(z.arg * Complex.I)) else 1 := by
  have hexp : Complex.exp (z.arg * Complex.I) = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, Complex.ofReal_one, one_mul] at this
  change two 0 1 (turn z.arg) = _
  rw [turn, two_diagonal h01, hexp]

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
  · rw [duo_diagonal h01 hz, WordPhase.ctl_diagonal hxS, phase_letterProj]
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

theorem zero (d : ℕ) : CircuitState d (0 : Word (Site L) q → ℂ) :=
  ⟨1, 0, (DepthOn.one univ d).hasDepth, (zero_smul ℂ _).symm⟩

theorem of_circuit {U : Op (Site L) q} (hU : HasDepth d U) : CircuitState d (U *ᵥ Pi.single 0 1) :=
  ⟨U, 1, hU, (one_smul ℂ _).symm⟩

/-- The word of zeros is a circuit state. -/
theorem single (d : ℕ) : CircuitState d (Pi.single 0 1 : Word (Site L) q → ℂ) :=
  ⟨1, 1, (DepthOn.one univ d).hasDepth, by rw [one_mulVec, one_smul]⟩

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

omit [NeZero q] in
/-- An operator near the identity does not shorten a vector too much. -/
theorem KnownWord.half_mul_vnorm_le {M : Op (Site L) q} {α : ℝ} (hM : ‖M - 1‖ ≤ 1 - α / 2)
    (ψ : Word (Site L) q → ℂ) : α / 2 * vnorm ψ ≤ vnorm (M *ᵥ ψ) := by
  have h2 : ψ = M *ᵥ ψ - (M - 1) *ᵥ ψ := by rw [sub_mulVec, one_mulVec, sub_sub_cancel]
  have h3 : vnorm ψ ≤ vnorm (M *ᵥ ψ) + vnorm ((M - 1) *ᵥ ψ) := by
    conv_lhs => rw [h2]
    exact vnorm_sub_le _ _
  have h4 := vnorm_mulVec_le (M - 1) ψ
  have h5 := mul_le_mul_of_nonneg_right hM (vnorm_nonneg ψ)
  linarith

/-- An operator near the identity does not shorten a unit vector too much. -/
theorem KnownWord.half_le_vnorm {M U : Op (Site L) q} {α : ℝ} (hU : U ∈ unitary (Op (Site L) q))
    (hM : ‖M - 1‖ ≤ 1 - α / 2) : α / 2 ≤ vnorm (M *ᵥ (U *ᵥ Pi.single 0 1)) := by
  have h := half_mul_vnorm_le hM (U *ᵥ Pi.single 0 1)
  rwa [vnorm_unitary_mulVec hU, LocalUpdates.vnorm_single, mul_one] at h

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

/-! ### Exact phases with no blank site -/

section FullPhase

theorem KnownWord.exists_unit_root {q : ℕ} (hq : 0 < q) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ζ ^ q = z := by
  obtain ⟨ζ, h⟩ := IsAlgClosed.exists_pow_nat_eq z hq
  refine ⟨ζ, ?_, h⟩
  have h1 : ‖ζ‖ ^ q = 1 := by rw [← norm_pow, h, hz]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hq.ne').mp h1

/-- One letter more in the test of a word: the phase with a root of the angle on the shorter word, and a
controlled gate of determinant one. -/
theorem KnownWord.phase_insert {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {x : V}
    {S : Finset V} (hx : x ∉ S) (c : Word V q) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    phase (letterProj (insert x S) c) (ζ ^ q) =
      ctl x S c (diagonal fun k => (if k = c x then ζ ^ q else 1) * star ζ) * phase (letterProj S c) ζ := by
  have h1 : star ζ * ζ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hζ]; simp
  rw [ctl_diagonal hx, phase_letterProj, phase_letterProj, diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : ∀ y ∈ S, i y = c y
  · rw [if_pos h, if_pos h, mul_assoc, h1, mul_one]
    refine if_congr ⟨fun h' => h' x (mem_insert_self x S), fun h' y hy => ?_⟩ rfl rfl
    rcases mem_insert.mp hy with rfl | hy
    · exact h'
    · exact h y hy
  · rw [if_neg h, if_neg h, if_neg fun h' => h fun y hy => h' y (mem_insert_of_mem hy), one_mul]

theorem KnownWord.root_gate {q : ℕ} (k₀ : Fin q) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (diagonal fun k => (if k = k₀ then ζ ^ q else 1) * star ζ) ∈ unitary (Matrix (Fin q) (Fin q) ℂ) ∧
      (diagonal fun k => (if k = k₀ then ζ ^ q else 1) * star ζ : Matrix (Fin q) (Fin q) ℂ).det = 1 := by
  have h1 : star ζ * ζ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hζ]; simp
  refine ⟨?_, ?_⟩
  · have h2 (k : Fin q) :
        star ((if k = k₀ then ζ ^ q else 1) * star ζ) * ((if k = k₀ then ζ ^ q else 1) * star ζ) = 1 := by
      rw [Complex.star_def, Complex.conj_mul', norm_mul, RCLike.norm_conj, hζ, mul_one]
      split_ifs
      · rw [norm_pow, hζ, one_pow]; simp
      · simp
    rw [Unitary.mem_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      diagonal_mul_diagonal, ← diagonal_one]
    refine ⟨congrArg _ (funext fun k => h2 k), congrArg _ (funext fun k => ?_)⟩
    rw [mul_comm]
    exact h2 k
  · rw [det_diagonal, prod_mul_distrib, prod_ite_eq' univ k₀ fun _ => ζ ^ q, if_pos (mem_univ _), prod_const,
      card_univ, Fintype.card_fin, ← mul_pow, mul_comm, h1, one_pow]

/-- The constant in the depth of an exact phase with no blank site. -/
def phaseConst (q : ℕ) : ℕ := (q + 3 * q ^ 2) * ctlConst q

variable {L q : ℕ} [NeZero L] [NeZero q] {a b : ZMod L} {N : ℕ} {S : Finset (Site L)}

/-- **Exact phases about words, with no blank site.** The phase `z` on the words with the letters of `c` on
`S` is a circuit in a box of side `N` that contains `S`, of depth `C N` for every site of `S`. All sites of
the box may be occupied, and `S` may be the whole box, or the whole torus. -/
theorem depthOn_box_phase (hq : 2 ≤ q) (h1 : 1 ≤ N) (hN : N ≤ L) (hS : S ⊆ box a b N N)
    (c : Word (Site L) q) {z : ℂ} (hz : ‖z‖ = 1) :
    DepthOn (box a b N N) (#S * (phaseConst q * N) + 1) (phase (letterProj S c) z) := by
  induction S using Finset.induction_on generalizing z with
  | empty =>
    have hab : (a, b) ∈ box a b N N := mem_box.mpr ⟨0, h1, 0, h1, by simp⟩
    have e : phase (letterProj ∅ c) z = z • (1 : Op (Site L) q) := by
      rw [phase_letterProj, smul_one_eq_diagonal]
      exact congrArg _ (funext fun i => if_pos fun _ h => absurd h (notMem_empty _))
    rw [e, card_empty, zero_mul, zero_add]
    exact WordPhase.depthOn_scalar hab hz
  | insert x S hx ih =>
    obtain ⟨ζ, hζ, rfl⟩ := exists_unit_root (by omega : 0 < q) hz
    obtain ⟨h2, h3⟩ := root_gate (c x) hζ
    rw [phase_insert hx c hζ, card_insert_of_notMem hx]
    refine ((depthOn_ctl_special hq h1 hN (hS (mem_insert_self x S)) ((subset_insert x S).trans hS) hx c h2
      h3).mul (ih ((subset_insert x S).trans hS) hζ)).mono_depth (le_of_eq ?_)
    rw [phaseConst]
    ring

end FullPhase

/-! ### Selection of a word on a set of sites -/

section Select

/-- One angle with two operators in place of the phases, which are correct up to errors `s` and `t` on the two
vectors that occur. -/
theorem KnownWord.select_stable {n : Type*} [Fintype n] [DecidableEq n] {W R₀ R₁ P : Matrix n n ℂ}
    (hW : W ∈ unitary (Matrix n n ℂ)) (hP : IsProj P) {e : n → ℂ} (he : vnorm e = 1) {z : ℂ} (hz : ‖z‖ = 1)
    (h0 : P *ᵥ (W *ᵥ e) ≠ 0) (hz1 : ‖z - 1‖ = 1 / vnorm (P *ᵥ (W *ᵥ e))) (hR₀ : R₀ ∈ unitary (Matrix n n ℂ))
    {s t : ℝ} (h₁ : vnorm (R₁ *ᵥ (W *ᵥ e) - phase P z *ᵥ (W *ᵥ e)) ≤ s)
    (h₀ : vnorm (R₀ *ᵥ (Wᴴ *ᵥ (phase P z *ᵥ (W *ᵥ e))) -
      phase (ket e) z *ᵥ (Wᴴ *ᵥ (phase P z *ᵥ (W *ᵥ e)))) ≤ t) :
    vnorm ((W * R₀ * Wᴴ * R₁ * W) *ᵥ e - (z - 1) • (P *ᵥ (W *ᵥ e))) ≤ s + t := by
  rw [← one_angle_circuit hW hP he hz h0 hz1]
  simp only [← mulVec_mulVec]
  rw [← mulVec_sub, vnorm_unitary_mulVec hW]
  refine (LocalUpdates.vnorm_sub_le_add _ (R₀ *ᵥ (Wᴴ *ᵥ (phase P z *ᵥ (W *ᵥ e)))) _).trans (add_le_add ?_ h₀)
  rw [← mulVec_sub, vnorm_unitary_mulVec hR₀, ← mulVec_sub,
    vnorm_unitary_mulVec (U := Wᴴ) (Unitary.star_mem hW)]
  exact h₁

variable {L q : ℕ} [NeZero L] [NeZero q] {a b : ZMod L} {N D : ℕ} {Y : Finset (Site L)} {W : Op (Site L) q}

/-- The vector to which the phase about the word of zeros is applied is blank off the box. -/
theorem KnownWord.blank_select (hW : DepthOn (box a b N N) D W) (hY : Y ⊆ box a b N N) (c : Word (Site L) q)
    (z : ℂ) : Blank (box a b N N)ᶜ (Wᴴ *ᵥ (phase (letterProj Y c) z *ᵥ (W *ᵥ Pi.single 0 1))) := by
  have hP : SupportedOn (box a b N N) (letterProj Y c) := (FreeCircuits.supportedOn_letterProj Y c).mono hY
  exact (((blank_single _).mulVec hW.supportedOn disjoint_compl_right).mulVec (supportedOn_phase hP z)
    disjoint_compl_right).mulVec hW.supportedOn.conjTranspose disjoint_compl_right

/-- **Selection of a word, exactly.** `W` is a circuit of depth `D` in a box of side `N`, and its output on
the word of zeros has the letters of `c` on `Y` with probability at least `1 / 4`. Then the normalized
component with these letters is the output of a circuit of depth `3 D + C N³` in the box. No site of the box
has to be free. The box may be the whole torus. -/
theorem exists_selection (hq : 2 ≤ q) (h1 : 1 ≤ N) (hN : N ≤ L) (hW : DepthOn (box a b N N) D W)
    (hY : Y ⊆ box a b N N) (c : Word (Site L) q)
    (hn : 1 / 2 ≤ vnorm (letterProj Y c *ᵥ (W *ᵥ Pi.single 0 1))) :
    ∃ (S : Op (Site L) q) (ν : ℂ), DepthOn (box a b N N) (3 * D + 2 * (phaseConst q * N ^ 3 + 1)) S ∧ ν ≠ 0 ∧
      S *ᵥ Pi.single 0 1 = ν • (letterProj Y c *ᵥ (W *ᵥ Pi.single 0 1)) := by
  set e₀ : Word (Site L) q → ℂ := Pi.single 0 1 with he₀
  set P : Op (Site L) q := letterProj Y c with hP
  obtain ⟨z, hz, hz1⟩ := exists_angle hn
  have hne : P *ᵥ (W *ᵥ e₀) ≠ 0 := fun h => by
    rw [h, vnorm_zero] at hn
    linarith
  have hd {S : Finset (Site L)} (hS : S ⊆ box a b N N) (c' : Word (Site L) q) :
      DepthOn (box a b N N) (phaseConst q * N ^ 3 + 1) (phase (letterProj S c') z) := by
    refine (depthOn_box_phase hq h1 hN hS c' hz).mono_depth (Nat.add_le_add_right ?_ 1)
    calc #S * (phaseConst q * N) ≤ N * N * (phaseConst q * N) :=
          Nat.mul_le_mul_right _ ((card_le_card hS).trans (card_box hN hN).le)
      _ = phaseConst q * N ^ 3 := by ring
  have h2 := hd Subset.rfl 0
  have h := select_stable (R₀ := phase (letterProj (box a b N N) 0) z) (R₁ := phase P z) (s := 0) (t := 0)
    hW.unitary (letterProj_isProj Y c) (LocalUpdates.vnorm_single 0) hz hne hz1 h2.unitary
    (by rw [sub_self, vnorm_zero]) (by rw [phase_blank (blank_select hW hY c z), sub_self, vnorm_zero])
  refine ⟨W * phase (letterProj (box a b N N) 0) z * Wᴴ * phase P z * W, z - 1, ?_, fun h0 => ?_, ?_⟩
  · exact ((((hW.mul h2).mul hW.conjTranspose).mul (hd hY c)).mul hW).mono_depth (by omega)
  · rw [h0, norm_zero] at hz1
    have : 0 < 1 / vnorm (P *ᵥ (W *ᵥ e₀)) := by positivity
    linarith
  · rw [add_zero] at h
    exact sub_eq_zero.mp (vnorm_eq_zero.mp (le_antisymm h (vnorm_nonneg _)))

/-- **Selection of a word at linear depth.** As in `exists_selection`, but with a circuit of depth `3 D + C N`
and the error `C e^{-κ |Y|}`. The constants depend only on `q`. -/
theorem exists_selection_approx (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ (C : ℕ) (κ : ℝ), 0 < κ ∧
    ∀ (L : ℕ) [NeZero L] (a b : ZMod L) (N D : ℕ) (W : Op (Site L) q) (Y : Finset (Site L))
      (c : Word (Site L) q), 1 ≤ N → N ≤ L → DepthOn (box a b N N) D W → Y ⊆ box a b N N →
      1 / 2 ≤ vnorm (letterProj Y c *ᵥ (W *ᵥ Pi.single 0 1)) →
      ∃ (S : Op (Site L) q) (ν : ℂ), DepthOn (box a b N N) (3 * D + C * N) S ∧
        ‖ν‖ = 1 / vnorm (letterProj Y c *ᵥ (W *ᵥ Pi.single 0 1)) ∧
        vnorm (S *ᵥ Pi.single 0 1 - ν • (letterProj Y c *ᵥ (W *ᵥ Pi.single 0 1))) ≤
          C * Real.exp (-(κ * #Y)) := by
  obtain ⟨C, κ, hκ, H⟩ := word_phase_on q hq
  refine ⟨2 * C, κ, hκ, fun L _ a b N D W Y c h1 hN hW hY hn => ?_⟩
  set e₀ : Word (Site L) q → ℂ := Pi.single 0 1 with he₀
  set P : Op (Site L) q := letterProj Y c with hP
  obtain ⟨z, hz, hz1⟩ := exists_angle hn
  have hne : P *ᵥ (W *ᵥ e₀) ≠ 0 := fun h => by
    rw [h, vnorm_zero] at hn
    linarith
  have hWu := hW.unitary
  have hPu : phase P z ∈ unitary (Op (Site L) q) := phase_mem_unitary (letterProj_isProj Y c) hz
  have hn1 : vnorm (W *ᵥ e₀) = 1 := by rw [vnorm_unitary_mulVec hWu, LocalUpdates.vnorm_single]
  have hn2 : vnorm (Wᴴ *ᵥ (phase P z *ᵥ (W *ᵥ e₀))) = 1 := by
    rw [vnorm_unitary_mulVec (U := Wᴴ) (Unitary.star_mem hWu), vnorm_unitary_mulVec hPu, hn1]
  obtain ⟨R₁, -, hR₁, h3⟩ := H L a b N h1 hN Y hY c z hz 1 (fun _ => W *ᵥ e₀) fun _ => hn1.le
  obtain ⟨R₀, hR₀u, hR₀, h4⟩ := H L a b N h1 hN (box a b N N) Subset.rfl 0 z hz 1
    (fun _ => Wᴴ *ᵥ (phase P z *ᵥ (W *ᵥ e₀))) fun _ => hn2.le
  have h3 := h3 0
  have h4 := h4 0
  rw [phase_blank (blank_select hW hY c z)] at h4
  have h := select_stable hWu (letterProj_isProj Y c) (LocalUpdates.vnorm_single 0) hz hne hz1 hR₀u h3 h4
  refine ⟨W * R₀ * Wᴴ * R₁ * W, z - 1, ?_, hz1, h.trans ?_⟩
  · exact ((((hW.mul hR₀).mul hW.conjTranspose).mul hR₁).mul hW).mono_depth (by
      rw [Nat.mul_assoc 2 C N]; omega)
  · have h5 : Real.exp (-(κ * #(box a b N N))) ≤ Real.exp (-(κ * #Y)) := Real.exp_le_exp.mpr (by
      have : (#Y : ℝ) ≤ #(box a b N N) := by exact_mod_cast card_le_card hY
      nlinarith)
    have h6 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    rw [Nat.cast_one, Real.sqrt_one, mul_one]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h5 h6]

end Select

/-! ### An exact phase on a prepared vector at linear depth -/

namespace KnownWord

section Blank
variable {L q : ℕ} [NeZero L] [NeZero q] {A : Finset (Site L)} {ψ χ : Word (Site L) q → ℂ}

theorem blank_of_letterProj (h : letterProj A 0 *ᵥ ψ = ψ) : Blank A ψ := fun v hv y hy => by
  by_contra h1
  refine hv ?_
  rw [← h, letterProj, mulVec_diagonal, if_neg fun h2 : AgreeOn A v 0 => h1 (h2 y hy), zero_mul]

/-- Operators that commute with the test of the letters on `A` keep them zero. -/
theorem blank_mulVec_of_comm {R : Op (Site L) q} (h : Blank A ψ)
    (hR : letterProj A 0 * R = R * letterProj A 0) : Blank A (R *ᵥ ψ) := blank_of_letterProj (by
  rw [mulVec_mulVec, hR, ← mulVec_mulVec, letterProj_mulVec_blank h])

omit [NeZero L] in
theorem blank_add (h : Blank A ψ) (h' : Blank A χ) : Blank A (ψ + χ) := fun v hv y hy => by
  by_cases h1 : ψ v = 0
  · refine h' v (fun h2 => hv ?_) y hy
    rw [Pi.add_apply, h1, h2, add_zero]
  · exact h v h1 y hy

omit [NeZero L] in
theorem blank_smul (h : Blank A ψ) (c : ℂ) : Blank A (c • ψ) := fun v hv y hy =>
  h v (fun h1 => hv (by rw [Pi.smul_apply, h1, smul_zero])) y hy

theorem blank_letterProj_mulVec (h : Blank A ψ) (B : Finset (Site L)) (c : Word (Site L) q) :
    Blank A (letterProj B c *ᵥ ψ) := fun v hv y hy => by
  rw [letterProj, mulVec_diagonal] at hv
  exact h v (right_ne_zero_of_mul hv) y hy

end Blank

theorem phase_ket_conj {n : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℂ}
    (hW : W ∈ unitary (Matrix n n ℂ)) (ψ : n → ℂ) (z : ℂ) :
    W * phase (ket ψ) z * Wᴴ = phase (ket (W *ᵥ ψ)) z := by
  have hWW : W * Wᴴ = 1 := hW.2
  rw [phase, phase, ← mul_ket_mul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, hWW]

section Prepared
variable {L q : ℕ} [NeZero L] [NeZero q] {d d₂ : ℕ} {U C K : Op (Site L) q} {Z J : Finset (Site L)}
  {x y : Site L}

/-- The controlled gate with the phases `z` and `z⁻¹` on the letters `0` and `1` at `y` is the phase about the
word of zeros, for vectors without the word that has the letter `1` at `y` and is zero elsewhere. -/
theorem ctl_full (hq : 2 ≤ q) (y : Site L) {z : ℂ} (hz : ‖z‖ = 1) {η : Word (Site L) q → ℂ}
    (hη : η (Pi.single y 1) = 0) :
    ctl y (univ.erase y) 0 (duo true 0 1 z.arg) *ᵥ η = phase (ket (Pi.single 0 1)) z *ᵥ η := by
  have h01 : (0 : Fin q) ≠ 1 := (one_ne_zero_letter hq).symm
  rw [duo_diagonal h01 hz, WordPhase.ctl_diagonal (notMem_erase y univ), Blocks.ket_single, phase_letterProj]
  funext v
  rw [mulVec_diagonal, mulVec_diagonal]
  by_cases hv : ∀ s ∈ univ.erase y, v s = (0 : Word (Site L) q) s
  · rw [if_pos hv]
    by_cases h0 : v y = 0
    · rw [if_pos h0, if_pos fun s _ => ?_]
      by_cases hs : s = y
      · rw [hs]; exact h0
      · exact hv s (mem_erase.mpr ⟨hs, mem_univ s⟩)
    · have h2 : ¬ ∀ s ∈ univ, v s = (0 : Word (Site L) q) s := fun h => h0 (h y (mem_univ y))
      rw [if_neg h0, if_neg h2]
      by_cases h1 : v y = 1
      · have e : v = Pi.single y 1 := funext fun s => by
          by_cases hs : s = y
          · subst hs; rw [Pi.single_eq_same]; exact h1
          · rw [Pi.single_eq_of_ne hs]; exact hv s (mem_erase.mpr ⟨hs, mem_univ s⟩)
        rw [e, hη, mul_zero, mul_zero]
      · rw [if_neg h1]
  · rw [if_neg hv, if_neg fun h => hv fun s hs => h s (mem_univ s)]

/-- A circuit `K` away from `y` maps the word with the letter `1` at `y` to a vector with this letter at `y`,
which is blank at `x` if `K |0⟩` is. It is orthogonal to all vectors with equal letters at `x` and `y`. -/
theorem wrong_word (hq : 2 ≤ q) (hK : SupportedOn J K) (hx : x ∈ J) (hy : y ∉ J)
    (hb : Blank {x} (K *ᵥ Pi.single 0 1)) {ξ : Word (Site L) q → ℂ} (hξ : ∀ v, ξ v ≠ 0 → v x = v y) :
    (Kᴴ *ᵥ ξ) (Pi.single y 1) = 0 := by
  have hxy : x ≠ y := fun e => hy (e ▸ hx)
  refine sum_eq_zero fun v _ => ?_
  change Kᴴ (Pi.single y 1) v * ξ v = 0
  rw [conjTranspose_apply]
  by_contra h
  have h1 : K v (Pi.single y 1) ≠ 0 := fun h' => h (by rw [h', star_zero, zero_mul])
  have h2 := hξ v (right_ne_zero_of_mul h)
  have h3 : AgreeOff J v (Pi.single y 1) := by
    by_contra h3
    exact h1 (hK.zero _ _ h3)
  have h4 : v y = 1 := by rw [h3 y hy, Pi.single_eq_same]
  -- the same entry without the letter at `y`
  have h5 : K v (Pi.single y 1) = K (Function.update v y 0) 0 := by
    refine hK.same _ _ _ _ h3 (fun s hs => ?_) (fun s hs => ?_) fun s hs => ?_
    · by_cases e : s = y
      · rw [e, Function.update_self]; rfl
      · rw [Function.update_of_ne e, h3 s hs, Pi.single_eq_of_ne e]; rfl
    · rw [Function.update_of_ne fun e : s = y => hy (e ▸ hs)]
    · rw [Pi.single_eq_of_ne fun e : s = y => hy (e ▸ hs)]; rfl
  have h6 : (K *ᵥ Pi.single 0 1) (Function.update v y 0) ≠ 0 := by
    rw [mulVec_single_one, col_apply, ← h5]
    exact h1
  have h7 := hb _ h6 x (mem_singleton_self x)
  rw [Function.update_of_ne hxy, h2, h4] at h7
  exact one_ne_zero_letter hq h7

end Prepared

end KnownWord

section PreparedPhase
variable {L q : ℕ} [NeZero L] [NeZero q] {d d₂ : ℕ} {U C : Op (Site L) q} {Z : Finset (Site L)} {x y : Site L}

/-- The part of a circuit off the cone of `Z` can be applied last, and it commutes with all operators on
`Z`. -/
theorem KnownWord.exists_cone_frame {L q : ℕ} [NeZero L] {d : ℕ} {U : Op (Site L) q} (hU : HasDepth d U)
    (Z : Finset (Site L)) :
    ∃ T K : Op (Site L) q, DepthOn univ (2 * d) T ∧ DepthOn (nbhd Z d) d K ∧ U = T * K ∧
      ∀ M, SupportedOn Z M → T * M = M * T := by
  have hUd := depthOn_univ.mpr hU
  have hUU : U * Uᴴ = 1 := (Unitary.mem_iff.mp hUd.unitary).2
  obtain ⟨K, hK, hcone⟩ := hU.exists_cone Z
  have hKK : Kᴴ * K = 1 := (Unitary.mem_iff.mp hK.unitary).1
  have hKK' : K * Kᴴ = 1 := (Unitary.mem_iff.mp hK.unitary).2
  refine ⟨U * Kᴴ, K, (hUd.mul (hK.mono_region (subset_univ _)).conjTranspose).mono_depth (by omega), hK, ?_,
    fun M hM => ?_⟩
  · rw [Matrix.mul_assoc, hKK, Matrix.mul_one]
  · calc U * Kᴴ * M = U * (Kᴴ * M * K) * Kᴴ := by
          rw [show U * (Kᴴ * M * K) * Kᴴ = U * Kᴴ * M * (K * Kᴴ) by simp only [Matrix.mul_assoc], hKK',
            Matrix.mul_one]
      _ = U * Uᴴ * M * U * Kᴴ := by rw [← hcone M hM]; simp only [Matrix.mul_assoc]
      _ = M * (U * Kᴴ) := by rw [hUU, Matrix.one_mul, Matrix.mul_assoc]

/-- The addition of the letter at `y` to other letters does not change a vector that is blank at `y`. -/
theorem KnownWord.broadcast_mulVec_blank {ψ : Word (Site L) q → ℂ} (h : Blank {y} ψ) (v : Word (Site L) q) :
    (wordOp (broadcast y v) : Op (Site L) q) *ᵥ ψ = ψ := by
  funext w
  rw [wordOp_mulVec]
  by_cases hw : w y = 0
  · have h1 : broadcast y v w = w := by
      funext s
      by_cases hs : s = y
      · rw [hs, broadcast_self]
      · rw [broadcast_of_ne w hs, hw, zero_mul, add_zero]
    conv_lhs => rw [← h1]
    exact congrArg ψ ((broadcast y v).symm_apply_apply w)
  · have h1 : ψ w = 0 := by
      by_contra h1
      exact hw (h w h1 y (mem_singleton_self y))
    have h2 : ψ ((broadcast y v)⁻¹ w) = 0 := by
      by_contra h2
      have h3 := h _ h2 y (mem_singleton_self y)
      have h4 : broadcast y v ((broadcast y v)⁻¹ w) = w := (broadcast y v).apply_symm_apply w
      refine hw ?_
      rw [← h4, broadcast_self]
      exact h3
    rw [h1, h2]

/-- After the addition of the letter at `y` to a blank letter at `x`, the two letters are equal. -/
theorem KnownWord.broadcast_mulVec_eq (hxy : x ≠ y) {ψ : Word (Site L) q → ℂ} (h : Blank {x} ψ)
    (w : Word (Site L) q)
    (hw : ((wordOp (broadcast y (Pi.single x 1)) : Op (Site L) q) *ᵥ ψ) w ≠ 0) : w x = w y := by
  rw [wordOp_mulVec] at hw
  have h1 := h _ hw x (mem_singleton_self x)
  have h2 : w = broadcast y (Pi.single x 1) ((broadcast y (Pi.single x 1))⁻¹ w) :=
    ((broadcast y (Pi.single x 1)).apply_symm_apply w).symm
  rw [h2, broadcast_of_ne _ hxy, broadcast_self, h1, zero_add, Pi.single_eq_same, mul_one]

/-- The two nonlocal gates of the exact phase, on the whole torus. -/
theorem KnownWord.depthOn_univ_gates (hq : 2 ≤ q) (x y : Site L) (t : ℝ) :
    DepthOn univ (ctlConst q * L) (wordOp (broadcast y (Pi.single x 1)) : Op (Site L) q) ∧
      DepthOn univ (ctlConst q * L) (ctl y (univ.erase y) 0 (duo true 0 1 t) : Op (Site L) q) := by
  have h1L : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  have hbox : box (0 : ZMod L) 0 L L = univ := box_eq_univ
  have hy : y ∈ box (0 : ZMod L) 0 L L := by rw [hbox]; exact mem_univ y
  constructor
  · have h := depthOn_broadcast (q := q) L h1L le_rfl hy (v := Pi.single x 1) fun s hs =>
      absurd (by rw [hbox]; exact mem_univ s) hs
    rwa [hbox] at h
  · have h := WordPhase.depthOn_ctl_duo (q := q) hq L h1L le_rfl true (one_ne_zero_letter hq).symm t hy
      (S := univ.erase y) (by rw [hbox]; exact subset_univ _) (notMem_erase y univ) 0
    rwa [hbox] at h

/-- **An exact phase on a prepared vector, at linear depth.** `U` is a circuit of depth `d` on the torus, and
`C` is a circuit of depth `d₂` that acts on the sites of `Z` only. The vector `Ψ = C U |0⟩` is blank at a site
`x` of `Z`, and some site `y` lies outside of the ball of radius `d` about `Z`. Then a circuit of depth
`6 d + 2 d₂ + C L` acts on all vectors that are blank at `x` as the phase `z` on the line of `Ψ`.

The gate in the middle is controlled by all sites but `y`. It has determinant one, and it also multiplies the
word with the letter one at `y` by `z⁻¹`. In the frame of `Ψ` this word is blank at `x`. The letter at `y` is
added to the letter at `x` before, so the vector has no component on it. -/
theorem exists_prepared_phase (hq : 2 ≤ q) (hU : HasDepth d U) (hC : HasDepth d₂ C) (hCs : SupportedOn Z C)
    (hx : x ∈ Z) (hy : y ∉ nbhd Z d) (hb : Blank {x} (C *ᵥ (U *ᵥ Pi.single 0 1))) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ G : Op (Site L) q, HasDepth (6 * d + 2 * d₂ + 3 * (ctlConst q * L)) G ∧
      ∀ χ, Blank {x} χ → G *ᵥ χ = phase (ket (C *ᵥ (U *ᵥ Pi.single 0 1))) z *ᵥ χ := by
  obtain ⟨T, K₀, hTd, hK₀, rfl, hTM⟩ := exists_cone_frame hU Z
  have hTT' : Tᴴ * T = 1 := (Unitary.mem_iff.mp hTd.unitary).1
  have hTπ : letterProj {x} 0 * Tᴴ = Tᴴ * (letterProj {x} 0 : Op (Site L) q) := by
    have h := congrArg conjTranspose (hTM (letterProj {x} 0)
      ((FreeCircuits.supportedOn_letterProj {x} 0).mono (singleton_subset_iff.mpr hx)))
    rwa [conjTranspose_mul, conjTranspose_mul, (letterProj_isProj _ _).adj] at h
  -- the vector in the frame of `T`
  have hKd : DepthOn univ (d₂ + d) (C * K₀) := (depthOn_univ.mpr hC).mul (hK₀.mono_region (subset_univ _))
  have hKs : SupportedOn (nbhd Z d) (C * K₀) := (hCs.mono (subset_nbhd Z d)).mul hK₀.supportedOn
  have hΨ : C *ᵥ ((T * K₀) *ᵥ Pi.single 0 1) = T *ᵥ ((C * K₀) *ᵥ Pi.single 0 1) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← hTM C hCs, Matrix.mul_assoc]
  generalize C * K₀ = K at hKd hKs hΨ
  rw [hΨ] at hb ⊢
  have hKb : Blank {x} (K *ᵥ Pi.single 0 1) := by
    have h := blank_mulVec_of_comm hb hTπ
    rwa [mulVec_mulVec _ Tᴴ T, hTT', one_mulVec] at h
  have hx' := subset_nbhd Z d hx
  have hxy : x ≠ y := fun e => hy (e ▸ hx')
  have hKy : Blank {y} (K *ᵥ Pi.single 0 1) :=
    (blank_single {y}).mulVec hKs (disjoint_singleton_right.mpr hy)
  -- the letter at `y` is added to the letter at `x`
  obtain ⟨hVd, hGd⟩ := depthOn_univ_gates hq x y z.arg
  have hVK := broadcast_mulVec_blank hKy (Pi.single x 1)
  have hVe := fun χ (hχ : Blank {x} χ) => broadcast_mulVec_eq hxy (blank_mulVec_of_comm hχ hTπ)
  generalize (wordOp (broadcast y (Pi.single x 1)) : Op (Site L) q) = V at hVd hVK hVe
  have hVV : Vᴴ * V = 1 := (Unitary.mem_iff.mp hVd.unitary).1
  have hVK' : Vᴴ *ᵥ (K *ᵥ Pi.single 0 1) = K *ᵥ Pi.single 0 1 := by
    conv_lhs => rw [← hVK]
    rw [mulVec_mulVec, hVV, one_mulVec]
  refine ⟨T * Vᴴ * K * ctl y (univ.erase y) 0 (duo true 0 1 z.arg) * Kᴴ * V * Tᴴ, ?_, fun χ hχ => ?_⟩
  · exact (((((((hTd.mul hVd.conjTranspose).mul hKd).mul hGd).mul hKd.conjTranspose).mul hVd).mul
      hTd.conjTranspose).mono_depth (by omega)).hasDepth
  · have h1 := ctl_full hq y hz (wrong_word hq hKs hx' hy hKb (hVe χ hχ))
    have hW : T * Vᴴ ∈ unitary (Op (Site L) q) := mul_mem hTd.unitary (Unitary.star_mem hVd.unitary)
    have h2 : (T * Vᴴ) *ᵥ (K *ᵥ Pi.single 0 1) = T *ᵥ (K *ᵥ Pi.single 0 1) := by rw [← mulVec_mulVec, hVK']
    rw [← h2, ← phase_ket_conj hW, ← phase_ket_conj hKd.unitary]
    simp only [← mulVec_mulVec, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [h1]

end PreparedPhase

/-! ### One update on the whole torus -/

section Update
variable {L q : ℕ} [NeZero L] [NeZero q] {d d₁ d₂ N : ℕ} {α : ℝ} {C W M : Op (Site L) q}
  {A Y Z Λ : Finset (Site L)} {c : Word (Site L) q} {x y : Site L} {ψ φ : Word (Site L) q → ℂ} {a b : ZMod L}

omit [NeZero q] in
theorem KnownWord.update_zero (hC : HasDepth d₂ C) (hα : 0 < α)
    (h : letterProj Y c *ᵥ (W *ᵥ (C *ᵥ ((0 : ℂ) • ψ))) = (α : ℂ)⁻¹ • (C *ᵥ φ)) : φ = 0 := by
  have hα' : (α : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hα.ne')
  rw [zero_smul, mulVec_zero, mulVec_zero, mulVec_zero] at h
  rw [← vnorm_eq_zero, ← vnorm_unitary_mulVec (depthOn_univ.mpr hC).unitary,
    (smul_eq_zero.mp h.symm).resolve_left hα', vnorm_zero]

/-- The vector that is selected in one update, for a unit vector `U |0⟩`. -/
theorem KnownWord.update_aux {U : Op (Site L) q} {ν : ℂ} (hν : ν ≠ 0) (hU : HasDepth d U) (hC : HasDepth d₂ C)
    (hα : 0 < α) (h : letterProj Y c *ᵥ (W *ᵥ (C *ᵥ (ν • (U *ᵥ Pi.single 0 1)))) = (α : ℂ)⁻¹ • (C *ᵥ φ))
    (hn : α / 2 * vnorm (ν • (U *ᵥ Pi.single 0 1)) ≤ vnorm φ) :
    φ = (α * ν) • (Cᴴ *ᵥ (letterProj Y c *ᵥ (W *ᵥ (C *ᵥ (U *ᵥ Pi.single 0 1))))) ∧
      1 / 2 ≤ vnorm (letterProj Y c *ᵥ (W *ᵥ (C *ᵥ (U *ᵥ Pi.single 0 1)))) := by
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hCu := (depthOn_univ.mpr hC).unitary
  have hCC : Cᴴ * C = 1 := (Unitary.mem_iff.mp hCu).1
  have h1 : (α * ν) • (letterProj Y c *ᵥ (W *ᵥ (C *ᵥ (U *ᵥ Pi.single 0 1)))) = C *ᵥ φ := by
    rw [mulVec_smul, mulVec_smul, mulVec_smul] at h
    rw [SemigroupAction.mul_smul, h, smul_smul, mul_inv_cancel₀ hα', one_smul]
  refine ⟨by rw [← mulVec_smul, h1, mulVec_mulVec, hCC, one_mulVec], ?_⟩
  have h2 := congrArg vnorm h1
  rw [vnorm_smul, vnorm_unitary_mulVec hCu, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le] at h2
  rw [vnorm_smul, vnorm_unitary_mulVec (depthOn_univ.mpr hU).unitary, LocalUpdates.vnorm_single, mul_one,
    ← h2] at hn
  have h3 : 0 < α * ‖ν‖ := mul_pos hα (norm_pos_iff.mpr hν)
  by_contra h4
  have h5 := mul_lt_mul_of_pos_left (not_le.mp h4) h3
  linarith

/-- **One update of a state with a known circuit, exactly.** The state `ψ` is the output of a circuit of
depth `d`. The circuit `C` makes room, and the circuit `W` uses it: if the letters on the sites `Y` are found
to be those of `c`, the vector is a multiple of `C φ`. If this happens with probability at least `1 / 4`, then
`φ` is the output of a circuit of depth `3 (d + d₁ + d₂) + d₂ + C L³`. No other site has to be free, and `φ`
may differ from `ψ` on the whole torus.

For an operator `M` with a block at the scale `α` in the frame of `C` take `φ = M ψ`. If `M` is within
`1 - α / 2` of the identity, the condition on the norms is `KnownWord.half_mul_vnorm_le`. -/
theorem CircuitState.update (hq : 2 ≤ q) (hψ : CircuitState d ψ) (hC : HasDepth d₂ C) (hW : HasDepth d₁ W)
    (hα : 0 < α) (h : letterProj Y c *ᵥ (W *ᵥ (C *ᵥ ψ)) = (α : ℂ)⁻¹ • (C *ᵥ φ))
    (hn : α / 2 * vnorm ψ ≤ vnorm φ) :
    CircuitState (3 * (d + d₁ + d₂) + d₂ + 2 * (phaseConst q * L ^ 3 + 1)) φ := by
  obtain ⟨U, ν, hU, rfl⟩ := hψ
  have hbox : box (0 : ZMod L) 0 L L = univ := box_eq_univ
  have hUd := depthOn_univ.mpr hU
  have hCd := depthOn_univ.mpr hC
  have hWd := depthOn_univ.mpr hW
  by_cases hν : ν = 0
  · rw [hν] at h
    rw [update_zero hC hα h]
    exact zero _
  · obtain ⟨h1, h2⟩ := update_aux hν hU hC hα h hn
    have hD : DepthOn (box (0 : ZMod L) 0 L L) (d + d₁ + d₂) (W * C * U) := by
      rw [hbox]
      exact ((hWd.mul hCd).mul hUd).mono_depth (by omega)
    have e : (W * C * U) *ᵥ Pi.single 0 1 = W *ᵥ (C *ᵥ (U *ᵥ Pi.single 0 1)) := by
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    obtain ⟨S, ν', hS, hν', h3⟩ := exists_selection hq (Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)) le_rfl hD
      (Y := Y) (by rw [hbox]; exact subset_univ Y) c (by rw [e]; exact h2)
    rw [hbox] at hS
    refine ⟨Cᴴ * S, α * ν * ν'⁻¹, ((hCd.conjTranspose.mul hS).mono_depth (by omega)).hasDepth, ?_⟩
    rw [← mulVec_mulVec, h3, e, mulVec_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hν', mul_one]
    exact h1

/-- **One update at linear depth, exactly.** As in `CircuitState.update`, but with depth `C L` in place of
`C L³`. This version needs one blank site `x`, which is not tested, in the region `Z` of the circuit `C`, and
one site `y` outside of the ball of radius `d` about `Z`. The site `x` is blank in the state after `C`, after
`W`, and in `W† C φ`. -/
theorem CircuitState.update_linear (hq : 2 ≤ q) (hψ : CircuitState d ψ) (hC : HasDepth d₂ C)
    (hW : HasDepth d₁ W) (hα : 0 < α) (h : letterProj Y c *ᵥ (W *ᵥ (C *ᵥ ψ)) = (α : ℂ)⁻¹ • (C *ᵥ φ))
    (hn : α / 2 * vnorm ψ ≤ vnorm φ) (hCs : SupportedOn Z C) (hx : x ∈ Z) (hxY : x ∉ Y) (hy : y ∉ nbhd Z d)
    (h₁ : Blank {x} (C *ᵥ ψ)) (h₂ : Blank {x} (W *ᵥ (C *ᵥ ψ))) (h₃ : Blank {x} (Wᴴ *ᵥ (C *ᵥ φ))) :
    CircuitState (3 * d₁ + 4 * d₂ + 7 * d + 4 * (ctlConst q * L)) φ := by
  obtain ⟨U, ν, hU, rfl⟩ := hψ
  have hbox : box (0 : ZMod L) 0 L L = univ := box_eq_univ
  have h1L : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  have hUd := depthOn_univ.mpr hU
  have hCd := depthOn_univ.mpr hC
  have hWd := depthOn_univ.mpr hW
  by_cases hν : ν = 0
  · rw [hν] at h
    rw [update_zero hC hα h]
    exact zero _
  · obtain ⟨h4, h5⟩ := update_aux hν hU hC hα h hn
    have hWW : Wᴴ * W = 1 := (Unitary.mem_iff.mp hWd.unitary).1
    -- the three vectors are blank at `x`
    have hb {χ : Word (Site L) q → ℂ} (hχ : Blank {x} (ν • χ)) : Blank {x} χ := by
      have := blank_smul hχ ν⁻¹
      rwa [smul_smul, inv_mul_cancel₀ hν, one_smul] at this
    rw [mulVec_smul] at h₁ h₂ h
    rw [mulVec_smul] at h₂ h
    have hb₁ := hb h₁
    have hb₂ := hb h₂
    set Ψ := C *ᵥ (U *ᵥ (Pi.single 0 1 : Word (Site L) q → ℂ)) with hΨ
    have hΨ1 : vnorm Ψ = 1 := by
      rw [hΨ, vnorm_unitary_mulVec hCd.unitary, vnorm_unitary_mulVec hUd.unitary, LocalUpdates.vnorm_single]
    have hb₃ : Blank {x} (Wᴴ *ᵥ (letterProj Y c *ᵥ (W *ᵥ Ψ))) := hb (by
      rw [← mulVec_smul, ← mulVec_smul, h, mulVec_smul]
      exact blank_smul h₃ _)
    -- the angle and the two phases
    obtain ⟨z, hz, hz1⟩ := exists_angle h5
    have hne : letterProj Y c *ᵥ (W *ᵥ Ψ) ≠ 0 := fun h0 => by
      rw [h0, vnorm_zero] at h5
      linarith
    obtain ⟨G₀, hG₀, hG₀'⟩ := exists_prepared_phase hq hU hC hCs hx hy hb₁ hz
    obtain ⟨G₁, hG₁, -, hG₁'⟩ := exists_box_phase (a := (0 : ZMod L)) (b := 0) (N := L) (S := Y) hq h1L le_rfl
      (by rw [hbox]; exact mem_univ x) (by rw [hbox]; exact subset_univ Y) hxY c hz
    rw [hbox] at hG₁
    have hG₀d := depthOn_univ.mpr hG₀
    have hb₄ : Blank {x} (Wᴴ *ᵥ (phase (letterProj Y c) z *ᵥ (W *ᵥ Ψ))) := by
      rw [LocalUpdates.phase_mulVec, mulVec_add, mulVec_mulVec _ Wᴴ W, hWW, one_mulVec, mulVec_smul]
      exact blank_add hb₁ (blank_smul hb₃ _)
    have h6 := select_stable (R₀ := G₀) (R₁ := G₁) (s := 0) (t := 0) hWd.unitary (letterProj_isProj Y c) hΨ1
      hz hne hz1 hG₀d.unitary (by rw [hG₁' _ hb₂, sub_self, vnorm_zero])
      (by rw [hG₀' _ hb₄, sub_self, vnorm_zero])
    rw [add_zero] at h6
    have h7 := sub_eq_zero.mp (vnorm_eq_zero.mp (le_antisymm h6 (vnorm_nonneg _)))
    have hz0 : z - 1 ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hz1
      have : 0 < 1 / vnorm (letterProj Y c *ᵥ (W *ᵥ Ψ)) := by positivity
      linarith
    refine ⟨Cᴴ * (W * G₀ * Wᴴ * G₁ * W) * C * U, α * ν * (z - 1)⁻¹, ?_, ?_⟩
    · exact ((((hCd.conjTranspose.mul ((((hWd.mul hG₀d).mul hWd.conjTranspose).mul hG₁).mul hWd)).mul hCd).mul
        hUd).mono_depth (by omega)).hasDepth
    · rw [show (Cᴴ * (W * G₀ * Wᴴ * G₁ * W) * C * U) *ᵥ Pi.single 0 1 =
          Cᴴ *ᵥ ((W * G₀ * Wᴴ * G₁ * W) *ᵥ Ψ) by simp only [hΨ, mulVec_mulVec, Matrix.mul_assoc], h7,
        mulVec_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hz0, mul_one]
      exact h4

/-- **One update at linear depth, with a spare site.** The conditions on the blank site `x` in
`CircuitState.update_linear` follow from the first one if `W` keeps the letter zero at `x`, for example if `W`
does not act at `x` (`CircAux.comm`). -/
theorem CircuitState.update_spare (hq : 2 ≤ q) (hψ : CircuitState d ψ) (hC : HasDepth d₂ C)
    (hW : HasDepth d₁ W) (hα : 0 < α) (h : letterProj Y c *ᵥ (W *ᵥ (C *ᵥ ψ)) = (α : ℂ)⁻¹ • (C *ᵥ φ))
    (hn : α / 2 * vnorm ψ ≤ vnorm φ) (hCs : SupportedOn Z C) (hx : x ∈ Z) (hxY : x ∉ Y) (hy : y ∉ nbhd Z d)
    (hb : Blank {x} (C *ᵥ ψ)) (hWx : letterProj {x} 0 * W = W * letterProj {x} 0) :
    CircuitState (3 * d₁ + 4 * d₂ + 7 * d + 4 * (ctlConst q * L)) φ := by
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have h₂ := blank_mulVec_of_comm hb hWx
  refine hψ.update_linear hq hC hW hα h hn hCs hx hxY hy hb h₂ (blank_mulVec_of_comm ?_ ?_)
  · have e : C *ᵥ φ = (α : ℂ) • (letterProj Y c *ᵥ (W *ᵥ (C *ᵥ ψ))) := by
      rw [h, smul_smul, mul_inv_cancel₀ hα', one_smul]
    rw [e]
    exact blank_smul (blank_letterProj_mulVec h₂ Y c) _
  · have h3 := congrArg conjTranspose hWx
    rw [conjTranspose_mul, conjTranspose_mul, (letterProj_isProj _ _).adj] at h3
    exact h3.symm

/-- **One operator with a block, on a state with blank work sites.** The state `ψ` of a circuit of depth `d`
is blank at the work sites `A` of a block of `M`. The operator `M` and the box may cover the whole torus. -/
theorem CircuitState.block (hq : 2 ≤ q) (hψ : CircuitState d ψ) (hb : Blank A ψ)
    (hM : BoxBlock a b N d₁ α Λ A M) (hn : α / 2 * vnorm ψ ≤ vnorm (M *ᵥ ψ)) :
    CircuitState (3 * (d + d₁) + 2 * (phaseConst q * L ^ 3 + 1)) (M *ᵥ ψ) := by
  obtain ⟨hα, -, -, W, hWd, -, hW⟩ := hM
  have h := hψ.update (φ := M *ᵥ ψ) (C := 1) (Y := A) (c := 0) (d₂ := 0) hq (DepthOn.one univ 0).hasDepth
    hWd.hasDepth hα (by
      calc letterProj A 0 *ᵥ (W *ᵥ ((1 : Op (Site L) q) *ᵥ ψ))
          = (letterProj A 0 * W * letterProj A 0) *ᵥ ψ := by
            rw [one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, letterProj_mulVec_blank hb]
        _ = _ := by rw [hW, smul_mulVec, ← mulVec_mulVec, letterProj_mulVec_blank hb, one_mulVec]) hn
  exact h.mono (by omega)

/-- **One update at linear depth, with errors.** The unit vector `U |0⟩` is the output of a circuit of depth
`d`. After the circuits `C` and `W` the component with the letters of `c` on `Y` is `s C φ` up to the error
`δ`, for a unit vector `φ`, and `|s| ≥ 1 / 2 + δ`. Then a circuit of depth `3 (d + d₁ + d₂) + d₂ + C L`
prepares `φ` up to a phase and the error `C e^{-κ |Y|} + 4 δ`. No other site has to be free. The constants
depend only on `q`. The conclusion has the form of the condition in `ExactEnsemble`. -/
theorem exists_update_approx (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ (C₀ : ℕ) (κ : ℝ), 0 < κ ∧
    ∀ (L : ℕ) [NeZero L] (d d₁ d₂ : ℕ) (U C W : Op (Site L) q) (Y : Finset (Site L)) (c : Word (Site L) q)
      (φ : Word (Site L) q → ℂ) (s : ℂ) (δ : ℝ), HasDepth d U → HasDepth d₂ C → HasDepth d₁ W →
      vnorm φ = 1 → 1 / 2 + δ ≤ ‖s‖ →
      vnorm (letterProj Y c *ᵥ (W *ᵥ (C *ᵥ (U *ᵥ Pi.single 0 1))) - s • (C *ᵥ φ)) ≤ δ →
      ∃ (V : Op (Site L) q) (θ : ℂ), HasDepth (3 * (d + d₁ + d₂) + d₂ + C₀ * L) V ∧ ‖θ‖ = 1 ∧
        vnorm (V *ᵥ Pi.single 0 1 - θ • φ) ≤ C₀ * Real.exp (-(κ * #Y)) + 4 * δ := by
  obtain ⟨C₀, κ, hκ, H⟩ := exists_selection_approx q hq
  refine ⟨C₀, κ, hκ, fun L _ d d₁ d₂ U C W Y c φ s δ hU hC hW hφ hs hδ => ?_⟩
  have hbox : box (0 : ZMod L) 0 L L = univ := box_eq_univ
  have hUd := depthOn_univ.mpr hU
  have hCd := depthOn_univ.mpr hC
  have hWd := depthOn_univ.mpr hW
  have hCC : Cᴴ * C = 1 := (Unitary.mem_iff.mp hCd.unitary).1
  have hCu : Cᴴ ∈ unitary (Op (Site L) q) := Unitary.star_mem hCd.unitary
  have hD : DepthOn (box (0 : ZMod L) 0 L L) (d + d₁ + d₂) (W * C * U) := by
    rw [hbox]
    exact ((hWd.mul hCd).mul hUd).mono_depth (by omega)
  have e : (W * C * U) *ᵥ Pi.single 0 1 = W *ᵥ (C *ᵥ (U *ᵥ Pi.single 0 1)) := by
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  have H1 := H L 0 0 L (d + d₁ + d₂) (W * C * U) Y c (Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)) le_rfl hD
    (by rw [hbox]; exact subset_univ Y)
  rw [e, hbox] at H1
  set v := letterProj Y c *ᵥ (W *ᵥ (C *ᵥ (U *ᵥ (Pi.single 0 1 : Word (Site L) q → ℂ)))) with hv
  -- the norm of the selected vector
  have hsφ : vnorm (s • (C *ᵥ φ)) = ‖s‖ := by rw [vnorm_smul, vnorm_unitary_mulVec hCd.unitary, hφ, mul_one]
  have h1 : ‖s‖ ≤ vnorm v + δ := by
    have h := vnorm_sub_le v (v - s • (C *ᵥ φ))
    rw [sub_sub_cancel, hsφ] at h
    linarith
  have h2 : vnorm v ≤ ‖s‖ + δ := by
    have h := vnorm_add_le (v - s • (C *ᵥ φ)) (s • (C *ᵥ φ))
    rw [sub_add_cancel, hsφ] at h
    linarith
  have h3 : 1 / 2 ≤ vnorm v := by linarith
  have hv0 : 0 < vnorm v := by linarith
  have hδ0 : 0 ≤ δ := (vnorm_nonneg _).trans hδ
  obtain ⟨S, ν, hS, hν, hSv⟩ := H1 h3
  have hν2 : ‖ν‖ ≤ 2 := by
    rw [hν, div_le_iff₀ hv0]
    linarith
  -- the phase
  set θ : ℂ := Complex.exp ((ν * s).arg * Complex.I) with hθ
  have hθ1 : ‖θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hθs : ν * s - θ = ((‖ν * s‖ - 1 : ℝ) : ℂ) * θ := by
    have := Complex.norm_mul_exp_arg_mul_I (ν * s)
    rw [Complex.ofReal_sub, sub_mul, hθ, this, Complex.ofReal_one, one_mul]
  have h4 : ‖ν * s - θ‖ ≤ 2 * δ := by
    rw [hθs, norm_mul, hθ1, mul_one, Complex.norm_real, Real.norm_eq_abs, norm_mul, hν]
    have e1 : 1 / vnorm v * ‖s‖ - 1 = (‖s‖ - vnorm v) / vnorm v := by field_simp
    rw [e1, abs_div, abs_of_pos hv0, div_le_iff₀ hv0]
    have h5 : |‖s‖ - vnorm v| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  refine ⟨Cᴴ * S, θ, ((hCd.conjTranspose.mul hS).mono_depth (by omega)).hasDepth, hθ1, ?_⟩
  have e2 : (Cᴴ * S) *ᵥ Pi.single 0 1 - θ • φ =
      Cᴴ *ᵥ (S *ᵥ Pi.single 0 1 - ν • v) + (ν • (Cᴴ *ᵥ (v - s • (C *ᵥ φ))) + (ν * s - θ) • φ) := by
    rw [mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_mulVec φ, hCC, one_mulVec, smul_sub,
      smul_smul, sub_smul, ← mulVec_mulVec]
    abel
  rw [e2]
  refine (vnorm_add_le _ _).trans (add_le_add ?_ ((vnorm_add_le _ _).trans ?_))
  · rw [vnorm_unitary_mulVec hCu]
    exact hSv
  · rw [vnorm_smul, vnorm_unitary_mulVec hCu, vnorm_smul, hφ, mul_one]
    have := mul_le_mul hν2 hδ (vnorm_nonneg _) zero_le_two
    linarith

end Update

/-! ### One family of tiles in disjoint boxes, with no free sites -/

section Tiles
variable {L q : ℕ} [NeZero L] [NeZero q] {τ : Type*} {l : List τ} {U : Op (Site L) q} {d d₁ d₂ N : ℕ}
  {α : τ → ℝ} {Q : τ → Finset (Site L)} {a b : τ → ZMod L} {M : τ → Op (Site L) q}

/-- **Local operators on a state with a known circuit, with work inside of the cones.** The balls of radius
`d` about the sets `Q T` lie in disjoint boxes of side `N`. In every box a circuit `W` of depth `d₁` is
applied to the word of zeros, and the letters of `c` on a set `Y` select a multiple of `C (U† M_T U) |0⟩`.
Here `W` contains the circuit `C`, which makes room for the work inside of the box. No free site is needed,
so a box may be filled by its ball, and one tile may be the whole torus. -/
theorem known_word_select (hq : 2 ≤ q) (h1 : 1 ≤ N) (hN : N ≤ L) (hU : HasDepth d U)
    (hbox : l.Pairwise fun T T' => Disjoint (box (a T) (b T) N N) (box (a T') (b T') N N))
    (hM : ∀ T ∈ l, SupportedOn (Q T) (M T)) (hcone : ∀ T ∈ l, nbhd (Q T) d ⊆ box (a T) (b T) N N)
    (htile : ∀ T ∈ l, 0 < α T ∧ ∃ (W C : Op (Site L) q) (Y : Finset (Site L)) (c : Word (Site L) q),
      DepthOn (box (a T) (b T) N N) d₁ W ∧ DepthOn (box (a T) (b T) N N) d₂ C ∧ Y ⊆ box (a T) (b T) N N ∧
      letterProj Y c *ᵥ (W *ᵥ Pi.single 0 1) =
        (α T : ℂ)⁻¹ • (C *ᵥ ((Uᴴ * M T * U) *ᵥ Pi.single 0 1)))
    (hnorm : ∀ T ∈ l, α T / 2 ≤ vnorm (M T *ᵥ (U *ᵥ Pi.single 0 1))) :
    ∃ (S : Op (Site L) q) (ν : ℂ), HasDepth (3 * d₁ + d₂ + 2 * (phaseConst q * N ^ 3 + 1)) S ∧ ν ≠ 0 ∧
      (l.map M).prod *ᵥ (U *ᵥ Pi.single 0 1) = ν • ((U * S) *ᵥ Pi.single 0 1) := by
  set e₀ : Word (Site L) q → ℂ := Pi.single 0 1 with he₀
  have hUu := (depthOn_univ.mpr hU).unitary
  let G : τ → Op (Site L) q := fun T => Uᴴ * M T * U
  have key : ∀ T : τ, ∃ S : Op (Site L) q, T ∈ l →
      DepthOn (box (a T) (b T) N N) (3 * d₁ + d₂ + 2 * (phaseConst q * N ^ 3 + 1)) S ∧
        SupportedOn (box (a T) (b T) N N) (G T) ∧ ∃ c : ℂ, c ≠ 0 ∧ S *ᵥ e₀ = c • (G T *ᵥ e₀) := fun T => by
    by_cases hT : T ∈ l
    · obtain ⟨hα, W, C, Y, c, hW, hC, hY, h⟩ := htile T hT
      have hCC : Cᴴ * C = 1 := (Unitary.mem_iff.mp hC.unitary).1
      have hα' : (α T : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hα.ne')
      obtain ⟨V, hV, hV'⟩ := hU.exists_cone (Q T)
      have hGs : SupportedOn (box (a T) (b T) N N) (G T) := by
        have h2 : G T = Vᴴ * M T * V := hV' (M T) (hM T hT)
        rw [h2]
        exact ((hV.supportedOn.conjTranspose.mul ((hM T hT).mono (subset_nbhd _ _))).mul hV.supportedOn).mono
          (hcone T hT)
      have hn : 1 / 2 ≤ vnorm (letterProj Y c *ᵥ (W *ᵥ e₀)) := by
        have e : G T *ᵥ e₀ = Uᴴ *ᵥ (M T *ᵥ (U *ᵥ e₀)) := by
          simp only [G, mulVec_mulVec, Matrix.mul_assoc]
        rw [h, vnorm_smul, vnorm_unitary_mulVec hC.unitary]
        change _ ≤ _ * vnorm (G T *ᵥ e₀)
        rw [e, vnorm_unitary_mulVec (U := Uᴴ) (Unitary.star_mem hUu), norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hα.le]
        have h3 := mul_le_mul_of_nonneg_left (hnorm T hT) (inv_pos.mpr hα).le
        calc (1 : ℝ) / 2 = (α T)⁻¹ * (α T / 2) := by field_simp
          _ ≤ _ := h3
      obtain ⟨S, ν, hS, hν, h4⟩ := exists_selection hq h1 hN hW hY c hn
      refine ⟨Cᴴ * S, fun _ => ⟨(hC.conjTranspose.mul hS).mono_depth (by omega), hGs, ν * (α T : ℂ)⁻¹,
        mul_ne_zero hν hα', ?_⟩⟩
      rw [← mulVec_mulVec, h4, h, smul_smul, mulVec_smul, mulVec_mulVec _ Cᴴ C, hCC, one_mulVec]
    · exact ⟨1, fun h => absurd h hT⟩
  choose S hS using key
  obtain ⟨m, hm, hd⟩ := exists_rounds (k := 1) (fun _ => 0) (fun T hT => (hS T hT).1) (hbox.imp fun h _ => h)
  have hc : l.Pairwise fun T T' => (Commute (S T) (G T') ∧ Commute (S T') (G T)) ∧ Commute (G T) (G T') :=
    hbox.imp_of_mem fun {T T'} hT hT' h => ⟨⟨CircAux.comm (hS T hT).1.supportedOn (hS T' hT').2.1 h,
      CircAux.comm (hS T' hT').1.supportedOn (hS T hT).2.1 h.symm⟩,
      CircAux.comm (hS T hT).2.1 (hS T' hT').2.1 h⟩
  have hcm := (hm.pairwise_iff (fun {T T'} h => ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩)).mpr hc
  obtain ⟨c, hc0, h5⟩ := prod_mulVec (e := e₀) (l := m) (S := S) (G := G)
    (fun T hT => (hS T (hm.mem_iff.mp hT)).2.2) (hcm.imp fun h => ⟨h.1.1, h.2⟩)
  have h6 : (m.map G).prod = (l.map G).prod := (hm.map G).prod_eq' (by
    rw [List.pairwise_map]
    exact hcm.imp fun h => h.2)
  rw [one_mul] at hd
  refine ⟨_, c⁻¹, hd, inv_ne_zero hc0, ?_⟩
  rw [mulVec_mulVec, prod_conj hUu, ← mulVec_mulVec, ← mulVec_mulVec, h5, h6, mulVec_smul, smul_smul,
    inv_mul_cancel₀ hc0, one_smul]

end Tiles

/-! ### Mixtures of circuit states -/

section Sums
variable {L q : ℕ} [NeZero L] [NeZero q] {d D : ℕ} {A M : Op (Site L) q} {ψ : Word (Site L) q → ℂ}

theorem CircuitState.circuitSum (h : CircuitState d ψ) : CircuitSum d (ket ψ) := by
  obtain ⟨U, ν, hU, rfl⟩ := h
  rw [ket_smul]
  exact (CircuitSum.ket hU).smul (sq_nonneg _)

/-- **Exact updates of mixtures.** If the operator `M` maps the states of circuits of depth `d` to states of
circuits of depth `D`, then it maps their combinations with nonnegative weights to such combinations. -/
theorem CircuitSum.map (h : CircuitSum d A)
    (hM : ∀ U : Op (Site L) q, HasDepth d U → CircuitState D (M *ᵥ (U *ᵥ Pi.single 0 1))) :
    CircuitSum D (M * A * Mᴴ) := by
  obtain ⟨Z, _, c, U, hc, hU, rfl⟩ := h
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine CircuitSum.sum fun z _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_ket_mul]
  exact (hM (U z) (hU z)).circuitSum.smul (hc z)

/-- **Updates of mixtures with errors.** `A` is a combination of states of circuits of depth `d`, and `M A M†`
is a density. If a circuit of depth `D` prepares every normalized vector `M U |0⟩` up to a phase and the error
`δ`, then the density has an exact ensemble with circuits in the sense of Eq. (23). -/
theorem CircuitSum.exactEnsemble {δ : ℝ} (h : CircuitSum d A) (htr : trace (M * A * Mᴴ) = 1) (hδ : 0 ≤ δ)
    (hM : ∀ U : Op (Site L) q, HasDepth d U → M *ᵥ (U *ᵥ Pi.single 0 1) ≠ 0 →
      ∃ (V : Op (Site L) q) (θ : ℂ), HasDepth D V ∧ ‖θ‖ = 1 ∧ vnorm (V *ᵥ Pi.single 0 1 -
        θ • ((vnorm (M *ᵥ (U *ᵥ Pi.single 0 1)) : ℂ)⁻¹ • (M *ᵥ (U *ᵥ Pi.single 0 1)))) ≤ δ) :
    ExactEnsemble D δ (M * A * Mᴴ) := by
  classical
  obtain ⟨Z, _, c, U, hc, hU, rfl⟩ := h
  set e₀ : Word (Site L) q → ℂ := Pi.single 0 1 with he₀
  -- the vectors, and the word of zeros for the terms that vanish
  let v : Z → Word (Site L) q → ℂ := fun z => M *ᵥ (U z *ᵥ e₀)
  have key : ∀ z, ∃ (φ : Word (Site L) q → ℂ) (V : Op (Site L) q), vnorm φ = 1 ∧ HasDepth D V ∧
      GibbsDepth.ket (v z) = ((vnorm (v z) ^ 2 : ℝ) : ℂ) • GibbsDepth.ket φ ∧
      ∃ θ : ℂ, ‖θ‖ = 1 ∧ vnorm (V *ᵥ e₀ - θ • φ) ≤ δ := by
    intro z
    by_cases hz : v z = 0
    · refine ⟨e₀, 1, LocalUpdates.vnorm_single 0, (DepthOn.one univ D).hasDepth, ?_, 1, norm_one, ?_⟩
      · rw [hz, vnorm_zero, GibbsDepth.ket, zero_vecMulVec]
        simp
      · rw [one_mulVec, one_smul, sub_self, vnorm_zero]
        exact hδ
    · obtain ⟨V, θ, hV, hθ, h1⟩ := hM (U z) (hU z) hz
      have h0 : (vnorm (v z) : ℂ) ≠ 0 := by exact_mod_cast fun h => hz (vnorm_eq_zero.mp h)
      refine ⟨(vnorm (v z) : ℂ)⁻¹ • v z, V, ?_, hV, ?_, θ, hθ, h1⟩
      · rw [vnorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (vnorm_nonneg _)]
        exact inv_mul_cancel₀ (by exact_mod_cast h0)
      · rw [ket_smul, smul_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (vnorm_nonneg _), inv_pow,
          ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero 2 (by exact_mod_cast h0)), Complex.ofReal_one,
          one_smul]
  choose φ V hφ hV hk hθ using key
  have hsum : M * (∑ z, (c z : ℂ) • GibbsDepth.ket (U z *ᵥ e₀)) * Mᴴ =
      ∑ z, ((c z * vnorm (v z) ^ 2 : ℝ) : ℂ) • GibbsDepth.ket (φ z) := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_ket_mul, show GibbsDepth.ket (M *ᵥ (U z *ᵥ e₀)) = _ from hk z,
      smul_smul, Complex.ofReal_mul]
  have hp : ∑ z, c z * vnorm (v z) ^ 2 = 1 := by
    rw [hsum, trace_sum, sum_congr rfl fun z _ => by rw [trace_smul, trace_ket, hφ z, one_pow,
      Complex.ofReal_one, smul_eq_mul, mul_one]] at htr
    exact_mod_cast htr
  have e := Fintype.equivFin Z
  refine ⟨Fintype.card Z, fun i => c (e.symm i) * vnorm (v (e.symm i)) ^ 2, fun i => φ (e.symm i),
    fun i => V (e.symm i), fun i => mul_nonneg (hc _) (sq_nonneg _), ?_, fun i => hV _, fun i => hφ _, ?_,
    fun i => hθ _⟩
  · exact (Equiv.sum_comp e.symm fun z => c z * vnorm (v z) ^ 2).trans hp
  · rw [hsum]
    exact (Equiv.sum_comp e.symm fun z =>
      ((c z * vnorm (v z) ^ 2 : ℝ) : ℂ) • GibbsDepth.ket (φ z)).symm

/-- **One exact global update of a mixture of circuit states.** `A` is a combination of states of circuits of
depth `d`. For every such state `U |0⟩` a circuit `C` of depth `d₂` makes room, and a circuit `W` of depth
`d₁` contains `α⁻¹ M` in the frame of `C`: this is the component with the letters of `c` on `Y`. Then `M A M†`
is a combination of circuit states. The operator `M` may act on the whole torus, and no site has to be
free. -/
theorem CircuitSum.update {d₁ d₂ : ℕ} {α : ℝ} (hq : 2 ≤ q) (hA : CircuitSum d A) (hα : 0 < α)
    (h : ∀ U : Op (Site L) q, HasDepth d U → α / 2 ≤ vnorm (M *ᵥ (U *ᵥ Pi.single 0 1)) ∧
      ∃ (C W : Op (Site L) q) (Y : Finset (Site L)) (c : Word (Site L) q), HasDepth d₂ C ∧ HasDepth d₁ W ∧
        letterProj Y c *ᵥ (W *ᵥ (C *ᵥ (U *ᵥ Pi.single 0 1))) =
          (α : ℂ)⁻¹ • (C *ᵥ (M *ᵥ (U *ᵥ Pi.single 0 1)))) :
    CircuitSum (3 * (d + d₁ + d₂) + d₂ + 2 * (phaseConst q * L ^ 3 + 1)) (M * A * Mᴴ) := by
  refine hA.map fun U hU => ?_
  obtain ⟨hn, C, W, Y, c, hC, hW, h1⟩ := h U hU
  refine (CircuitState.of_circuit hU).update hq hC hW hα h1 ?_
  rwa [vnorm_unitary_mulVec (depthOn_univ.mpr hU).unitary, LocalUpdates.vnorm_single, mul_one]

/-- **One global update of a mixture of circuit states, with errors.** `A` is a combination of states of
circuits of depth `d`, and `M A M†` is a density. For every such state `U |0⟩` a circuit `C` of depth `d₂`
makes room, and a circuit `W` of depth `d₁` contains `α⁻¹ M` in the frame of `C`, up to the error `δ`: this is
the component with the letters of `c` on `Y`, for a set `Y` of at least `m` sites. Then the density has an
exact ensemble with circuits of depth `3 (d + d₁ + d₂) + d₂ + C L` and vector error `C e^{-κ m} + 4 δ`. The
operator `M` may act on the whole torus, and no site has to be free. The constants depend only on `q`. -/
theorem exists_global_update (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ (C₀ : ℕ) (κ : ℝ), 0 < κ ∧
    ∀ (L : ℕ) [NeZero L] (d d₁ d₂ m : ℕ) (A M : Op (Site L) q) (α δ : ℝ), CircuitSum d A →
      trace (M * A * Mᴴ) = 1 → 0 < α → 0 ≤ δ →
      (∀ U : Op (Site L) q, HasDepth d U → α * (1 / 2 + δ) ≤ vnorm (M *ᵥ (U *ᵥ Pi.single 0 1)) ∧
        ∃ (C W : Op (Site L) q) (Y : Finset (Site L)) (c : Word (Site L) q), HasDepth d₂ C ∧ HasDepth d₁ W ∧
          m ≤ #Y ∧ vnorm (letterProj Y c *ᵥ (W *ᵥ (C *ᵥ (U *ᵥ Pi.single 0 1))) -
            (α : ℂ)⁻¹ • (C *ᵥ (M *ᵥ (U *ᵥ Pi.single 0 1)))) ≤ δ) →
      ExactEnsemble (3 * (d + d₁ + d₂) + d₂ + C₀ * L) (C₀ * Real.exp (-(κ * m)) + 4 * δ) (M * A * Mᴴ) := by
  obtain ⟨C₀, κ, hκ, H⟩ := exists_update_approx q hq
  refine ⟨C₀, κ, hκ, fun L _ d d₁ d₂ m A M α δ hA htr hα hδ h => hA.exactEnsemble htr (by positivity)
    fun U hU h0 => ?_⟩
  obtain ⟨hn, C, W, Y, c, hC, hW, hY, h1⟩ := h U hU
  set v := M *ᵥ (U *ᵥ (Pi.single 0 1 : Word (Site L) q → ℂ)) with hv
  have hv0 : 0 < vnorm v := lt_of_le_of_ne (vnorm_nonneg v) fun e => h0 (vnorm_eq_zero.mp e.symm)
  have hv0' : (vnorm v : ℂ) ≠ 0 := by exact_mod_cast hv0.ne'
  have h3 : vnorm ((vnorm v : ℂ)⁻¹ • v) = 1 := by
    rw [vnorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv0.le, inv_mul_cancel₀ hv0.ne']
  have h4 : 1 / 2 + δ ≤ ‖(α : ℂ)⁻¹ * vnorm v‖ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hα.le,
      Real.norm_of_nonneg hv0.le, inv_mul_eq_div, le_div_iff₀ hα]
    linarith
  have h5 : ((α : ℂ)⁻¹ * vnorm v) • (C *ᵥ ((vnorm v : ℂ)⁻¹ • v)) = (α : ℂ)⁻¹ • (C *ᵥ v) := by
    rw [mulVec_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hv0', mul_one]
  obtain ⟨V, θ, hV, hθ, h2⟩ := H L d d₁ d₂ U C W Y c _ _ δ hU hC hW h3 h4 (by rw [h5]; exact h1)
  have h6 : Real.exp (-(κ * #Y)) ≤ Real.exp (-(κ * m)) := Real.exp_le_exp.mpr (by
    have : (m : ℝ) ≤ #Y := by exact_mod_cast hY
    nlinarith)
  have h7 := mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg C₀ : (0 : ℝ) ≤ C₀)
  exact ⟨V, θ, hV, hθ, by linarith⟩

end Sums

end GibbsDepth
