import GibbsDepth.OrderOnSpins
import GibbsDepth.LineLists
import GibbsDepth.SeamAmplitude
import GibbsDepth.EntropyBound

/-!
# Cuts of the oriented amplitude: the gate, its cost, quiet evolutions and regularity

This file prepares the relative order at a disk, `DiskOrder.lean`. The statements hold for every set `C` of
crossing terms along boundedly many lines or closed curves, and for every region. The condition on `C` is
`Scales.FewCells`: the sites within `O(s)` of the terms in `C` belong to few cells. All constants depend only
on the range `r₀`, on the ratio `M` of the lengths and on the number `n` in this condition.

* `Scales.cutGate`: the gate `G_∂` at the cut `C`, Eq. (251). It is the ratio of the products of the right
  gates of the oriented amplitude without and with the terms in `C`. It acts within `O(s)` of the cut,
  `Scales.cutGate_supp_subset`. `Scales.cutList` is the list of its local gates.
* `exists_tameList_cut`: the list is tame, with costs `O((1 + b) s)` for every cell along the cut. If the cut
  has diameter `d`, the gate costs `O((1 + b) (d + s))`.
* `exists_quiet_cut`: Eq. (247) for ordinary Hamiltonians. The similarity by the gate hardly changes the
  evolution of an operator that is farther than `l₀` from the cut.
* `exists_cutRegular`: Eq. (249). The oriented amplitude of the terms in a region is regular in the sense of
  `CutRegular`, with the error `e^{-c s log s}`.
* `CutRegular.exists_density`, `exists_density_tiltAmp`: Lemma 15 for a regular amplitude, Eq. (239).
* `DiskOrder.exists_time`: the time `T = s^{1/4}` in Proposition 9.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace GibbsDepth
open OrientedBase Schedule LineLists

/-! ### The gate at a cut -/

namespace Scales
variable {L r₀ : ℕ} (G : Scales L r₀) [NeZero L] {q : ℕ} {b : ℝ} (H : Interaction L q r₀ b)
  (C : Finset (Finset (Site L)))

/-- **The gate at a cut**, Eq. (251): the ratio of the products of the right gates of the oriented amplitude,
without and with the terms in `C`. -/
def cutGate : Gate (Site L) q :=
  G.tiltRule.ratioGate ((G.ops H).cut C) (G.ops H) C fun _ h => Ops.cut_of_notMem h

/-- The gate at a cut as a list of local gates, the gates at the reached anchors. -/
def cutList : List (Gate (Site L) q) := G.tiltRule.ratioList ((G.ops H).cut C) (G.ops H) C

theorem cutGate_op : (G.cutGate H C).op = G.tiltRule.ratio ((G.ops H).cut C) (G.ops H) := rfl

theorem cutGate_inv : (G.cutGate H C).inv = G.tiltRule.ratio (G.ops H) ((G.ops H).cut C) := rfl

/-- The product of the list is the gate. -/
theorem gprod_cutList : gprod (G.cutList H C) = (G.cutGate H C).op ∧
    ginv (G.cutList H C) = (G.cutGate H C).inv :=
  GateRule.gprod_ratioList fun _ h => Ops.cut_of_notMem h

/-- The list in terms of the interaction without the terms in `C`. -/
theorem cutList_eq : G.cutList H C = G.ratioList (H.only fun Z => Z ∉ C) H C := by
  rw [cutList, GateRule.ratioList, ratioList, G.ops_cut, ← List.map_reverse, List.map_map]
  rfl

variable {C}

/-- **The support of the gate** lies within `O(s)` of the deleted terms. -/
theorem cutGate_supp_subset (hC : ∀ Z ∈ C, 0 < G.lev Z) :
    (G.cutGate H C).supp ⊆ nbhd (C.biUnion id) (769 * G.M ^ 2 * G.s) :=
  (G.zone_subset (q := q) hC rapid_A).2

end Scales

/-- **The gate at a cut along lines or closed curves.** Let the sites within `O(s)` of the terms in `C` belong
to few cells. Then the gates of `Scales.cutList` form a tame list, with costs `O((1 + b) s)` for every cell
along the cut. If the neighborhood of the cut has diameter `d`, the gate costs `O((1 + b) (d + s))`. -/
theorem exists_tameList_cut (r₀ M n : ℕ) : ∃ (C₀ κ : ℝ), 1 ≤ C₀ ∧ 0 ≤ κ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ {C : Finset (Finset (Site L))}, (∀ Z ∈ C, 0 < G.lev Z) →
        G.FewCells (nbhd (C.biUnion id) (769 * M ^ 2 * G.s)) n →
          (∀ T : ℕ, TameList (nbhd (C.biUnion id) (769 * M ^ 2 * G.s)) (noEnds L) T G.s (G.cutList H C)
            (1536 * M ^ 2 * G.s) (κ * (1 + b))) ∧
          AlongLines (G.cutList H C) univ (κ * (1 + b)) G.s ∧
          ∀ d : ℕ, DiamLE (nbhd (C.biUnion id) (769 * M ^ 2 * G.s)) d →
            (G.cutGate H C).CostLE (κ * (1 + b) * (d + G.s)) := by
  obtain ⟨C₁, κ₁, hC₁, hκ₁, h₁⟩ := exists_tameList_ratio r₀ M n
  obtain ⟨C₂, κ₂, hC₂, hκ₂, h₂⟩ := exists_alongLines_ratio r₀ M n
  obtain ⟨C₃, κ₃, hC₃, hκ₃, h₃⟩ := exists_norm_ratio_le r₀ M
  refine ⟨max C₁ (max C₂ C₃), max κ₁ (max κ₂ (κ₃ * n)), hC₁.trans (le_max_left _ _),
    hκ₁.trans (le_max_left _ _), ?_⟩
  intro L q _ b H G hM hs C hC hn
  have hb := WeightedEvolution.strength_nonneg H
  have hs' : ∀ {C'}, C' ≤ max C₁ (max C₂ C₃) → C' * (1 + b) ≤ Real.log G.s := fun h =>
    (mul_le_mul_of_nonneg_right h (by linarith)).trans hs
  have hcut : ∀ Z, Z ∉ C → (H.only fun Z => Z ∉ C).term Z = H.term Z := fun Z hZ =>
    Interaction.only_term_of_pos (H := H) (A := fun Z => Z ∉ C) hZ
  rw [G.cutList_eq H C]
  refine ⟨fun T => (h₁ _ H G hM (hs' (le_max_left _ _)) hC hn T).mono_const ?_,
    (h₂ _ H G hM (hs' ((le_max_left _ _).trans (le_max_right _ _))) hC hn).mono_const (Nat.cast_nonneg _) ?_,
    fun d hd => ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by linarith)
  · have hs₃ := hs' ((le_max_right C₂ C₃).trans (le_max_right _ _))
    -- the number of cells near the cut
    have h₄ := hn _ d hd
    rw [inter_self] at h₄
    have h₅ : κ₃ * (1 + b) * G.s * #((nbhd (C.biUnion id) (769 * M ^ 2 * G.s)).image (G.idx 0)) ≤
        max κ₁ (max κ₂ (κ₃ * n)) * (1 + b) * (d + G.s) := by
      have h₆ : (G.s : ℝ) * #((nbhd (C.biUnion id) (769 * M ^ 2 * G.s)).image (G.idx 0)) ≤ n * (d + G.s) := by
        have h₇ : G.s * (n * (1 + d / G.s)) ≤ n * (d + G.s) := by
          have h₈ := Nat.mul_div_le d G.s
          calc G.s * (n * (1 + d / G.s)) = n * (G.s + G.s * (d / G.s)) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
        exact_mod_cast (Nat.mul_le_mul_left _ h₄).trans h₇
      have h₉ : κ₃ * n ≤ max κ₁ (max κ₂ (κ₃ * n)) := (le_max_right _ _).trans (le_max_right _ _)
      have h₁₀ : (0 : ℝ) ≤ d + G.s := by positivity
      calc _ = κ₃ * (1 + b) * (G.s * #((nbhd (C.biUnion id) (769 * M ^ 2 * G.s)).image (G.idx 0))) := by ring
        _ ≤ κ₃ * (1 + b) * (n * (d + G.s)) := by gcongr
        _ = κ₃ * n * ((1 + b) * (d + G.s)) := by ring
        _ ≤ max κ₁ (max κ₂ (κ₃ * n)) * ((1 + b) * (d + G.s)) :=
            mul_le_mul_of_nonneg_right h₉ (mul_nonneg (by linarith) h₁₀)
        _ = _ := by ring
    constructor
    · rw [G.cutGate_op, ← G.ops_cut]
      exact (h₃ _ H G hM hs₃ hC hcut).trans (Real.exp_le_exp.mpr h₅)
    · rw [G.cutGate_inv, ← G.ops_cut]
      exact (h₃ H _ G hM hs₃ hC fun Z hZ => (hcut Z hZ).symm).trans (Real.exp_le_exp.mpr h₅)

/-! ### Evolutions far from a cut -/

namespace DiskOrder

/-- The ordinary terms in `F` as a Hamiltonian without cores. -/
def ordinary {L q r₀ : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (F : Finset (Finset (Site L))) :
    CoreHam L q r₀ b Empty where
  H := H
  F := F
  core := Empty.elim
  big := Empty.elim
  herm i := i.elim
  supp i := i.elim

section Ordinary
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (F : Finset (Finset (Site L)))

theorem ordinary_total : (ordinary H F).total = ∑ Z ∈ F, H.term Z := by
  rw [CoreHam.total, univ_eq_empty, sum_empty, add_zero]
  rfl

theorem ordinary_cores : (ordinary H F).cores = ∅ := by
  rw [CoreHam.cores, univ_eq_empty, biUnion_empty]

end Ordinary

end DiskOrder

open DiskOrder in
/-- **Evolutions far from a cut**, Eq. (247). Let `X` act on a set `S₀` of diameter at most `l₀` that is
farther than `l₀` from the neighborhood of the cut where the gates act. Then the similarity by the gate at the
cut changes the evolution of `X` under the ordinary terms in `F` by at most `2 ‖X‖ e^{-A l₀}`, up to the time
`T`. The exponent `A` is arbitrary, and `C₀` depends on it. The conditions on `l₀` and `T` are those of
`LineScale`. -/
theorem exists_quiet_cut (r₀ M n : ℕ) (A : ℝ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ {C : Finset (Finset (Site L))}, (∀ Z ∈ C, 0 < G.lev Z) →
        G.FewCells (nbhd (C.biUnion id) (769 * M ^ 2 * G.s)) n →
          ∀ (F : Finset (Finset (Site L))) {W : Finset (Site L)}, (∀ Z ∈ F, H.term Z ≠ 0 → Z ⊆ W) →
            ∀ {l₀ : ℕ} {T : ℝ}, G.s ≤ l₀ → l₀ ≤ L → 1 ≤ T → (C₀ * (1 + b) * T) ^ 2 ≤ l₀ →
              Real.log (#W + 2) ≤ l₀ → ∀ {S₀ : Finset (Site L)}, DiamLE S₀ l₀ →
                (∀ x ∈ S₀, ∀ y ∈ nbhd (C.biUnion id) (769 * M ^ 2 * G.s), l₀ < Site.dist x y) →
                  ∀ {X : Op (Site L) q}, SupportedOn S₀ X → ∀ {t : ℝ}, |t| ≤ T →
                    ‖(G.cutGate H C).inv * evo (∑ Z ∈ F, H.term Z) t X * (G.cutGate H C).op -
                      evo (∑ Z ∈ F, H.term Z) t X‖ ≤ 2 * ‖X‖ * Real.exp (-(A * l₀)) := by
  obtain ⟨C₁, κ, hC₁, hκ, h₁⟩ := exists_tameList_cut r₀ M n
  have hc := lineConst_pos r₀
  have hr := lineRate_pos r₀
  -- the cost of the gates per unit length
  set k : ℝ := 2 * ((1 : ℕ) + 1) * ((1536 * M ^ 2 : ℕ) + 1) + 55 * (1536 * M ^ 2 : ℕ) + 6 with hk
  have hk0 : 0 ≤ k := by positivity
  refine ⟨max C₁ (max (lineConst r₀ * (1 + k * κ)) (|A| / lineRate r₀)), hC₁.trans (le_max_left _ _), ?_⟩
  intro L q _ b H G hM hs C hC hn F W hW l₀ T hl₀ hL hT hT' hv S₀ hS₀ hfar X hX t ht
  have hb := WeightedEvolution.strength_nonneg H
  have hs' : ∀ {C'}, C' ≤ max C₁ (max (lineConst r₀ * (1 + k * κ)) (|A| / lineRate r₀)) →
      C' * (1 + b) ≤ Real.log G.s := fun h => (mul_le_mul_of_nonneg_right h (by linarith)).trans hs
  obtain ⟨h₂, -, -⟩ := h₁ H G hM (hs' (le_max_left _ _)) hC hn
  have h₃ := h₂ (1536 * M ^ 2 * G.s)
  have hs0 := G.s_pos
  have hlog : Real.log G.s ≤ Real.log l₀ :=
    Real.log_le_log (by exact_mod_cast hs0) (by exact_mod_cast hl₀)
  have h5 : 5 ≤ l₀ := by have := G.hs; omega
  have hM0 := G.M_pos
  rw [hM] at hM0
  have ha : 1 ≤ 1536 * M ^ 2 := Nat.succ_le_of_lt (by positivity)
  -- the scales of the locality estimate
  have hkc : lineConst r₀ * (1 + k * κ) ≤ max C₁ (max (lineConst r₀ * (1 + k * κ)) (|A| / lineRate r₀)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hsc : LineScale (lineConst r₀) b T (k * (κ * (1 + b))) l₀ #W := by
    refine ⟨hT, mul_nonneg hk0 (mul_nonneg hκ (by linarith)), le_trans ?_ hT', ?_, hv⟩
    · refine pow_le_pow_left₀ (mul_nonneg (mul_nonneg hc.le (by linarith)) (by linarith)) ?_ 2
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans ?_ hkc) (by linarith))
        (by linarith)
      exact le_mul_of_one_le_right hc.le (le_add_of_nonneg_right (mul_nonneg hk0 hκ))
    · refine le_trans ?_ ((hs' hkc).trans hlog)
      have h₄ : 0 ≤ k * κ := mul_nonneg hk0 hκ
      calc lineConst r₀ * (1 + k * (κ * (1 + b))) = lineConst r₀ * (1 + k * κ * (1 + b)) := by ring
        _ ≤ lineConst r₀ * ((1 + k * κ) * (1 + b)) := mul_le_mul_of_nonneg_left (by linarith) hc.le
        _ = _ := by ring
  have hcone := TameList.coneCost_of_diamLE h₃ le_rfl (ordinary H F) (ordinary_cores H F) W (C := 1)
    (a := 1536 * M ^ 2) (l₁ := l₀) (by rwa [one_mul]) (hl₀.trans (Nat.le_mul_of_pos_left _ ha))
    (Nat.mul_le_mul_left _ hl₀) le_rfl h5 hL
  -- the gates miss the neighborhood of the start
  have hsupp : ∀ g ∈ G.cutList H C, g.supp ⊆ nbhd (C.biUnion id) (769 * M ^ 2 * G.s) := fun g hg =>
    (h₃.supp g hg).resolve_right fun ⟨j, _⟩ => j.elim
  have hdisj : ∀ g ∈ G.cutList H C, Disjoint g.supp (thicken S₀ l₀) := fun g hg =>
    disjoint_left.mpr fun x hx hx' => by
      obtain ⟨z, hz, h₄⟩ := mem_thicken.mp hx'
      have h₅ := hfar z hz x (hsupp g hg hx)
      rw [Site.dist_comm] at h₅
      omega
  have key := (ordinary H F).line_locality_self (A := 0) hW hsc hcone
    ((ordinary H F).isCut_thicken _ T hsc.range_le fun x _ y hy => by
      rw [ordinary_cores] at hy; exact absurd hy (notMem_empty y)) hdisj isHermitian_zero
    (supportedOn_zero _) hX ht
  rw [add_zero, ordinary_total, (G.gprod_cutList H C).1, (G.gprod_cutList H C).2] at key
  refine key.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by positivity))
  -- the rate beats the exponent `A`
  have h₆ : |A| ≤ lineRate r₀ * Real.log l₀ := by
    have hA : |A| / lineRate r₀ ≤ max C₁ (max (lineConst r₀ * (1 + k * κ)) (|A| / lineRate r₀)) :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h₇ : |A| / lineRate r₀ ≤ Real.log l₀ :=
      (le_mul_of_one_le_right (by positivity) (by linarith)).trans ((hs' hA).trans hlog)
    rwa [div_le_iff₀' hr] at h₇
  calc A * l₀ ≤ |A| * l₀ := mul_le_mul_of_nonneg_right (le_abs_self A) (Nat.cast_nonneg _)
    _ ≤ lineRate r₀ * Real.log l₀ * l₀ := mul_le_mul_of_nonneg_right h₆ (Nat.cast_nonneg _)
    _ = _ := by ring

/-! ### Regularity and entropy of the oriented amplitude of a region -/

namespace DiskOrder

/-- The product of layers of gates that act in `X`. -/
theorem supportedOn_gatesOf {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {X : Finset V}
    {ls : List (ℕ × List (Gate V q))} (h : ∀ m ∈ ls, ∀ g ∈ m.2, SupportedOn X g.op) :
    SupportedOn X (gprod (gatesOf ls)) := SupportedOn.list_prod fun B hB => by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hB
  obtain ⟨m, hm, hgm⟩ := List.mem_flatten.mp hg
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
  exact h m' hm' g hgm

theorem alongLines_nil {L q : ℕ} [NeZero L] (X : Finset (Site L)) {K : ℝ} (hK : 0 ≤ K) (s : ℕ) :
    AlongLines ([] : List (Gate (Site L) q)) X K s := fun W _ d _ => by
  have h : hit ([] : List (Gate (Site L) q)) W = [] := List.sublist_nil.mp (hit_sublist _ _)
  rw [h, List.map_nil, List.sum_nil]
  positivity

/-- The bound in `oriented_errors`, for a region with at most `e^s` sites. -/
theorem exp_card_sub_one_le {n s : ℕ} {c : ℝ} (hc : 0 < c) (hs : 1 ≤ s) (hn : Real.log n ≤ s)
    (hlog : 4 / c ≤ Real.log s) :
    Real.exp (n * Real.exp (-c * (s * Real.log s))) - 1 ≤ Real.exp (-(c / 2 * (s * Real.log s))) := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h₁ : 4 * (s : ℝ) ≤ c * (s * Real.log s) := by
    rw [div_le_iff₀' hc] at hlog
    calc 4 * (s : ℝ) ≤ c * Real.log s * s := mul_le_mul_of_nonneg_right hlog (by linarith)
      _ = _ := by ring
  have h₂ : (n : ℝ) ≤ Real.exp s := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rw [Nat.cast_zero]; exact (Real.exp_pos _).le
    · exact (Real.log_le_iff_le_exp (by exact_mod_cast h)).mp hn
  set y := c * (s * Real.log s) with hy
  have e : -c * (s * Real.log s) = -y := by rw [hy]; ring
  have e' : c / 2 * (s * Real.log s) = y / 2 := by rw [hy]; ring
  rw [e, e']
  have h₃ : (n : ℝ) * Real.exp (-y) ≤ Real.exp (s - y) := by
    rw [sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
  have h₄ : (n : ℝ) * Real.exp (-y) ≤ 1 := h₃.trans (Real.exp_le_one_iff.mpr (by linarith))
  refine (exp_sub_one_le_of_card h₄).trans ?_
  have h₅ : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc 2 * (n : ℝ) * Real.exp (-y) = 2 * (n * Real.exp (-y)) := by ring
    _ ≤ Real.exp 1 * Real.exp (s - y) := mul_le_mul h₅ h₃ (by positivity) (Real.exp_pos _).le
    _ = Real.exp (1 + (s - y)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- The energy of a part of the terms. -/
theorem only_energy {L q r₀ : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b)
    (A : Finset (Site L) → Prop) [DecidablePred A] : (H.only A).energy = ∑ Z with A Z, H.term Z := by
  rw [Interaction.energy, sum_filter]
  refine sum_congr rfl fun Z _ => ?_
  split_ifs with h
  · exact Interaction.only_term_of_pos h
  · exact Interaction.only_term_of_neg h

end DiskOrder

open DiskOrder in
/-- **The oriented amplitude of the terms in a region is regular at a cut**, Eq. (249). The cut runs along
lines or closed curves as in `exists_tameList_cut`. The nonzero terms that satisfy `p` lie in the region `N`,
which has at most `e^s` sites. Then the oriented amplitude of these terms is regular for their sum, with the
error `e^{-c s log s}`. -/
theorem exists_cutRegular (r₀ M n : ℕ) : ∃ (C₀ c : ℝ), 1 ≤ C₀ ∧ 0 < c ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ {C : Finset (Finset (Site L))}, (∀ Z ∈ C, 0 < G.lev Z) →
        G.FewCells (nbhd (C.biUnion id) (769 * M ^ 2 * G.s)) n →
          ∀ (p : Finset (Site L) → Prop) [DecidablePred p] {N : Finset (Site L)},
            (∀ Z, p Z → H.term Z ≠ 0 → Z ⊆ N) → Real.log #N ≤ G.s →
              CutRegular N (G.cutGate H C) (H.only p).energy (Real.exp (-(c * (G.s * Real.log G.s))))
                (G.tiltAmp (H.only p)) := by
  obtain ⟨C₁, C', c₁, hC₁, hc₁, h₁⟩ := oriented_regular r₀ M
  obtain ⟨C₂, c₂, hC₂, hc₂, h₂⟩ := oriented_cut_errors r₀ M n
  obtain ⟨C₃, c₃, hC₃, hc₃, h₃⟩ := oriented_errors r₀ M (κ := 0) le_rfl
  have hc : 0 < min c₂ c₃ := lt_min hc₂ hc₃
  refine ⟨max C₁ (max C₂ (max C₃ (4 / min c₂ c₃))), min c₂ c₃ / 2, hC₁.trans (le_max_left _ _), half_pos hc,
    ?_⟩
  intro L q _ b H G hM hs C hC hn p _ N hp hN
  have hb := WeightedEvolution.strength_nonneg H
  have hs' : ∀ {C'}, C' ≤ max C₁ (max C₂ (max C₃ (4 / min c₂ c₃))) → C' * (1 + b) ≤ Real.log G.s := fun h =>
    (mul_le_mul_of_nonneg_right h (by linarith)).trans hs
  have hs0 := G.s_pos
  have hlog : 4 / min c₂ c₃ ≤ Real.log G.s := le_trans (le_mul_of_one_le_right (by positivity) (by linarith))
    (hs' ((le_max_right C₃ _).trans ((le_max_right C₂ _).trans (le_max_right _ _))))
  have hx : 0 ≤ (G.s : ℝ) * Real.log G.s :=
    mul_nonneg (Nat.cast_nonneg _) (le_trans (by positivity) hlog)
  have hterm : ∀ Z, (H.only p).term Z ≠ 0 → Z ⊆ N := fun Z hZ => by
    by_cases h : p Z
    · rw [Interaction.only_term_of_pos h] at hZ; exact hp Z h hZ
    · exact absurd (Interaction.only_term_of_neg h) hZ
  -- the bound for both errors
  have hε : ∀ {c'}, min c₂ c₃ ≤ c' →
      Real.exp (#(N.image (G.idx 0)) * Real.exp (-c' * (G.s * Real.log G.s))) - 1 ≤
        Real.exp (-(min c₂ c₃ / 2 * (G.s * Real.log G.s))) := fun {c'} hc' => by
    refine le_trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1) (exp_card_sub_one_le hc hs0 hN hlog)
    refine mul_le_mul (by exact_mod_cast card_image_le) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (neg_le_neg hc') hx
  obtain ⟨e, hU, hX⟩ := h₁ (H.only p) G hM (hs' (le_max_left _ _))
  obtain ⟨hZ, hE⟩ := hX hterm
  refine ⟨1, gprod (gatesOf (G.leftErr (H.only p))), gprod (gatesOf (G.rightErr (H.only p))), one_ne_zero,
    gprod_mem_unitary hU, supportedOn_gatesOf hZ.inside, supportedOn_gatesOf hE.inside,
    by rw [one_smul]; exact e, ?_, ?_⟩
  · exact (h₂ H G hM (hs' ((le_max_left _ _).trans (le_max_right _ _))) hC hn p hp _ (by simp)).trans
      (hε (min_le_left _ _))
  · have h₄ := h₃ (H.only p) G hM
      (hs' ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) hterm
      (N := []) (alongLines_nil N (by rw [zero_mul]) G.s) (gprod (gatesOf (G.rightErr (H.only p)))) (by simp)
    rw [gprod_nil, ginv_nil, Matrix.one_mul, Matrix.mul_one] at h₄
    exact h₄.trans (hε (min_le_right _ _))

/-- **Lemma 15 for a regular amplitude at a cut**, Eq. (239). Let the amplitude `M` on `N` be regular for
`K = ∑ k a`, and let the terms at every site of `Y ⊆ N` have total norm at most `b`. The terms at the other
sites of `N` are arbitrary, for instance fields. Then the normalized density of `M M†` on `N` has norm at most
`3 exp (-3 |Y| exp (-8 (1 + b)))`. -/
theorem CutRegular.exists_density {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} (hq : 2 ≤ q) {I : Type}
    [Fintype I] {k : I → Op V q} {S : I → Finset V} (hS : ∀ a, SupportedOn (S a) (k a))
    (hk : ∀ a, (k a).IsHermitian) {N Y : Finset V} (hN : ∀ a, S a ⊆ N) (hY : Y ⊆ N) {b : ℝ}
    (hb : ∀ x ∈ Y, ∑ a with x ∈ S a, ‖k a‖ ≤ b) (hb0 : 0 ≤ b) {g : Gate V q} {ε : ℝ} {M : Op V q}
    (h : CutRegular N g (∑ a, k a) ε M) (hε : ε ≤ 1 / 4) :
    ∃ (t : ℝ) (m : Op V q), 0 < t ∧ M * Mᴴ = (t : ℂ) • m ∧ m.PosSemidef ∧ SupportedOn N m ∧
      Transport.ptrace N m = 1 ∧ ‖m‖ ≤ 3 * Real.exp (-(3 * #Y * Real.exp (-8 * (1 + b)))) := by
  have hK : SupportedOn N (∑ a, k a) := SupportedOn.sum fun a _ => (hS a).mono (hN a)
  obtain ⟨c, U, E, hc, hU, hUN, hEN, rfl, -, hE⟩ := h
  obtain ⟨t, m, ht, e, hm⟩ := exists_density_on hq k S hS hk hN hY hb hb0 hU rfl (hE.trans hε)
    ((hUN.mul (OrderOnSpins.supportedOn_gibbsRoot hK)).mul hEN)
  refine ⟨‖c‖ ^ 2 * t, m, by positivity, ?_, hm⟩
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, e, smul_smul, smul_smul, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]

/-- **The density of the oriented amplitude of the terms in a region.** The sites in `Y ⊆ N` are counted. -/
theorem exists_density_tiltAmp (r₀ M : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → 2 ≤ q → ∀ (p : Finset (Site L) → Prop) [DecidablePred p]
        {N Y : Finset (Site L)}, (∀ Z, p Z → H.term Z ≠ 0 → Z ⊆ N) → Real.log #N ≤ G.s → Y ⊆ N →
          ∃ (t : ℝ) (m : Op (Site L) q), 0 < t ∧
            G.tiltAmp (H.only p) * (G.tiltAmp (H.only p))ᴴ = (t : ℂ) • m ∧ m.PosSemidef ∧ SupportedOn N m ∧
              Transport.ptrace N m = 1 ∧ ‖m‖ ≤ 3 * Real.exp (-(3 * #Y * Real.exp (-8 * (1 + b)))) := by
  obtain ⟨C₁, c, hC₁, hc, h₁⟩ := exists_cutRegular r₀ M 0
  refine ⟨max C₁ (2 / c), hC₁.trans (le_max_left _ _), ?_⟩
  intro L q _ b H G hM hs hq p _ N Y hp hN hY
  have hb := WeightedEvolution.strength_nonneg H
  have hs₁ : C₁ * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hs
  have hs₂ : 2 / c ≤ Real.log G.s := le_trans (le_mul_of_one_le_right (by positivity) (by linarith))
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hs)
  -- the empty cut
  have h := h₁ H G hM hs₁ (C := ∅) (by simp) (fun W d _ => by simp) p hp hN
  have hε : Real.exp (-(c * (G.s * Real.log G.s))) ≤ 1 / 4 := by
    have h₂ : (1 : ℝ) ≤ G.s := by exact_mod_cast G.s_pos
    have h₃ : 2 ≤ c * (G.s * Real.log G.s) := by
      rw [div_le_iff₀' hc] at hs₂
      calc 2 ≤ c * Real.log G.s := hs₂
        _ ≤ G.s * (c * Real.log G.s) := le_mul_of_one_le_left (by linarith) h₂
        _ = _ := by ring
    have h₄ : (4 : ℝ) ≤ Real.exp 2 := by
      have h₅ : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h₆ : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    calc _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 2)⁻¹ := Real.exp_neg 2
      _ ≤ 4⁻¹ := inv_anti₀ (by norm_num) h₄
      _ = _ := by norm_num
  -- the vanishing terms have empty supports
  refine CutRegular.exists_density hq (k := (H.only p).term)
    (S := fun Z => if (H.only p).term Z = 0 then ∅ else Z) (fun Z => ?_) (H.only p).hermitian (fun Z => ?_) hY
    (fun x _ => ?_) hb h hε
  · beta_reduce
    split_ifs with h₀
    · rw [h₀]; exact supportedOn_zero _
    · exact (H.only p).support Z
  · beta_reduce
    split_ifs with h₀
    · exact empty_subset _
    · by_cases h₂ : p Z
      · rw [Interaction.only_term_of_pos h₂] at h₀; exact hp Z h₂ h₀
      · exact absurd (Interaction.only_term_of_neg h₂) h₀
  · refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Z hZ => ?_) fun _ _ _ => norm_nonneg _)
      ((H.only p).strength x)
    have h₂ := (mem_filter.mp hZ).2
    refine (mem_filter_univ Z).mpr ?_
    beta_reduce at h₂
    split_ifs at h₂ with h₀
    · exact absurd h₂ (notMem_empty x)
    · exact h₂

/-! ### The time in Proposition 9 -/

namespace DiskOrder

theorem two_mul_le_exp {x : ℝ} (hx : 0 ≤ x) : 2 * x ≤ Real.exp x := by
  have h₁ := Real.add_one_le_exp (x / 2)
  have h₂ : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by rw [← Real.exp_add]; congr 1; ring
  rw [h₂]
  nlinarith [sq_nonneg (x / 2 - 1)]

/-- The eighth root of the cell size. -/
theorem root_spec {s : ℕ} {Z : ℝ} (hZ : 1 ≤ Z) (h : 8 * Z ≤ Real.log s) : (0 : ℝ) < s ∧
    ((s : ℝ) ^ (1 / 8 : ℝ)) ^ 8 = s ∧ Z ≤ (s : ℝ) ^ (1 / 8 : ℝ) ∧
      Real.log s ≤ 8 * (s : ℝ) ^ (1 / 8 : ℝ) := by
  have hs0 : (0 : ℝ) < s := by
    rcases Nat.eq_zero_or_pos s with h' | h'
    · rw [h', Nat.cast_zero, Real.log_zero] at h; linarith
    · exact_mod_cast h'
  set z : ℝ := (s : ℝ) ^ (1 / 8 : ℝ) with hz
  have hz0 : 0 < z := Real.rpow_pos_of_pos hs0 _
  have hzs : z ^ 8 = s := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
    norm_num
  have hlogz : Real.log s = 8 * Real.log z := by rw [← hzs, Real.log_pow]; norm_num
  have hlz : Real.log z ≤ z := Real.log_le_self hz0.le
  exact ⟨hs0, hzs, by linarith, by linarith⟩

/-- The error of Proposition 9 for the time `z²`, if the cost is at most `8 κ e^{2 z}`. -/
theorem time_bounds {κ z D Λ : ℝ} (hκ : 0 ≤ κ) (hz : 8 ≤ z) (hκz : 64 * κ ≤ z) (hD : z ^ 8 ≤ D)
    (hΛ : Λ ≤ 8 * κ * Real.exp (2 * z)) : 4 * Λ ≤ Real.cosh (z ^ 2) ∧
      cutMoveErr (Real.exp (-D)) Λ (z ^ 2) ≤ slopeBound * (5 + 32 * κ) * Real.exp (-z) := by
  have hB := slopeBound_pos
  have hzexp : z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have hz2 : 3 * z ≤ z ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hz4 : z ^ 2 ≤ z ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hcosh : Real.exp (z ^ 2) ≤ 2 * Real.cosh (z ^ 2) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-z ^ 2)]
  constructor
  · have h₂ : 64 * κ * Real.exp (2 * z) ≤ Real.exp (z ^ 2) := by
      calc _ ≤ Real.exp z * Real.exp (2 * z) :=
            mul_le_mul_of_nonneg_right (hκz.trans hzexp) (Real.exp_pos _).le
        _ = Real.exp (3 * z) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.mpr hz2
    linarith
  · -- the three terms of the error
    have h₁ : Real.exp (-D) * z ^ 2 ≤ Real.exp (-z) := by
      have h₂ : z ^ 2 ≤ Real.exp (2 * z) := by
        calc z ^ 2 ≤ Real.exp z ^ 2 := pow_le_pow_left₀ (by linarith) hzexp 2
          _ = _ := by rw [← Real.exp_nat_mul]; norm_num
      calc _ ≤ Real.exp (-D) * Real.exp (2 * z) := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le
        _ = Real.exp (-D + 2 * z) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    have h₂ : 2 * Λ / Real.cosh (z ^ 2) ≤ 32 * κ * Real.exp (-z) := by
      rw [div_le_iff₀ (Real.cosh_pos _)]
      have h₃ : Real.exp (2 * z) ≤ Real.exp (-z) * Real.exp (z ^ 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      calc 2 * Λ ≤ 16 * κ * Real.exp (2 * z) := by linarith
        _ ≤ 16 * κ * (Real.exp (-z) * Real.exp (z ^ 2)) := by gcongr
        _ ≤ 16 * κ * (Real.exp (-z) * (2 * Real.cosh (z ^ 2))) := by gcongr
        _ = _ := by ring
    have h₃ : Real.exp (-z ^ 2) ≤ Real.exp (-z) := Real.exp_le_exp.mpr (by linarith)
    calc cutMoveErr (Real.exp (-D)) Λ (z ^ 2) ≤
          slopeBound * (4 * Real.exp (-z) + 32 * κ * Real.exp (-z) + Real.exp (-z)) := by
          unfold cutMoveErr; gcongr
      _ = _ := by ring

/-- **The choice of the time** `T = s^{1/4}` in Proposition 9. If `log r ≤ s^{1/8}` and `log s ≥ C₀ y`, then
the hyperbolic cosine beats the cost `Λ = κ y r`, and the error of Proposition 9 is at most `η`. The error
`e^{-c s log s}` of a regular amplitude is also at most `η`. -/
theorem exists_time {κ η C₁ c : ℝ} (hκ : 0 ≤ κ) (hη : 0 < η) (hC₁ : 1 ≤ C₁) (hc : 0 < c) :
    ∃ C₀ : ℝ, C₁ ≤ C₀ ∧ ∀ {y : ℝ} {s r D : ℕ}, 1 ≤ y → C₀ * y ≤ Real.log s → s ≤ D → 1 ≤ r →
      Real.log r ≤ (s : ℝ) ^ (1 / 8 : ℝ) → Real.exp (-(c * (s * Real.log s))) ≤ η ∧
        ∃ T : ℝ, 1 ≤ T ∧ (C₁ * y * T) ^ 2 ≤ D ∧ 4 * (κ * y * r) ≤ Real.cosh T ∧
          cutMoveErr (Real.exp (-D)) (κ * y * r) T ≤ η := by
  have hB := slopeBound_pos
  have hZ₁ : 0 ≤ 1 / (c * η) := by positivity
  have hZ₂ : 0 ≤ slopeBound * (5 + 32 * κ) / η := by positivity
  set Z : ℝ := 8 + 64 * κ + 1 / (c * η) + slopeBound * (5 + 32 * κ) / η with hZ
  have hZ8 : 8 ≤ Z := by linarith
  refine ⟨C₁ + 8 * Z, by linarith, fun {y s r D} hy hs hsD hr hlr => ?_⟩
  have hs8 : 8 * Z ≤ Real.log s := by
    refine le_trans ?_ hs
    calc 8 * Z ≤ C₁ + 8 * Z := by linarith
      _ ≤ (C₁ + 8 * Z) * y := le_mul_of_one_le_right (by linarith) hy
  have hCy : C₁ * y ≤ Real.log s :=
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hs
  obtain ⟨hs0, hzs, hzZ, hlog⟩ := root_spec (by linarith) hs8
  set z : ℝ := (s : ℝ) ^ (1 / 8 : ℝ) with hz
  have hz8 : 8 ≤ z := hZ8.trans hzZ
  have hzexp : z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have hzD : z ^ 8 ≤ D := by rw [hzs]; exact_mod_cast hsD
  have hy8 : y ≤ 8 * z := (le_mul_of_one_le_left (by linarith) hC₁).trans (hCy.trans hlog)
  have hr' : (r : ℝ) ≤ Real.exp z := (Real.log_le_iff_le_exp (by exact_mod_cast hr)).mp hlr
  have hzs' : z ≤ s := by rw [← hzs]; exact le_self_pow₀ (by linarith) (by norm_num)
  have hΛ : κ * y * r ≤ 8 * κ * Real.exp (2 * z) := by
    calc κ * y * r ≤ κ * (8 * Real.exp z) * Real.exp z := by gcongr; linarith
      _ = 8 * κ * (Real.exp z * Real.exp z) := by ring
      _ = 8 * κ * Real.exp (2 * z) := by rw [← Real.exp_add]; congr 2; ring
  obtain ⟨h₁, h₂⟩ := time_bounds hκ hz8 (by linarith) hzD hΛ
  refine ⟨?_, z ^ 2, one_le_pow₀ (by linarith), ?_, h₁, h₂.trans ?_⟩
  · -- the error of the regular amplitude
    have h₃ : 1 / η ≤ c * (s * Real.log s) := by
      have h₄ : 1 / (c * η) ≤ s * Real.log s := by
        calc 1 / (c * η) ≤ z := by linarith
          _ ≤ s := hzs'
          _ ≤ _ := le_mul_of_one_le_right hs0.le (by linarith)
      calc 1 / η = c * (1 / (c * η)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h₄ hc.le
    have h₄ : 1 / η ≤ Real.exp (c * (s * Real.log s)) := by
      linarith [Real.add_one_le_exp (c * (s * Real.log s))]
    rw [Real.exp_neg]
    calc _ ≤ (1 / η)⁻¹ := inv_anti₀ (by positivity) h₄
      _ = η := by rw [one_div, inv_inv]
  · -- the time is small compared with `D`
    refine le_trans ?_ hzD
    have h₃ : C₁ * y * z ^ 2 ≤ z * z * z ^ 2 := by
      refine mul_le_mul_of_nonneg_right ((hCy.trans hlog).trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right hz8 (by linarith)
    calc (C₁ * y * z ^ 2) ^ 2 ≤ (z * z * z ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h₃ 2
      _ = z ^ 8 := by ring
  · have h₃ : slopeBound * (5 + 32 * κ) / η ≤ Real.exp z := by linarith
    rw [div_le_iff₀ hη] at h₃
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith

end DiskOrder

end GibbsDepth
