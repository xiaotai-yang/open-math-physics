import LocalExpectations.BranchFamilies
import LocalExpectations.CutRegions
import LocalExpectations.InstrumentMeasurement
import GibbsDepth.DiskOrderAux

/-!
# The thermal amplitude at the boundary of a region (Lemma 6, Eq. (44))

Let `A(H) = e^(-K/2) U†` be the amplitude of the measurement (`rootAmp`), and let `Ω` be a union of bottom
cells. Let `H'` be the interaction without the terms that cross the boundary of `Ω`. This file proves

  `A(H) = E A(H') G_∂`

and bounds the logarithms of the norms of `E`, `G_∂` and of their inverses by `κ (1 + b) (d + s)`, where `d`
is the diameter of the boundary. The operator `G_∂` acts near the boundary. The amplitude `A(H')` is a product
of an operator on `Ω` and of an operator on the complement (`rootAmp_split`). The structure `AmplitudeCut`
collects these properties.

**The proof.** By `root_mul_frame`, `A(H) = T(H) L(H)`, where `L` is the oriented amplitude `G.tiltAmp` and
`T(H)` is a product of layers of gates that are close to the identity (`corrProd`). By `Scales.tiltAmp_cut`
there is a unitary `U_∂` near the boundary with `U_∂ L(H) = L(H') G_∂` exactly. So `E = T(H) U_∂† T(H')⁻¹`.
* The gates of `T(H)` and of `T(H')` depend only on the terms in their supports. So they agree away from the
  boundary, and there they cancel in `E` (`sandwich`). In a layer the gates have disjoint supports, so at most
  `O((d + r) r)` gates of length `r` remain. Each of them has size `e^(-c r log r)`. Together they cost
  `O(d + 1)` (`exists_corrections_le`).
* The operator `G_∂` is the ratio of the right gates with and without the crossing terms. It costs
  `O((1 + b) (d + s))` by `exists_tameList_cut` of the depth library.

In contrast to the paper, `G_∂` stays on the side of the copy, where it commutes with all steps of the
measurement far from the boundary (`inputMat_eq_of_cut`). So no bound for `A⁻¹` is needed.

The namespace `AmplitudeCuts` contains technical lemmas. (In preparation: the final theorem `exists_amplitudeCut`,
which combines the steps above. All steps in this file are proved.)
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace LocalExpectations
namespace AmplitudeCuts

/-! ### Two lists of gates that agree away from a set -/

section Lists
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- Two gates with the same support that are equal if the support misses `S`. -/
def AgreeOff (S : Finset V) (g g' : Gate V q) : Prop := g.supp = g'.supp ∧ (Disjoint g.supp S → g = g')

/-- **Moving two lists past an operator.** Let the gates of `l` and `l'` agree away from `S`, and let `X` act
on `Z ⊇ S`. In `(∏ l) X (∏ l')⁻¹` all gates outside of the cone of `Z` cancel. -/
theorem sandwich {S Z : Finset V} (hSZ : S ⊆ Z) {X : Op V q} (hX : SupportedOn Z X) {δ : ℝ}
    {l l' : List (Gate V q)} (h : List.Forall₂ (AgreeOff S) l l') (h₁ : ∀ g ∈ l, ‖g.op‖ ≤ Real.exp δ)
    (h₂ : ∀ g ∈ l', ‖g.inv‖ ≤ Real.exp δ) :
    SupportedOn (cone l.reverse Z) (gprod l * X * ginv l') ∧
      ‖gprod l * X * ginv l'‖ ≤ ‖X‖ * Real.exp (2 * δ * (hit l.reverse Z).length) := by
  induction h with
  | nil => simpa [gprod, ginv] using hX
  | @cons g g' l l' hg h ih =>
    obtain ⟨ih₁, ih₂⟩ := ih (fun g hg => h₁ g (List.mem_cons_of_mem _ hg))
      fun g hg => h₂ g (List.mem_cons_of_mem _ hg)
    have e : gprod (g :: l) * X * ginv (g' :: l') = g.op * (gprod l * X * ginv l') * g'.inv := by
      rw [gprod_cons, ginv_cons]; simp only [Matrix.mul_assoc]
    rw [e, List.reverse_cons, cone_append, hit_append]
    set Y := gprod l * X * ginv l'
    set W := cone l.reverse Z with hW
    by_cases hd : Disjoint g.supp W
    · -- the gate is the same in both lists, and it commutes with the operator
      have hgg : g = g' := hg.2 (hd.mono_right (hSZ.trans (subset_cone _ _)))
      have e' : g.op * Y * g'.inv = Y := by
        rw [← hgg, g.supp_op.mul_comm ih₁ hd, Matrix.mul_assoc, g.op_inv, Matrix.mul_one]
      rw [e', cone_cons_of_disjoint hd, hit_cons_of_disjoint hd, cone_nil, hit_nil, List.append_nil]
      exact ⟨ih₁, ih₂⟩
    · rw [cone_cons_of_not_disjoint hd, hit_cons_of_not_disjoint hd, cone_nil, hit_nil]
      refine ⟨((g.supp_op.mono subset_union_right).mul (ih₁.mono subset_union_left)).mul
        (g'.supp_inv.mono (hg.1 ▸ subset_union_right)), ?_⟩
      have a₁ := h₁ g List.mem_cons_self
      have a₂ := h₂ g' List.mem_cons_self
      calc ‖g.op * Y * g'.inv‖ ≤ ‖g.op‖ * ‖Y‖ * ‖g'.inv‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ Real.exp δ * (‖X‖ * Real.exp (2 * δ * (hit l.reverse Z).length)) * Real.exp δ := by gcongr
        _ = ‖X‖ * (Real.exp δ * Real.exp (2 * δ * (hit l.reverse Z).length) * Real.exp δ) := by ring
        _ = _ := by
            rw [← Real.exp_add, ← Real.exp_add, List.length_append, List.length_singleton]
            congr 2; push_cast; ring

end Lists

section Layers
variable {L q : ℕ} [NeZero L]

/-- **The same for layers of gates.** In every layer the gates have disjoint supports, so the number of
gates that do not cancel is at most the number of sites near `Z`. -/
theorem sandwich_layers {S Z : Finset (Site L)} (hSZ : S ⊆ Z) {X : Op (Site L) q} (hX : SupportedOn Z X)
    {δ : ℝ} (hδ : 0 ≤ δ) {k r : ℕ} {ls ls' : List (List (Gate (Site L) q))} (hls : Layered k r ls)
    (h : List.Forall₂ (List.Forall₂ (AgreeOff S)) ls ls') (h₁ : ∀ g ∈ ls.flatten, ‖g.op‖ ≤ Real.exp δ)
    (h₂ : ∀ g ∈ ls'.flatten, ‖g.inv‖ ≤ Real.exp δ) {Z' : Finset (Site L)} (hZ' : nbhd Z (k * r) ⊆ Z') :
    SupportedOn Z' (gprod ls.flatten * X * ginv ls'.flatten) ∧
      ‖gprod ls.flatten * X * ginv ls'.flatten‖ ≤ ‖X‖ * Real.exp (2 * δ * (k * #Z')) := by
  obtain ⟨a₁, a₂⟩ := sandwich hSZ hX (List.rel_flatten h) h₁ h₂
  have hcone : cone ls.flatten.reverse Z ⊆ Z' := (hls.cone_reverse_subset_nbhd Z).trans hZ'
  refine ⟨a₁.mono hcone, a₂.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _))⟩
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hd : ∀ l ∈ (ls.map List.reverse).reverse, DisjointLayer l := fun l hl => by
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
    exact (hls.2 l' hl').1.reverse
  have h3 := length_hit_flatten_le hd Z
  rw [← List.reverse_flatten, List.length_reverse, List.length_map] at h3
  exact_mod_cast h3.trans (Nat.mul_le_mul hls.1 (card_le_card hcone))

end Layers

/-! ### The corrections on the two sides of an operator -/

section Between
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} (G : Scales L r₀) (H H' : Interaction L q r₀ b)

/-- The inverse of `G.transfer H m`. -/
def transferInv (m : ℕ) : Op (Site L) q :=
  ((List.range m).map fun j => ginv (G.lengthLayers H j).flatten).prod

theorem transferInv_succ (m : ℕ) :
    transferInv G H (m + 1) = transferInv G H m * ginv (G.lengthLayers H m).flatten := by
  rw [transferInv, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, transferInv]

theorem transferInv_mul (m : ℕ) : transferInv G H m * G.transfer H m = 1 := by
  induction m with
  | zero => simp [transferInv, Scales.transfer]
  | succ m ih =>
    rw [transferInv_succ, Scales.transfer_succ]
    calc _ = transferInv G H m * (ginv (G.lengthLayers H m).flatten * gprod (G.lengthLayers H m).flatten) *
          G.transfer H m := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [ginv_mul_gprod, Matrix.mul_one, ih]

/-- The small corrections `T(H) = G.transfer H m * G.physLayers H 0` up to level `m`. -/
def corrProd (m : ℕ) : Op (Site L) q := G.transfer H m * gprod (G.physLayers H 0).flatten

/-- The inverse of `corrProd`. -/
def corrInv (m : ℕ) : Op (Site L) q := ginv (G.physLayers H 0).flatten * transferInv G H m

theorem corrInv_mul (m : ℕ) : corrInv G H m * corrProd G H m = 1 := by
  rw [corrInv, corrProd]
  calc _ = ginv (G.physLayers H 0).flatten * (transferInv G H m * G.transfer H m) *
        gprod (G.physLayers H 0).flatten := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [transferInv_mul, Matrix.mul_one, ginv_mul_gprod]

variable {H H'}

/-- Gates that depend only on the terms in their supports agree away from the terms that differ. -/
theorem agreeOff_of_sameTerms {S : Finset (Site L)}
    (hS : ∀ Y, H.term Y ≠ H'.term Y → Y.Nonempty ∧ Y ⊆ S) {g g' : Gate (Site L) q}
    (h : SameTerms H H' g g') : AgreeOff S g g' :=
  ⟨h.1, fun hd => h.2 fun Y hY => by
    by_contra hne
    obtain ⟨⟨y, hy⟩, h₂⟩ := hS Y hne
    exact disjoint_left.mp hd (hY hy) (h₂ hy)⟩

theorem agreeOff_layers {S : Finset (Site L)} (hS : ∀ Y, H.term Y ≠ H'.term Y → Y.Nonempty ∧ Y ⊆ S)
    {ls ls' : List (List (Gate (Site L) q))} (h : List.Forall₂ (List.Forall₂ (SameTerms H H')) ls ls') :
    List.Forall₂ (List.Forall₂ (AgreeOff S)) ls ls' :=
  h.imp fun _ _ h' => h'.imp fun _ _ => agreeOff_of_sameTerms hS

end Between


section Levels
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} (G : Scales L r₀) (H H' : Interaction L q r₀ b)

/-- The radius that is reached after the corrections of the levels below `m`. -/
def reachRad (m : ℕ) : ℕ := 1537 * G.M ^ 2 * G.s + 768 * G.M ^ 2 * ∑ j ∈ range m, G.len j

omit [NeZero L] in
theorem reachRad_succ_le (m : ℕ) : reachRad G (m + 1) ≤ 3073 * G.M ^ 2 * G.len m := by
  have h1 := LengthSteps.sum_len_le G m
  have h2 := G.s_le_len m
  calc reachRad G (m + 1) ≤ 1537 * G.M ^ 2 * G.len m + 768 * G.M ^ 2 * (2 * G.len m) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h2) (Nat.mul_le_mul_left _ h1)
    _ = _ := by ring

variable {H H'}

/-- **The corrections on the two sides of an operator**, level by level. Let `H` and `H'` have the same terms
except for some terms inside `S`. For an operator `X` near `S` the matrix `T(H) X T(H')⁻¹` acts near `S`, and
its norm is bounded by the sizes of the gates near `S`. -/
theorem levels_le {S : Finset (Site L)} (hS : ∀ Y, H.term Y ≠ H'.term Y → Y.Nonempty ∧ Y ⊆ S)
    {X : Op (Site L) q} (hX : SupportedOn (nbhd S (769 * G.M ^ 2 * G.s)) X) (hX1 : ‖X‖ ≤ 1)
    {δ₀ : ℝ} {δ : ℕ → ℝ} (hδ₀ : 0 ≤ δ₀) (hδ : ∀ j, 0 ≤ δ j)
    (h₀ : ∀ g ∈ (G.physLayers H 0).flatten, g.size ≤ δ₀)
    (h₀' : ∀ g ∈ (G.physLayers H' 0).flatten, g.size ≤ δ₀)
    (h₁ : ∀ j < G.p, ∀ g ∈ (G.lengthLayers H j).flatten, g.size ≤ δ j)
    (h₁' : ∀ j < G.p, ∀ g ∈ (G.lengthLayers H' j).flatten, g.size ≤ δ j) :
    ∀ m ≤ G.p, SupportedOn (nbhd S (reachRad G m)) (corrProd G H m * X * corrInv G H' m) ∧
      ‖corrProd G H m * X * corrInv G H' m‖ ≤ Real.exp (512 * (δ₀ * #(nbhd S (reachRad G 0)) +
        ∑ j ∈ range m, δ j * #(nbhd S (reachRad G (j + 1))))) := by
  intro m
  induction m with
  | zero =>
    intro _
    have e : corrProd G H 0 * X * corrInv G H' 0 =
        gprod (G.physLayers H 0).flatten * X * ginv (G.physLayers H' 0).flatten := by
      simp [corrProd, corrInv, transferInv, Scales.transfer]
    have hr : nbhd (nbhd S (769 * G.M ^ 2 * G.s)) (256 * (3 * G.M ^ 2 * G.s)) ⊆ nbhd S (reachRad G 0) := by
      rw [nbhd_nbhd]
      refine nbhd_mono Subset.rfl (le_of_eq ?_)
      rw [reachRad, range_zero, sum_empty]; ring
    obtain ⟨a₁, a₂⟩ := sandwich_layers (subset_nbhd S _) hX hδ₀ (G.layered_physLayers H 0)
      (agreeOff_layers hS (physLayers_sameTerms G H H' 0)) (fun g hg => (g.costLE_size.mono (h₀ g hg)).1)
      (fun g hg => (g.costLE_size.mono (h₀' g hg)).2) hr
    rw [e]
    refine ⟨a₁, a₂.trans ((mul_le_of_le_one_left (Real.exp_pos _).le hX1).trans
      (Real.exp_le_exp.mpr (le_of_eq ?_)))⟩
    rw [range_zero, sum_empty]; push_cast; ring
  | succ m ih =>
    intro hm
    obtain ⟨ih₁, ih₂⟩ := ih (Nat.le_of_succ_le hm)
    have e : corrProd G H (m + 1) * X * corrInv G H' (m + 1) = gprod (G.lengthLayers H m).flatten *
        (corrProd G H m * X * corrInv G H' m) * ginv (G.lengthLayers H' m).flatten := by
      rw [corrProd, corrInv, Scales.transfer_succ, transferInv_succ, corrProd, corrInv]
      simp only [Matrix.mul_assoc]
    have hr : nbhd (nbhd S (reachRad G m)) (256 * (3 * G.side (m + 1))) ⊆ nbhd S (reachRad G (m + 1)) := by
      rw [nbhd_nbhd]
      refine nbhd_mono Subset.rfl ?_
      have h1 := G.side_succ_le hm
      rw [reachRad, reachRad, sum_range_succ, mul_add, ← add_assoc]
      refine Nat.add_le_add_left ?_ _
      calc 256 * (3 * G.side (m + 1)) = 768 * G.side (m + 1) := by ring
        _ ≤ 768 * (G.M ^ 2 * G.len m) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨a₁, a₂⟩ := sandwich_layers (subset_nbhd S _) ih₁ (hδ m) (G.layered_lengthLayers H m)
      (agreeOff_layers hS (lengthLayers_sameTerms G H H' m))
      (fun g hg => (g.costLE_size.mono (h₁ m hm g hg)).1)
      (fun g hg => (g.costLE_size.mono (h₁' m hm g hg)).2) hr
    rw [e]
    refine ⟨a₁, a₂.trans ((mul_le_mul_of_nonneg_right ih₂ (Real.exp_pos _).le).trans ?_)⟩
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr (le_of_eq ?_)
    rw [sum_range_succ]; push_cast; ring

end Levels

/-- The numbers: the squares of the lengths are smaller than the inverse sizes of the gates. -/
theorem sq_mul_exp_le {c r : ℝ} (hc : 0 < c) (hr : 1 ≤ r) (h : 4 / c ≤ r) :
    r ^ 2 * Real.exp (-c * (r * Real.log r)) ≤ Real.exp (-(c / 2) * (r * Real.log r)) := by
  have hr0 : 0 < r := by linarith
  have hl : 0 ≤ Real.log r := Real.log_nonneg hr
  have e : r ^ 2 = Real.exp (2 * Real.log r) := by
    rw [two_mul, Real.exp_add, Real.exp_log hr0, sq]
  rw [e, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : 4 ≤ c * r := by rwa [div_le_iff₀' hc] at h
  nlinarith

/-- **The norm of the corrections around a cut.** Let `H` and `H'` have the same terms except for some terms
inside `S`, and let at most `K (ρ² (d + 1))` sites have distance at most `ρ ≥ s` from `S`. For an operator `X`
near `S` with norm at most `1`, the matrix `T(H) X T(H')⁻¹` has norm at most `e^(C K (d + 1))`. -/
theorem exists_corrections_le (r₀ M : ℕ) : ∃ C₀ C : ℝ, 1 ≤ C₀ ∧ 0 ≤ C ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H H' : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ {S : Finset (Site L)},
        (∀ Y, H.term Y ≠ H'.term Y → Y.Nonempty ∧ Y ⊆ S) → ∀ {K D : ℝ}, 0 ≤ K → 0 ≤ D →
          (∀ ρ : ℕ, G.s ≤ ρ → (#(nbhd S ρ) : ℝ) ≤ K * ((ρ : ℝ) ^ 2 * D)) →
            ∀ {X : Op (Site L) q}, SupportedOn (nbhd S (769 * G.M ^ 2 * G.s)) X → ‖X‖ ≤ 1 →
              ‖corrProd G H G.p * X * corrInv G H' G.p‖ ≤ Real.exp (C * (K * D)) := by
  obtain ⟨C₁, Cd₁, c₁, hC₁, hc₁, h₁⟩ := thermal_list_of_scales r₀ M
  obtain ⟨C₂, Cd₂, c₂, hC₂, hc₂, h₂⟩ := oriented_base r₀ M
  set c := min c₁ c₂ with hc
  have hc0 : 0 < c := lt_min hc₁ hc₂
  set A : ℝ := 3073 * (M : ℝ) ^ 2 with hA
  have hc4 : 0 < 4 / c := by positivity
  have hm1 : 1 ≤ max C₁ C₂ := hC₁.trans (le_max_left _ _)
  refine ⟨max C₁ C₂ + 4 / c, 512 * (3 * A ^ 2), by linarith, by positivity, ?_⟩
  intro L q _ b H H' G hM hs S hS K D hK hD hcount X hX hX1
  have hb := WeightedEvolution.strength_nonneg H
  have hs0 : (0 : ℝ) < G.s := by exact_mod_cast G.s_pos
  have hs1 : (1 : ℝ) ≤ G.s := by exact_mod_cast G.s_pos
  have hs₁ : C₁ * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right ((le_max_left C₁ C₂).trans (by linarith)) (by linarith)).trans hs
  have hs₂ : C₂ * (1 + b) ≤ Real.log G.s :=
    (mul_le_mul_of_nonneg_right ((le_max_right C₁ C₂).trans (by linarith)) (by linarith)).trans hs
  have hlog : 1 + 4 / c ≤ Real.log G.s := by
    refine le_trans ?_ hs
    nlinarith
  have hsc : 4 / c ≤ G.s := by
    have := Real.log_le_sub_one_of_pos hs0
    linarith
  -- the sizes of the gates
  set δ : ℕ → ℝ := fun j => Real.exp (-c * (G.len j * Real.log (G.len j))) with hδ
  have hlen1 : ∀ j, (1 : ℝ) ≤ G.len j := fun j => by exact_mod_cast G.len_pos j
  have hx : ∀ j, 0 ≤ (G.len j : ℝ) * Real.log (G.len j) := fun j =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (hlen1 j))
  have b₁ : ∀ H : Interaction L q r₀ b, ∀ j < G.p, ∀ g ∈ (G.lengthLayers H j).flatten, g.size ≤ δ j :=
    fun H j hj g hg => (((h₁ H G hM hs₁).2.1 j hj).2.1 g hg).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (hx j)))
  have b₂ : ∀ H : Interaction L q r₀ b, ∀ g ∈ (G.physLayers H 0).flatten, g.size ≤ δ 0 := fun H g hg => by
    refine ((h₂ H G hM hs₂).2.1.2 g hg).trans (Real.exp_le_exp.mpr ?_)
    have h3 := hx 0
    rw [G.len_zero] at h3 ⊢
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) h3
  refine (levels_le G hS hX hX1 (Real.exp_pos _).le (fun j => (Real.exp_pos _).le) (b₂ H) (b₂ H') (b₁ H)
    (b₁ H') G.p le_rfl).2.trans (Real.exp_le_exp.mpr ?_)
  -- the number of the gates near the cut
  have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by
    have : 1 ≤ M ^ 2 := by rw [← hM]; exact Nat.one_le_pow _ _ G.M_pos
    exact_mod_cast this
  have hone : ∀ (j ρ : ℕ), G.s ≤ ρ → (ρ : ℝ) ≤ A * G.len j →
      δ j * #(nbhd S ρ) ≤ A ^ 2 * (K * D) * Real.exp (-(c / 2) * (G.len j * Real.log (G.len j))) :=
    fun j ρ h3 h4 => by
      have h5 : (ρ : ℝ) ^ 2 ≤ (A * G.len j) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h4 2
      have h6 := sq_mul_exp_le hc0 (hlen1 j) (hsc.trans (by exact_mod_cast G.s_le_len j))
      calc δ j * #(nbhd S ρ) ≤ δ j * (K * ((A * G.len j) ^ 2 * D)) := by
            refine mul_le_mul_of_nonneg_left ((hcount ρ h3).trans ?_) (Real.exp_pos _).le
            gcongr
        _ = A ^ 2 * (K * D) * ((G.len j : ℝ) ^ 2 * δ j) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
  have h0 : δ 0 * #(nbhd S (reachRad G 0)) ≤ A ^ 2 * (K * D) * 1 := by
    refine (hone 0 _ ?_ ?_).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · rw [reachRad, range_zero, sum_empty, mul_zero, add_zero]
      have : 1 ≤ 1537 * G.M ^ 2 := Nat.mul_pos (by norm_num) (Nat.pow_pos G.M_pos)
      exact Nat.le_mul_of_pos_left _ this
    · rw [reachRad, range_zero, sum_empty, mul_zero, add_zero, G.len_zero, hM, hA]
      push_cast
      have : 0 ≤ (M : ℝ) ^ 2 * G.s := by positivity
      nlinarith
    · rw [Real.exp_le_one_iff]
      have := hx 0
      nlinarith
  have hsum : ∑ j ∈ range G.p, δ j * #(nbhd S (reachRad G (j + 1))) ≤ A ^ 2 * (K * D) * 2 := by
    have h3 : ∀ j ∈ range G.p, δ j * #(nbhd S (reachRad G (j + 1))) ≤
        A ^ 2 * (K * D) * Real.exp (-(c / 2) * (G.len j * Real.log (G.len j))) := fun j _ => by
      refine hone j _ ?_ ?_
      · rw [reachRad]
        have : 1 ≤ 1537 * G.M ^ 2 := Nat.mul_pos (by norm_num) (Nat.pow_pos G.M_pos)
        exact (Nat.le_mul_of_pos_left _ this).trans (Nat.le_add_right _ _)
      · have h4 := reachRad_succ_le G j
        rw [hM] at h4
        rw [hA]
        exact_mod_cast h4
    refine (sum_le_sum h3).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 : 1 ≤ c / 2 * (G.s * Real.log G.s) := by
      have h5 : 4 ≤ c * G.s := by rwa [div_le_iff₀' hc0] at hsc
      nlinarith
    refine (OrientedBase.sum_tail_le G (by positivity) h4 G.p).trans ?_
    have h5 : Real.exp (-(c / 2) * (G.s * Real.log G.s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith
    linarith
  calc 512 * (δ 0 * #(nbhd S (reachRad G 0)) + ∑ j ∈ range G.p, δ j * #(nbhd S (reachRad G (j + 1))))
      ≤ 512 * (A ^ 2 * (K * D) * 1 + A ^ 2 * (K * D) * 2) := by gcongr
    _ = _ := by ring

end AmplitudeCuts

section Amplitude
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ} (G : Scales L r₀) (H : Interaction L q r₀ b)

/-- **The amplitude `A = e^(-K/2) U†`** of the measurement, with the unitary `U = frame G H`. -/
def rootAmp : Op (Site L) q := GibbsDepth.gibbsRoot H.energy * (frame G H)ᴴ

namespace AmplitudeCuts

variable {Ω : Finset (Site L)}

variable {H} in
/-- The Hamiltonian splits. -/
theorem energy_split (h : ∀ Z, H.term Z ≠ 0 → Z ⊆ Ω ∨ Disjoint Z Ω) :
    ∃ K₁ K₂, H.energy = K₁ + K₂ ∧ SupportedOn Ω K₁ ∧ SupportedOn Ωᶜ K₂ := by
  refine ⟨∑ Z, if Z ⊆ Ω then H.term Z else 0, ∑ Z, if Z ⊆ Ω then 0 else H.term Z, ?_, ?_, ?_⟩
  · rw [Interaction.energy, ← sum_add_distrib]
    exact sum_congr rfl fun Z _ => by split_ifs <;> simp
  · refine SupportedOn.sum fun Z _ => ?_
    split_ifs with h₁
    · exact (H.support Z).mono h₁
    · exact supportedOn_zero _
  · refine SupportedOn.sum fun Z _ => ?_
    split_ifs with h₁
    · exact supportedOn_zero _
    · by_cases h₀ : H.term Z = 0
      · rw [h₀]; exact supportedOn_zero _
      · exact (H.support Z).compl_of_disjoint ((h Z h₀).resolve_left h₁)

variable {H} in
/-- The products of a gate rule split. -/
theorem rule_split (h : ∀ Z, H.term Z ≠ 0 → Z ⊆ Ω ∨ Disjoint Z Ω) (R : GateRule G.schedule q) :
    ∃ P Q, R.prod (G.ops H) = P * Q ∧ SupportedOn Ω P ∧ SupportedOn Ωᶜ Q := by
  obtain ⟨h₁, h₂, h₃⟩ := OrientedBase.prod_eq_keep_mul_keep (k := G.ops H) (A := fun Z => Z ⊆ Ω) (X := Ω)
    (Y := Ωᶜ) R disjoint_compl_right fun Z _ h₀ => by
      by_cases h₁ : Z ⊆ Ω
      · exact Or.inl ⟨h₁, h₁⟩
      · exact Or.inr ⟨h₁, fun x hx => mem_compl.mpr fun hx' =>
          disjoint_left.mp ((h Z h₀).resolve_left h₁) hx hx'⟩
  exact ⟨_, _, h₁, h₂, h₃⟩

variable {H} in
/-- **Separate pieces.** If no term crosses the boundary of `Ω`, the amplitude is a product of an operator on
`Ω` and an operator on the complement. -/
theorem rootAmp_split (h : ∀ Z, H.term Z ≠ 0 → Z ⊆ Ω ∨ Disjoint Z Ω) :
    ∃ A₁ A₂, rootAmp G H = A₁ * A₂ ∧ SupportedOn Ω A₁ ∧ SupportedOn Ωᶜ A₂ := by
  obtain ⟨K₁, K₂, hK, s₁, s₂⟩ := energy_split h
  obtain ⟨P₀, Q₀, e₀, p₀, q₀⟩ := rule_split G h (G.stepRule rapid_A)
  obtain ⟨P, Q, e, p, q'⟩ := rule_split G h (G.schedule.exactRule rapid_A)
  rw [G.stepRule_prod_A H] at e₀
  rw [(LocalFilter.exactRule_prod G H rapid_A).1, ← G.Uamp_eq] at e
  have hd : Disjoint Ω Ωᶜ := disjoint_compl_right
  have t₁ := LocalFilter.supportedOn_gibbsRoot s₁
  have t₂ := LocalFilter.supportedOn_gibbsRoot s₂
  have hroot : GibbsDepth.gibbsRoot H.energy = GibbsDepth.gibbsRoot K₁ * GibbsDepth.gibbsRoot K₂ := by
    rw [hK, LocalFilter.gibbsRoot_add (s₁.commute s₂ hd)]
  have u₁ : SupportedOn Ω (Pᴴ * P₀) := p.conjTranspose.mul p₀
  have u₂ : SupportedOn Ωᶜ (Qᴴ * Q₀) := q'.conjTranspose.mul q₀
  refine ⟨GibbsDepth.gibbsRoot K₁ * (Pᴴ * P₀), GibbsDepth.gibbsRoot K₂ * (Qᴴ * Q₀), ?_, t₁.mul u₁, t₂.mul u₂⟩
  have hframe : (frame G H)ᴴ = (Pᴴ * P₀) * (Qᴴ * Q₀) := by
    rw [frame, e₀, e, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    calc Qᴴ * Pᴴ * (P₀ * Q₀) = Qᴴ * (Pᴴ * P₀) * Q₀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← u₁.mul_comm q'.conjTranspose hd]; simp only [Matrix.mul_assoc]
  rw [rootAmp, hroot, hframe]
  calc _ = GibbsDepth.gibbsRoot K₁ * (GibbsDepth.gibbsRoot K₂ * (Pᴴ * P₀)) * (Qᴴ * Q₀) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [← u₁.mul_comm t₂ hd]; simp only [Matrix.mul_assoc]

open Classical in
/-- The terms that cross the boundary of a region. -/
def crossingTerms (r₀ : ℕ) (Ω : Finset (Site L)) : Finset (Finset (Site L)) :=
  univ.filter fun Z => DiamLE Z r₀ ∧ ¬ Z ⊆ Ω ∧ ¬ Disjoint Z Ω

/-- The interaction without the terms that cross the boundary of a region. -/
def cutInt (Ω : Finset (Site L)) : Interaction L q r₀ b := H.only fun Z => Z ∉ crossingTerms r₀ Ω

open Classical in
theorem mem_crossingTerms {Z : Finset (Site L)} :
    Z ∈ crossingTerms r₀ Ω ↔ DiamLE Z r₀ ∧ ¬ Z ⊆ Ω ∧ ¬ Disjoint Z Ω := by
  rw [crossingTerms, mem_filter, and_iff_right (mem_univ Z)]

theorem cutInt_sep (Z : Finset (Site L)) (h : (cutInt H Ω).term Z ≠ 0) : Z ⊆ Ω ∨ Disjoint Z Ω := by
  by_contra h₁
  push Not at h₁
  by_cases hZ : Z ∈ crossingTerms r₀ Ω
  · exact h (Interaction.only_term_of_neg (H := H) (A := fun Z => Z ∉ crossingTerms r₀ Ω) (not_not.mpr hZ))
  · exact hZ (mem_crossingTerms.mpr ⟨(cutInt H Ω).range Z h, h₁.1, h₁.2⟩)

variable {H} in
theorem cutInt_ne {Z : Finset (Site L)} (h : H.term Z ≠ (cutInt H Ω).term Z) : Z ∈ crossingTerms r₀ Ω := by
  by_contra hZ
  exact h (Interaction.only_term_of_pos (H := H) (A := fun Z => Z ∉ crossingTerms r₀ Ω) hZ).symm

theorem nonempty_of_mem_crossing {Z : Finset (Site L)} (h : Z ∈ crossingTerms r₀ Ω) : Z.Nonempty := by
  by_contra h₁
  rw [not_nonempty_iff_eq_empty] at h₁
  exact (mem_crossingTerms.mp h).2.1 (h₁ ▸ empty_subset _)

end AmplitudeCuts

end Amplitude

/-- **The amplitude at a cut**, Eq. (44) of the paper: `A = E (A₁ A₂) G_∂`. The operator `A₁` acts on the
region `Ω` and `A₂` on its complement. The invertible operator `G_∂` acts on a set `N` near the boundary, and
`E` is any invertible operator. The norms of `E`, of `G_∂` and of the inverses are at most `e^v`. -/
structure AmplitudeCut {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (A : Op V q) (Ω N : Finset V)
    (v : ℝ) where
  (E Ei Gd Gi A₁ A₂ : Op V q)
  eq : A = E * (A₁ * A₂) * Gd
  inv_E : Ei * E = 1
  inv_G : Gd * Gi = 1
  supp₁ : SupportedOn Ω A₁
  supp₂ : SupportedOn Ωᶜ A₂
  supp_Gd : SupportedOn N Gd
  supp_Gi : SupportedOn N Gi
  norm_E : ‖E‖ ≤ Real.exp v
  norm_Ei : ‖Ei‖ ≤ Real.exp v
  norm_Gd : ‖Gd‖ ≤ Real.exp v
  norm_Gi : ‖Gi‖ ≤ Real.exp v

/-! ### The input of the measurement at a cut -/

section Registers
variable {L R : ℕ} [NeZero L] {b : ℝ} {W : Type*} [Fintype W] [DecidableEq W]

namespace AmplitudeCuts

/-- The blank input adds zeros on the registers off the copy. -/
theorem blankEmb_eq_addWord (copy : Site L ↪ W) : blankEmb copy = addWord copy 0 := by
  ext u w
  rw [blankEmb, of_apply, addWord, submatrix_apply, id, one_apply]
  refine if_congr ((Iff.trans ?_ (fillWord_eq_iff copy 0 w u).symm)) rfl rfl
  exact ⟨fun h => ⟨h.2, funext h.1⟩, fun h => ⟨congrFun h.2, h.1⟩⟩

end AmplitudeCuts

/-- **The input of the measurement at a cut.** The operator `G_∂` acts on the copy near the boundary of the
region, so it commutes with all steps of the measurement far from the boundary. -/
theorem inputMat_eq_of_cut (G : Scales L R) (H : Interaction L 2 R b) (copy : Site L ↪ W)
    {Ω N : Finset (Site L)} {v : ℝ} (cut : AmplitudeCut (rootAmp G H) Ω N v) :
    ∃ c : ℝ, 0 < c ∧ ∃ g gi : Op W 2, SupportedOn (N.map copy) g ∧ SupportedOn (N.map copy) gi ∧ gi * g = 1 ∧
      ‖g‖ ≤ Real.exp v ∧ ‖gi‖ ≤ Real.exp v ∧
      inputMat G H copy = (c : ℂ) • (g * (blankEmb copy * (cut.A₁ * cut.A₂)ᴴ) * cut.Eᴴ) := by
  obtain ⟨t, ht, hroot⟩ := exists_gibbsRoot_eq H.energy (energy_isHermitian H)
  refine ⟨t, ht, extendOp copy cut.Gdᴴ, extendOp copy cut.Giᴴ, supportedOn_extendOp copy
    cut.supp_Gd.conjTranspose, supportedOn_extendOp copy cut.supp_Gi.conjTranspose, ?_, ?_, ?_, ?_⟩
  · rw [← map_mul, ← conjTranspose_mul, cut.inv_G, conjTranspose_one, map_one]
  · rw [norm_extendOp, l2_opNorm_conjTranspose]; exact cut.norm_Gd
  · rw [norm_extendOp, l2_opNorm_conjTranspose]; exact cut.norm_Gi
  · have h1 : frame G H * GibbsDepth.gibbsRoot H.energy = cut.Gdᴴ * ((cut.A₁ * cut.A₂)ᴴ * cut.Eᴴ) := by
      have h2 : (rootAmp G H)ᴴ = (cut.E * (cut.A₁ * cut.A₂) * cut.Gd)ᴴ := congrArg conjTranspose cut.eq
      have h3 : (rootAmp G H)ᴴ = frame G H * GibbsDepth.gibbsRoot H.energy := by
        rw [rootAmp, conjTranspose_mul, conjTranspose_conjTranspose,
          Restoration.gibbsRoot_isHermitian (energy_isHermitian H)]
      rw [← h3, h2, conjTranspose_mul, conjTranspose_mul]
    rw [inputMat, hroot, Matrix.mul_smul, Matrix.mul_smul, h1, ← Matrix.mul_assoc (blankEmb copy),
      AmplitudeCuts.blankEmb_eq_addWord, ← extendOp_mul_addWord]
    simp only [Matrix.mul_assoc]

end Registers

end LocalExpectations
