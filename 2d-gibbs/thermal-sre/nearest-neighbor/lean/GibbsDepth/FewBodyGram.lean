import GibbsDepth.ScaleForm
import GibbsDepth.WeightedEvolution
import GibbsDepth.ThermalList

/-!
# Gram matrices of local sublists as sums of operators on few sites, Eqs. (423) and (424)

The paper expands the thermal gates into words and counts letters. Here every operator is measured in the
norm `(cellWeight (tileCell L n) hκ).wnorm`, which charges a factor `e^κ` for every cell of side `L / n` on
which it depends. Only the number of cells in a support matters.

* `wnorm_thermal_gate_le`: the thermal gates of length `r` are within `e^{-c r log r}` of the identity in
  this norm, for cells whose side is at least a multiple of `(log X)²`. `wnorm_lengthLayers_le` is the same
  with `(log r)²`, and `Scales.evoBounds_cellWeight` are the inputs of Proposition 5.
* `wnorm_frame_le`: conjugation by a unitary frame is bounded, if one passes from cells of side
  `(log X)²` to cells of side `X^{1/8}`. `wnorm_le_of_diamLE_side` is the bound for operators on a set that
  is no larger than a cell.
* `SupportWeight.wnorm_conjTranspose`: the weighted norm is invariant under the adjoint.
* `fewBody_gram`: Eq. (423) for a list of gates that are close to the identity in the weighted norm.
* `weakForm_of_framed`: Eq. (423) for all local sublists of a branch, so that `PreWeakForm` implies
  `WeakForm`.
-/

noncomputable section
open Matrix Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### The weighted norm of an adjoint -/

/-- The weighted norm of the adjoint is at most that of the operator. -/
theorem FewBodyGram.wnorm_conjTranspose_le {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (ω : SupportWeight V) (A : Op V q) : ω.wnorm Aᴴ ≤ ω.wnorm A := by
  refine le_csInf (ω.nonempty A) ?_
  rintro r ⟨D, hD, rfl⟩
  have h : SupportWeight.Decomp Aᴴ fun S => (D S)ᴴ :=
    ⟨fun S => (hD.1 S).conjTranspose, by rw [← conjTranspose_sum, hD.2]⟩
  refine (ω.wnorm_le_cost h).trans_eq (sum_congr rfl fun S _ => ?_)
  rw [l2_opNorm_conjTranspose]

/-- **The weighted norm is invariant under the adjoint.** -/
theorem SupportWeight.wnorm_conjTranspose {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (ω : SupportWeight V) (A : Op V q) : ω.wnorm Aᴴ = ω.wnorm A := by
  refine le_antisymm (FewBodyGram.wnorm_conjTranspose_le ω A) ?_
  have h := FewBodyGram.wnorm_conjTranspose_le ω Aᴴ
  rwa [conjTranspose_conjTranspose] at h

/-! ### Cells near a set -/

namespace FewBodyGram
variable {L : ℕ} [NeZero L] {n n' : ℕ}

theorem mem_cellsMeeting {W : Finset (Site L)} {i : Fin n × Fin n} :
    i ∈ cellsMeeting L n W ↔ ∃ x ∈ tileCell L n i, x ∈ W := by
  rw [cellsMeeting, mem_filter_univ, not_disjoint_iff]

/-- The `r`-neighborhood of a set of diameter `d` meets at most `9 (1 + ⌊(r + d) / ρ⌋)²` cells of side
`ρ = L / n`. -/
theorem card_cells_near_le (hn : 1 ≤ n) (hρ : 1 ≤ L / n) {Z : Finset (Site L)} {d : ℕ}
    (hZ : DiamLE Z d) (r : ℕ) :
    #{i : Fin n × Fin n | ∃ x ∈ tileCell L n i, ∃ z ∈ Z, Site.dist x z ≤ r} ≤
      9 * (1 + (r + d) / (L / n)) ^ 2 := by
  refine (card_le_card_of_injOn (fun i : Fin n × Fin n => ((i.1 : ℕ), (i.2 : ℕ))) (fun i hi => ?_)
    fun i _ j _ hij => ?_).trans (card_tiles_meeting_le hn hρ le_rfl hZ r)
  · exact mem_filter.mpr ⟨mem_tileIndices.mpr ⟨i.1.2, i.2.2⟩, (mem_filter_univ i).mp hi⟩
  · exact Prod.ext (Fin.ext (congrArg Prod.fst hij)) (Fin.ext (congrArg Prod.snd hij))

/-- A set of diameter `d` meets at most `9 (1 + ⌊d / ρ⌋)²` cells of side `ρ = L / n`. -/
theorem card_cellsMeeting_le_of_diamLE (hn : 1 ≤ n) (hρ : 1 ≤ L / n) {Z : Finset (Site L)} {d : ℕ}
    (hZ : DiamLE Z d) : #(cellsMeeting L n Z) ≤ 9 * (1 + d / (L / n)) ^ 2 := by
  have h := card_cells_near_le hn hρ hZ 0
  rw [zero_add] at h
  refine (card_le_card fun i hi => ?_).trans h
  obtain ⟨x, hx, hxZ⟩ := mem_cellsMeeting.mp hi
  exact (mem_filter_univ i).mpr ⟨x, hx, x, hxZ, by rw [Site.dist_self]⟩

/-- A set whose diameter is at most the side of the cells meets at most nine cells. -/
theorem card_cellsMeeting_le_nine (hn : 1 ≤ n) {Z : Finset (Site L)} (hZ : DiamLE Z (L / n)) :
    #(cellsMeeting L n Z) ≤ 9 := by
  rcases (cellsMeeting L n Z).eq_empty_or_nonempty with h0 | ⟨i₀, hi₀⟩
  · rw [h0, card_empty]; exact Nat.zero_le _
  obtain ⟨z, hz, hzZ⟩ := mem_cellsMeeting.mp hi₀
  let A (a : ZMod L) : Finset ℕ := {k ∈ range n | arcDist n (arcIdx n a) k ≤ 1}
  have h1 : #(cellsMeeting L n Z) ≤ #(A z.1 ×ˢ A z.2) := by
    refine card_le_card_of_injOn (fun i : Fin n × Fin n => ((i.1 : ℕ), (i.2 : ℕ))) (fun i hi => ?_)
      fun i _ j _ hij =>
        Prod.ext (Fin.ext (congrArg Prod.fst hij)) (Fin.ext (congrArg Prod.snd hij))
    obtain ⟨x, hx, hxZ⟩ := mem_cellsMeeting.mp hi
    obtain ⟨e1, e2⟩ := Prod.ext_iff.mp (mem_tile.mp hx)
    have h := hZ z hzZ x hxZ
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr i.1.2, ?_⟩,
      mem_filter.mpr ⟨mem_range.mpr i.2.2, ?_⟩⟩
    · have h2 := arcDist_le_of_cyc_le (j := 1) hn
        ((Site.cyc_fst_le z x).trans (h.trans_eq (one_mul _).symm))
      rwa [show arcIdx n x.1 = i.1 from e1] at h2
    · have h2 := arcDist_le_of_cyc_le (j := 1) hn
        ((Site.cyc_snd_le z x).trans (h.trans_eq (one_mul _).symm))
      rwa [show arcIdx n x.2 = i.2 from e2] at h2
  refine h1.trans ?_
  rw [card_product]
  exact Nat.mul_le_mul (card_arcDist_le hn _ 1) (card_arcDist_le hn _ 1)

/-- If the coarse cells are larger than the radius plus the diameter of a fine cell, the neighborhood of a
set meets at most nine coarse cells for every fine cell that the set meets. -/
theorem card_cellsMeeting_nbhd_le (hn : 1 ≤ n) {ρ : ℕ} (h : ρ + 2 * (L / n) < L / n')
    (S : Finset (Site L)) : #(cellsMeeting L n' (nbhd S ρ)) ≤ 9 * #(cellsMeeting L n S) := by
  classical
  have hn' : 1 ≤ n' := (Nat.div_pos_iff.mp (Nat.zero_lt_of_lt h)).1
  have h1 : cellsMeeting L n' (nbhd S ρ) ⊆ (cellsMeeting L n S).biUnion fun i =>
      {k : Fin n' × Fin n' | ∃ x ∈ tileCell L n' k, ∃ z ∈ tileCell L n i, Site.dist x z ≤ ρ} := by
    intro k hk
    obtain ⟨x, hx, hxS⟩ := mem_cellsMeeting.mp hk
    obtain ⟨y, hy, hyx⟩ := mem_nbhd.mp hxS
    obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp (subset_biUnion_cellsMeeting hn S hy)
    exact mem_biUnion.mpr ⟨i, hi, (mem_filter_univ k).mpr ⟨x, hx, y, hyi, by rwa [Site.dist_comm]⟩⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ 9 fun i _ => ?_).trans_eq (by rw [smul_eq_mul, mul_comm])
  have h2 := card_cells_near_le hn' (Nat.zero_lt_of_lt h) (tile_diamLE hn (i.1, i.2)) ρ
  rwa [Nat.div_eq_of_lt h, add_zero, one_pow, mul_one] at h2

/-- The number of sites of a set is bounded by the number of cells that meet it. -/
theorem card_le_card_cellsMeeting_mul (hn : 1 ≤ n) (S : Finset (Site L)) :
    #S ≤ #(cellsMeeting L n S) * (L / n + 1) ^ 2 :=
  (card_le_card (subset_biUnion_cellsMeeting hn S)).trans
    (card_biUnion_le_card_mul _ _ _ fun i _ => card_tile_le hn (i.1, i.2))

end FewBodyGram

/-! ### Thermal gates in the weighted norm -/

section Thermal
open Restoration
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ}

/-- The Hamiltonian of a step as the energy of a rescaled interaction. -/
theorem FewBodyGram.pathHam_eq (G : Scales L r₀) (H : Interaction L q r₀ b) {Z : Finset (Site L)}
    (hZ : Z ∈ G.order) (i : ℕ) {w : ℝ} (hw : |w| ≤ 1) : G.pathHam H i Z w =
      ∑ Y ∈ insert Z {Y ∈ G.present Z | Y ⊆ G.region i Z}, (H.partly Z hw).term Y :=
  (H.sum_partly (G.notMem_filter_present hZ _) hw).symm

/-- The terms of a step at the levels `j` and `j + 1` lie in a zone of level `j + 1`. -/
theorem FewBodyGram.region_subset (G : Scales L r₀) {j i : ℕ} (hj : j + 1 ≤ G.p)
    (hi : i = j ∨ i = j + 1) {Z : Finset (Site L)} (hZ : Z ∈ G.late j) :
    G.region i Z ⊆ G.zone (j + 1) (G.idx (j + 1) (Scales.anchor Z)) := by
  refine Subset.trans ?_ (G.thicken_region_subset hj (G.mem_late.mp hZ).2)
  refine Subset.trans ?_ (subset_thicken _ _)
  rcases hi with rfl | rfl
  exacts [subset_union_left, subset_union_right]

/-- **The inputs of Proposition 5 for the weighted norm.** At level `j` all terms of a step lie in a region
with at most `N₀` sites, hence in at most `N₀` cells. The side of the cells has to be at least a multiple
of `1 + b T + κ + log N₀ + log T`. -/
theorem Scales.evoBounds_cellWeight (G : Scales L r₀) (H : Interaction L q r₀ b) {κ : ℝ} (hκ : 0 ≤ κ)
    {n j : ℕ} (hj : j + 1 ≤ G.p) {N₀ T : ℝ} (hN₀ : 1 ≤ N₀)
    (hN : (((6 * G.side (j + 1) + 1) ^ 2 : ℕ) : ℝ) ≤ N₀) (hT : 1 ≤ T) (hT' : T ≤ √(G.len j))
    (hlog : tailThreshold r₀ * (1 + b) ≤ Real.log (G.len j))
    (hρ : evoSideConst r₀ * (1 + b * T + κ + Real.log N₀ + Real.log T) ≤ (L / n : ℕ)) :
    G.EvoBounds H ((cellWeight (tileCell L n) hκ).matNorm q) j T (2 * (1 + 2 * Real.exp κ) ^ 9)
      (Real.exp (κ * N₀))
      (4 * √(Real.exp (-tailRate r₀ * (G.len j * Real.log (G.len j)))) * (1 + 2 * Real.exp κ) ^ 9) := by
  have hb : 0 ≤ b := strength_nonneg H
  have h2 : 2 * r₀ ≤ L / n := WeightedEvolution.two_mul_range_le hb hκ hT hN₀ hρ
  have hn : 1 ≤ n := by
    have h1 := one_le_evoSideConst r₀
    have hlN : 0 ≤ Real.log N₀ := Real.log_nonneg hN₀
    have hlT : 0 ≤ Real.log T := Real.log_nonneg hT
    have hbT : 0 ≤ b * T := mul_nonneg hb (by linarith)
    have h3 : (1 : ℝ) ≤ (L / n : ℕ) := le_trans (by nlinarith) hρ
    have h4 : 1 ≤ L / n := by exact_mod_cast h3
    exact (Nat.div_pos_iff.mp h4).1
  -- the data of one step
  have key : ∀ Z ∈ G.late j, ∀ i, i = j ∨ i = j + 1 → ∀ w : ℝ, ∀ hw : |w| ≤ 1,
      ∀ Y ∈ insert Z {Y ∈ G.present Z | Y ⊆ G.region i Z}, (H.partly Z hw).term Y ≠ 0 →
        Y ⊆ G.zone (j + 1) (G.idx (j + 1) (Scales.anchor Z)) := by
    intro Z hZ i hi w hw Y hY _
    refine Subset.trans ?_ (FewBodyGram.region_subset G hj hi hZ)
    rcases mem_insert.mp hY with rfl | hY
    · exact G.subset_region i (G.mem_order.mp (G.mem_late.mp hZ).1).2
    · exact (mem_filter.mp hY).2
  have hZW : ∀ Z ∈ G.late j, Z ⊆ G.zone (j + 1) (G.idx (j + 1) (Scales.anchor Z)) := fun Z hZ =>
    (G.subset_region j (G.mem_order.mp (G.mem_late.mp hZ).1).2).trans
      (FewBodyGram.region_subset G hj (Or.inl rfl) hZ)
  have hZd : ∀ Z ∈ G.late j, DiamLE Z (L / n / 2) := fun Z hZ =>
    (G.mem_order.mp (G.mem_late.mp hZ).1).2.mono (by omega)
  have hcard : ∀ k, (#(cellsMeeting L n (G.zone (j + 1) k)) : ℝ) ≤ N₀ := fun k => by
    refine le_trans (Nat.cast_le.mpr ((card_cellsMeeting_le n _).trans
      (EvoAux.card_le_of_diamLE (G.zone_diamLE (j + 1) k)))) (le_trans (le_of_eq ?_) hN)
    congr 1; ring
  have habs : ∀ w ∈ Set.Icc (0 : ℝ) 1, |w| ≤ 1 := fun w hw => abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
  refine ⟨fun Z hZ w hw t ht => ?_, fun i hi Z hZ w hw t => ?_, fun Z hZ w hw t ht => ?_⟩
  · have hZo := (G.mem_late.mp hZ).1
    rw [SupportWeight.matNorm_apply, FewBodyGram.pathHam_eq G H hZo j (habs w hw)]
    exact (H.partly Z (habs w hw)).wnorm_evo_le_const (key Z hZ j (Or.inl rfl) w _) (hZW Z hZ) (hZd Z hZ)
      (subset_biUnion_cellsMeeting hn _) hN₀ (hcard _) (H.support Z) hκ hT hρ ht
  · have hZo := (G.mem_late.mp hZ).1
    rw [SupportWeight.matNorm_apply, FewBodyGram.pathHam_eq G H hZo i (habs w hw)]
    refine ((H.partly Z (habs w hw)).wnorm_evo_le_exp (key Z hZ i hi w _) (hZW Z hZ)
      (subset_biUnion_cellsMeeting hn _) (H.support Z) hκ t).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hcard _) hκ))
      (norm_nonneg _)
  · have hZo := (G.mem_late.mp hZ).1
    have hd := G.norm_evo_pathHam_sub_le_exp H hlog hZ hw (ht.trans hT')
    rw [mul_comm] at hd
    rw [SupportWeight.matNorm_apply]
    rw [FewBodyGram.pathHam_eq G H hZo j (habs w hw),
      FewBodyGram.pathHam_eq G H hZo (j + 1) (habs w hw)] at hd ⊢
    exact (H.partly Z (habs w hw)).wnorm_evo_sub_le_const (H.partly Z (habs w hw))
      (key Z hZ (j + 1) (Or.inr rfl) w _) (key Z hZ j (Or.inl rfl) w _) (hZW Z hZ) (hZd Z hZ)
      (subset_biUnion_cellsMeeting hn _) hN₀ (hcard _) (H.support Z) hκ hT hρ ht (Real.exp_pos _).le hd

namespace FewBodyGram

theorem evoBounds_mono {G : Scales L r₀} {H : Interaction L q r₀ b}
    {P : MatNorm (Word (Site L) q)} {j : ℕ} {T C₁ M₁ δ δ' : ℝ} (h : G.EvoBounds H P j T C₁ M₁ δ)
    (hδ : δ ≤ δ') : G.EvoBounds H P j T C₁ M₁ δ' :=
  ⟨h.short, h.long, fun Z hZ w hw t ht =>
    (h.diff Z hZ w hw t ht).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))⟩

omit [NeZero L] in
/-- The number of sites of a zone of level `j + 1`, in terms of the length `r_j`. -/
theorem zone_sites_le (G : Scales L r₀) {j : ℕ} (hj : j + 1 ≤ G.p) :
    (((6 * G.side (j + 1) + 1) ^ 2 : ℕ) : ℝ) ≤ 36 * (G.M : ℝ) ^ 4 * (G.len j : ℝ) ^ 2 := by
  have h1 := G.side_succ_le hj
  have h2 : (6 * G.side (j + 1) + 1) ^ 2 ≤ (6 * (G.M ^ 2 * G.len j)) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  calc (((6 * G.side (j + 1) + 1) ^ 2 : ℕ) : ℝ) ≤ (((6 * (G.M ^ 2 * G.len j)) ^ 2 : ℕ) : ℝ) :=
        Nat.cast_le.mpr h2
    _ = _ := by push_cast; ring

theorem four_mul_le_exp_half {l : ℝ} (h : 32 ≤ l) : 4 * l ≤ Real.exp (l / 2) := by
  have h2 := Real.quadratic_le_exp_of_nonneg (x := l / 2) (by linarith)
  nlinarith

theorem log_sites_le {N r : ℝ} (hN : 0 < N) (hr : 0 < r) (hl : 1 ≤ Real.log r) :
    Real.log (N * r ^ 2) ≤ (N + 2) * Real.log r ^ 2 := by
  rw [Real.log_mul hN.ne' (by positivity), Real.log_pow]
  have h1 := Real.log_le_sub_one_of_pos hN
  have h2 : Real.log r ≤ Real.log r ^ 2 := by nlinarith
  have h3 : 1 ≤ Real.log r ^ 2 := by nlinarith
  have h4 : N ≤ N * Real.log r ^ 2 := le_mul_of_one_le_right hN.le h3
  push_cast
  linarith

theorem tail_exponent_le {A c r l : ℝ} (hA : 0 ≤ A) (hc : c ≤ 1) (hl0 : 0 ≤ l)
    (hlr : l ≤ r) (hr : 1 ≤ r) (h : 5 * (A + 1) ≤ r) :
    A * r ^ 2 + -(1 / 5) * r ^ 4 ≤ -c * (r * l) := by
  have h1 : c * (r * l) ≤ r ^ 2 := by
    have h3 : 0 ≤ r * l := by positivity
    have h4 : r * l ≤ r * r := mul_le_mul_of_nonneg_left hlr (by linarith)
    nlinarith
  have h2 : 5 * (A + 1) ≤ r ^ 2 := by nlinarith
  have h3 : 5 * (A + 1) * r ^ 2 ≤ r ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg r)
  nlinarith

theorem side_sum_le {b l κ N x y : ℝ} (hb : b ≤ l) (hκ : 0 ≤ κ) (hl : 1 ≤ l)
    (hx : x ≤ (N + 2) * l ^ 2) (hy : y ≤ 4 * l ^ 2) :
    1 + b * (4 * l) + κ + x + y ≤ (11 + κ + N) * l ^ 2 := by
  have h3 : 1 ≤ l ^ 2 := by nlinarith
  have h1 : b * (4 * l) ≤ 4 * l ^ 2 := by nlinarith
  have h2 : κ ≤ κ * l ^ 2 := le_mul_of_one_le_right hκ h3
  linarith

/-- The factorial tail absorbs a constant factor. -/
theorem absorb {K c y : ℝ} (hc : 0 < c) (h : K / c ≤ y) :
    K * Real.exp (-(2 * c) * y) ≤ Real.exp (-c * y) := by
  have h2 : K ≤ Real.exp (c * y) := by
    have h3 : K = c * (K / c) := by field_simp
    have h5 := Real.add_one_le_exp (c * y)
    have h6 := mul_le_mul_of_nonneg_left h hc.le
    linarith
  calc K * Real.exp (-(2 * c) * y) ≤ Real.exp (c * y) * Real.exp (-(2 * c) * y) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end FewBodyGram

/-- **Thermal gates in the weighted norm**, Eq. (11) for the norm that charges `e^κ` for every cell. For a
gate of length `r = r_j` the side of the cells has to be at least `C₁ (log r)²`. The rate `c` depends only on
the range. -/
theorem wnorm_lengthLayers_le (r₀ M : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C₀ C₁ c : ℝ, 1 ≤ C₀ ∧ 1 ≤ C₁ ∧ 0 < c ∧
      ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
        C₀ * (1 + b) ≤ Real.log G.s → ∀ {j : ℕ}, j < G.p → ∀ {n : ℕ},
        C₁ * Real.log (G.len j) ^ 2 ≤ (L / n : ℕ) → ∀ g ∈ (G.lengthLayers H j).flatten,
          (cellWeight (tileCell L n) hκ).wnorm (g.op - 1) +
              (cellWeight (tileCell L n) hκ).wnorm (g.inv - 1) ≤
            Real.exp (-c * (G.len j * Real.log (G.len j))) := by
  set K : ℝ := 2 * (1 + 2 * Real.exp κ) ^ 9 with hK
  have hE := Real.exp_pos κ
  have hK0 : 0 < K := by positivity
  set c₁ : ℝ := tailRate r₀ / 4 with hc₁
  have hc₁0 : 0 < c₁ := div_pos (tailRate_pos r₀) (by norm_num)
  have hc₁1 : c₁ ≤ 1 := by have := tailRate_le r₀; rw [hc₁]; linarith
  obtain ⟨C₂, hC₂, h⟩ := correction_size_norm r₀ M (C₁ := K) (c := c₁) hK0.le hc₁0
  set N : ℝ := 36 * (M : ℝ) ^ 4 with hN
  have hN0 : 0 ≤ N := by positivity
  have hθ := one_le_tailThreshold r₀
  set C₀ : ℝ := C₂ + tailThreshold r₀ + 32 + 5 * (κ * N + 1) + 2 * K / c₁ with hC₀
  have hκN : 0 ≤ κ * N := mul_nonneg hκ hN0
  have hKc : 0 ≤ 2 * K / c₁ := by positivity
  have hs1 := one_le_evoSideConst r₀
  have hs2 : 1 ≤ evoSideConst r₀ * (11 + κ + N) := one_le_mul_of_one_le_of_one_le hs1 (by linarith)
  refine ⟨C₀, evoSideConst r₀ * (11 + κ + N), c₁ / 2, by linarith, hs2, by positivity, ?_⟩
  intro L q _ b H G hGM hs j hj n hn g hg
  have hb : 0 ≤ b := strength_nonneg H
  have hr0 : (0 : ℝ) < G.len j := by exact_mod_cast G.len_pos j
  have hNsites := FewBodyGram.zone_sites_le G (Nat.succ_le_of_lt hj)
  rw [hGM, ← hN] at hNsites
  set r : ℝ := (G.len j : ℝ) with hr
  set l : ℝ := Real.log r with hl
  have hsl : Real.log G.s ≤ l := Real.log_le_log (by exact_mod_cast G.s_pos)
    (by rw [hr]; exact_mod_cast G.s_le_len j)
  have hmono : ∀ {x : ℝ}, x ≤ C₀ → x * (1 + b) ≤ Real.log G.s := fun hx =>
    (mul_le_mul_of_nonneg_right hx (by linarith)).trans hs
  have hl0 : C₀ * (1 + b) ≤ l := hs.trans hsl
  have hC₀l : C₀ ≤ l := le_trans (le_mul_of_one_le_right (by linarith) (by linarith)) hl0
  have hbl : b ≤ l := by
    have h1 : 1 * (1 + b) ≤ C₀ * (1 + b) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hl1 : 1 ≤ l := by linarith
  have hlr : l + 1 ≤ r := by
    have := Real.log_le_sub_one_of_pos hr0
    linarith
  have hr1 : 1 ≤ r := by linarith
  have hexp : Real.exp l = r := Real.exp_log hr0
  -- the number of sites and the time
  set N₀ : ℝ := N * r ^ 2 with hN₀
  have hN₀1 : 1 ≤ N₀ := le_trans (by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)) hNsites
  have hNpos : 0 < N := hN0.lt_of_ne fun h0 => by
    rw [hN₀, ← h0, zero_mul] at hN₀1
    linarith
  have hlogN₀ : Real.log N₀ ≤ (N + 2) * l ^ 2 := FewBodyGram.log_sites_le hNpos hr0 hl1
  set T : ℝ := 4 * l with hT
  have hT1 : 1 ≤ T := by linarith
  have hlogT : Real.log T ≤ 4 * l ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < T)
    have h2 : l ≤ l ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hl1
    linarith
  have hTr : T ≤ √r := by
    have h1 : √r = Real.exp (l / 2) := by rw [Real.exp_half, hexp]
    rw [h1]
    exact FewBodyGram.four_mul_le_exp_half (by linarith)
  have hexpT : Real.exp T = r ^ 4 := by
    rw [hT, show (4 : ℝ) * l = ((4 : ℕ) : ℝ) * l by norm_num, Real.exp_nat_mul, hexp]
  -- the tail of the kernel
  have htail : Real.exp (κ * N₀) * Real.exp (-(1 / 5) * Real.exp T) ≤ Real.exp (-c₁ * (r * l)) := by
    rw [← Real.exp_add, hexpT, hN₀, ← mul_assoc]
    exact Real.exp_le_exp.mpr (FewBodyGram.tail_exponent_le hκN hc₁1 (by linarith) (by linarith) hr1
      (by linarith))
  -- the difference of the evolutions
  have hdiff : 4 * √(Real.exp (-tailRate r₀ * (r * l))) * (1 + 2 * Real.exp κ) ^ 9 ≤
      Real.exp (-c₁ * (r * l)) := by
    have h1 : √(Real.exp (-tailRate r₀ * (r * l))) = Real.exp (-(2 * c₁) * (r * l)) := by
      rw [← Real.exp_half]; congr 1; rw [hc₁]; ring
    have h4 : 2 * K / c₁ ≤ r * l :=
      le_trans (by linarith) (le_mul_of_one_le_left (by linarith : 0 ≤ l) hr1)
    calc 4 * √(Real.exp (-tailRate r₀ * (r * l))) * (1 + 2 * Real.exp κ) ^ 9
        = 2 * K * Real.exp (-(2 * c₁) * (r * l)) := by rw [h1, hK]; ring
      _ ≤ _ := FewBodyGram.absorb hc₁0 h4
  -- the side of the cells
  have hρ : evoSideConst r₀ * (1 + b * T + κ + Real.log N₀ + Real.log T) ≤ (L / n : ℕ) := by
    refine le_trans ?_ hn
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (FewBodyGram.side_sum_le hbl hκ hl1 hlogN₀ hlogT) (by linarith)
  have hev := FewBodyGram.evoBounds_mono (G.evoBounds_cellWeight H hκ (Nat.succ_le_of_lt hj) hN₀1 hNsites
    hT1 hTr ((hmono (by linarith)).trans hsl) hρ) hdiff
  exact h H G hGM (hmono (by linarith)) _ hj (by linarith) (Real.exp_pos _).le htail hev g hg

/-- **Thermal gates in the weighted norm, for all lengths up to `X²`.** If the side of the cells is at least
`C₁ (log X)²`, all thermal gates of length `r ≤ X²` are within `e^{-c r log r}` of the identity in the norm
that charges `e^κ` for every cell. -/
theorem wnorm_thermal_gate_le (r₀ M : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ C₀ C₁ c : ℝ, 1 ≤ C₀ ∧ 1 ≤ C₁ ∧ 0 < c ∧
      ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
        C₀ * (1 + b) ≤ Real.log G.s → ∀ {X : ℝ} {j : ℕ}, j < G.p → (G.len j : ℝ) ≤ X ^ 2 → ∀ {n : ℕ},
        C₁ * Real.log X ^ 2 ≤ (L / n : ℕ) → ∀ g ∈ (G.lengthLayers H j).flatten,
          (cellWeight (tileCell L n) hκ).wnorm (g.op - 1) +
              (cellWeight (tileCell L n) hκ).wnorm (g.inv - 1) ≤
            Real.exp (-c * (G.len j * Real.log (G.len j))) := by
  obtain ⟨C₀, C₁, c, h1, h2, h3, h⟩ := wnorm_lengthLayers_le r₀ M hκ
  refine ⟨C₀, 4 * C₁, c, h1, by linarith, h3, ?_⟩
  intro L q _ b H G hGM hs X j hj hX n hn g hg
  refine h H G hGM hs hj (le_trans ?_ hn) g hg
  have h4 : 1 ≤ (G.len j : ℝ) := by exact_mod_cast G.len_pos j
  have h5 : Real.log (G.len j) ≤ 2 * Real.log X := by
    have h6 := Real.log_le_log (by linarith) hX
    rwa [Real.log_pow, Nat.cast_ofNat] at h6
  have h6 := pow_le_pow_left₀ (Real.log_nonneg h4) h5 2
  calc C₁ * Real.log (G.len j) ^ 2 ≤ C₁ * (2 * Real.log X) ^ 2 :=
        mul_le_mul_of_nonneg_left h6 (by linarith)
    _ = _ := by ring

end Thermal

/-! ### Conjugation by a unitary frame -/

section Frame
variable {L q : ℕ} [NeZero L] {n n' : ℕ}

/-- **Conjugation by a unitary frame.** Let the cones of the unitary gates `us` have radius at most `ρ`,
and let the side `L / n'` of the coarse cells be larger than `ρ` plus the diameter `2 (L / n)` of a fine
cell. If the coarse norm charges `e^κ'` for a cell, conjugation by the frame is bounded by the fine norm
that charges `e^κ` for a cell, for `κ ≥ 9 κ'`. -/
theorem wnorm_frame_le {us : List (Gate (Site L) q)} (hus : ∀ u ∈ us, u.IsUnitary) {ρ : ℕ}
    (hcone : ∀ Z, cone us Z ⊆ nbhd Z ρ) (hn : 1 ≤ n) (h : ρ + 2 * (L / n) < L / n') {κ κ' : ℝ}
    (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (hκκ' : 9 * κ' ≤ κ) (A : Op (Site L) q) :
    (cellWeight (tileCell L n') hκ').wnorm (ginv us * A * gprod us) ≤
      (cellWeight (tileCell L n) hκ).wnorm A := by
  set ω := cellWeight (tileCell L n) hκ with hω
  set ω' := cellWeight (tileCell L n') hκ' with hω'
  refine le_csInf (ω.nonempty A) ?_
  rintro r ⟨D, hD, rfl⟩
  have e : ginv us * A * gprod us = ∑ S, ginv us * D S * gprod us := by
    rw [← hD.2, Finset.mul_sum, Finset.sum_mul]
  have h1 := (ω'.matNorm q).sum_le univ fun S => ginv us * D S * gprod us
  rw [← e] at h1
  refine h1.trans (sum_le_sum fun S _ => ?_)
  refine (ω'.wnorm_le_of_supported ((supportedOn_conj us (hD.1 S)).mono (hcone S))).trans ?_
  rw [norm_conj_of_isUnitary hus]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  change κ' * (#(cellsMeeting L n' (nbhd S ρ)) : ℝ) ≤ κ * (#(cellsMeeting L n S) : ℝ)
  have h2 : (#(cellsMeeting L n' (nbhd S ρ)) : ℝ) ≤ 9 * #(cellsMeeting L n S) := by
    exact_mod_cast FewBodyGram.card_cellsMeeting_nbhd_le hn h S
  calc κ' * (#(cellsMeeting L n' (nbhd S ρ)) : ℝ) ≤ κ' * (9 * #(cellsMeeting L n S)) :=
        mul_le_mul_of_nonneg_left h2 hκ'
    _ = 9 * κ' * #(cellsMeeting L n S) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hκκ' (Nat.cast_nonneg _)

/-- A framed gate is as close to the identity in the coarse norm as the gate in the fine norm. -/
theorem IsFramed.wnorm_le {ρ : ℕ} {e g : Gate (Site L) q} (hf : IsFramed ρ e g) (hn : 1 ≤ n)
    (h : ρ + 2 * (L / n) < L / n') {κ κ' : ℝ} (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (hκκ' : 9 * κ' ≤ κ) :
    (cellWeight (tileCell L n') hκ').wnorm (e.op - 1) ≤ (cellWeight (tileCell L n) hκ).wnorm (g.op - 1) ∧
      (cellWeight (tileCell L n') hκ').wnorm (e.inv - 1) ≤
        (cellWeight (tileCell L n) hκ).wnorm (g.inv - 1) := by
  obtain ⟨us, hus, hcone, h1, h2⟩ := hf
  have key : ∀ A : Op (Site L) q, ginv us * A * gprod us - 1 = ginv us * (A - 1) * gprod us := fun A => by
    rw [mul_sub, sub_mul, mul_one, ginv_mul_gprod]
  rw [h1, h2, key, key]
  exact ⟨wnorm_frame_le hus hcone hn h hκ hκ' hκκ' _, wnorm_frame_le hus hcone hn h hκ hκ' hκκ' _⟩

/-- **Operators on a set of diameter `d`.** The norm that charges `e^κ` for a cell of side `L / n` is at most
`exp (9 κ (1 + ⌊d / (L / n)⌋)²)` times the operator norm. -/
theorem wnorm_le_of_diamLE (hn : 1 ≤ n) (hρ : 1 ≤ L / n) {κ : ℝ} (hκ : 0 ≤ κ) {Z : Finset (Site L)}
    {d : ℕ} (hZ : DiamLE Z d) {A : Op (Site L) q} (hA : SupportedOn Z A) :
    (cellWeight (tileCell L n) hκ).wnorm A ≤
      Real.exp (κ * (9 * (1 + d / (L / n)) ^ 2 : ℕ)) * ‖A‖ := by
  refine ((cellWeight (tileCell L n) hκ).wnorm_le_of_supported hA).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (FewBodyGram.card_cellsMeeting_le_of_diamLE hn hρ hZ)) hκ

/-- **Operators on a set that is no larger than a cell.** The norm that charges `e^κ` for a cell is at
most `e^{9 κ}` times the operator norm. -/
theorem wnorm_le_of_diamLE_side {κ : ℝ} (hκ : 0 ≤ κ) {Z : Finset (Site L)} (hZ : DiamLE Z (L / n))
    {A : Op (Site L) q} (hA : SupportedOn Z A) :
    (cellWeight (tileCell L n) hκ).wnorm A ≤ Real.exp (9 * κ) * ‖A‖ := by
  refine ((cellWeight (tileCell L n) hκ).wnorm_le_of_supported hA).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  change κ * (#(cellsMeeting L n Z) : ℝ) ≤ 9 * κ
  have h : #(cellsMeeting L n Z) ≤ 9 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (card_le_univ _).trans (by simp)
    · exact FewBodyGram.card_cellsMeeting_le_nine hn hZ
  rw [mul_comm 9]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) hκ

end Frame

/-! ### Gram matrices of lists of weak gates -/

section Gram
variable {L q : ℕ} [NeZero L] {n : ℕ}

/-- **Few-body operators from the weighted norm.** If the norm that charges `e^κ` for every cell of side
`ρ = L / n` is below `r`, the operator is within `r e^{-κ Λ}` of a sum of operators on at most
`Λ (ρ + 1)²` sites, with sum of norms at most `r`. -/
theorem fewBody_of_wnorm_lt (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 < κ) {A : Op (Site L) q} {r Λ : ℝ}
    (h : (cellWeight (tileCell L n) hκ.le).wnorm A < r) {v : ℕ}
    (hv : Λ * ((L / n : ℕ) + 1) ^ 2 ≤ v) : FewBody A v r (r * Real.exp (-(κ * Λ))) := by
  obtain ⟨D, h1, h2, h3, h4⟩ :=
    (cellWeight (tileCell L n) hκ.le).exists_truncation h (Real.exp_pos (κ * Λ))
  refine ⟨D, h1, fun S hS => h2 S ?_, ?_, ?_⟩
  · refine Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ?_ hκ)
    change Λ < (#(cellsMeeting L n S) : ℝ)
    by_contra hle
    have h5 : (#S : ℝ) ≤ #(cellsMeeting L n S) * ((L / n : ℕ) + 1) ^ 2 := by
      exact_mod_cast FewBodyGram.card_le_card_cellsMeeting_mul hn S
    have h6 : (v : ℝ) < #S := by exact_mod_cast hS
    have h7 := mul_le_mul_of_nonneg_right (not_lt.mp hle) (sq_nonneg (((L / n : ℕ) : ℝ) + 1))
    linarith
  · refine (sum_le_sum fun S _ => ?_).trans h3.le
    exact le_mul_of_one_le_left (norm_nonneg _) ((cellWeight (tileCell L n) hκ.le).one_le S)
  · rwa [Real.exp_neg, ← div_eq_mul_inv]

theorem FewBodyGram.fewBody_mono {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {F : Op V q}
    {v v' : ℕ} {K K' ε ε' : ℝ} (h : FewBody F v K ε) (hv : v ≤ v') (hK : K ≤ K') (hε : ε ≤ ε') :
    FewBody F v' K' ε' := by
  obtain ⟨D, h1, h2, h3, h4⟩ := h
  exact ⟨D, h1, fun S hS => h2 S (hv.trans_lt hS), h3.trans hK, h4.trans hε⟩

/-- A list of `N` gates whose deviations have weighted norm at most `δ` has a Gram matrix of weighted norm
at most `e^{2 N δ}`. -/
theorem FewBodyGram.wnorm_gram_le (ω : SupportWeight (Site L)) (l : List (WGate L q)) {δ : ℝ}
    (h : ∀ e ∈ l, ω.wnorm (e.gate.op - 1) ≤ δ) :
    ω.wnorm ((wprod l)ᴴ * wprod l) ≤ Real.exp (2 * (l.length * δ)) := by
  have h1 : ω.wnorm (wprod l) ≤ Real.exp (l.length * δ) := by
    have h2 := Restoration.gprod_map_le (ω.matNorm q) (G := WGate.gate) (c := fun _ => δ) (l := l)
      fun e he => by
        have e1 : e.gate.op = (e.gate.op - 1) + 1 := by rw [sub_add_cancel]
        rw [e1]
        have h3 := h e he
        have h4 := (ω.matNorm q).add_le (e.gate.op - 1) 1
        have h5 := (ω.matNorm q).one_le
        have h6 := Real.add_one_le_exp δ
        rw [SupportWeight.matNorm_apply (A := e.gate.op - 1)] at h4
        linarith
    rwa [List.map_const', List.sum_replicate, nsmul_eq_mul] at h2
  calc ω.wnorm ((wprod l)ᴴ * wprod l) ≤ ω.wnorm (wprod l)ᴴ * ω.wnorm (wprod l) := ω.wnorm_mul_le _ _
    _ ≤ Real.exp (l.length * δ) * Real.exp (l.length * δ) := by
        rw [ω.wnorm_conjTranspose]
        exact mul_le_mul h1 h1 (ω.wnorm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Gram

/-! ### Large lengths -/

namespace FewBodyGram

theorem rpow_mul_rpow {x a b : ℝ} (hx : 0 < x) {c : ℝ} (h : a + b = c) : x ^ a * x ^ b = x ^ c := by
  rw [← Real.rpow_add hx, h]

/-- The number of sites in `2 x log x` cells of side `4 x^{1/8}`, Eq. (424). -/
theorem eventually_sites : ∀ᶠ x : ℝ in atTop,
    2 * (x * Real.log x) * (4 * x ^ (1 / 8 : ℝ) + 1) ^ 2 + 1 ≤ x ^ (4 / 3 : ℝ) := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 24)).eventually_ge_atTop 1201] with x hx1 hx2
  have hx0 : 0 < x := by linarith
  have h1 : Real.log x ≤ 24 * x ^ (1 / 24 : ℝ) := by
    have := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 24)
    linarith
  have h2 : 1 ≤ x ^ (1 / 8 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have h3 : (4 * x ^ (1 / 8 : ℝ) + 1) ^ 2 ≤ 25 * x ^ (1 / 4 : ℝ) := by
    rw [← rpow_mul_rpow hx0 (by norm_num : (1 / 8 : ℝ) + 1 / 8 = 1 / 4)]
    nlinarith
  have h4 : 1 ≤ x ^ (31 / 24 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have h5 : 0 ≤ Real.log x := Real.log_nonneg hx1
  calc 2 * (x * Real.log x) * (4 * x ^ (1 / 8 : ℝ) + 1) ^ 2 + 1
      ≤ 2 * (x * (24 * x ^ (1 / 24 : ℝ))) * (25 * x ^ (1 / 4 : ℝ)) + 1 := by gcongr
    _ = 1200 * (x ^ (1 : ℝ) * x ^ (1 / 24 : ℝ) * x ^ (1 / 4 : ℝ)) + 1 := by rw [Real.rpow_one]; ring
    _ = 1200 * x ^ (31 / 24 : ℝ) + 1 := by
        rw [rpow_mul_rpow hx0 (rfl : (1 : ℝ) + 1 / 24 = 1 + 1 / 24),
          rpow_mul_rpow hx0 (by norm_num : (1 : ℝ) + 1 / 24 + 1 / 4 = 31 / 24)]
    _ ≤ 1201 * x ^ (31 / 24 : ℝ) := by linarith
    _ ≤ x ^ (1 / 24 : ℝ) * x ^ (31 / 24 : ℝ) := mul_le_mul_of_nonneg_right hx2 (by linarith)
    _ = _ := rpow_mul_rpow hx0 (by norm_num)

/-- A polynomial number of gates of size `x^{-20}`. -/
theorem pow_four_mul_le {x : ℝ} (hx : 4 ≤ x) : x ^ 4 * x ^ (-20 : ℝ) ≤ 1 / 4 := by
  have hx0 : 0 < x := by linarith
  have h1 : x ^ (-20 : ℝ) = (x ^ 20)⁻¹ := by
    rw [Real.rpow_neg hx0.le]; congr 1; exact_mod_cast Real.rpow_natCast x 20
  rw [h1, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have h2 : (4 : ℝ) ≤ x ^ 16 := hx.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h3 : 0 ≤ x ^ 4 := by positivity
  calc x ^ 4 = 1 / 4 * (x ^ 4 * 4) := by ring
    _ ≤ 1 / 4 * (x ^ 4 * x ^ 16) := by gcongr
    _ = _ := by ring

theorem exp_half_lt_two : Real.exp (1 / 2) < 2 := by
  have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.exp_pos (1 / 2)
  nlinarith

/-- The fine cells of side `2 C (log x)²` and the frame are small compared with `x^{1/8}`. -/
theorem eventually_fine {C : ℝ} (hC : 0 ≤ C) : ∀ᶠ x : ℝ in atTop,
    x ^ (1 / 16 : ℝ) + 4 * (C * Real.log x ^ 2) + 6 < x ^ (1 / 8 : ℝ) := by
  filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop
    (by norm_num : (0 : ℝ) < 1 / 16)).eventually_gt_atTop (7 + 4096 * C)] with x hx1 hx2
  have hx0 : 0 < x := by linarith
  have h1 : Real.log x ≤ 32 * x ^ (1 / 32 : ℝ) := by
    have := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 32)
    linarith
  have h2 : Real.log x ^ 2 ≤ 1024 * x ^ (1 / 16 : ℝ) := by
    rw [← rpow_mul_rpow hx0 (by norm_num : (1 / 32 : ℝ) + 1 / 32 = 1 / 16)]
    calc Real.log x ^ 2 ≤ (32 * x ^ (1 / 32 : ℝ)) ^ 2 := pow_le_pow_left₀ (Real.log_nonneg hx1) h1 2
      _ = _ := by ring
  have h3 : 1 ≤ x ^ (1 / 16 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have h4 := mul_le_mul_of_nonneg_left h2 hC
  rw [← rpow_mul_rpow hx0 (by norm_num : (1 / 16 : ℝ) + 1 / 16 = 1 / 8)]
  nlinarith

/-- Constant factors are absorbed by a power. -/
theorem eventually_short (K : ℝ) : ∀ᶠ x : ℝ in atTop, K * x ^ (-100 : ℝ) ≤ x ^ (-20 : ℝ) := by
  filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop
    (by norm_num : (0 : ℝ) < 80)).eventually_ge_atTop K] with x hx1 hx2
  have hx0 : 0 < x := by linarith
  calc K * x ^ (-100 : ℝ) ≤ x ^ (80 : ℝ) * x ^ (-100 : ℝ) :=
        mul_le_mul_of_nonneg_right hx2 (Real.rpow_nonneg hx0.le _)
    _ = _ := rpow_mul_rpow hx0 (by norm_num)

/-- A power wins over a logarithm. -/
theorem eventually_long {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, 20 * Real.log x ≤ a * x ^ (1 / 8 : ℝ) := by
  filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop
    (by norm_num : (0 : ℝ) < 1 / 16)).eventually_ge_atTop (320 / a)] with x hx1 hx2
  have hx0 : 0 < x := by linarith
  have h1 : Real.log x ≤ 16 * x ^ (1 / 16 : ℝ) := by
    have := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 16)
    linarith
  have h2 : 320 ≤ a * x ^ (1 / 16 : ℝ) := by rwa [div_le_iff₀' ha] at hx2
  have h3 : 0 ≤ x ^ (1 / 16 : ℝ) := Real.rpow_nonneg hx0.le _
  calc 20 * Real.log x ≤ 320 * x ^ (1 / 16 : ℝ) := by linarith
    _ ≤ a * x ^ (1 / 16 : ℝ) * x ^ (1 / 16 : ℝ) := mul_le_mul_of_nonneg_right h2 h3
    _ = _ := by rw [mul_assoc, rpow_mul_rpow hx0 (by norm_num : (1 / 16 : ℝ) + 1 / 16 = 1 / 8)]

end FewBodyGram

/-! ### Eq. (423) -/

/-- **Eqs. (423) and (424).** Let `X` be large and cut the torus into cells of side between `X^{1/8}` and
`4 X^{1/8}`. A list of at most `X^4` gates, whose deviations have size at most `X^{-20}` in the norm that
charges `e` for every cell, has a Gram matrix within `e^{-X log X}` of a sum of operators on at most
`X^{4/3}` sites, with sum of norms at most `4`. -/
theorem fewBody_gram : ∃ X₀ : ℕ, ∀ {L q : ℕ} [NeZero L] {X n : ℕ}, X₀ ≤ X →
    (X : ℝ) ^ (1 / 8 : ℝ) ≤ (L / n : ℕ) → ((L / n : ℕ) : ℝ) ≤ 4 * (X : ℝ) ^ (1 / 8 : ℝ) →
    ∀ l : List (WGate L q), l.length ≤ X ^ 4 →
      (∀ e ∈ l, (cellWeight (tileCell L n) (zero_le_one : (0 : ℝ) ≤ 1)).wnorm (e.gate.op - 1) +
        (cellWeight (tileCell L n) (zero_le_one : (0 : ℝ) ≤ 1)).wnorm (e.gate.inv - 1) ≤
          (X : ℝ) ^ (-20 : ℝ)) →
      FewBody ((wprod l)ᴴ * wprod l) ⌊(X : ℝ) ^ (4 / 3 : ℝ)⌋₊ 4 (Real.exp (-(X : ℝ) * Real.log X)) := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually FewBodyGram.eventually_sites)
  refine ⟨max X₀ 4, ?_⟩
  intro L q _ X n hX h1 h2 l hl hsize
  have hX4 : (4 : ℝ) ≤ X := by exact_mod_cast (le_max_right X₀ 4).trans hX
  have hsites := hX₀ X ((le_max_left X₀ 4).trans hX)
  have hn : 1 ≤ n := by
    have h3 : (1 : ℝ) ≤ (L / n : ℕ) := (Real.one_le_rpow (by linarith) (by norm_num)).trans h1
    have h4 : 1 ≤ L / n := by exact_mod_cast h3
    exact (Nat.div_pos_iff.mp h4).1
  have hlog : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  -- the weighted norm is below two
  have hw : (cellWeight (tileCell L n) (zero_lt_one : (0 : ℝ) < 1).le).wnorm ((wprod l)ᴴ * wprod l) < 2 := by
    refine (FewBodyGram.wnorm_gram_le _ l (δ := (X : ℝ) ^ (-20 : ℝ)) fun e he => ?_).trans_lt ?_
    · have h3 := (cellWeight (tileCell L n) (zero_le_one : (0 : ℝ) ≤ 1)).wnorm_nonneg (e.gate.inv - 1)
      linarith [hsize e he]
    · refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) FewBodyGram.exp_half_lt_two
      have h3 : (l.length : ℝ) ≤ (X : ℝ) ^ 4 := by exact_mod_cast hl
      have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ X) (-20))
      linarith [FewBodyGram.pow_four_mul_le hX4]
  -- cut at `2 X log X` cells
  have h3 := fewBody_of_wnorm_lt hn zero_lt_one hw (Λ := 2 * (X * Real.log X))
    (v := ⌊(X : ℝ) ^ (4 / 3 : ℝ)⌋₊) (by
      have h4 := Nat.lt_floor_add_one ((X : ℝ) ^ (4 / 3 : ℝ))
      have h5 : 2 * (X * Real.log X) * (((L / n : ℕ) : ℝ) + 1) ^ 2 ≤
          2 * (X * Real.log X) * (4 * (X : ℝ) ^ (1 / 8 : ℝ) + 1) ^ 2 := by gcongr
      linarith)
  refine FewBodyGram.fewBody_mono h3 le_rfl (by norm_num) ?_
  have h4 : 2 ≤ Real.exp (X * Real.log X) := by
    have h5 := Real.add_one_le_exp ((X : ℝ) * Real.log X)
    nlinarith
  calc 2 * Real.exp (-(1 * (2 * (X * Real.log X))))
      ≤ Real.exp (X * Real.log X) * Real.exp (-(1 * (2 * (X * Real.log X)))) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-! ### Assembly -/

section Assembly
variable {L q : ℕ} [NeZero L] {C c : ℝ} {X : ℕ} {l : List (WGate L q)}

/-- The bounds of Eq. (422) are monotone in the rate. -/
theorem FewBodyGram.preWeakForm_mono {c' : ℝ} (h : PreWeakForm C c X l) (hc : c' ≤ c) :
    PreWeakForm C c' X l where
  len_pos := h.len_pos
  len_le := h.len_le
  near := h.near
  size_short := h.size_short
  size_long e he hX := (h.size_long e he hX).trans (Real.exp_le_exp.mpr (by
    have h1 := Real.log_natCast_nonneg X
    have h2 : (0 : ℝ) ≤ e.len := Nat.cast_nonneg _
    gcongr))
  cone_subset := h.cone_subset
  cone_reverse_subset := h.cone_reverse_subset
  count := h.count

/-- A short gate in the norm that charges `e` for every cell of side at least `X^{1/8}`. -/
theorem FewBodyGram.wnorm_short_le (hC : 0 ≤ C) (h : PreWeakForm C c X l) {e : WGate L q} (he : e ∈ l)
    (hs : (e.len : ℝ) < (X : ℝ) ^ (1 / 8 : ℝ)) {n : ℕ} (hside : (X : ℝ) ^ (1 / 8 : ℝ) ≤ (L / n : ℕ)) :
    (cellWeight (tileCell L n) (zero_le_one : (0 : ℝ) ≤ 1)).wnorm (e.gate.op - 1) +
        (cellWeight (tileCell L n) (zero_le_one : (0 : ℝ) ≤ 1)).wnorm (e.gate.inv - 1) ≤
      Real.exp (9 * (1 + 2 * C) ^ 2) * (X : ℝ) ^ (-100 : ℝ) := by
  have h0 : (0 : ℝ) < (L / n : ℕ) := ((Nat.cast_nonneg _).trans_lt hs).trans_le hside
  have hρ : 1 ≤ L / n := by exact_mod_cast h0
  have hn : 1 ≤ n := (Nat.div_pos_iff.mp hρ).1
  set d := ⌊2 * C * (L / n : ℕ)⌋₊ with hd
  have hd0 : (d : ℝ) ≤ 2 * C * (L / n : ℕ) := Nat.floor_le (by positivity)
  have hdiam : DiamLE e.gate.supp d := by
    intro x hx y hy
    refine Nat.le_floor ?_
    have h1 := h.near e he x hx
    have h2 := h.near e he y hy
    have h3 : (Site.dist x y : ℝ) ≤ Site.dist e.center x + Site.dist e.center y := by
      have h4 := Site.dist_triangle x e.center y
      rw [Site.dist_comm x e.center] at h4
      exact_mod_cast h4
    have h5 : C * e.len ≤ C * (L / n : ℕ) := mul_le_mul_of_nonneg_left (hs.le.trans hside) hC
    linarith
  have key : ∀ A : Op (Site L) q, SupportedOn e.gate.supp A →
      (cellWeight (tileCell L n) (zero_le_one : (0 : ℝ) ≤ 1)).wnorm A ≤
        Real.exp (9 * (1 + 2 * C) ^ 2) * ‖A‖ := by
    intro A hA
    refine (wnorm_le_of_diamLE hn hρ zero_le_one hdiam hA).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
    have h1 : ((d / (L / n) : ℕ) : ℝ) ≤ 2 * C := Nat.cast_div_le.trans ((div_le_iff₀ h0).mpr hd0)
    push_cast
    rw [one_mul]
    push_cast at h1
    gcongr
  have h1 := key _ (e.gate.supp_op.sub (SupportedOn.one _))
  have h2 := key _ (e.gate.supp_inv.sub (SupportedOn.one _))
  calc _ ≤ Real.exp (9 * (1 + 2 * C) ^ 2) * e.gate.size := by rw [Gate.size, mul_add]; exact add_le_add h1 h2
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.size_short e he hs) (Real.exp_pos _).le

end Assembly

/-- **Eq. (423) for all local sublists of a branch.** Let the weak part `l` of a branch satisfy the bounds of
Eq. (422), and let every gate of length at least `X^{1/8}` be a thermal gate of the list of Proposition 5,
conjugated by a unitary frame of radius at most `X^{1/16}`. The lengths of the thermal gates are at most
`X²` and at least the declared lengths, up to the factor `C`. Then the Gram matrices of all sublists with at
most `X^4` gates have the approximation of Eq. (423). The threshold `C₀` depends only on the range and on
the ratio of lengths. -/
theorem weakForm_of_framed (r₀ M : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {C c : ℝ}, 1 ≤ C → 0 < c → ∃ X₀ : ℕ,
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ {X : ℕ}, X₀ ≤ X → X ≤ L → ∀ {l : List (WGate L q)},
      PreWeakForm C c X l →
      (∀ e ∈ l, (e.len : ℝ) < (X : ℝ) ^ (1 / 8 : ℝ) ∨
        ∃ (ρ j : ℕ) (g : Gate (Site L) q), (ρ : ℝ) ≤ (X : ℝ) ^ (1 / 16 : ℝ) ∧ IsFramed ρ e.gate g ∧
          j < G.p ∧ g ∈ (G.lengthLayers H j).flatten ∧ G.len j ≤ X ^ 2 ∧ (e.len : ℝ) ≤ C * G.len j) →
      WeakForm C (min c 1) X l := by
  obtain ⟨C₀, C₁, c₁, hC₀, hC₁, hc₁, hgate⟩ := wnorm_thermal_gate_le r₀ M (κ := 9) (by norm_num)
  refine ⟨C₀, hC₀, fun {C c} hC hc => ?_⟩
  obtain ⟨X₁, hgram⟩ := fewBody_gram
  have hev : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧
      x ^ (1 / 16 : ℝ) + 4 * (C₁ * Real.log x ^ 2) + 6 < x ^ (1 / 8 : ℝ) ∧
      Real.exp (9 * (1 + 2 * C) ^ 2) * x ^ (-100 : ℝ) ≤ x ^ (-20 : ℝ) ∧
      20 * Real.log x ≤ c₁ / C * x ^ (1 / 8 : ℝ) :=
    (eventually_ge_atTop 1).and ((FewBodyGram.eventually_fine (by linarith)).and
      ((FewBodyGram.eventually_short _).and (FewBodyGram.eventually_long (div_pos hc₁ (by linarith)))))
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨max X₁ X₂, ?_⟩
  intro L q _ b H G hGM hs X hX hXL l hl hframe
  obtain ⟨hX1, hfine, hshort, hlong⟩ := hX₂ X ((le_max_right X₁ X₂).trans hX)
  have hX0 : (0 : ℝ) < X := by linarith
  set y : ℝ := (X : ℝ) ^ (1 / 8 : ℝ) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hX1 (by norm_num)
  have hyX : y ≤ X := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 8 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at h1
  have hlog2 : 0 ≤ C₁ * Real.log X ^ 2 := by positivity
  have hρ0 : 0 ≤ (X : ℝ) ^ (1 / 16 : ℝ) := Real.rpow_nonneg hX0.le _
  -- the coarse cells
  obtain ⟨n', hn', -, hw1, hw2⟩ := exists_arc_number (L := L) (w := ⌈y⌉₊)
    (Nat.one_le_ceil_iff.mpr (by linarith)) ((Nat.ceil_le.mpr hyX).trans hXL)
  have hside1 : y ≤ (L / n' : ℕ) := (Nat.le_ceil y).trans (by exact_mod_cast hw1)
  have hside2 : ((L / n' : ℕ) : ℝ) ≤ 4 * y := by
    have h1 : ((L / n' : ℕ) : ℝ) + 1 ≤ 2 * ⌈y⌉₊ := by exact_mod_cast hw2
    have h2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ y)
    linarith
  -- the fine cells
  set w := ⌈C₁ * Real.log X ^ 2⌉₊ + 1 with hw
  have hwr : (w : ℝ) < C₁ * Real.log X ^ 2 + 2 := by
    have h1 := Nat.ceil_lt_add_one hlog2
    rw [hw]; push_cast; linarith
  have hwL : w ≤ L := by
    have h1 : (w : ℝ) ≤ X := by linarith
    exact (by exact_mod_cast h1 : w ≤ X).trans hXL
  obtain ⟨n, hn, -, hv1, hv2⟩ := exists_arc_number (L := L) (w := w) (Nat.succ_pos _) hwL
  have hside3 : C₁ * Real.log X ^ 2 ≤ (L / n : ℕ) := by
    refine (Nat.le_ceil _).trans ?_
    have h1 : ((w : ℕ) : ℝ) ≤ (L / n : ℕ) := by exact_mod_cast hv1
    rw [hw] at h1; push_cast at h1 ⊢; linarith
  have hside4 : ((L / n : ℕ) : ℝ) + 1 ≤ 2 * w := by exact_mod_cast hv2
  refine { toPreWeakForm := FewBodyGram.preWeakForm_mono hl (min_le_left c 1), few := ?_ }
  intro l' hl' hlen
  have key : ∀ e ∈ l', (cellWeight (tileCell L n') (zero_le_one : (0 : ℝ) ≤ 1)).wnorm (e.gate.op - 1) +
      (cellWeight (tileCell L n') (zero_le_one : (0 : ℝ) ≤ 1)).wnorm (e.gate.inv - 1) ≤
        (X : ℝ) ^ (-20 : ℝ) := by
    intro e he
    have he' := hl'.subset he
    have hshort' : (e.len : ℝ) < y → _ := fun h1 =>
      (FewBodyGram.wnorm_short_le (by linarith) hl he' h1 hside1).trans hshort
    rcases lt_or_ge (e.len : ℝ) y with h1 | h1
    · exact hshort' h1
    rcases hframe e he' with h2 | ⟨ρ, j, g, hρ, hf, hj, hg, hjX, hlen'⟩
    · exact hshort' h2
    have hfit : ρ + 2 * (L / n) < L / n' := by
      have h2 : (ρ : ℝ) + 2 * (L / n : ℕ) < (L / n' : ℕ) := by linarith
      exact_mod_cast h2
    obtain ⟨h3, h4⟩ := hf.wnorm_le hn hfit (by norm_num : (0 : ℝ) ≤ 9) zero_le_one (by norm_num)
    have h2 := hgate H G hGM hs (X := X) hj (by exact_mod_cast hjX) hside3 g hg
    refine (add_le_add h3 h4).trans (h2.trans ?_)
    -- the exponent of a long gate
    rw [Real.rpow_def_of_pos hX0]
    refine Real.exp_le_exp.mpr ?_
    have hr0 : (0 : ℝ) < G.len j := by exact_mod_cast G.len_pos j
    have hb : 0 ≤ b := Restoration.strength_nonneg H
    have hlr : 1 ≤ Real.log (G.len j) := by
      have h5 : Real.log G.s ≤ Real.log (G.len j) := Real.log_le_log (by exact_mod_cast G.s_pos)
        (by exact_mod_cast G.s_le_len j)
      nlinarith
    have h5 : c₁ / C * y ≤ c₁ * (G.len j * Real.log (G.len j)) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      have h6 : (G.len j : ℝ) ≤ G.len j * Real.log (G.len j) := le_mul_of_one_le_right hr0.le hlr
      have h7 : y ≤ G.len j * Real.log (G.len j) * C := by nlinarith
      calc c₁ * y ≤ c₁ * (G.len j * Real.log (G.len j) * C) := mul_le_mul_of_nonneg_left h7 hc₁.le
        _ = _ := by ring
    linarith
  refine FewBodyGram.fewBody_mono (hgram ((le_max_left X₁ X₂).trans hX) hside1 hside2 l' hlen key) le_rfl
    le_rfl (Real.exp_le_exp.mpr ?_)
  have h1 : min c 1 * (X * Real.log X) ≤ 1 * (X * Real.log X) :=
    mul_le_mul_of_nonneg_right (min_le_right c 1) (mul_nonneg hX0.le (Real.log_natCast_nonneg X))
  linarith

end GibbsDepth
