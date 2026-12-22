import GibbsDepth.MeshAmplitude
import GibbsDepth.BandGeometry
import GibbsDepth.LineLists
import GibbsDepth.LinkedAmplitude

/-!
# The transport of changes to the output, for both passes on the mesh (Section 11.4)

In one pass of the assembly a change `F` at the cut `i` is moved to the output by the similarity with
`X = (∏ u)† (∏ T) (R_O ∏ R_in)`, see `Assembly.frame`. This file bounds the support and the norm of `X F X⁻¹`
for the two passes of `MeshAmplitude.lean`, and it gives the cones with all their geometric properties. The
operations `T i` are arbitrary gates on the zones with a given logarithmic cost.

**The calculus.** `Moves X W W' K` says that the similarity by `X` moves operators on `W` to operators on `W'`
at the cost `K`. This is the field `CutPass.transport`.
* `Moves.mul`: the factors of a product act one after another.
* `Moves.of_list`: a list of gates, `Moves.of_unitary_list`: unitary gates, `Moves.of_root`: a Gibbs root, of
  which only the terms near `W` matter, `Moves.of_cprod`: commuting gates on disjoint regions.
* `Moves.inter`: if `X` acts in `U`, then so do the operators that are moved.
* `Moves.frame`: the frame of a pass, from the transport through the amplitude after the cuts.

**The first pass**, the disks and the oriented base amplitude `L = U† S V~`.
* `OrientedBase.exists_moves_tiltAmp`: the similarity by `L` moves every set by `G.zw = O(s)`, and it costs
  `O(1 + b)` for every site that is reached.
* `MeshData.dRO_mul_dRin`, `family_eq_tiltAmp`: the amplitude after the cuts.
* `MeshData.exists_disk_transport`: the transport. The zones are any sets near the boundaries of the disks,
  for instance `A.rim v w` or `A.bandW v`. The cone of the zone `Z` is `thicken Z G.zw`.
  `exists_disk_transport_pow` has the cost `m³`. `MeshData.disk_cones` contains the geometric fields, with one
  color.

**The second pass**, the corridors and the replaced amplitude for a set `exc` and configurations `ξ`.
* `MeshData.corrCone exc e`: the cone of the edge `e`. The fields and the terms between the designated lines
  are one exact root for every opened disk, so a change at a corridor reaches the two disks at its ends. From
  there it reaches the operations `T e'` at the other edges of these two disks. So the cone contains the two
  disks and the bands of all tested edges that have a common end with `e`, and the cones of two edges that are
  joined by a tested edge intersect.
* `MeshTransport.edgeColor`: a coloring of the edges with `163` colors for every mesh. Different edges of one
  color are at distance at least `5`, which is more than the size of the cones.
* `SeamScales.exists_moves_amp`: the transport through a replaced amplitude after any deletions.
* `SeamScales.cRO_mul_cRin`: the amplitude after the cuts.
* `SeamScales.exists_corridor_transport`: the transport. The cost is `K (1 + b) m²`, four times the number
  `4 A.K` of arcs of a disk times the bound for the fields, and `16` times the cost of one operation `T`.
  `exists_corridor_transport_pow` has a power of `m`. `SeamScales.corridor_cones` contains the geometric
  fields.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

open OrientedBase Schedule LineLists Assembly

/-! ### The calculus of transport -/

/-- **The transport of changes.** The similarity by `X` moves the operators on `W` to operators on `W'`, and
it increases the norm at most by the factor `e^K`. For the frame of a pass this is the field
`CutPass.transport`. -/
def Moves {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (X : Op V q) (W W' : Finset V) (K : ℝ) : Prop :=
  ∀ F : Op V q, SupportedOn W F → SupportedOn W' (X * F * X⁻¹) ∧ ‖X * F * X⁻¹‖ ≤ Real.exp K * ‖F‖

namespace Moves
variable {V ι I : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {X Y : Op V q} {W W₁ W₂ W' W₁' : Finset V}
  {K K' : ℝ}

theorem mono (h : Moves X W W' K) (hW : W₁ ⊆ W) (hW' : W' ⊆ W₁') (hK : K ≤ K') : Moves X W₁ W₁' K' :=
  fun F hF => by
    obtain ⟨h₁, h₂⟩ := h F (hF.mono hW)
    exact ⟨h₁.mono hW', h₂.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hK) (norm_nonneg F))⟩

/-- The factors of a product act one after another, the last one first. -/
theorem mul (hX : Moves X W₁ W₂ K') (hY : Moves Y W W₁ K) : Moves (X * Y) W W₂ (K + K') := fun F hF => by
  obtain ⟨h₁, h₂⟩ := hY F hF
  obtain ⟨h₃, h₄⟩ := hX _ h₁
  have e : X * Y * F * (X * Y)⁻¹ = X * (Y * F * Y⁻¹) * X⁻¹ := by
    rw [Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
  have h₅ : Real.exp K' * ‖Y * F * Y⁻¹‖ ≤ Real.exp (K + K') * ‖F‖ := by
    calc Real.exp K' * ‖Y * F * Y⁻¹‖ ≤ Real.exp K' * (Real.exp K * ‖F‖) :=
          mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le
      _ = Real.exp (K + K') * ‖F‖ := by rw [Real.exp_add]; ring
  rw [e]
  exact ⟨h₃, h₄.trans h₅⟩

/-- If `X` acts in `U`, then so do the operators that are moved. -/
theorem inter (h : Moves X W W' K) {U : Finset V} (hX : SupportedOn U X) (hu : IsUnit X) (hW : W ⊆ U) :
    Moves X W (W' ∩ U) K := fun F hF => by
  obtain ⟨h₁, h₂⟩ := h F hF
  have h₃ : X * X⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu)
  exact ⟨h₁.inter ((hX.mul (hF.mono hW)).mul (hX.of_mul_eq_one h₃)), h₂⟩

/-- **A list of gates.** The gates are read from the last one, their supports lie in the sets `S i`, and only
the gates near the reached set enter the cost. -/
theorem of_list {l : List ι} {g : ι → Gate V q} {S : ι → Finset V} (hS : ∀ i ∈ l, (g i).supp ⊆ S i)
    {c : ι → ℝ} (hc : ∀ i ∈ l, (g i).CostLE (c i)) (hc₀ : ∀ i ∈ l, 0 ≤ c i)
    (hW : reachOf S l.reverse W ⊆ W') (hK : 2 * costOn S c l W' ≤ K) :
    Moves (gprod (l.map g)) W W' K := fun F hF => by
  rw [inv_gprod]
  constructor
  · refine (supportedOn_conj_reverse (l.map g) hF).mono (Subset.trans ?_ hW)
    rw [← List.map_reverse]
    exact cone_map_subset (fun i hi => hS i (List.mem_reverse.mp hi)) W
  · have hm : ∀ i ∈ reachedRev S (fun _ => False) l W, i ∈ l := fun i hi =>
      (reachedRev_sublist S (fun _ => False) l W).subset hi
    refine (norm_conj_reachedRev_le (S := S) (D := fun _ => False) (G := g) (G' := g) (c := c) (c' := c) hF hS
      hS (fun _ _ _ => rfl) (fun i hi => hc i (hm i hi)) fun i hi => hc i (hm i hi)).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_trans ?_ hK)) (norm_nonneg F)
    -- the hit gates are among the gates near the reached set
    have h₁ : ((reachedRev S (fun _ => False) l W).map c).sum ≤ costOn S c l W' := by
      rw [← costOn_reverse, reachedRev, List.map_reverse, List.sum_reverse]
      refine List.Sublist.sum_le_sum (List.Sublist.map c ?_) fun x hx => ?_
      · have h₂ := reached_sublist_filter (S := S) (D := fun _ => False) (l := l.reverse) hW
        simpa only [false_or] using h₂
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        exact hc₀ i (List.mem_reverse.mp (List.mem_filter.mp hi).1)
    rw [List.sum_map_add]
    linarith

/-- **A list of unitary gates in the other direction**, as for the left factor of an amplitude. -/
theorem of_unitary_list {l : List ι} {g : ι → Gate V q} {S : ι → Finset V} (hS : ∀ i ∈ l, (g i).supp ⊆ S i)
    (hu : ∀ i ∈ l, (g i).IsUnitary) (hW : reachOf S l W ⊆ W') : Moves (ginv (l.map g)) W W' 0 := by
  have e : ginv (l.map g) = gprod (l.reverse.map fun i => (g i).symm) := by
    rw [gprod_map_symm, List.reverse_reverse]
  rw [e]
  refine of_list (S := S) (c := fun _ => 0) (fun i hi => hS i (List.mem_reverse.mp hi))
    (fun i hi => (hu i (List.mem_reverse.mp hi)).symm.costLE le_rfl) (fun _ _ => le_rfl)
    (by rwa [List.reverse_reverse]) (le_of_eq ?_)
  rw [costOn, List.map_const', List.sum_replicate, smul_zero, mul_zero]

/-- **A Gibbs root.** If every nonzero term lies in `W` or does not meet it, only the terms in `W` matter. -/
theorem of_root {s : Finset ι} {k : ι → Op V q} {S : ι → Finset V} (hk : ∀ i ∈ s, SupportedOn (S i) (k i))
    (h : ∀ i ∈ s, k i ≠ 0 → S i ⊆ W ∨ Disjoint (S i) W)
    (hK : 2 * ∑ i ∈ s with ¬ Disjoint (S i) W, ‖k i‖ ≤ K) : Moves (gibbsRoot (∑ i ∈ s, k i)) W W K := by
  classical
  set A := ∑ i ∈ s with ¬ Disjoint (S i) W, k i with hA
  set B := ∑ i ∈ s with ¬ ¬ Disjoint (S i) W, k i with hB
  have hAs : SupportedOn W A := SupportedOn.sum fun i hi => by
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hi
    by_cases h₀ : k i = 0
    · rw [h₀]; exact supportedOn_zero _
    · exact (hk i h₁).mono ((h i h₁ h₀).resolve_right h₂)
  have hBs : SupportedOn Wᶜ B := SupportedOn.sum fun i hi => by
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hi
    exact (hk i h₁).mono (subset_compl_iff_disjoint_right.mpr (not_not.mp h₂))
  have e : ∑ i ∈ s, k i = B + A := by
    rw [hA, hB, add_comm]; exact (sum_filter_add_sum_filter_not s _ _).symm
  rw [e, Restoration.gibbsRoot_add (hBs.commute hAs disjoint_compl_left)]
  have h₁ : Moves (gibbsRoot A) W W K := by
    have h₂ := of_list (l := [()]) (g := fun _ => Restoration.rootGate W A hAs) (S := fun _ => W) (W := W)
      (W' := W) (c := fun _ => ‖A‖) (K := K) (fun _ _ => Subset.rfl)
      (fun _ _ => Restoration.rootGate_costLE _ _ _) (fun _ _ => norm_nonneg A)
      (reachOf_subset_of_closed Subset.rfl fun _ _ _ => Subset.rfl) ?_
    · simpa [gprod] using h₂
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ zero_le_two) hK
      refine le_trans ?_ (norm_sum_le _ _)
      rw [← hA, costOn]
      refine (List.Sublist.sum_le_sum (List.filter_sublist.map _) fun x hx => ?_).trans_eq
        (by rw [List.map_singleton, List.sum_singleton])
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx
      exact norm_nonneg A
  have h₂ : Moves (gibbsRoot B) W W 0 := by
    have h₃ := of_list (l := [()]) (g := fun _ => Restoration.rootGate Wᶜ B hBs) (S := fun _ => Wᶜ) (W := W)
      (W' := W) (c := fun _ => ‖B‖) (K := 0) (fun _ _ => Subset.rfl)
      (fun _ _ => Restoration.rootGate_costLE _ _ _) (fun _ _ => norm_nonneg B)
      (reachOf_subset_of_closed Subset.rfl fun _ _ h => absurd disjoint_compl_left h) (le_of_eq ?_)
    · simpa [gprod] using h₃
    · rw [costOn, List.filter_cons_of_neg (by simpa using disjoint_compl_left)]
      simp
  simpa using h₂.mul h₁

/-- **Commuting gates with disjoint supports.** At most `n` of the regions `Z i` meet `W`. -/
theorem of_cprod [Fintype I] {Z : I → Finset V} (hZ : ∀ i j, i ≠ j → Disjoint (Z i) (Z j)) {f : I → Op V q}
    (hf : ∀ i, SupportedOn (Z i) (f i)) {g : I → Op V q} (hfg : ∀ i, f i * g i = 1) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc : ∀ i, ‖f i‖ ≤ Real.exp c ∧ ‖g i‖ ≤ Real.exp c) {s : Finset I} (hs : ∀ i, ¬ Disjoint (Z i) W → i ∈ s)
    {n : ℕ} (hn : #s ≤ n) : Moves (cprod univ f) W (W ∪ s.biUnion Z) (2 * (n * c)) := by
  classical
  let G : I → Gate V q := fun i => Gate.ofMulEqOne (Z i) (f i) (g i) (hf i) (hfg i)
  have e : cprod univ f = gprod ((univ : Finset I).toList.map G) := by
    rw [gprod, List.map_map]; rfl
  rw [e]
  have hmeet : ∀ i, ¬ Disjoint (Z i) (W ∪ s.biUnion Z) → i ∈ s := fun i hi => by
    by_contra his
    refine hi (disjoint_union_right.mpr ⟨?_, (disjoint_biUnion_right _ _ _).mpr fun j hj =>
      hZ i j fun h => his (h ▸ hj)⟩)
    by_contra h
    exact his (hs i h)
  refine of_list (S := Z) (c := fun _ => c) (fun _ _ => Subset.rfl) (fun i _ => hc i) (fun _ _ => hc₀)
    (reachOf_subset_of_closed subset_union_left fun i _ h =>
      (subset_biUnion_of_mem Z (hmeet i h)).trans subset_union_right)
    (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rw [costOn, List.map_const', List.sum_replicate, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_trans ?_ hn)) hc₀
  have h₁ : ((univ : Finset I).toList.filter fun i =>
      decide (¬ Disjoint (Z i) (W ∪ s.biUnion Z))).toFinset ⊆ s := fun i hi => by
    have h₂ := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
    exact hmeet i (of_decide_eq_true h₂)
  rw [← List.toFinset_card_of_nodup ((univ : Finset I).nodup_toList.filter _)]
  exact card_le_card h₁

/-- **The frame of a pass.** The amplitude after the cuts is `R_O ∏ R_in`. The operations `T i` and the
rotations `u i` act on the disjoint zones, and at most `n` of the zones meet the region that is reached
through the amplitude. -/
theorem frame [Fintype I] {zone : I → Finset V} (hZ : ∀ i j, i ≠ j → Disjoint (zone i) (zone j))
    {u : I → Op V q} (hu : ∀ i, SupportedOn (zone i) (u i)) (hu' : ∀ i, u i ∈ unitary (Op V q))
    {T : I → Gate V q} (hT : ∀ i, (T i).supp ⊆ zone i) {Λ : ℝ} (hΛ : 0 ≤ Λ) (hTc : ∀ i, (T i).CostLE Λ)
    {RO : Op V q} {Rin : I → Op V q} (hA : Moves (RO * cprod univ Rin) W W' K) {s : Finset I}
    (hs : ∀ i, ¬ Disjoint (zone i) W' → i ∈ s) {n : ℕ} (hn : #s ≤ n) :
    Moves (Assembly.frame u (fun i => (T i).op) RO Rin) W (W' ∪ s.biUnion zone) (K + 2 * (n * Λ)) := by
  classical
  have hu₁ : ∀ i, SupportedOn (zone i) (u i)ᴴ := fun i => (hu i).conjTranspose
  have hT₁ : ∀ i, SupportedOn (zone i) (T i).op := fun i => (T i).supp_op.mono (hT i)
  have e : (cprod univ u)ᴴ * cprod univ (fun i => (T i).op) = cprod univ fun i => (u i)ᴴ * (T i).op := by
    rw [conjTranspose_cprod (commute_of_supp hZ hu hu), cprod_mul (commute_of_supp hZ hu₁ hu₁)
      (commute_of_supp hZ hT₁ hT₁) (commute_of_supp hZ hu₁ hT₁)]
  rw [Assembly.frame, e]
  refine (of_cprod hZ (fun i => (hu₁ i).mul (hT₁ i)) (g := fun i => (T i).inv * u i) (fun i => ?_) hΛ
    (fun i => ?_) hs hn).mul hA
  · calc (u i)ᴴ * (T i).op * ((T i).inv * u i) = (u i)ᴴ * ((T i).op * (T i).inv) * u i := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [(T i).op_inv, Matrix.mul_one]
          exact Unitary.star_mul_self_of_mem (hu' i)
  · constructor
    · exact (CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hu' i))).trans_le (hTc i).1
    · exact (CStarRing.norm_mul_mem_unitary _ (hu' i)).trans_le (hTc i).2

end Moves

/-! ### The oriented base amplitude -/

namespace MeshTransport

section Base
variable {L r₀ q : ℕ} [NeZero L] {b : ℝ}

/-- Every cell has at least `s` sites. -/
theorem card_cells_mul_le (G : Scales L r₀) (W : Finset (Site L)) :
    #(W.image (G.idx 0)) * G.s ≤ #(thicken W (2 * G.side 0)) := by
  classical
  have h₁ : ∀ k ∈ W.image (G.idx 0), G.s ≤ #(tile L (G.num 0) k) := fun k hk => by
    obtain ⟨x, -, rfl⟩ := mem_image.mp hk
    have h₂ := le_card_tile (L := L) (G.num_pos 0) (tileIdx_mem (G.num_pos 0) x)
    have h₃ := G.s_le_side 0
    refine le_trans ?_ h₂
    calc G.s ≤ G.side 0 * 1 := by omega
      _ ≤ G.side 0 * G.side 0 := Nat.mul_le_mul_left _ (G.side_pos 0)
      _ = (L / G.num 0) ^ 2 := by rw [sq]; rfl
  calc #(W.image (G.idx 0)) * G.s ≤ ∑ k ∈ W.image (G.idx 0), #(tile L (G.num 0) k) := by
        rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ h₁
    _ = #((W.image (G.idx 0)).biUnion (tile L (G.num 0))) :=
        (card_biUnion fun i _ j _ h => disjoint_tile h).symm
    _ ≤ _ := card_le_card fun y hy => by
        obtain ⟨k, hk, hy⟩ := mem_biUnion.mp hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
        exact mem_thicken.mpr ⟨x, hx, G.dist_le_of_idx_eq (mem_tile.mp hy)⟩

/-- The terms that meet a set have total norm at most `b` for every site. -/
theorem sum_meet_le (H : Interaction L q r₀ b) (s : Finset (Finset (Site L))) (W : Finset (Site L)) :
    ∑ Z ∈ s with ¬ Disjoint Z W, ‖H.term Z‖ ≤ #W * b := by
  classical
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Z hZ => mem_filter.mpr ⟨mem_univ Z, ?_⟩)
    fun _ _ _ => norm_nonneg _) (EvoAux.sum_touching_le (J := univ) (w := fun Z => ‖H.term Z‖) (S := id)
      (X := W) (b := b) (fun _ _ => norm_nonneg _) fun x _ => H.strength x)
  exact not_disjoint_iff_nonempty_inter.mp (mem_filter.mp hZ).2

end Base

end MeshTransport

open MeshTransport in
/-- **The transport through the oriented base amplitude.** The similarity by `L(H) = U† S V~` moves the
operators on `W` to operators on the neighborhood of `W` of radius `O(s)`. The right gates, the roots of the
cells and the left gates are reached one after another. The logarithm of the norm is at most `K (1 + b)` for
every site of this neighborhood. -/
theorem OrientedBase.exists_moves_tiltAmp (r₀ M : ℕ) : ∃ (C₀ K : ℝ), 1 ≤ C₀ ∧ 0 ≤ K ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ W : Finset (Site L),
        Moves (G.tiltAmp H) W (thicken W G.zw) (K * (1 + b) * #(thicken W G.zw)) := by
  obtain ⟨C₀, K, hC₀, hK, h₁⟩ := exists_cell_cost r₀ M
  refine ⟨C₀, 2 * K + 2, hC₀, by positivity, ?_⟩
  intro L q _ b H G hM hs W
  have hb := WeightedEvolution.strength_nonneg H
  -- the lengths
  have l₁ : G.side 0 ≤ G.M * G.s := by have := G.side_zero_succ_le; omega
  have l₂ : 10000 * (G.M * G.s) ≤ G.M ^ 2 * G.s := by
    have h := Nat.mul_le_mul_right (G.M * G.s) G.hM
    calc _ ≤ G.M * (G.M * G.s) := h
      _ = _ := by ring
  have e₁ : 768 * G.M ^ 2 * G.s = 768 * (G.M ^ 2 * G.s) := by ring
  have e₂ : G.zw = 1600 * (G.M ^ 2 * G.s) := by rw [Scales.zw]; ring
  -- the regions after the right gates, the root and the left gates
  set W₁ := thicken W (768 * G.M ^ 2 * G.s) with hW₁
  set W₂ : Finset (Site L) := {x | ∃ y ∈ W₁, G.idx 0 x = G.idx 0 y} with hW₂
  set W' := thicken W G.zw with hW'
  have s₁ : thicken W₁ (782 * G.side 0) ⊆ W' := (thicken_thicken_subset _ _ _).trans
    (thicken_mono Subset.rfl (by omega))
  have s₂ : W₂ ⊆ thicken W₁ (2 * G.side 0) := fun x hx => by
    obtain ⟨y, hy, h⟩ := (mem_filter_univ x).mp hx
    exact mem_thicken.mpr ⟨y, hy, G.dist_le_of_idx_eq h⟩
  have s₃ : W₂ ⊆ W' := s₂.trans ((thicken_mono Subset.rfl (by omega)).trans s₁)
  have s₄ : W₁ ⊆ W₂ := fun x hx => (mem_filter_univ x).mpr ⟨x, hx, rfl⟩
  have s₅ : thicken W₂ (388 * G.side 0) ⊆ W' := (thicken_mono s₂ le_rfl).trans
    ((thicken_thicken_subset _ _ _).trans ((thicken_mono Subset.rfl (by omega)).trans s₁))
  -- the right gates
  have m₁ : Moves (G.tiltRule.prod (G.ops H)) W W₁ (2 * (K * (1 + b) * #W')) := by
    refine Moves.of_list (S := G.patch) (c := fun Z => logCost (G.tiltRule.gate (G.ops H) Z)) (fun Z hZ => ?_)
      (fun _ _ => costLE_logCost _) (fun _ _ => logCost_nonneg _)
      (G.reached_patch_subset (List.Sublist.refl _) W).2 (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    · exact (G.tiltRule.gate_supp (G.ops H) Z hZ).trans (G.tiltRule_region hZ).subset
    refine (costOn_le_card_mul (fun _ _ => logCost_nonneg _) (cell := fun Z => G.idx 0 (Scales.anchor Z))
      (Q := (thicken W₁ (780 * G.side 0)).image (G.idx 0)) (fun Z _ h => ?_)
      fun k => (h₁ H G hM hs).2 (List.Sublist.refl _) k).trans ?_
    · obtain ⟨x, hx, hxW⟩ := not_disjoint_iff.mp h
      refine mem_image_of_mem _ (mem_thicken.mpr ⟨x, hxW, ?_⟩)
      rw [Site.dist_comm]
      exact Scales.mem_ball.mp hx
    · have h₂ : #((thicken W₁ (780 * G.side 0)).image (G.idx 0)) * G.s ≤ #W' :=
        (card_cells_mul_le G _).trans (card_le_card (((thicken_thicken_subset _ _ _).trans
          (thicken_mono Subset.rfl (by omega))).trans s₁))
      have h₃ : ((#((thicken W₁ (780 * G.side 0)).image (G.idx 0)) * G.s : ℕ) : ℝ) ≤ #W' :=
        Nat.cast_le.mpr h₂
      push_cast at h₃
      calc _ = K * (1 + b) * (#((thicken W₁ (780 * G.side 0)).image (G.idx 0)) * G.s) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)
  -- the roots of the cells
  have m₂ : Moves (G.ops H).S₀ W₂ W₂ (2 * (b * #W')) := by
    refine Moves.of_root (s := G.schedule.root) (k := G.ops H) (S := id) (fun Z _ => H.support Z)
      (fun Z hZ _ => ?_) (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    · by_cases h : Disjoint Z W₂
      · exact .inr h
      · obtain ⟨x, hx, hxW⟩ := not_disjoint_iff.mp h
        obtain ⟨y, hy, h₂⟩ := (mem_filter_univ x).mp hxW
        have h₃ : G.Inside 0 Z := G.lev_le_iff.mp (G.mem_internal.mp hZ).le
        exact .inl fun x' hx' => (mem_filter_univ x').mpr ⟨y, hy, (h₃ x' hx' x hx).trans h₂⟩
    · refine (sum_meet_le H G.schedule.root W₂).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card s₃)) hb
  -- the left gates
  have m₃ : Moves (((G.stepRule rapid_A).prod (G.ops H))ᴴ) W₂ W' 0 := by
    rw [(MeshAmplitude.stepRule_isUnitary G q).prod_conjTranspose]
    refine Moves.of_unitary_list (S := G.region 0) (fun Z hZ => (G.stepRule rapid_A).gate_supp (G.ops H) Z hZ)
      (fun Z hZ => MeshAmplitude.stepRule_isUnitary G q (G.ops H) Z hZ) ?_
    exact (G.reached_region_subset (List.Sublist.refl _) W₂).1.trans s₅
  refine ((m₃.mul m₂).mul (m₁.mono Subset.rfl s₄ le_rfl)).mono Subset.rfl Subset.rfl ?_
  have h₂ : (0 : ℝ) ≤ #W' := Nat.cast_nonneg _
  nlinarith

/-! ### Edges with a common end -/

namespace MeshTransport

/-- The edges `e` and `e'` have a common end. -/
def Touch {n : ℕ} (e e' : Edg n) : Prop := (e'.1 = e.1 ∨ e'.1 = tip e) ∨ tip e' = e.1 ∨ tip e' = tip e

instance {n : ℕ} (e : Edg n) : DecidablePred (Touch e) := fun e' =>
  inferInstanceAs (Decidable ((e'.1 = e.1 ∨ e'.1 = tip e) ∨ tip e' = e.1 ∨ tip e' = tip e))

theorem Touch.refl {n : ℕ} (e : Edg n) : Touch e e := .inl (.inl rfl)

section Edges
variable {n : ℕ} [NeZero n]

/-- At most eight edges have a common end with `e`, where `e` is included. -/
theorem card_touch_le (e : Edg n) : #{e' | Touch e e'} ≤ 8 := by
  have h₁ : ∀ v : Vtx n, #{e' : Edg n | e'.1 = v} ≤ 2 := fun v =>
    (card_le_card_of_injOn (t := (univ : Finset Bool)) Prod.snd (fun _ _ => mem_univ _)
      fun e he e' he' h => Prod.ext (((mem_filter_univ e).mp (mem_coe.mp he)).trans
        ((mem_filter_univ e').mp (mem_coe.mp he')).symm) h).trans (by simp)
  have h₂ : ∀ v : Vtx n, #{e' : Edg n | tip e' = v} ≤ 2 := fun v =>
    (card_le_card_of_injOn (t := (univ : Finset Bool)) Prod.snd (fun _ _ => mem_univ _)
      fun e he e' he' h => by
        have h₃ := ((mem_filter_univ e).mp (mem_coe.mp he)).trans
          ((mem_filter_univ e').mp (mem_coe.mp he')).symm
        rw [tip, tip, h] at h₃
        exact Prod.ext (add_right_cancel h₃) h).trans (by simp)
  let P (f : Edg n → Vtx n) (v : Vtx n) : Finset (Edg n) := {e' | f e' = v}
  have h₃ : ({e' | Touch e e'} : Finset (Edg n)) ⊆
      (P Prod.fst e.1 ∪ P Prod.fst (tip e)) ∪ (P tip e.1 ∪ P tip (tip e)) := fun e' he' => by
    simp only [P, mem_union, mem_filter_univ]
    exact (mem_filter_univ e').mp he'
  refine (card_le_card h₃).trans ((card_union_le _ _).trans ?_)
  have h₄ := (card_union_le (P Prod.fst e.1) (P Prod.fst (tip e))).trans
    (Nat.add_le_add (h₁ e.1) (h₁ (tip e)))
  have h₅ := (card_union_le (P tip e.1) (P tip (tip e))).trans (Nat.add_le_add (h₂ e.1) (h₂ (tip e)))
  omega

/-- The two ends of an edge are neighbors. -/
theorem supDist_tip (e : Edg n) : supDist e.1 (tip e) ≤ 1 := by
  have h : e.1 ∈ around (tip e) := by
    obtain ⟨v, b⟩ := e
    cases b <;> simp [tip, around]
  rw [SeparatedSigns.supDist_comm]
  exact supDist_of_mem_around h

end Edges

/-- The number of colors for the edges. -/
def edgeColors : ℕ := 163

/-- **A coloring of the edges.** There is a coloring of the edges of every `n × n` mesh with `163` colors,
such that different edges of one color are at distance at least `5`. -/
theorem exists_edgeColor (n : ℕ) [NeZero n] : ∃ c : Edg n → Fin edgeColors,
    ∀ e e', e ≠ e' → c e = c e' → 4 < supDist e.1 e'.1 := by
  classical
  obtain ⟨c, hc⟩ := exists_coloring (α := Edg n) (fun e e' => supDist e.1 e'.1 ≤ 4)
    (fun e e' h => (SeparatedSigns.supDist_comm _ _).trans_le h) (D := 162) fun e => by
      have h₁ : ({e' | e' ≠ e ∧ supDist e.1 e'.1 ≤ 4} : Finset (Edg n)) ⊆
          (univ.filter fun v : Vtx n => supDist e.1 v ≤ 4) ×ˢ (univ : Finset Bool) := fun e' he' =>
        mem_product.mpr ⟨(mem_filter_univ e'.1).mpr ((mem_filter_univ e').mp he').2, mem_univ _⟩
      refine (card_le_card h₁).trans ?_
      rw [card_product, card_univ, Fintype.card_bool]
      exact Nat.mul_le_mul_right 2 (SeparatedSigns.card_supDist_le e.1 4)
  exact ⟨c, fun e e' h h' => not_le.mp fun h₁ => hc e e' h h₁ h'⟩

/-- The color of an edge. -/
def edgeColor {n : ℕ} [NeZero n] : Edg n → Fin edgeColors := (exists_edgeColor n).choose

theorem lt_supDist_of_edgeColor {n : ℕ} [NeZero n] {e e' : Edg n} (h : e ≠ e')
    (hc : edgeColor e = edgeColor e') : 4 < supDist e.1 e'.1 := (exists_edgeColor n).choose_spec e e' h hc

end MeshTransport

/-! ### The cones -/

namespace MeshData
open RingData DiskData RingGeometry MeshTransport

section Defs
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] (A : MeshData G)

/-- The sites at distance at most `n` from the junction `v`, in the maximum norm. -/
def vtxBall (v : Vtx A.n) (n : ℕ) : Finset (Site L) := {x | (A.dsk v).rho x ≤ n}

/-- The bands of an edge and the two disks at its ends. The seams and the new root atoms of a replaced
amplitude do not lead out of this region. -/
def edgeCore (e : Edg A.n) : Finset (Site L) :=
  A.band e ∪ (A.vtxBall e.1 (A.r + A.D) ∪ A.vtxBall (tip e) (A.r + A.D))

/-- **The cone of a corridor.** It consists of the sites within `O(s)` of the bands of the edge and of the two
disks at its ends, without the free sites of the opened disks, and of the bands of the tested edges that have
a common end with this edge. -/
def corrCone (exc : Finset (Vtx A.n)) (e : Edg A.n) : Finset (Site L) :=
  thicken (A.edgeCore e) G.zw \ excᶜ.biUnion A.unused ∪
    ({e' | (e'.1 ∉ exc ∧ tip e' ∉ exc) ∧ Touch e e'} : Finset (Edg A.n)).biUnion A.band

end Defs

section Cones
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {v v' : Vtx A.n} {n n' w : ℕ}
  {x y : Site L} {e e' : Edg A.n} {exc : Finset (Vtx A.n)}

theorem mem_vtxBall : x ∈ A.vtxBall v n ↔ (A.dsk v).rho x ≤ n := mem_filter_univ x

theorem vtxBall_mono (h : n ≤ n') : A.vtxBall v n ⊆ A.vtxBall v n' := fun _ hx =>
  mem_vtxBall.mpr ((mem_vtxBall.mp hx).trans h)

theorem thicken_vtxBall_subset : thicken (A.vtxBall v n) w ⊆ A.vtxBall v (n + w) := fun x hx => by
  obtain ⟨z, hz, h⟩ := mem_thicken.mp hx
  have h₁ := (A.dsk v).toRingData.rho_le_add x z
  have h₂ := supDist_le_dist x z
  have h₃ := mem_vtxBall.mp hz
  exact mem_vtxBall.mpr (by omega)

/-- Balls about different junctions are disjoint. -/
theorem disjoint_vtxBall (h : v ≠ v') (hn : n ≤ 3 * A.r) (hn' : n' ≤ 3 * A.r) :
    Disjoint (A.vtxBall v n) (A.vtxBall v' n') := disjoint_left.mpr fun _ hx hx' =>
  h (vtx_unique ((mem_vtxBall.mp hx).trans hn) ((mem_vtxBall.mp hx').trans hn'))

theorem card_vtxBall_le (A : MeshData G) (v : Vtx A.n) (n : ℕ) : #(A.vtxBall v n) ≤ (2 * n + 1) ^ 2 := by
  refine le_trans (card_le_card fun x hx => ?_) (SeparatedSigns.card_supDist_le (A.dsk v).c n)
  rw [mem_filter_univ, SeparatedSigns.supDist_comm]
  exact mem_vtxBall.mp hx

theorem vtxBall_diamLE (A : MeshData G) (v : Vtx A.n) (n : ℕ) : DiamLE (A.vtxBall v n) (4 * n) :=
  fun _ hx _ hy => dist_le_of_rho_le (mem_vtxBall.mp hx) (mem_vtxBall.mp hy)

theorem disk_subset_vtxBall (A : MeshData G) (v : Vtx A.n) : (A.dsk v).disk ⊆ A.vtxBall v (2 * A.r) :=
  fun _ hx => mem_vtxBall.mpr (rho_le_of_mem hx)

theorem rim_subset_vtxBall (A : MeshData G) (v : Vtx A.n) (w : ℕ) : A.rim v w ⊆ A.vtxBall v (A.r + A.D + w) :=
  fun _ hx => mem_vtxBall.mpr (mem_rim.mp hx).2

theorem bandW_subset_vtxBall (A : MeshData G) (v : Vtx A.n) : A.bandW v ⊆ A.vtxBall v (A.r + 2 * A.D) :=
  fun x hx => by
    have h₀ := A.band_lengths
    have h₁ := rho_le_of_mem_box (mem_bandW_union_disk (mem_union_left _ hx))
    exact mem_vtxBall.mpr (by omega)

/-! #### The junctions and the edges near the core of an edge -/

/-- **The junctions near the core of an edge** are the two ends of the edge. -/
theorem vtx_of_near_core (hw : w ≤ A.u) (hx : x ∈ thicken (A.edgeCore e) w) (hv : (A.dsk v).rho x ≤ 2 * A.r) :
    v = e.1 ∨ v = tip e := by
  have h₀ := A.toDiskLengths.scales
  obtain ⟨z, hz, h₁⟩ := mem_thicken.mp hx
  have h₂ := (A.dsk v).toRingData.rho_le_add' x z
  have h₃ := supDist_le_dist x z
  rcases mem_union.mp hz with hz | hz
  · obtain ⟨h₄, h₅, -⟩ := tr_le_of_mem (mem_union_right _ hz)
    exact vtx_of_near_axis h₄ (by omega) (by omega)
  · rcases mem_union.mp hz with hz | hz
    · have h₄ := mem_vtxBall.mp hz
      exact .inl (vtx_unique (x := z) (by omega) (by omega))
    · have h₄ := mem_vtxBall.mp hz
      exact .inr (vtx_unique (x := z) (by omega) (by omega))

theorem vtxBall_subset_core (hv : v = e.1 ∨ v = tip e) : A.vtxBall v (A.r + A.D) ⊆ A.edgeCore e := by
  rcases hv with rfl | rfl
  · exact subset_union_left.trans subset_union_right
  · exact subset_union_right.trans subset_union_right

/-- **The bands near the core of an edge** belong to edges with a common end. -/
theorem touch_of_near_core (hw : w ≤ A.u) (hx : x ∈ thicken (A.edgeCore e) w) (hx' : x ∈ A.band e') :
    Touch e e' := by
  have h₀ := A.toDiskLengths.scales
  obtain ⟨z, hz, h₁⟩ := mem_thicken.mp hx
  obtain ⟨h₄, h₅, -⟩ := tr_le_of_mem (mem_union_right _ hx')
  have key : ∀ v, z ∈ A.vtxBall v (A.r + A.D) → v = e'.1 ∨ v = tip e' := fun v hv => by
    have h₂ := (A.dsk v).toRingData.rho_le_add x z
    have h₃ := supDist_le_dist x z
    have h₆ := mem_vtxBall.mp hv
    exact vtx_of_near_axis h₄ (by omega) (by omega)
  rcases mem_union.mp hz with hz | hz
  · by_cases h : e = e'
    · subst h; exact .refl e
    · have h₂ := dist_corr_corr h (mem_union_right _ hz) (mem_union_right _ hx')
      rw [Site.dist_comm] at h₂
      omega
  · rcases mem_union.mp hz with hz | hz
    · exact (key _ hz).elim (fun h => .inl (.inl h.symm)) fun h => .inr (.inl h.symm)
    · exact (key _ hz).elim (fun h => .inl (.inr h.symm)) fun h => .inr (.inr h.symm)

/-! #### The regions that the cones avoid -/

/-- **The zone lies in the cone**, the field `zone_subset`. -/
theorem band_subset_corrCone (A : MeshData G) (exc : Finset (Vtx A.n)) (e : Edg A.n) :
    A.band e ⊆ A.corrCone exc e := fun x hx => mem_union_left _ (mem_sdiff.mpr
  ⟨subset_thicken _ _ (mem_union_left _ hx), fun h => by
    obtain ⟨v, -, h⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (disjoint_corr_removed e) (mem_union_right _ hx)
      (mem_biUnion.mpr ⟨v, mem_univ v, h⟩)⟩)

/-- **The cones do not use the free sites of the opened disks**, the field `avoid_unused`. -/
theorem disjoint_corrCone_unused (A : MeshData G) (exc : Finset (Vtx A.n)) (e : Edg A.n) :
    Disjoint (A.corrCone exc e ∪ A.corr e) (excᶜ.biUnion A.unused) := by
  have h₁ : ∀ e, Disjoint (A.corr e ∪ A.band e) (excᶜ.biUnion A.unused) := fun e =>
    (disjoint_corr_removed e).mono_right (biUnion_subset_biUnion_of_subset_left _ (subset_univ _))
  exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨sdiff_disjoint,
    (disjoint_biUnion_left _ _ _).mpr fun e' _ => (h₁ e').mono_left subset_union_right⟩,
    (h₁ e).mono_left subset_union_left⟩

/-- **The cones avoid the disks that are not opened, and everything near them**, the field `avoid_exc`. The
disk, the rim and the bands at a junction `v` lie in the ball `A.vtxBall v (2 * A.r)`. -/
theorem disjoint_corrCone_vtxBall (hzw : G.zw ≤ A.u) (h₁ : e.1 ∉ exc) (h₂ : tip e ∉ exc) (hv : v ∈ exc) :
    Disjoint (A.corrCone exc e ∪ A.corr e) (A.vtxBall v (2 * A.r)) := by
  have h₀ := A.toDiskLengths.scales
  -- the bands and the corridors of the tested edges
  have key : ∀ e : Edg A.n, e.1 ∉ exc → tip e ∉ exc → ∀ x ∈ A.corr e ∪ A.band e, x ∉ A.vtxBall v (2 * A.r) :=
    fun e h₁ h₂ x hx hx' => by
      obtain ⟨h₃, h₄, -⟩ := tr_le_of_mem hx
      have h₅ := mem_vtxBall.mp hx'
      rcases vtx_of_near_axis h₃ (by omega) (v := v) (by omega) with rfl | rfl
      exacts [h₁ hv, h₂ hv]
  refine disjoint_left.mpr fun x hx hx' => ?_
  rcases mem_union.mp hx with hx | hx
  · rcases mem_union.mp hx with hx | hx
    · rcases vtx_of_near_core hzw (mem_sdiff.mp hx).1 (mem_vtxBall.mp hx') with rfl | rfl
      exacts [h₁ hv, h₂ hv]
    · obtain ⟨e', he', hx⟩ := mem_biUnion.mp hx
      obtain ⟨⟨h₃, h₄⟩, -⟩ := (mem_filter_univ e').mp he'
      exact key e' h₃ h₄ x (mem_union_right _ hx) hx'
  · exact key e h₁ h₂ x (mem_union_left _ hx) hx'

/-! #### Diameters -/

/-- The sites of a band are close to both ends of the edge. -/
theorem dist_center_of_mem_band (hx : x ∈ A.band e) : Site.dist x (A.center e.1) ≤ A.m + 1 + A.r ∧
    Site.dist x (A.center (tip e)) ≤ A.m + 1 + A.r := by
  obtain ⟨h₁, h₂, -⟩ := tr_le_of_mem (mem_union_right _ hx)
  have h₃ := disp_of_col h₁
  have h₄ := disp_of_col' h₁
  have h₅ := len_bounds (A := A) (lon e.2 e.1)
  have l : ∀ (b : Bool) (v : Vtx A.n), lon b (A.center v) = A.start (lon b v) := fun b v => by cases b <;> rfl
  have r : ∀ (b : Bool) (v : Vtx A.n), tra b (A.center v) = A.start (tra b v) := fun b v => by cases b <;> rfl
  have t : cyc (tra e.2 x - A.start (tra e.2 e.1)) = (A.tr e x).natAbs := rfl
  constructor
  · rw [dist_eq e.2, l, r, t, cyc]
    omega
  · rw [dist_eq e.2, l, r, lon_tip, tra_tip, t, cyc]
    omega

theorem dist_center_tip (e : Edg A.n) : Site.dist (A.center (tip e)) (A.center e.1) ≤ A.m + 1 := by
  have h₅ := len_bounds (A := A) (lon e.2 e.1)
  have l : ∀ (b : Bool) (v : Vtx A.n), lon b (A.center v) = A.start (lon b v) := fun b v => by cases b <;> rfl
  have r : ∀ (b : Bool) (v : Vtx A.n), tra b (A.center v) = A.start (tra b v) := fun b v => by cases b <;> rfl
  rw [dist_eq e.2, l, l, r, r, lon_tip, tra_tip, sub_self, cyc_zero, start_add_one, add_sub_cancel_left]
  have := cyc_natCast_le (L := L) (A.len (lon e.2 e.1))
  omega

theorem dist_center_of_mem_vtxBall (hx : x ∈ A.vtxBall v n) : Site.dist x (A.center v) ≤ 2 * n :=
  (dist_le_two_mul_supDist x (A.center v)).trans (Nat.mul_le_mul_left 2 (mem_vtxBall.mp hx))

/-- The sites near the core of an edge are close to its first end. -/
theorem dist_center_of_near_core (hw : w ≤ A.u) (hx : x ∈ thicken (A.edgeCore e) w) :
    Site.dist x (A.center e.1) ≤ 2 * A.m := by
  have h₀ := A.toDiskLengths.scales
  have h₀' := A.sizes
  obtain ⟨z, hz, h₁⟩ := mem_thicken.mp hx
  have h₂ := Site.dist_triangle x z (A.center e.1)
  rcases mem_union.mp hz with hz | hz
  · have := (dist_center_of_mem_band hz).1
    omega
  · rcases mem_union.mp hz with hz | hz
    · have := dist_center_of_mem_vtxBall hz
      omega
    · have h₃ := dist_center_of_mem_vtxBall hz
      have h₄ := Site.dist_triangle z (A.center (tip e)) (A.center e.1)
      have h₅ := dist_center_tip e
      omega

theorem dist_center_of_mem_corrCone (hzw : G.zw ≤ A.u) (hx : x ∈ A.corrCone exc e) :
    Site.dist x (A.center e.1) ≤ 3 * A.m := by
  have h₀ := A.toDiskLengths.scales
  have h₀' := A.sizes
  rcases mem_union.mp hx with hx | hx
  · have := dist_center_of_near_core hzw (mem_sdiff.mp hx).1
    omega
  · obtain ⟨e', he', hx⟩ := mem_biUnion.mp hx
    obtain ⟨h₁, h₂⟩ := dist_center_of_mem_band hx
    have h₃ := dist_center_tip e
    have h₄ := Site.dist_triangle x (A.center (tip e)) (A.center e.1)
    rcases ((mem_filter_univ e').mp he').2 with (h | h) | h | h
    · rw [h] at h₁; omega
    · rw [h] at h₁; omega
    · rw [h] at h₂; omega
    · rw [h] at h₂; omega

/-- **The diameters of the cones**, the field `diam_cone`. -/
theorem corrCone_diamLE (hzw : G.zw ≤ A.u) (exc : Finset (Vtx A.n)) (e : Edg A.n) :
    DiamLE (A.corrCone exc e) (6 * A.m) := fun x hx y hy => by
  have h₁ := dist_center_of_mem_corrCone hzw hx
  have h₂ := dist_center_of_mem_corrCone hzw hy
  have h₃ := Site.dist_triangle x (A.center e.1) y
  rw [Site.dist_comm (A.center e.1) y] at h₃
  omega

/-- The number of sites near the core of an edge. -/
theorem card_near_core_le (hw : w ≤ A.u) : #(thicken (A.edgeCore e) w) ≤ 25 * A.m ^ 2 := by
  have h₀' := A.sizes
  refine le_trans (card_le_card (t := {y | Site.dist (A.center e.1) y ≤ 2 * A.m}) fun x hx => ?_)
    ((Site.card_ball_le _ _).trans ?_)
  · rw [mem_filter_univ, Site.dist_comm]
    exact dist_center_of_near_core hw hx
  · calc (2 * (2 * A.m) + 1) ^ 2 ≤ (5 * A.m) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 25 * A.m ^ 2 := by ring

/-! #### Colors -/

/-- Close sites lie in the same square or in neighboring squares. -/
theorem supDist_sq_le_one (h : Site.dist x y ≤ A.m) : supDist (A.sq x) (A.sq y) ≤ 1 := by
  have key : ∀ a a' : ZMod L, cyc (a - a') ≤ A.m → cyc (A.col a - A.col a') ≤ 1 := fun a a' h =>
    arcDist_le_of_cyc_le (j := 1) A.n_pos (by rw [one_mul]; exact h)
  exact max_le (key _ _ ((Site.cyc_fst_le x y).trans h)) (key _ _ ((Site.cyc_snd_le x y).trans h))

/-- **The squares of a cone** are close to the first end of the edge. -/
theorem supDist_of_mem_corrCone (hzw : G.zw ≤ A.u) (hx : x ∈ A.corrCone exc e) :
    supDist e.1 (A.sq x) ≤ 2 := by
  have h₀ := A.toDiskLengths.scales
  have h₀' := A.sizes
  have hb : ∀ e, ∀ z ∈ A.band e, supDist e.1 (A.sq z) ≤ 1 ∧ supDist (tip e) (A.sq z) ≤ 1 := fun e z hz => by
    obtain ⟨⟨a₁, a₂⟩, a₃, a₄⟩ := SeamScales.side_mem_around (A := A) e
    rcases sq_of_mem_corr (mem_union_right _ hz) with h | h <;> rw [h]
    exacts [⟨supDist_of_mem_around a₁, supDist_of_mem_around a₃⟩,
      ⟨supDist_of_mem_around a₂, supDist_of_mem_around a₄⟩]
  have ht := supDist_tip e
  have tri := SeparatedSigns.supDist_triangle e.1 (tip e) (A.sq x)
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨z, hz, h₁⟩ := mem_thicken.mp (mem_sdiff.mp hx).1
    rcases mem_union.mp hz with hz | hz
    · have h₂ := (hb e z hz).1
      have h₃ := supDist_sq_le_one (A := A) (x := z) (y := x) (by rw [Site.dist_comm]; omega)
      have h₄ := SeparatedSigns.supDist_triangle e.1 (A.sq z) (A.sq x)
      omega
    · have key : ∀ v, z ∈ A.vtxBall v (A.r + A.D) → supDist v (A.sq x) ≤ 1 := fun v hv => by
        have h₂ := (A.dsk v).toRingData.rho_le_add x z
        have h₃ := supDist_le_dist x z
        have h₄ := mem_vtxBall.mp hv
        exact supDist_of_mem_around (sq_mem_around_of_rho_le (by omega))
      rcases mem_union.mp hz with hz | hz
      · have := key _ hz; omega
      · have := key _ hz; omega
  · obtain ⟨e', he', hx⟩ := mem_biUnion.mp hx
    obtain ⟨h₁, h₂⟩ := hb e' x hx
    rcases ((mem_filter_univ e').mp he').2 with (h | h) | h | h
    · rw [h] at h₁; omega
    · rw [h] at h₁; omega
    · rw [h] at h₂; omega
    · rw [h] at h₂; omega

/-- **Cones of different edges with one color are disjoint**, the field `cone_disjoint`. -/
theorem disjoint_corrCone (hzw : G.zw ≤ A.u) (h : e ≠ e') (hc : edgeColor e = edgeColor e') :
    Disjoint (A.corrCone exc e) (A.corrCone exc e') := disjoint_left.mpr fun x hx hx' => by
  have h₁ := lt_supDist_of_edgeColor h hc
  have h₂ := supDist_of_mem_corrCone hzw hx
  have h₃ := supDist_of_mem_corrCone hzw hx'
  have h₄ := SeparatedSigns.supDist_triangle e.1 (A.sq x) e'.1
  rw [SeparatedSigns.supDist_comm (A.sq x)] at h₄
  omega

end Cones

end MeshData

/-! ### The first pass -/

namespace MeshData
open RingData DiskData RingGeometry MeshAmplitude

section First
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {v v' : Vtx A.n}
  {Z Z' : Finset (Site L)} {x : Site L}

/-- **The amplitude of the first pass after the cuts.** The outside factor and the inside factors form the
oriented amplitude of the terms that cross no boundary of a disk. -/
theorem dRO_mul_dRin (A : MeshData G) (H : Interaction L q ρ₀ b) :
    A.dRO H * cprod univ (A.dRin H) = G.tiltAmp (H.only fun Z => ∀ v, Z ∉ A.dcut v) := by
  have key := amp_eq_pieces (stepRule_isUnitary G q) G.tiltRule ((G.ops H).keep fun Z => ∀ v, Z ∉ A.dcut v)
    (J := Vtx A.n) (X₀ := (univ.biUnion fun v => (A.dsk v).disk)ᶜ) (X := fun v => (A.dsk v).disk)
    (A₀ := fun Z => ∀ v, Disjoint Z (A.dsk v).disk) (A := fun v Z => Z.Nonempty ∧ Z ⊆ (A.dsk v).disk)
    (fun v v' h => disjoint_disk h)
    (fun v => disjoint_left.mpr fun x hx hx' => mem_compl.mp hx (mem_biUnion.mpr ⟨v, mem_univ v, hx'⟩))
    (fun Z _ hne => by
      obtain ⟨hn, hne⟩ := keep_ne_zero hne
      by_contra hcon
      simp only [not_or, not_forall, not_exists] at hcon
      obtain ⟨⟨v, h₁⟩, h₂⟩ := hcon
      obtain ⟨x, hx, -⟩ := not_disjoint_iff.mp h₁
      exact hn v (mem_dcut.mpr ⟨H.range Z hne, h₁, fun h => h₂ v ⟨⟨x, hx⟩, h⟩⟩))
    (fun Z _ _ h => ⟨fun x hx => mem_compl.mpr fun h' => by
        obtain ⟨v, -, h'⟩ := mem_biUnion.mp h'
        exact disjoint_left.mp (h v) hx h',
      fun v ⟨⟨x, hx⟩, h'⟩ => disjoint_left.mp (h v) hx (h' hx)⟩)
    fun Z _ _ v h => ⟨h.2, fun v' h' => vtx_of_subset_disk h.1 h'.2 h.2⟩
  -- the terms in the pieces cross no boundary
  have k₀ : ((G.ops H).keep fun Z => ∀ v, Z ∉ A.dcut v).keep (fun Z => ∀ v, Disjoint Z (A.dsk v).disk) =
      (G.ops H).keep fun Z => ∀ v, Disjoint Z (A.dsk v).disk := Ops.keep_eq_keep fun Z h =>
    Ops.keep_of_pos (A := fun Z => ∀ v, Z ∉ A.dcut v) fun v h' => (mem_dcut.mp h').2.1 (h v)
  have k₁ : ∀ v, ((G.ops H).keep fun Z => ∀ v, Z ∉ A.dcut v).keep
      (fun Z => Z.Nonempty ∧ Z ⊆ (A.dsk v).disk) =
      (G.ops H).keep fun Z => Z.Nonempty ∧ Z ⊆ (A.dsk v).disk := fun v => Ops.keep_eq_keep fun Z h =>
    Ops.keep_of_pos (A := fun Z => ∀ v, Z ∉ A.dcut v) fun v' h' => by
      by_cases e : v = v'
      · subst e; exact (mem_dcut.mp h').2.2 h.2
      · exact (mem_dcut.mp h').2.1 (disjoint_of_subset_disk e h.2)
  rw [Scales.tiltAmp_only, key, k₀, dRO, Scales.tiltAmp_only]
  exact congrArg _ (cprod_congr fun v _ => by rw [k₁, dRin, Scales.tiltAmp_only])

/-- The same for the data of Proposition 10 for any family of cuts of the oriented amplitude. -/
theorem family_eq_tiltAmp {I : Type*} [Fintype I] {H : Interaction L q ρ₀ b}
    {C₀ : I → Finset (Finset (Site L))} (F : CutFamily (G.stepRule rapid_A) G.tiltRule (G.ops H) C₀) :
    F.RO * cprod univ F.Rin = G.tiltAmp (H.only fun Z => Z ∉ univ.biUnion C₀) := by
  rw [← F.amp_cut, Scales.tiltAmp_only]; rfl

/-- The cone of a disk lies near the junction. -/
theorem diskCone_subset_vtxBall (hzw : G.zw ≤ A.D) (hZ : Z ⊆ A.vtxBall v (A.r + 2 * A.D)) :
    thicken Z G.zw ⊆ A.vtxBall v (2 * A.r) := by
  have h₀ := A.toDiskLengths.scales
  exact ((thicken_mono hZ le_rfl).trans thicken_vtxBall_subset).trans (vtxBall_mono (by omega))

/-- **The cones of different disks are disjoint**, the field `cone_disjoint` with one color. -/
theorem disjoint_diskCone (hzw : G.zw ≤ A.D) (h : v ≠ v') (hZ : Z ⊆ A.vtxBall v (A.r + 2 * A.D))
    (hZ' : Z' ⊆ A.vtxBall v' (A.r + 2 * A.D)) : Disjoint (thicken Z G.zw) (thicken Z' G.zw) :=
  (disjoint_vtxBall h (Nat.mul_le_mul_right _ (by norm_num)) (Nat.mul_le_mul_right _ (by norm_num))).mono
    (diskCone_subset_vtxBall hzw hZ) (diskCone_subset_vtxBall hzw hZ')

/-- **The diameter of the cone of a disk**, the field `diam_cone`. -/
theorem diskCone_diamLE (hzw : G.zw ≤ A.D) (hZ : Z ⊆ A.vtxBall v (A.r + 2 * A.D)) :
    DiamLE (thicken Z G.zw) A.m := by
  have h₀ := A.sizes
  exact ((A.vtxBall_diamLE v (2 * A.r)).subset (diskCone_subset_vtxBall hzw hZ)).mono (by omega)

/-- The cone of a disk lies in the four squares around the junction. -/
theorem sq_mem_around_of_mem_diskCone (hzw : G.zw ≤ A.D) (hZ : Z ⊆ A.vtxBall v (A.r + 2 * A.D))
    (hx : x ∈ thicken Z G.zw) : A.sq x ∈ around v :=
  sq_mem_around_of_rho_le (mem_vtxBall.mp (diskCone_subset_vtxBall hzw hZ hx))

theorem card_diskCone_le (hzw : G.zw ≤ A.D) (hZ : Z ⊆ A.vtxBall v (A.r + 2 * A.D)) :
    #(thicken Z G.zw) ≤ 25 * A.r ^ 2 := by
  have h₀ := A.toDiskLengths.scales
  refine (card_le_card (diskCone_subset_vtxBall hzw hZ)).trans ((A.card_vtxBall_le v (2 * A.r)).trans ?_)
  calc (2 * (2 * A.r) + 1) ^ 2 ≤ (5 * A.r) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ = 25 * A.r ^ 2 := by ring

/-- **All geometric fields for the cones of the disks.** The cone of the zone `zone v` is
`thicken (zone v) G.zw`. The parts are `zone_subset`, `cone_disjoint` with one color, `diam_cone`, and the
position in the four squares around the junction. -/
theorem disk_cones (hzw : G.zw ≤ A.D) {zone : Vtx A.n → Finset (Site L)}
    (hzone : ∀ v, zone v ⊆ A.vtxBall v (A.r + 2 * A.D)) : (∀ v, zone v ⊆ thicken (zone v) G.zw) ∧
      (∀ v v', v ≠ v' → Disjoint (thicken (zone v) G.zw) (thicken (zone v') G.zw)) ∧
      (∀ v, DiamLE (thicken (zone v) G.zw) A.m) ∧ ∀ v, ∀ x ∈ thicken (zone v) G.zw, A.sq x ∈ around v :=
  ⟨fun _ => subset_thicken _ _, fun v v' h => disjoint_diskCone hzw h (hzone v) (hzone v'),
    fun v => diskCone_diamLE hzw (hzone v), fun v _ hx => sq_mem_around_of_mem_diskCone hzw (hzone v) hx⟩

/-- The width `G.zw` is small under the condition for the bands of the first pass. -/
theorem zw_le_of_margin (h : 32 * (769 * G.M ^ 2 * G.s) ≤ A.D) : G.zw ≤ A.D := by
  have e₁ : 769 * G.M ^ 2 * G.s = 769 * (G.M ^ 2 * G.s) := by ring
  have e₂ : G.zw = 1600 * (G.M ^ 2 * G.s) := by rw [Scales.zw]; ring
  omega

end First

/-- **The transport of the first pass**, the field `CutPass.transport` for the disks. The zones lie near the
boundaries of the disks, the rotations `u v` are unitary, and the operations `T v` are gates on the zones with
logarithmic cost at most `Λ`. The hypothesis on `R_O ∏ R_in` is `dRO_mul_dRin` or `family_eq_tiltAmp`, and `H`
is the interaction after the cuts. -/
theorem exists_disk_transport (ρ₀ M : ℕ) : ∃ (C₀ K : ℝ), 1 ≤ C₀ ∧ 0 ≤ K ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} {H : Interaction L q ρ₀ b} {G : Scales L ρ₀} {A : MeshData G}, G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → G.zw ≤ A.D → ∀ {zone : Vtx A.n → Finset (Site L)},
        (∀ v, zone v ⊆ A.vtxBall v (A.r + 2 * A.D)) → ∀ {u : Vtx A.n → Op (Site L) q},
          (∀ v, SupportedOn (zone v) (u v)) → (∀ v, u v ∈ unitary (Op (Site L) q)) →
            ∀ {T : Vtx A.n → Gate (Site L) q} {Λ : ℝ}, (∀ v, (T v).supp ⊆ zone v) → 0 ≤ Λ →
              (∀ v, (T v).CostLE Λ) → ∀ {RO : Op (Site L) q} {Rin : Vtx A.n → Op (Site L) q},
                RO * cprod univ Rin = G.tiltAmp H → ∀ v, Moves (frame u (fun v => (T v).op) RO Rin) (zone v)
                  (thicken (zone v) G.zw) (K * (1 + b) * #(thicken (zone v) G.zw) + 2 * Λ) := by
  obtain ⟨C₀, K, hC₀, hK, h₁⟩ := OrientedBase.exists_moves_tiltAmp ρ₀ M
  refine ⟨C₀, K, hC₀, hK, ?_⟩
  intro L q _ b H G A hM hs hzw zone hzone u hu hu' T Λ hT hΛ hTc RO Rin hR v
  have hd := (disk_cones hzw hzone).2.1
  have m := h₁ H G hM hs (zone v)
  rw [← hR] at m
  have m' := Moves.frame (fun v v' h => (hd v v' h).mono (subset_thicken _ _) (subset_thicken _ _)) hu hu' hT
    hΛ hTc m (s := {v}) (fun v' h => mem_singleton.mpr (by
      by_contra hne
      exact h ((hd v' v hne).mono_left (subset_thicken _ _)))) (n := 1) (card_singleton v).le
  refine m'.mono Subset.rfl (union_subset Subset.rfl ?_) (le_of_eq (by push_cast; ring))
  rw [singleton_biUnion]
  exact subset_thicken _ _

end MeshData

/-! ### The replaced amplitude near an edge -/

namespace SeamScales
open RingData DiskData RingGeometry MeshData MeshAmplitude MeshTransport

section Near
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ} {H : Interaction L q ρ₀ b}
  {exc : Finset (Vtx A.n)} {ξ : ∀ v, Cfg (A.dsk v) q} {t : SeamScales A} {e : Edg A.n} {v : Vtx A.n}
  {Z : Finset (Site L)} {C : Finset (Finset (Site L))} {w : ℕ} {cap : ℝ}

/-- **The seams do not lead out of the core of an edge.** A seam whose region meets a small neighborhood of
the core belongs to one of the two disks at the edge, and its region lies in the core. -/
theorem region_subset_core (hw : w ≤ A.u) (hZ : Z ∈ (t.seams exc ξ).seams)
    (h : ¬ Disjoint (t.region exc ξ Z) (thicken (A.edgeCore e) w)) :
    Z.Nonempty ∧ Z ⊆ t.region exc ξ Z ∧ t.region exc ξ Z ⊆ A.edgeCore e := by
  have h₀ := A.toDiskLengths.scales
  obtain ⟨v, -, hne, -, h₁⟩ := exists_vtx_of_mem_seams hZ
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp h
  have hv := vtx_of_near_core hw hx' (v := v) (by have := h₁ x hx; omega)
  exact ⟨hne, subset_region (G.mem_order.mp (mem_seams.mp hZ).1).2,
    fun y hy => vtxBall_subset_core hv (mem_vtxBall.mpr (by have := h₁ y hy; omega))⟩

/-- **The new root atoms do not lead out of the core of an edge.** -/
theorem extra_subset_core (hZ : A.Extra exc ξ Z) (h : ¬ Disjoint Z (A.edgeCore e)) : Z ⊆ A.edgeCore e := by
  have h₀ := A.toDiskLengths.scales
  obtain ⟨v, -, -, h₁⟩ := hZ.exists_subset
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp h
  have h₂ : ∀ y ∈ Z, (A.dsk v).rho y ≤ A.r + A.D := fun y hy => by
    have h₃ : (A.dsk v).rho y ≤ A.r + A.D / 2 + 2 * G.side 0 + 2 := rho_le_of_mem_cbox (h₁ hy)
    omega
  have hv := vtx_of_near_core (w := 0) (Nat.zero_le _) (subset_thicken _ _ hx') (v := v)
    (by have := h₂ x hx; omega)
  exact fun y hy => vtxBall_subset_core hv (mem_vtxBall.mpr (h₂ y hy))

/-! #### The operators -/

/-- The operator of an ordinary term is the term or zero. -/
theorem norm_cut_kop_le (hZ : DiamLE Z ρ₀) : ‖(t.ops exc ξ H).cut C Z‖ ≤ ‖H.term Z‖ := by
  by_cases h : Z ∈ C
  · rw [Ops.cut_of_mem h, norm_zero]; exact norm_nonneg _
  · rw [Ops.cut_of_notMem h]
    change ‖A.kop H exc ξ Z‖ ≤ _
    by_cases hk : A.Kept exc ξ Z
    · rw [kop_of_kept hZ hk]
    · rw [kop_of_not_kept hZ hk, norm_zero]; exact norm_nonneg _

/-- In general there is also a field. -/
theorem norm_cut_kop_le_add (Z : Finset (Site L)) :
    ‖(t.ops exc ξ H).cut C Z‖ ≤ ‖H.term Z‖ + ‖A.fieldAt exc ξ Z‖ := by
  by_cases h : Z ∈ C
  · rw [Ops.cut_of_mem h, norm_zero]; positivity
  · rw [Ops.cut_of_notMem h]
    change ‖(if A.Kept exc ξ Z then H.term Z else 0) - A.fieldAt exc ξ Z‖ ≤ _
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _

/-- **The base of the replaced amplitude** consists of the kept terms that are no new atoms. -/
theorem base_eq_ops (t : SeamScales A) (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n))
    (ξ : ∀ v, Cfg (A.dsk v) q) (C : Finset (Finset (Site L))) : (t.seams exc ξ).base ((t.ops exc ξ H).cut C) =
      G.ops (H.only fun Z => (t.seams exc ξ).Old Z ∧ Z ∉ C ∧ A.Kept exc ξ Z) := by
  ext1 Z
  change (if (t.seams exc ξ).Old Z then (if Z ∉ C then A.kop H exc ξ Z else 0) else 0) =
    (H.only fun Z => (t.seams exc ξ).Old Z ∧ Z ∉ C ∧ A.Kept exc ξ Z).term Z
  by_cases ho : (t.seams exc ξ).Old Z
  · have h₀ : A.fieldAt exc ξ Z = 0 := by
      by_contra h
      obtain ⟨v, hv, a, rfl⟩ := fieldAt_ne_zero h
      exact ho.1 (mem_extra.mpr ⟨v, hv, .inl ⟨a, rfl⟩⟩)
    rw [if_pos ho]
    by_cases hC : Z ∉ C
    · rw [if_pos hC, kop, h₀, sub_zero]
      by_cases hk : A.Kept exc ξ Z
      · rw [if_pos hk, Interaction.only_term_of_pos ⟨ho, hC, hk⟩]
      · rw [if_neg hk, Interaction.only_term_of_neg fun h => hk h.2.2]
    · rw [if_neg hC, Interaction.only_term_of_neg fun h => hC h.2.1]
  · rw [if_neg ho, Interaction.only_term_of_neg fun h => ho h.1]

/-- **The norms of the fields near an edge.** They belong to the two disks at the edge, with `4 A.K` arcs
each. -/
theorem sum_fieldAt_le (hcap₀ : 0 ≤ cap) (hcap : ∀ v ∉ exc, ∀ a, ‖(ξ v).P a‖ ≤ cap)
    (s : Finset (Finset (Site L))) (hs : ∀ Z ∈ s, ¬ Disjoint Z (A.edgeCore e)) :
    ∑ Z ∈ s, ‖A.fieldAt exc ξ Z‖ ≤ 8 * (A.K * cap) := by
  classical
  have h₂ : ∀ Z, ‖A.fieldAt exc ξ Z‖ ≤ ∑ v ∈ excᶜ, ∑ a, if Z = (A.dsk v).fld (ξ v).σ a then cap else 0 :=
    fun Z => (norm_sum_le _ _).trans (sum_le_sum fun v hv => (norm_sum_le _ _).trans (sum_le_sum fun a _ => by
      split_ifs
      · exact hcap v (mem_compl.mp hv) a
      · rw [norm_zero]))
  have h₃ : ∀ v, ∑ Z ∈ s, ∑ a, (if Z = (A.dsk v).fld (ξ v).σ a then cap else 0) ≤
      if v ∈ ({e.1, tip e} : Finset (Vtx A.n)) then 4 * A.K * cap else 0 := fun v => by
    rw [sum_comm]
    by_cases hv : v ∈ ({e.1, tip e} : Finset (Vtx A.n))
    · rw [if_pos hv]
      have h₄ : Fintype.card (A.dsk v).Arc = 4 * A.K := (A.dsk v).toRingData.card_arc
      calc _ ≤ ∑ _a : (A.dsk v).Arc, cap := sum_le_sum fun a _ => by
              rw [sum_ite_eq']
              split_ifs
              exacts [le_rfl, hcap₀]
        _ = 4 * A.K * cap := by rw [sum_const, card_univ, h₄, nsmul_eq_mul]; push_cast; ring
    · rw [if_neg hv]
      refine (sum_eq_zero fun a _ => ?_).le
      rw [sum_ite_eq', if_neg]
      intro h
      obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp (hs _ h)
      have h₀ := A.toDiskLengths.scales
      have h₅ : (A.dsk v).rho x ≤ A.r + 30 * A.hmax := (rho_of_mem_fld hx).2
      refine hv ?_
      rw [mem_insert, mem_singleton]
      exact vtx_of_near_core (w := 0) (Nat.zero_le _) (subset_thicken _ _ hx') (by omega)
  calc ∑ Z ∈ s, ‖A.fieldAt exc ξ Z‖
      ≤ ∑ Z ∈ s, ∑ v ∈ excᶜ, ∑ a, (if Z = (A.dsk v).fld (ξ v).σ a then cap else 0) :=
        sum_le_sum fun Z _ => h₂ Z
    _ = ∑ v ∈ excᶜ, ∑ Z ∈ s, ∑ a, (if Z = (A.dsk v).fld (ξ v).σ a then cap else 0) := sum_comm
    _ ≤ ∑ v, ∑ Z ∈ s, ∑ a, (if Z = (A.dsk v).fld (ξ v).σ a then cap else 0) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => sum_nonneg fun Z _ =>
          sum_nonneg fun a _ => by
            split_ifs
            exacts [hcap₀, le_rfl]
    _ ≤ ∑ v, if v ∈ ({e.1, tip e} : Finset (Vtx A.n)) then 4 * A.K * cap else 0 := sum_le_sum fun v _ => h₃ v
    _ = #({e.1, tip e} : Finset (Vtx A.n)) * (4 * A.K * cap) := by
        rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    _ ≤ 2 * (4 * A.K * cap) := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_two) (by positivity)
    _ = _ := by ring

/-! #### The factors of the amplitude -/

/-- **The transport through the right steps at the seams.** They do not lead out of the core of the edge. -/
theorem moves_seams_right (t : SeamScales A) (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n))
    (ξ : ∀ v, Cfg (A.dsk v) q) (C : Finset (Finset (Site L))) (e : Edg A.n) :
    Moves ((t.seams exc ξ).patch ((t.ops exc ξ H).cut C)).Vamp (A.edgeCore e) (A.edgeCore e)
      (2 * (flowConst * (#(A.edgeCore e) * b))) := by
  classical
  set P := (t.seams exc ξ).patch ((t.ops exc ξ H).cut C) with hP
  have hcore : ∀ Z ∈ (t.seams exc ξ).seams, ¬ Disjoint (t.region exc ξ Z) (A.edgeCore e) →
      Z.Nonempty ∧ Z ⊆ t.region exc ξ Z ∧ t.region exc ξ Z ⊆ A.edgeCore e := fun Z hZ h =>
    region_subset_core (w := 0) (Nat.zero_le _) hZ fun h' => h (h'.mono_right (subset_thicken _ _))
  rw [P.Vamp_eq]
  refine Moves.of_list (S := t.region exc ξ) (c := fun Z => flowConst * ‖P.k Z‖)
    (fun Z hZ => P.gate_supp_subset rapid_F hZ) (fun Z _ => P.gate_costLE rapid_F Z)
    (fun Z _ => mul_nonneg flowConst_nonneg (norm_nonneg _))
    (reachOf_subset_of_closed Subset.rfl fun Z hZ h => (hcore Z (List.mem_reverse.mp hZ) h).2.2)
    (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  -- the costs of the seams near the edge
  change (((t.seams exc ξ).seams.filter _).map _).sum ≤ _
  rw [List.sum_map_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ flowConst_nonneg
  rw [← List.sum_toFinset _ ((t.seams exc ξ).nodup.filter _)]
  refine le_trans ?_ (sum_meet_le H univ (A.edgeCore e))
  refine le_trans (sum_le_sum fun Z hZ => ?_) (sum_le_sum_of_subset_of_nonneg (fun Z hZ => ?_)
    fun _ _ _ => norm_nonneg _)
  · have h₁ := (List.mem_filter.mp (List.mem_toFinset.mp hZ)).1
    exact norm_cut_kop_le (G.mem_order.mp (mem_seams.mp h₁).1).2
  · obtain ⟨h₁, h₂⟩ := List.mem_filter.mp (List.mem_toFinset.mp hZ)
    obtain ⟨⟨x, hx⟩, h₃, h₄⟩ := hcore Z h₁ (of_decide_eq_true h₂)
    exact mem_filter.mpr ⟨mem_univ _, not_disjoint_iff.mpr ⟨x, hx, h₄ (h₃ hx)⟩⟩

/-- **The transport through the left steps at the seams.** -/
theorem moves_seams_left (t : SeamScales A) (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n))
    (ξ : ∀ v, Cfg (A.dsk v) q) (C : Finset (Finset (Site L))) (e : Edg A.n) (hw : w ≤ A.u) :
    Moves (((t.seams exc ξ).patch ((t.ops exc ξ H).cut C)).Uampᴴ) (thicken (A.edgeCore e) w)
      (thicken (A.edgeCore e) w) 0 := by
  set P := (t.seams exc ξ).patch ((t.ops exc ξ H).cut C) with hP
  rw [P.Uamp_conjTranspose]
  exact Moves.of_unitary_list (S := t.region exc ξ) (fun Z hZ => P.gate_supp_subset rapid_A hZ)
    (fun Z _ => P.gate_isUnitary Z) (reachOf_subset_of_closed Subset.rfl fun Z hZ h =>
      (region_subset_core hw hZ h).2.2.trans (subset_thicken _ _))

/-- **The transport through the root of the opened disks.** The fields and the ordinary terms between the
designated lines are exact roots, and they do not lead out of the core of the edge. -/
theorem moves_extraRoot (t : SeamScales A) (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n))
    (ξ : ∀ v, Cfg (A.dsk v) q) (hcap₀ : 0 ≤ cap) (hcap : ∀ v ∉ exc, ∀ a, ‖(ξ v).P a‖ ≤ cap)
    (C : Finset (Finset (Site L))) (e : Edg A.n) :
    Moves ((t.seams exc ξ).extraRoot ((t.ops exc ξ H).cut C)) (A.edgeCore e) (A.edgeCore e)
      (2 * (#(A.edgeCore e) * b + 8 * (A.K * cap))) := by
  classical
  refine Moves.of_root (s := (t.seams exc ξ).extra) (k := (t.ops exc ξ H).cut C) (S := id)
    (fun Z _ => ((t.ops exc ξ H).cut C).supp Z) (fun Z hZ _ => ?_) (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  · by_cases h : Disjoint Z (A.edgeCore e)
    · exact .inr h
    · exact .inl (extra_subset_core (mem_extra.mp hZ) h)
  · refine (sum_le_sum fun Z _ => norm_cut_kop_le_add Z).trans ?_
    rw [sum_add_distrib]
    exact add_le_add (sum_meet_le H _ _) (sum_fieldAt_le hcap₀ hcap _ fun Z hZ => (mem_filter.mp hZ).2)

end Near

/-- **The transport through a replaced amplitude**, after the deletion of any terms. The similarity by the
amplitude moves the operators on the bands of the edge `e` to operators near the core of the edge. The free
sites of the opened disks are not touched. The logarithm of the norm is at most `K (1 + b) m²`, and four times
the number `4 A.K` of arcs of a disk times the bound for the norms of the fields. -/
theorem exists_moves_amp (ρ₀ M : ℕ) : ∃ (C₀ K : ℝ), 1 ≤ C₀ ∧ 0 ≤ K ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q ρ₀ b) {G : Scales L ρ₀} {A : MeshData G}
      (t : SeamScales A), G.M = M → C₀ * (1 + b) ≤ Real.log G.s → ∀ (exc : Finset (Vtx A.n))
        (ξ : ∀ v, Cfg (A.dsk v) q) {cap : ℝ}, 0 ≤ cap → (∀ v ∉ exc, ∀ a, ‖(ξ v).P a‖ ≤ cap) →
          ∀ (C : Finset (Finset (Site L))) (e : Edg A.n),
            Moves ((t.leftRule exc ξ).amp (t.rightRule exc ξ) ((t.ops exc ξ H).cut C)) (A.band e)
              (thicken (A.edgeCore e) G.zw \ excᶜ.biUnion A.unused)
              (K * (1 + b) * A.m ^ 2 + 16 * (A.K * cap)) := by
  obtain ⟨C₀, K, hC₀, hK, h₁⟩ := OrientedBase.exists_moves_tiltAmp ρ₀ M
  have hf := flowConst_nonneg
  refine ⟨C₀, 25 * (2 * flowConst + 2 + K), hC₀, by positivity, ?_⟩
  intro L q _ b H G A t hM hs exc ξ cap hcap₀ hcap C e
  have hb := WeightedEvolution.strength_nonneg H
  have hzw := t.zw_le_u
  set k := (t.ops exc ξ H).cut C with hk
  -- the factors of the amplitude
  have e₁ : (t.leftRule exc ξ).amp (t.rightRule exc ξ) k = ((t.seams exc ξ).patch k).Uampᴴ *
      (G.tiltAmp (H.only fun Z => (t.seams exc ξ).Old Z ∧ Z ∉ C ∧ A.Kept exc ξ Z) *
        (t.seams exc ξ).extraRoot k) * ((t.seams exc ξ).patch k).Vamp := by
    rw [leftRule, rightRule, Seams.amp_eq ((fits t exc ξ H).cut C), base_eq_ops]; rfl
  have m₁ := moves_seams_right t H exc ξ C e
  have m₂ := moves_extraRoot t H exc ξ hcap₀ hcap C e
  have m₃ := h₁ (H.only fun Z => (t.seams exc ξ).Old Z ∧ Z ∉ C ∧ A.Kept exc ξ Z) G hM hs (A.edgeCore e)
  have m₄ := moves_seams_left t H exc ξ C e hzw
  have m := (m₄.mul (m₃.mul m₂)).mul m₁
  rw [← hk, ← e₁] at m
  -- the amplitude does not act on the free sites
  have hsupp : SupportedOn (excᶜ.biUnion A.unused)ᶜ ((t.leftRule exc ξ).amp (t.rightRule exc ξ) k) :=
    GateRule.supportedOn_amp fun Z _ hne => by
      have h₂ := (LinkedAmplitude.cut_ne_zero hne).2
      exact subset_compl_iff_disjoint_right.mpr ((disjoint_biUnion_right _ _ _).mpr fun v hv =>
        disjoint_unused (mem_compl.mp hv) h₂)
  have hband : A.band e ⊆ (excᶜ.biUnion A.unused)ᶜ := subset_compl_iff_disjoint_right.mpr
    ((disjoint_corrCone_unused A exc e).mono_left ((band_subset_corrCone A exc e).trans subset_union_left))
  have m' := (m.mono (show A.band e ⊆ A.edgeCore e from subset_union_left) Subset.rfl le_rfl).inter hsupp
    (isUnit_amp (leftRule_isUnitary t exc ξ) _ _) hband
  rw [← sdiff_eq_inter_compl] at m'
  refine m'.mono Subset.rfl Subset.rfl ?_
  -- the costs
  have n₁ : ((#(A.edgeCore e) : ℕ) : ℝ) ≤ 25 * (A.m : ℝ) ^ 2 := by
    exact_mod_cast (card_le_card (subset_thicken _ _)).trans (card_near_core_le (A := A) (e := e) (w := 0)
      (Nat.zero_le _))
  have n₂ : ((#(thicken (A.edgeCore e) G.zw) : ℕ) : ℝ) ≤ 25 * (A.m : ℝ) ^ 2 := by
    exact_mod_cast card_near_core_le (A := A) (e := e) hzw
  have hm : (0 : ℝ) ≤ (A.m : ℝ) ^ 2 := by positivity
  have c₁ := mul_le_mul_of_nonneg_right n₁ hb
  have c₂ := mul_le_mul_of_nonneg_left c₁ hf
  have c₃ := mul_le_mul_of_nonneg_left n₂ (show 0 ≤ K * (1 + b) by positivity)
  have c₄ : 0 ≤ (2 * flowConst + 2) * (25 * (A.m : ℝ) ^ 2) := by positivity
  nlinarith

/-! ### The second pass -/

section Second
variable {L ρ₀ q : ℕ} {G : Scales L ρ₀} [NeZero L] {A : MeshData G} {b : ℝ}

/-- **The amplitude of the second pass after the cuts.** The outside factor and the inside factors form the
replaced amplitude without the terms that cross a cut line of a tested edge. For a `CutFamily` this is
`CutFamily.amp_cut`. -/
theorem cRO_mul_cRin (t : SeamScales A) (H : Interaction L q ρ₀ b) (exc : Finset (Vtx A.n))
    (ξ : ∀ v, Cfg (A.dsk v) q) : t.cRO H exc ξ * cprod univ (fun e : Tested exc => t.cRin H exc ξ e.1) =
      (t.leftRule exc ξ).amp (t.rightRule exc ξ)
        ((t.ops exc ξ H).cut (univ.biUnion fun e : Tested exc => A.ecut exc ξ e.1)) := by
  set C := univ.biUnion fun e : Tested exc => A.ecut exc ξ e.1 with hC
  have hst : ∀ (e : Tested exc) (Z : Finset (Site L)), Z ∈ A.ecut exc ξ e.1 → Straddles (A.corr e.1) Z :=
    fun e Z hZ => by
      rcases mem_union.mp hZ with hZ | hZ
      exacts [straddles_slab e.2.1 e.2.2 (central_labAt A 1) (central_labAt A 4)
          (labAt_strictMono (by decide)) (.inl rfl) hZ,
        straddles_slab e.2.1 e.2.2 (central_labAt A 1) (central_labAt A 4)
          (labAt_strictMono (by decide)) (.inr rfl) hZ]
  have hdc : ∀ e e' : Tested exc, e ≠ e' → Disjoint (A.corr e.1) (A.corr e'.1) := fun e e' h =>
    (disjoint_corr fun h' => h (Subtype.ext h')).mono subset_union_left subset_union_left
  have key := amp_eq_pieces (leftRule_isUnitary t exc ξ) (t.rightRule exc ξ) ((t.ops exc ξ H).cut C)
    (J := Tested exc) (X₀ := (univ.biUnion fun e : Tested exc => A.corr e.1)ᶜ) (X := fun e => A.corr e.1)
    (A₀ := fun Z => ∀ e : Tested exc, Disjoint Z (A.corr e.1)) (A := fun e Z => Z.Nonempty ∧ Z ⊆ A.corr e.1)
    hdc (fun e => disjoint_left.mpr fun x hx hx' => mem_compl.mp hx (mem_biUnion.mpr ⟨e, mem_univ e, hx'⟩))
    (fun Z _ hne => ?_) (fun Z _ _ h => ⟨fun x hx => mem_compl.mpr fun h' => ?_, fun e h' => ?_⟩)
    fun Z _ _ e h => ⟨h.2, fun e' h' => ?_⟩
  · -- the atoms in the pieces are not cut
    have k₀ : ((t.ops exc ξ H).cut C).keep (fun Z => ∀ e : Tested exc, Disjoint Z (A.corr e.1)) =
        (t.ops exc ξ H).keep fun Z => ∀ e : Tested exc, Disjoint Z (A.corr e.1) :=
      Ops.keep_eq_keep fun Z h => Ops.cut_of_notMem fun h' => by
        obtain ⟨e, -, h'⟩ := mem_biUnion.mp h'
        exact (hst e Z h').1 (h e)
    have k₁ : ∀ e : Tested exc, ((t.ops exc ξ H).cut C).keep (fun Z => Z.Nonempty ∧ Z ⊆ A.corr e.1) =
        (t.ops exc ξ H).keep fun Z => Z.Nonempty ∧ Z ⊆ A.corr e.1 := fun e =>
      Ops.keep_eq_keep fun Z h => Ops.cut_of_notMem fun h' => by
        obtain ⟨e', -, h'⟩ := mem_biUnion.mp h'
        by_cases he : e = e'
        · subst he; exact (hst e Z h').2 h.2
        · exact (hst e' Z h').1 (disjoint_of_subset_left h.2 (hdc e e' he))
    rw [key, k₀]
    exact congrArg _ (cprod_congr fun e _ => by rw [k₁]; rfl)
  · obtain ⟨hn, hne⟩ := LinkedAmplitude.cut_ne_zero hne
    by_contra hcon
    simp only [not_or, not_forall, not_exists] at hcon
    obtain ⟨⟨e, h₁⟩, h₂⟩ := hcon
    obtain ⟨x, hx, -⟩ := not_disjoint_iff.mp h₁
    rcases (corridor_regions e.2.1 e.2.2 hne).1 fun h => hn (mem_biUnion.mpr ⟨e, mem_univ e, h⟩) with h | h
    · exact h₂ e ⟨⟨x, hx⟩, h⟩
    · exact h₁ h
  · obtain ⟨e, -, h'⟩ := mem_biUnion.mp h'
    exact disjoint_left.mp (h e) hx h'
  · obtain ⟨⟨x, hx⟩, h'⟩ := h'
    exact disjoint_left.mp (h e) hx (h' hx)
  · by_contra he
    obtain ⟨⟨x, hx⟩, h₁⟩ := h
    exact disjoint_left.mp (hdc e' e he) (h'.2 hx) (h₁ hx)

/-- **All geometric fields for the cones of the corridors**, with the color `edgeColor e.1` of the tested edge
`e`. The parts are `zone_subset`, `cone_disjoint`, `avoid_unused`, `avoid_exc` and `diam_cone`. For
`avoid_exc` use `rim_subset_vtxBall`, `bandW_subset_vtxBall` or `disk_subset_vtxBall`. -/
theorem corridor_cones (t : SeamScales A) (exc : Finset (Vtx A.n)) :
    (∀ e : Tested exc, A.band e.1 ⊆ A.corrCone exc e.1) ∧
      (∀ e e' : Tested exc, e ≠ e' → edgeColor e.1 = edgeColor e'.1 →
        Disjoint (A.corrCone exc e.1) (A.corrCone exc e'.1)) ∧
      (∀ e : Tested exc, Disjoint (A.corrCone exc e.1 ∪ A.corr e.1) (excᶜ.biUnion A.unused)) ∧
      (∀ e : Tested exc, ∀ v ∈ exc, Disjoint (A.corrCone exc e.1 ∪ A.corr e.1) (A.vtxBall v (2 * A.r))) ∧
      ∀ e : Tested exc, DiamLE (A.corrCone exc e.1) (6 * A.m) :=
  ⟨fun e => band_subset_corrCone A exc e.1,
    fun _ _ h => disjoint_corrCone t.zw_le_u fun h' => h (Subtype.ext h'),
    fun e => disjoint_corrCone_unused A exc e.1,
    fun e _ hv => disjoint_corrCone_vtxBall t.zw_le_u e.2.1 e.2.2 hv,
    fun e => corrCone_diamLE t.zw_le_u exc e.1⟩

end Second

/-- **The transport of the second pass**, the field `CutPass.transport` for the tested corridors of a replaced
amplitude. The zones are the bands of the edges, the rotations `u e` are unitary, and the operations `T e` are
gates on the bands with logarithmic cost at most `Λ`. All fields of the opened disks have norm at most `cap`.
The hypothesis on `R_O ∏ R_in` is `cRO_mul_cRin` or `CutFamily.amp_cut`. The operations at the edges that have
a common end with `e` are reached through the opened disks. So the cone contains their bands, and the cost
contains `2 Λ` for at most `8` edges. For smaller zones use `Moves.mono`. -/
theorem exists_corridor_transport (ρ₀ M : ℕ) : ∃ (C₀ K : ℝ), 1 ≤ C₀ ∧ 0 ≤ K ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} {H : Interaction L q ρ₀ b} {G : Scales L ρ₀} {A : MeshData G}
      (t : SeamScales A), G.M = M → C₀ * (1 + b) ≤ Real.log G.s → ∀ {exc : Finset (Vtx A.n)}
        {ξ : ∀ v, Cfg (A.dsk v) q} {cap : ℝ}, 0 ≤ cap → (∀ v ∉ exc, ∀ a, ‖(ξ v).P a‖ ≤ cap) →
          ∀ {u : Tested exc → Op (Site L) q}, (∀ e, SupportedOn (A.band e.1) (u e)) →
            (∀ e, u e ∈ unitary (Op (Site L) q)) → ∀ {T : Tested exc → Gate (Site L) q} {Λ : ℝ},
              (∀ e, (T e).supp ⊆ A.band e.1) → 0 ≤ Λ → (∀ e, (T e).CostLE Λ) →
                ∀ {RO : Op (Site L) q} {Rin : Tested exc → Op (Site L) q} {C : Finset (Finset (Site L))},
                  RO * cprod univ Rin = (t.leftRule exc ξ).amp (t.rightRule exc ξ) ((t.ops exc ξ H).cut C) →
                    ∀ e : Tested exc, Moves (frame u (fun e => (T e).op) RO Rin) (A.band e.1)
                      (A.corrCone exc e.1) (K * (1 + b) * A.m ^ 2 + 16 * (A.K * cap) + 16 * Λ) := by
  obtain ⟨C₀, K, hC₀, hK, h₁⟩ := exists_moves_amp ρ₀ M
  refine ⟨C₀, K, hC₀, hK, ?_⟩
  intro L q _ b H G A t hM hs exc ξ cap hcap₀ hcap u hu hu' T Λ hT hΛ hTc RO Rin C hR e
  have m := h₁ H t hM hs exc ξ hcap₀ hcap C e.1
  rw [← hR] at m
  have hd : ∀ e e' : Tested exc, e ≠ e' → Disjoint (A.band e.1) (A.band e'.1) := fun e e' h =>
    (disjoint_corr fun h' => h (Subtype.ext h')).mono subset_union_right subset_union_right
  have hcard : #(univ.filter fun e' : Tested exc => Touch e.1 e'.1) ≤ 8 :=
    (card_le_card_of_injOn (t := {e' | Touch e.1 e'}) Subtype.val
      (fun e' he' => mem_coe.mpr ((mem_filter_univ _).mpr ((mem_filter_univ e').mp (mem_coe.mp he'))))
      fun _ _ _ _ h => Subtype.ext h).trans (card_touch_le e.1)
  have m' := Moves.frame hd hu hu' hT hΛ hTc m (s := univ.filter fun e' : Tested exc => Touch e.1 e'.1)
    (fun e' h => (mem_filter_univ e').mpr (by
      obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp h
      exact touch_of_near_core t.zw_le_u (mem_sdiff.mp hx').1 hx)) hcard
  refine m'.mono Subset.rfl (union_subset_union Subset.rfl fun x hx => ?_) (le_of_eq (by push_cast; ring))
  obtain ⟨e', he', hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨e'.1, (mem_filter_univ _).mpr ⟨e'.2, (mem_filter_univ e').mp he'⟩, hx⟩

end SeamScales

/-! ### Powers of the pitch -/

namespace MeshTransport

section Numbers
variable {L ρ₀ : ℕ} {G : Scales L ρ₀} {A : MeshData G}

/-- The number of arcs of a disk is small compared with the pitch. -/
theorem sixteen_mul_K_le (A : MeshData G) : 16 * A.K ≤ A.m := by
  have h₀ := A.toDiskLengths.scales
  have h₀' := A.sizes
  have h₁ : A.K = 2 * (A.r - 20 * A.u) / A.step + 1 := rfl
  have h₂ := Nat.div_le_self (2 * (A.r - 20 * A.u)) A.step
  omega

/-- A constant is small compared with the pitch, for large cells. -/
theorem const_mul_le_pitch {C C₀ b : ℝ} (hb : 0 ≤ b) (hC : C ≤ C₀) (hs : C₀ * (1 + b) ≤ Real.log G.s) :
    C * (1 + b) ≤ A.m := by
  have h₁ : (0 : ℝ) < G.s := Nat.cast_pos.mpr G.s_pos
  have h₂ : (G.s : ℝ) ≤ A.m := Nat.cast_le.mpr (G.s_le_side A.im)
  have h₃ := Real.log_le_sub_one_of_pos h₁
  have h₄ := mul_le_mul_of_nonneg_right hC (show 0 ≤ 1 + b by linarith)
  linarith

end Numbers

end MeshTransport

open MeshTransport in
/-- **The transport of the first pass with a power of the pitch.** The operations `T v` cost at most
`κ (1 + b) r D`, as in Proposition 10 for the cuts at the disks. Then a change is moved to the output at the
cost `m³`. -/
theorem MeshData.exists_disk_transport_pow (ρ₀ M : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} {H : Interaction L q ρ₀ b} {G : Scales L ρ₀} {A : MeshData G}, G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → G.zw ≤ A.D → ∀ {zone : Vtx A.n → Finset (Site L)},
        (∀ v, zone v ⊆ A.vtxBall v (A.r + 2 * A.D)) → ∀ {u : Vtx A.n → Op (Site L) q},
          (∀ v, SupportedOn (zone v) (u v)) → (∀ v, u v ∈ unitary (Op (Site L) q)) →
            ∀ {T : Vtx A.n → Gate (Site L) q}, (∀ v, (T v).supp ⊆ zone v) →
              (∀ v, (T v).CostLE (κ * (1 + b) * (A.r * A.D))) →
                ∀ {RO : Op (Site L) q} {Rin : Vtx A.n → Op (Site L) q}, RO * cprod univ Rin = G.tiltAmp H →
                  ∀ v, Moves (frame u (fun v => (T v).op) RO Rin) (zone v) (thicken (zone v) G.zw)
                    ((A.m : ℝ) ^ 3) := by
  obtain ⟨C₀, K, hC₀, hK, h₁⟩ := exists_disk_transport ρ₀ M
  refine ⟨C₀ + (25 * K + 2 * κ), by linarith, ?_⟩
  intro L q _ b H G A hM hs hzw zone hzone u hu hu' T hT hTc RO Rin hR v
  have hb := WeightedEvolution.strength_nonneg H
  have hb₁ : 0 ≤ 1 + b := by linarith
  refine (h₁ hM ((mul_le_mul_of_nonneg_right (by linarith) hb₁).trans hs) hzw hzone hu hu' hT (by positivity)
    hTc hR v).mono Subset.rfl Subset.rfl ?_
  have h₂ := const_mul_le_pitch (A := A) (C := 25 * K + 2 * κ) hb (by linarith) hs
  have h₃ : (A.D : ℝ) ≤ A.r := by exact_mod_cast (by have := A.toDiskLengths.scales; omega : A.D ≤ A.r)
  have h₄ : (A.r : ℝ) ≤ A.m := by exact_mod_cast (by have := A.sizes; omega : A.r ≤ A.m)
  have h₅ : (0 : ℝ) ≤ A.r := Nat.cast_nonneg _
  have h₆ : ((#(thicken (zone v) G.zw) : ℕ) : ℝ) ≤ 25 * (A.r : ℝ) ^ 2 := by
    exact_mod_cast card_diskCone_le hzw (hzone v)
  calc K * (1 + b) * #(thicken (zone v) G.zw) + 2 * (κ * (1 + b) * (A.r * A.D))
      ≤ K * (1 + b) * (25 * A.r ^ 2) + 2 * (κ * (1 + b) * (A.r * A.r)) := by gcongr
    _ = (25 * K + 2 * κ) * (1 + b) * A.r ^ 2 := by ring
    _ ≤ A.m * (A.m : ℝ) ^ 2 := by gcongr
    _ = _ := by ring

open MeshTransport in
/-- **The transport of the second pass with a power of the pitch.** If the fields have norms at most `m^a` and
the operations `T e` cost at most `m^a'`, then a change is moved to the output at the cost
`m^(max 2 a a' + 2)`. Since `r ≤ m`, a bound `r^a` for the fields is sufficient. -/
theorem SeamScales.exists_corridor_transport_pow (ρ₀ M : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] {b : ℝ} {H : Interaction L q ρ₀ b} {G : Scales L ρ₀} {A : MeshData G}
      (t : SeamScales A), G.M = M → C₀ * (1 + b) ≤ Real.log G.s → ∀ {exc : Finset (Vtx A.n)}
        {ξ : ∀ v, Cfg (A.dsk v) q} {a a' : ℕ}, (∀ v ∉ exc, ∀ i, ‖(ξ v).P i‖ ≤ (A.m : ℝ) ^ a) →
          ∀ {u : Tested exc → Op (Site L) q}, (∀ e, SupportedOn (A.band e.1) (u e)) →
            (∀ e, u e ∈ unitary (Op (Site L) q)) → ∀ {T : Tested exc → Gate (Site L) q},
              (∀ e, (T e).supp ⊆ A.band e.1) → (∀ e, (T e).CostLE ((A.m : ℝ) ^ a')) →
                ∀ {RO : Op (Site L) q} {Rin : Tested exc → Op (Site L) q} {C : Finset (Finset (Site L))},
                  RO * cprod univ Rin = (t.leftRule exc ξ).amp (t.rightRule exc ξ) ((t.ops exc ξ H).cut C) →
                    ∀ e : Tested exc, Moves (frame u (fun e => (T e).op) RO Rin) (A.band e.1)
                      (A.corrCone exc e.1) ((A.m : ℝ) ^ (max 2 (max a a') + 2)) := by
  obtain ⟨C₀, K, hC₀, hK, h₁⟩ := exists_corridor_transport ρ₀ M
  refine ⟨C₀ + K, by linarith, ?_⟩
  intro L q _ b H G A t hM hs exc ξ a a' hcap u hu hu' T hT hTc RO Rin C hR e
  have hb := WeightedEvolution.strength_nonneg H
  have hb₁ : 0 ≤ 1 + b := by linarith
  refine (h₁ t hM ((mul_le_mul_of_nonneg_right (by linarith) hb₁).trans hs) (by positivity) hcap hu hu' hT
    (by positivity) hTc hR e).mono Subset.rfl Subset.rfl ?_
  set h := max 2 (max a a') with hh
  have hm : (1000 : ℝ) ≤ A.m := by exact_mod_cast A.sizes.2.2.2.2
  have hm₀ : (0 : ℝ) ≤ A.m := by linarith
  have h₂ := const_mul_le_pitch (A := A) (C := K) hb (by linarith) hs
  have h₃ : 16 * (A.K : ℝ) ≤ A.m := by exact_mod_cast sixteen_mul_K_le A
  have key : ∀ k ≤ h, (A.m : ℝ) * (A.m : ℝ) ^ k ≤ (A.m : ℝ) ^ (h + 1) := fun k hk => by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have p₁ := (mul_le_mul_of_nonneg_right h₂ (pow_nonneg hm₀ 2)).trans (key 2 (le_max_left _ _))
  have p₂ := (mul_le_mul_of_nonneg_right h₃ (pow_nonneg hm₀ a)).trans
    (key a ((le_max_left _ _).trans (le_max_right _ _)))
  have p₃ := (mul_le_mul_of_nonneg_right (show (16 : ℝ) ≤ A.m by linarith) (pow_nonneg hm₀ a')).trans
    (key a' ((le_max_right _ _).trans (le_max_right _ _)))
  calc K * (1 + b) * A.m ^ 2 + 16 * (A.K * (A.m : ℝ) ^ a) + 16 * (A.m : ℝ) ^ a'
      ≤ 3 * (A.m : ℝ) ^ (h + 1) := by linarith
    _ ≤ A.m * (A.m : ℝ) ^ (h + 1) := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hm₀ _)
    _ = _ := by rw [← pow_succ']

end GibbsDepth
