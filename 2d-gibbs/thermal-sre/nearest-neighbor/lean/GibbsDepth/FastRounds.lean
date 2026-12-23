import GibbsDepth.FastInputs

/-!
# Local updates of whole cells

The updates of `LocalUpdates.lean` include one gate at a time. Here one update includes all gates whose
anchors lie in one cell of the lattice, for all lengths at once and in the inherited order. The cells have a
side comparable to the largest length, so a bounded number of colors is enough.

* `exists_cells`: the cells of a net, with a number of colors that depends only on the ratio of the range `X`
  of an update and the size `s` of a cell.
* `exists_cell_change`: the change of the product when the gates of one cell are included. It is a gate near
  the cell, and it is close to the identity since all gates are weak.
* `exists_round_cells`, `prepares_cells`: the updates of the cells of one color run in parallel, and one
  round for every color prepares the unit vector of the full list.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open LocalUpdates

namespace FastRounds

/-! ### Cells -/

section Cells
variable {L : ℕ} [NeZero L]

/-- A lower bound for the number of sites in a ball. -/
theorem sq_le_card_nbhd (x : Site L) {r : ℕ} (hr : r / 2 + 1 ≤ L) : (r + 1) ^ 2 ≤ 4 * #(nbhd {x} r) := by
  have h1 : box x.1 x.2 (r / 2 + 1) (r / 2 + 1) ⊆ nbhd {x} r := fun y hy => by
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_box.mp hy
    rw [mem_nbhd_singleton, Site.dist_comm, Site.dist]
    dsimp only
    rw [add_sub_cancel_left, add_sub_cancel_left]
    have h2 := cyc_natCast_le (L := L) i
    have h3 := cyc_natCast_le (L := L) j
    omega
  have h2 := card_le_card h1
  rw [card_box hr hr] at h2
  have h3 : r + 1 ≤ 2 * (r / 2 + 1) := by omega
  calc (r + 1) ^ 2 ≤ (2 * (r / 2 + 1)) ^ 2 := Nat.pow_le_pow_left h3 2
    _ = 4 * ((r / 2 + 1) * (r / 2 + 1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 h2

/-- A net: points at mutual distance more than `s` such that every site is within `s` of one of them. -/
theorem exists_net (L s : ℕ) [NeZero L] : ∃ P : Finset (Site L),
    (∀ a ∈ P, ∀ b ∈ P, a ≠ b → s < Site.dist a b) ∧ ∀ y, ∃ a ∈ P, Site.dist a y ≤ s := by
  classical
  obtain ⟨P, hP, hmax⟩ := exists_max_image
    ((univ : Finset (Finset (Site L))).filter fun P => ∀ a ∈ P, ∀ b ∈ P, a ≠ b → s < Site.dist a b)
    card ⟨∅, by simp⟩
  have hP' := (mem_filter.mp hP).2
  refine ⟨P, hP', fun y => ?_⟩
  by_contra h
  push Not at h
  have hy : y ∉ P := fun hy => by
    have := h y hy
    rw [Site.dist_self] at this
    omega
  have h1 := hmax (insert y P) (mem_filter.mpr ⟨mem_univ _, fun a ha b hb hab => ?_⟩)
  · rw [card_insert_of_notMem hy] at h1
    omega
  · rcases mem_insert.mp ha with ha' | ha' <;> rcases mem_insert.mp hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hab
    · rw [ha', Site.dist_comm]; exact h b hb'
    · rw [hb']; exact h a ha'
    · exact hP' a ha' b hb' hab

/-- **Cells with a bounded number of colors.** For every `B` there is a number `Kc` of colors with the
following property. The sites are divided into cells: `β y` is the center of the cell of `y`, within `s` of
`y`. The balls of radius `X ≤ B s` about different centers of one color are disjoint. -/
theorem exists_cells (B : ℕ) : ∃ Kc : ℕ, ∀ (L s X : ℕ) [NeZero L], 1 ≤ s → s ≤ L → X ≤ B * s →
    ∃ (P : Finset (Site L)) (β : Site L → Site L) (color : Site L → Fin Kc),
      (∀ y, β y ∈ P ∧ Site.dist (β y) y ≤ s) ∧
      ∀ a ∈ P, ∀ b ∈ P, a ≠ b → color a = color b → Disjoint (nbhd {a} X) (nbhd {b} X) := by
  classical
  refine ⟨16 * (4 * B + 2) ^ 2 + 1, fun L s X _ hs hsL hX => ?_⟩
  obtain ⟨P, hP, hcov⟩ := exists_net L s
  choose β hβ using hcov
  have hcount : ∀ a ∈ P, #{b ∈ P | b ≠ a ∧ Site.dist a b ≤ 2 * X} ≤ 16 * (4 * B + 2) ^ 2 := by
    intro a _
    -- the balls of radius `s / 2` about the points of the net are disjoint
    set Q := {b ∈ P | b ≠ a ∧ Site.dist a b ≤ 2 * X} with hQ
    have h1 : #(Q.biUnion fun b => nbhd {b} (s / 2)) = ∑ b ∈ Q, #(nbhd {b} (s / 2)) :=
      card_biUnion fun b hb b' hb' hbb => by
        change Disjoint (nbhd {b} (s / 2)) (nbhd {b'} (s / 2))
        rw [disjoint_nbhd_nbhd, disjoint_singleton_left, mem_nbhd_singleton, Site.dist_comm]
        have := hP b (mem_filter.mp hb).1 b' (mem_filter.mp hb').1 hbb
        omega
    have h2 : (Q.biUnion fun b => nbhd {b} (s / 2)) ⊆ nbhd {a} (2 * X + s / 2) := fun y hy => by
      obtain ⟨b, hb, hy⟩ := mem_biUnion.mp hy
      rw [mem_nbhd_singleton] at hy ⊢
      have h3 := (mem_filter.mp hb).2.2
      have := Site.dist_triangle a b y
      omega
    have h3 := (card_le_card h2).trans (card_nbhd_singleton_le a _)
    rw [h1] at h3
    have h4 : #Q * (s / 2 + 1) ^ 2 ≤ 4 * ∑ b ∈ Q, #(nbhd {b} (s / 2)) := by
      rw [mul_sum, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun b _ => sq_le_card_nbhd b (by omega)
    have h5 : #Q * (2 * (s / 2 + 1)) ^ 2 ≤ 16 * (2 * (2 * X + s / 2) + 1) ^ 2 := by
      calc #Q * (2 * (s / 2 + 1)) ^ 2 = 4 * (#Q * (s / 2 + 1) ^ 2) := by ring
        _ ≤ 4 * (4 * (2 * (2 * X + s / 2) + 1) ^ 2) :=
            Nat.mul_le_mul_left 4 (h4.trans (Nat.mul_le_mul_left 4 h3))
        _ = _ := by ring
    have h6 : 2 * (2 * X + s / 2) + 1 ≤ (4 * B + 2) * s := by
      have h7 : 4 * X ≤ 4 * B * s := by rw [mul_assoc]; exact Nat.mul_le_mul_left 4 hX
      have h8 : (4 * B + 2) * s = 4 * B * s + 2 * s := by ring
      omega
    have h7 : s ^ 2 ≤ (2 * (s / 2 + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h8 : #Q * s ^ 2 ≤ 16 * (4 * B + 2) ^ 2 * s ^ 2 :=
      calc #Q * s ^ 2 ≤ #Q * (2 * (s / 2 + 1)) ^ 2 := Nat.mul_le_mul_left _ h7
        _ ≤ 16 * (2 * (2 * X + s / 2) + 1) ^ 2 := h5
        _ ≤ 16 * ((4 * B + 2) * s) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h6 2)
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h8 (by positivity)
  obtain ⟨c, hc⟩ := exists_coloring_finset (fun a b : Site L => Site.dist a b ≤ 2 * X) P
    (fun a _ b _ h => (Site.dist_comm b a).trans_le h) hcount
  refine ⟨P, β, c, fun y => hβ y, fun a ha b hb hab h => ?_⟩
  rw [disjoint_nbhd_nbhd, disjoint_singleton_left, mem_nbhd_singleton, Site.dist_comm]
  exact fun h1 => hc a ha b hb hab (by omega) h

end Cells

/-! ### The rounds -/

section Rounds
variable {L q : ℕ} [NeZero L] [NeZero q] {w : Word (Site L) q} {ρ X₁ Xd Xw X₂ T d₁ d₂ : ℕ} {ε₁ ε₂ κ : ℝ}
  {ι : Type*} [DecidableEq ι] {x : ι → Site L} {l : Finset ι → List (Gate (Site L) q)}

/-- **One round.** The list `l S` contains the gates of the cells in `S`. If one more cell `b` is included,
the product changes by a gate near the center `x b`. The cells `cs` have centers with disjoint balls of
radius `X₂`. They are included in parallel, and their errors add. -/
theorem exists_round_cells (hready : ∀ S, Ready w ρ X₁ Xd Xw X₂ T d₁ d₂ ε₁ ε₂ κ (l S))
    (hl : ∀ S b, b ∉ S → ∃ g : Gate (Site L) q, gprod (l (insert b S)) = g.op * gprod (l S) ∧
      g.size ≤ 1 / 4 ∧ g.supp ⊆ nbhd {x b} ρ) (hε₁ : 0 ≤ ε₁) (hX : Xw ≤ X₂) (S : Finset ι) {cs : List ι}
    (hcs : cs.Nodup) (hd : ∀ b ∈ cs, b ∉ S)
    (hfar : cs.Pairwise fun i j => Disjoint (nbhd {x i} X₂) (nbhd {x j} X₂)) :
    ∃ U : Op (Site L) q, DepthOn (suppUnion (fun i => nbhd {x i} X₂) cs) (2 * d₁ + 2 * d₂) U ∧
      ∃ θ : ℂ, ‖θ‖ = 1 ∧ vnorm (U *ᵥ gateVec w (l S) - θ • gateVec w (l (S ∪ cs.toFinset))) ≤
        cs.length * (4 * ε₁ + 4 * ε₂ + 10 * κ) := by
  induction cs with
  | nil =>
    refine ⟨1, .one _ _, 1, norm_one, ?_⟩
    rw [one_mulVec, one_smul, List.toFinset_nil, union_empty, sub_self, vnorm_zero]
    simp
  | cons b cs ih =>
    obtain ⟨hb, hcs'⟩ := List.nodup_cons.mp hcs
    obtain ⟨hfb, hfar'⟩ := List.pairwise_cons.mp hfar
    obtain ⟨U, hU, θ, hθ, h1⟩ := ih hcs' (fun j hj => hd j (List.mem_cons_of_mem b hj)) hfar'
    have hbS : b ∉ S ∪ cs.toFinset := by
      rw [mem_union, List.mem_toFinset, not_or]
      exact ⟨hd b List.mem_cons_self, hb⟩
    obtain ⟨g, hg, hsize, hsupp⟩ := hl _ b hbS
    obtain ⟨V, hV, θ', hθ', h2⟩ := exists_update (hready _) (hready _) hε₁ hX hg hsize hsupp
    have e : S ∪ (b :: cs).toFinset = insert b (S ∪ cs.toFinset) := by
      rw [List.toFinset_cons, union_insert]
    refine ⟨V * U, hV.par (disjoint_suppUnion_right.mpr hfb) hU, θ * θ',
      by rw [norm_mul, hθ, hθ', one_mul], ?_⟩
    have e1 : vnorm ((V * U) *ᵥ gateVec w (l S) - V *ᵥ (θ • gateVec w (l (S ∪ cs.toFinset)))) ≤
        cs.length * (4 * ε₁ + 4 * ε₂ + 10 * κ) := by
      rwa [← mulVec_mulVec, ← mulVec_sub, vnorm_unitary_mulVec hV.unitary]
    have e2 : vnorm (V *ᵥ (θ • gateVec w (l (S ∪ cs.toFinset))) - (θ * θ') •
        gateVec w (l (insert b (S ∪ cs.toFinset)))) ≤ 4 * ε₁ + 4 * ε₂ + 10 * κ := by
      rwa [mulVec_smul, ← smul_smul, ← smul_sub, vnorm_smul, hθ, one_mul]
    rw [e]
    refine (vnorm_sub_le_add _ _ _).trans ((add_le_add e1 e2).trans_eq ?_)
    rw [List.length_cons]
    push_cast
    ring

/-- **All rounds.** One round for every color includes all cells of `P`. -/
theorem prepares_cells (hready : ∀ S, Ready w ρ X₁ Xd Xw X₂ T d₁ d₂ ε₁ ε₂ κ (l S))
    (hl : ∀ S b, b ∉ S → ∃ g : Gate (Site L) q, gprod (l (insert b S)) = g.op * gprod (l S) ∧
      g.size ≤ 1 / 4 ∧ g.supp ⊆ nbhd {x b} ρ) (hε₁ : 0 ≤ ε₁) (hX : Xw ≤ X₂) (h0 : l ∅ = []) (P : Finset ι)
    {Kc : ℕ} {color : ι → Fin Kc} (hcolor : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → color a = color b →
      Disjoint (nbhd {x a} X₂) (nbhd {x b} X₂)) :
    Prepares w (l P) (Kc * (2 * d₁ + 2 * d₂)) (#P * (4 * ε₁ + 4 * ε₂ + 10 * κ)) := by
  have key : ∀ j ≤ Kc, Prepares w (l (P.filter fun b => (color b : ℕ) < j)) (j * (2 * d₁ + 2 * d₂))
      (#(P.filter fun b => (color b : ℕ) < j) * (4 * ε₁ + 4 * ε₂ + 10 * κ)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have e : (P.filter fun b => (color b : ℕ) < 0) = ∅ :=
        filter_eq_empty_iff.mpr fun b _ => Nat.not_lt_zero _
      rw [e, h0]
      exact (Prepares.nil w).mono (Nat.zero_le _) (by simp)
    | succ j ih =>
      intro hj
      set S := P.filter fun b => (color b : ℕ) < j with hS
      set Q := P.filter fun b => (color b : ℕ) = j with hQ
      have e : (P.filter fun b => (color b : ℕ) < j + 1) = S ∪ Q := by
        rw [hS, hQ, ← filter_or]
        exact filter_congr fun b _ => Nat.lt_succ_iff_lt_or_eq
      have hdis : Disjoint S Q := disjoint_filter.mpr fun b _ h h' => absurd h' h.ne
      obtain ⟨U, hU, hU'⟩ := exists_round_cells hready hl hε₁ hX S (cs := Q.toList) (nodup_toList Q)
        (fun b hb => disjoint_right.mp hdis (mem_toList.mp hb))
        ((nodup_toList Q).imp_of_mem fun {a b} ha hb hab => by
          obtain ⟨ha1, ha2⟩ := mem_filter.mp (mem_toList.mp ha)
          obtain ⟨hb1, hb2⟩ := mem_filter.mp (mem_toList.mp hb)
          exact hcolor a ha1 b hb1 hab (Fin.ext (ha2.trans hb2.symm)))
      rw [toList_toFinset, length_toList] at hU'
      rw [e, card_union_of_disjoint hdis]
      refine ((ih (by omega)).step ⟨U, hU, hU'⟩).mono (le_of_eq (by ring)) (le_of_eq ?_)
      push_cast
      ring
  have h := key Kc le_rfl
  rwa [filter_true_of_mem fun b _ => (color b).2] at h

end Rounds

/-! ### The change in one cell -/

section Change
variable {L q : ℕ} [NeZero L]

/-- The gates of a list whose anchors lie in the cells with centers in `S`, in the inherited order. -/
def cellGates (β : Site L → Site L) (S : Finset (Site L)) (l : List (Gate (Site L) q)) :
    List (Gate (Site L) q) := l.filter fun g => decide (β (BlockGrouping.anchor g.supp) ∈ S)

theorem cellGates_empty (β : Site L → Site L) (l : List (Gate (Site L) q)) : cellGates β ∅ l = [] :=
  List.filter_eq_nil_iff.mpr fun g _ => by simp

theorem cellGates_eq_self {β : Site L → Site L} {S : Finset (Site L)} (h : ∀ y, β y ∈ S)
    (l : List (Gate (Site L) q)) : cellGates β S l = l :=
  List.filter_eq_self.mpr fun _ _ => decide_eq_true (h _)

/-- The total size of gates that meet a region, for a list of disjoint layers. -/
theorem sum_size_le {ls : List (List (Gate (Site L) q))} (hdis : ∀ l ∈ ls, DisjointLayer l) {η : ℝ}
    (hη : 0 ≤ η) (hsize : ∀ g ∈ ls.flatten, g.size ≤ η) {W : Finset (Site L)} {m : List (Gate (Site L) q)}
    (hm : m.Sublist ls.flatten) (hW : ∀ g ∈ m, ¬ Disjoint g.supp W) :
    (m.map Gate.size).sum ≤ (ls.length * #W : ℕ) * η := by
  have h1 : m.Sublist (ls.flatten.filter fun g => decide (¬ Disjoint g.supp W)) := by
    have h2 := hm.filter fun g => decide (¬ Disjoint g.supp W)
    rwa [List.filter_eq_self.mpr fun g hg => decide_eq_true (hW g hg)] at h2
  have h2 := List.sum_le_card_nsmul (m.map Gate.size) η fun s hs => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hs
    exact hsize g (hm.subset hg)
  rw [List.length_map, nsmul_eq_mul] at h2
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ hη)
  exact_mod_cast h1.length_le.trans (LengthSteps.length_filter_meet_le hdis W)

/-- **The change in one cell.** The list `ls` contains layers of disjoint weak gates with total diameter `R`,
and `us` is a list of unitary gates. Include the gates of the cell with the center `b` in addition to those
of the cells in `S`, all conjugated by `us`. The product changes by a gate within `ρ` of `b` that is close to
the identity. -/
theorem exists_cell_change {β : Site L → Site L} {s r R R' ρ : ℕ} {η : ℝ} {ls : List (List (Gate (Site L) q))}
    {us : List (Gate (Site L) q)} (hβ : ∀ y, Site.dist (β y) y ≤ s) (hdis : ∀ l ∈ ls, DisjointLayer l)
    (hls : TotalDiamLE Gate.supp ls R) (hne : ∀ g ∈ ls.flatten, g.supp.Nonempty)
    (hdiam : ∀ g ∈ ls.flatten, DiamLE g.supp r) (hη0 : 0 ≤ η) (hsize : ∀ g ∈ ls.flatten, g.size ≤ η)
    (hus : ∀ g ∈ us, g.IsUnitary) (hcone : ∀ Z, cone us Z ⊆ nbhd Z R') (hρ : s + r + R + R' ≤ ρ)
    (hη : (ls.length * (2 * ρ + 1) ^ 2 : ℕ) * η ≤ 1 / 100) (S : Finset (Site L)) {b : Site L} (hb : b ∉ S) :
    ∃ g : Gate (Site L) q, gprod ((cellGates β (insert b S) ls.flatten).map (Gate.conj us)) =
        g.op * gprod ((cellGates β S ls.flatten).map (Gate.conj us)) ∧ g.size ≤ 1 / 4 ∧
        g.supp ⊆ nbhd {b} ρ := by
  classical
  set l := ls.flatten with hl
  set box : Gate (Site L) q → Site L := fun g => β (BlockGrouping.anchor g.supp) with hbox
  -- the gates of the cell are within `s + r` of the center
  have hnear : ∀ g ∈ l, box g = b → g.supp ⊆ nbhd {b} (s + r) := fun g hg hgb y hy => by
    have h1 := hβ (BlockGrouping.anchor g.supp)
    have h2 := BlockGrouping.dist_anchor_le (hdiam g hg) hy
    have h3 := Site.dist_triangle b (BlockGrouping.anchor g.supp) y
    rw [show β (BlockGrouping.anchor g.supp) = b from hgb] at h1
    rw [mem_nbhd_singleton]
    omega
  -- the total size of gates near the cell
  have hsum : ∀ m : List (Gate (Site L) q), m.Sublist l → (∀ g ∈ m, g.supp ⊆ nbhd {b} ρ) →
      (m.map Gate.size).sum ≤ 1 / 100 := fun m hm hmW => by
    refine (sum_size_le hdis hη0 hsize hm (W := nbhd {b} ρ) fun g hg hd => ?_).trans (le_trans ?_ hη)
    · obtain ⟨y, hy⟩ := hne g (hm.subset hg)
      exact Finset.disjoint_left.mp hd hy (hmW g hg hy)
    · refine mul_le_mul_of_nonneg_right ?_ hη0
      exact_mod_cast Nat.mul_le_mul_left _ (card_nbhd_singleton_le b ρ)
  -- the ratio of the two products without the frame
  let G : Gate (Site L) q → Gate (Site L) q := fun g => if decide (box g ∈ S) then g else Gate.idle g.supp
  let G' : Gate (Site L) q → Gate (Site L) q := fun g =>
    if decide (box g ∈ insert b S) then g else Gate.idle g.supp
  have hS : ∀ g ∈ l, (G g).supp ⊆ g.supp := fun g _ => by
    change (if decide (box g ∈ S) then g else Gate.idle g.supp).supp ⊆ _
    split_ifs <;> exact Subset.rfl
  have hS' : ∀ g ∈ l, (G' g).supp ⊆ g.supp := fun g _ => by
    change (if decide (box g ∈ insert b S) then g else Gate.idle g.supp).supp ⊆ _
    split_ifs <;> exact Subset.rfl
  have hsame : ∀ g ∈ l, ¬ box g = b → (G g).op = (G' g).op := fun g _ hg => by
    have h1 : (box g ∈ insert b S) ↔ (box g ∈ S) := by rw [mem_insert, or_iff_right hg]
    change (if decide (box g ∈ S) then g else Gate.idle g.supp).op =
      (if decide (box g ∈ insert b S) then g else Gate.idle g.supp).op
    simp only [h1]
  have hdiff : ∀ g ∈ l, box g = b → (G' g).op = g.op * (G g).op := fun g _ hg => by
    change (if decide (box g ∈ insert b S) then g else Gate.idle g.supp).op =
      g.op * (if decide (box g ∈ S) then g else Gate.idle g.supp).op
    rw [hg, if_pos (by simp), if_neg (by simpa using hb)]
    exact (Matrix.mul_one _).symm
  have hcost : ∀ g ∈ l, (G g).CostLE g.size := fun g _ => by
    change (if decide (box g ∈ S) then g else Gate.idle g.supp).CostLE g.size
    split_ifs
    exacts [g.costLE_size, (Gate.isUnitary_idle _).costLE g.size_nonneg]
  have eG : gprod (l.map G) = gprod (cellGates β S l) := by
    have h1 := gprod_map_idle (fun g => decide (box g ∈ S)) Gate.supp (fun g => g) l
    rw [List.map_id'] at h1
    exact h1
  have eG' : gprod (l.map G') = gprod (cellGates β (insert b S) l) := by
    have h1 := gprod_map_idle (fun g => decide (box g ∈ insert b S)) Gate.supp (fun g => g) l
    rw [List.map_id'] at h1
    exact h1
  set D := Gate.ratioLeft Gate.supp (fun g => box g = b) l G G' hS hS' hsame with hD
  refine ⟨Gate.conj us D, ?_, ?_, ?_⟩
  · have h1 : D.op * gprod (cellGates β S l) = gprod (cellGates β (insert b S) l) := by
      rw [hD, Gate.ratioLeft_op, ← eG, mul_ginv_mul_gprod, eG']
    rw [gprod_map_conj, gprod_map_conj, Gate.conj_op, ← h1]
    simp only [Matrix.mul_assoc, gprod_mul_ginv_mul]
  · -- the size
    rw [Gate.size_conj_of_isUnitary hus]
    have h1 := Gate.size_ratioLeft_le_of_cost (S := Gate.supp) (D := fun g => box g = b) (l := l) (G := G)
      (G' := G') (E := fun g => g) (c := Gate.size) (K := 1 / 100) hS hS' hsame hdiff hcost
      (fun g _ => g.size_nonneg) fun g hg hgb => ?_
    · have h2 : ((l.filter fun g => decide (box g = b)).map fun g => g.size).sum ≤ 1 / 100 :=
        hsum _ List.filter_sublist fun g hg => by
          obtain ⟨h3, h4⟩ := List.mem_filter.mp hg
          exact (hnear g h3 (of_decide_eq_true h4)).trans (nbhd_mono Subset.rfl (by omega))
      refine h1.trans ?_
      have h3 : Real.exp (2 * (1 / 100)) ≤ 2 := by
        have := GateCalculus.exp_sub_one_le_two_mul (x := 2 * (1 / 100)) (by norm_num) (by norm_num)
        linarith
      have h4 : ((l.filter fun g => decide (box g = b)).map fun g => g.size).sum * Real.exp (2 * (1 / 100)) ≤
          1 / 50 := by
        have h5 : 0 ≤ ((l.filter fun g => decide (box g = b)).map fun g => g.size).sum :=
          List.sum_nonneg fun x hx => by
            obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
            exact g.size_nonneg
        nlinarith [Real.exp_pos (2 * (1 / 100) : ℝ)]
      have h5 := Real.exp_le_exp.mpr h4
      have h6 := GateCalculus.exp_sub_one_le_two_mul (x := 1 / 50) (by norm_num) (by norm_num)
      linarith
    · -- the gates in the cone of a gate of the cell
      have h2 := hls.reachedRev_subset (D := fun _ => False) (Z := g.supp) (W := ∅) fun _ _ h => h.elim
      rw [union_empty] at h2
      refine hsum _ (reachedRev_sublist _ _ _ _) fun g' hg' => ?_
      refine ((subset_suppUnion hg').trans subset_union_right).trans (h2.trans ?_)
      refine (nbhd_mono (hnear g hg hgb) le_rfl).trans ?_
      rw [nbhd_nbhd]
      exact nbhd_mono Subset.rfl (by omega)
  · -- the support
    rw [Gate.conj_supp, hD, Gate.ratioLeft_supp]
    refine (hcone _).trans ((nbhd_mono hls.suppUnion_reachedRev_subset le_rfl).trans ?_)
    have h1 : suppUnion Gate.supp (l.filter fun g => decide (box g = b)) ⊆ nbhd {b} (s + r) :=
      suppUnion_subset_iff.mpr fun g hg => by
        obtain ⟨h3, h4⟩ := List.mem_filter.mp hg
        exact hnear g h3 (of_decide_eq_true h4)
    rw [nbhd_nbhd]
    refine (nbhd_mono h1 le_rfl).trans ?_
    rw [nbhd_nbhd]
    exact nbhd_mono Subset.rfl (by omega)

end Change

end FastRounds

end GibbsDepth
