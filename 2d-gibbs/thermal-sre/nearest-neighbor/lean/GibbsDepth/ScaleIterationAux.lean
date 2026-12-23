import GibbsDepth.CircuitResolution

/-!
# The start and the end of the iteration of the change of scale with circuits

* `ScaleIteration.exists_start`: a geometric resolution (`BranchSum`) at the start length is a resolution with
  exact circuits and exact data (`ScaleResolution`). In every branch the scalar gates are moved into the
  weight, the weak gates are moved to the left of the unitary ones, the unitary frame is regrouped into three
  layers of boxes, and the weak gates of every layer are grouped into boxes of three colors. All gates are
  synthesized exactly.
* `ScaleIteration.circuitResolutionF_of_scale`: the end. The maximally mixed input spins are resolved into
  letters.
* `ScaleIteration.circuitResolutionF_of_one`: the case of local dimension one, without gates.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace ScaleIteration
open WordPhase

/-! ### Exact data by exact synthesis -/

section Data
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {F T T' : ℕ} {a : ℝ} {g : Gate V q}

theorem exactData_mono (h : ExactData F T a g) (hT : T ≤ T') : ExactData F T' a g := by
  obtain ⟨y, r, hy, hr, hu, e⟩ := h
  exact ⟨y, r, hy.mono (Nat.mul_le_mul_left F hT) hT, hr.mono (Nat.mul_le_mul_left F hT) hT, hu, e⟩

/-- A small gate on few spins has exact data with one work spin. -/
theorem exactData_of_size_le (hq : 2 ≤ q) (ha : 0 < a) (h : g.size ≤ a)
    (hF : synthDepth q (#g.supp + 1) ≤ F) : ExactData F 1 a g := by
  have h1 : ∀ A : Op g.supp q, ‖A‖ ≤ a → HasBlock (F * 1) 1 a A := fun A hA => by
    have h2 := HasBlock.of_norm_le hq (SupportedOn.univ A) ha hA
    rw [card_univ, Fintype.card_coe] at h2
    exact h2.mono (by rw [mul_one]; exact hF) le_rfl
  have h2 := norm_nonneg (g.inv - 1)
  rw [Gate.size] at h
  refine ⟨restrict g.supp (g.op - 1), 0, h1 _ ((norm_restrict_le _ _).trans (by linarith)),
    h1 _ (by rw [norm_zero]; exact ha.le), by simp, by simp⟩

end Data

section Torus
variable {L q : ℕ} [NeZero L]

/-! ### Grouping the weak gates of one layer -/

/-- **Grouping a commuting layer into boxes of three colors.** The gates `f g` commute, and the support of
`f g` is near the support of `g`, for the gates `g` of a disjoint layer `m` without scalar gates. The product
is the product of three layers of gates on disjoint boxes. -/
theorem exists_groups {r ρ : ℕ} {η : ℝ} {m : List (Gate (Site L) q)} (hm : DisjointLayer m)
    (hne : ∀ g ∈ m, g.supp.Nonempty) (hr : ∀ g ∈ m, DiamLE g.supp r)
    (f : Gate (Site L) q → Gate (Site L) q)
    (hf : ∀ g ∈ m, (f g).supp ⊆ nbhd g.supp ρ ∧ (f g).size ≤ η)
    (hc : m.Pairwise fun g h => Commute (f g).op (f h).op) (hη0 : 0 ≤ η)
    (hη : ((12 * (1 + (r + ρ))) ^ 2 : ℕ) * η ≤ 1) :
    ∃ ls : List (List (Gate (Site L) q)), ls.length = 3 ∧ (∀ l ∈ ls, DisjointLayer l) ∧
      (∀ g ∈ ls.flatten, BoxLE g.supp (12 * (1 + (r + ρ))) ∧
        g.size ≤ 2 * (((12 * (1 + (r + ρ))) ^ 2 : ℕ) * η)) ∧ gprod ls.flatten = gprod (m.map f) := by
  classical
  obtain ⟨color, region, hball, hdisj, hside⟩ := exists_three_colors L (r + ρ)
  -- a site of the support of a gate, and the block of the gate
  let a : Gate (Site L) q → Site L := fun g => BlockGrouping.anchor g.supp
  have haS : ∀ g ∈ m, a g ∈ g.supp := fun g hg => by
    simp only [a, BlockGrouping.anchor, dif_pos (hne g hg)]
    exact (hne g hg).choose_spec
  let β : Gate (Site L) q → Fin 3 × Finset (Site L) := fun g => (color (a g), region (a g))
  let R : Fin 3 → Finset (Finset (Site L)) := fun i => ({x | color x = i} : Finset (Site L)).image region
  have hR : ∀ i, ∀ Z ∈ R i, ∃ x, color x = i ∧ region x = Z := fun i Z hZ => by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hZ
    exact ⟨x, (mem_filter_univ x).mp hx, rfl⟩
  let bs : List (Fin 3 × Finset (Site L)) :=
    (List.finRange 3).flatMap fun i => (R i).toList.map fun Z => (i, Z)
  have hbs : bs.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
    · exact (nodup_toList _).map fun Z Z' h => (Prod.ext_iff.mp h).2
    · refine (List.nodup_finRange 3).imp fun {i j} hij => ?_
      rw [Function.onFun, List.disjoint_left]
      intro p hp hp'
      obtain ⟨Z, -, rfl⟩ := List.mem_map.mp hp
      obtain ⟨Z', -, h⟩ := List.mem_map.mp hp'
      exact hij (Prod.ext_iff.mp h).1.symm
  have hZ : ∀ g ∈ m, (f g).supp ⊆ (β g).2 := fun g hg y hy => by
    obtain ⟨x, hx, hxy⟩ := mem_nbhd.mp ((hf g hg).1 hy)
    refine hball _ _ ((Site.dist_triangle _ x _).trans (Nat.add_le_add (hr g hg _ (haS g hg) x hx) hxy))
  have hβ : ∀ g ∈ m, β g ∈ bs := fun g _ => by
    refine List.mem_flatMap.mpr ⟨color (a g), List.mem_finRange _, List.mem_map.mpr ⟨region (a g), ?_, rfl⟩⟩
    exact mem_toList.mpr (mem_image_of_mem _ (by simp))
  have key := gprod_eq_blocks β bs hbs (fun p => p.2) f m hβ hZ
    (hc.imp (S := fun g h => β g ≠ β h → Commute (f g).op (f h).op) fun h _ => h)
  let G : Fin 3 × Finset (Site L) → Gate (Site L) q := fun b => Gate.group b.2
    ((m.filter fun i => β i = b).map f) (GateCalculus.supp_subset_of_mem_block hZ b)
  refine ⟨(List.finRange 3).map fun i => (R i).toList.map fun Z => G (i, Z), by simp, fun l hl => ?_,
    fun g hg => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl
    refine List.pairwise_map.mpr ((nodup_toList _).pairwise_of_forall_ne fun Z hZ Z' hZ' hne' => ?_)
    obtain ⟨x, hx, rfl⟩ := hR i Z (mem_toList.mp hZ)
    obtain ⟨y, hy, rfl⟩ := hR i Z' (mem_toList.mp hZ')
    exact (hdisj x y (hx.trans hy.symm)).resolve_left hne'
  · obtain ⟨l, hl, hgl⟩ := List.mem_flatten.mp hg
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl
    obtain ⟨Z, hZ', rfl⟩ := List.mem_map.mp hgl
    obtain ⟨x, hx, rfl⟩ := hR i Z (mem_toList.mp hZ')
    refine ⟨hside x, ?_⟩
    -- the number of gates in a box is at most the number of sites
    have hlen : ((m.filter fun g => β g = (i, region x)).length : ℝ) ≤ ((12 * (1 + (r + ρ))) ^ 2 : ℕ) := by
      refine Nat.cast_le.mpr (le_trans ?_ (hside x).card_le)
      refine length_le_card_of_pairwise_disjoint (S := Gate.supp) (hm.filter _) fun g hg => ?_
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hg
      have h3 : region (a g) = region x := (Prod.ext_iff.mp (of_decide_eq_true h2)).2
      refine not_disjoint_iff.mpr ⟨a g, haS g h1, ?_⟩
      rw [← h3]
      exact hball _ _ (by rw [Site.dist_self]; exact Nat.zero_le _)
    have hsum : (((m.filter fun g => β g = (i, region x)).map f).map Gate.size).sum ≤
        ((12 * (1 + (r + ρ))) ^ 2 : ℕ) * η := by
      rw [List.map_map]
      calc _ ≤ ((m.filter fun g => β g = (i, region x)).map fun _ => η).sum :=
            List.sum_le_sum fun g hg => (hf g (List.mem_filter.mp hg).1).2
        _ = (m.filter fun g => β g = (i, region x)).length * η := by
            rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hlen hη0
    exact (Gate.size_group_le_two_mul _ (hsum.trans hη)).trans (mul_le_mul_of_nonneg_left hsum zero_le_two)
  · rw [key]
    simp only [bs, G, List.flatMap, List.map_flatten, List.map_map, Function.comp_def]

/-- The layers of a list are regrouped one by one. -/
theorem exists_regroup {P : Gate (Site L) q → Prop} {Ms : List (List (Gate (Site L) q))}
    (h : ∀ M ∈ Ms, ∃ ls : List (List (Gate (Site L) q)), ls.length = 3 ∧ (∀ l ∈ ls, DisjointLayer l) ∧
      (∀ g ∈ ls.flatten, P g) ∧ gprod ls.flatten = gprod M) :
    ∃ ls : List (List (Gate (Site L) q)), ls.length = 3 * Ms.length ∧ (∀ l ∈ ls, DisjointLayer l) ∧
      (∀ g ∈ ls.flatten, P g) ∧ gprod ls.flatten = gprod Ms.flatten := by
  induction Ms with
  | nil => exact ⟨[], rfl, by simp, by simp, rfl⟩
  | cons M Ms ih =>
    obtain ⟨l₁, h1, h2, h3, h4⟩ := h M List.mem_cons_self
    obtain ⟨l₂, h1', h2', h3', h4'⟩ := ih fun M' hM' => h M' (List.mem_cons_of_mem _ hM')
    refine ⟨l₁ ++ l₂, by rw [List.length_append, h1, h1', List.length_cons]; ring, fun l hl => ?_,
      fun g hg => ?_, ?_⟩
    · exact (List.mem_append.mp hl).elim (h2 l) (h2' l)
    · rw [List.flatten_append] at hg
      exact (List.mem_append.mp hg).elim (h3 g) (h3' g)
    · rw [List.flatten_append, gprod_append, h4, h4', List.flatten_cons, gprod_append]

/-! ### The unitary frame -/

/-- The gates of a layer of box unitaries, each an exact circuit inside its box. -/
theorem exists_gates_of_isBoxLayer [NeZero q] {r F : ℕ} {U : Op (Site L) q} (h : IsBoxLayer r U)
    (hF : synthDepth q (r ^ 2 + 1) ≤ F) :
    ∃ l : List (Gate (Site L) q), DisjointLayer l ∧
      (∀ g ∈ l, DiamLE g.supp (2 * r) ∧ g.IsUnitary ∧ DepthOn g.supp (F * 1) g.op) ∧ gprod l = U := by
  obtain ⟨gates, hp, hg, rfl⟩ := h
  let G : {g // g ∈ gates} → Gate (Site L) q := fun g =>
    { supp := g.1.1, op := g.1.2, inv := g.1.2ᴴ, supp_op := (hg g.1 g.2).2.1,
      supp_inv := (hg g.1 g.2).2.1.conjTranspose, op_inv := (hg g.1 g.2).2.2.2, inv_op := (hg g.1 g.2).2.2.1 }
  refine ⟨gates.attach.map G, ?_, fun g' hg' => ?_, ?_⟩
  · refine List.pairwise_map.mpr ?_
    have h1 : (gates.attach.map Subtype.val).Pairwise fun g h => Disjoint g.1 h.1 := by
      rwa [List.attach_map_subtype_val]
    have h2 := List.pairwise_map.mp h1
    exact h2
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hg'
    obtain ⟨hb, hs, hu⟩ := hg g.1 g.2
    refine ⟨hb.diamLE, hu, ?_⟩
    change DepthOn g.1.1 (F * 1) g.1.2
    have hcard := hb.card_le
    obtain ⟨a, b, n₁, n₂, ⟨h₃, -, h₄⟩, ⟨h₅, -, h₆⟩, e⟩ := hb
    rw [e] at hs hcard ⊢
    rw [card_box h₄ h₆] at hcard
    refine (depthOn_of_supportedOn_box h₄ h₆ h₃ h₅ hu hs).mono_depth ?_
    rw [mul_one]
    exact (synthDepth_mono (q := q) (hcard.trans (Nat.le_succ _))).trans hF
  · rw [gprod, List.map_map]
    have e : (Gate.op ∘ G) = Prod.snd ∘ (Subtype.val : {g // g ∈ gates} → _) := rfl
    rw [e, ← List.map_map, List.attach_map_subtype_val]

/-- **The unitary frame as three layers of boxes**, by Lemma 2 and exact synthesis. -/
theorem exists_frameGates [NeZero q] {k r R F : ℕ} {us : List (List (Gate (Site L) q))} (hus : Layered k r us)
    (hu : ∀ g ∈ us.flatten, g.IsUnitary) (hR : 1 + k * r ≤ R) (hF : synthDepth q ((12 * R) ^ 2 + 1) ≤ F) :
    ∃ ls : List (List (Gate (Site L) q)), FrameGates 3 (24 * R) F 1 ls ∧
      gprod ls.flatten = gprod us.flatten := by
  have hlay : List.Forall₂ (fun U r => IsBlockLayer (L := L) (q := q) r U) (us.map gprod)
      (us.map fun _ => r) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro l hl
    exact BlockEnsemble.isBlockLayer_gprod (hus.2 l hl).1 (hus.2 l hl).2 fun g hg =>
      hu g (List.mem_flatten.mpr ⟨l, hl, hg⟩)
  obtain ⟨B₁, B₂, B₃, h₁, h₂, h₃, hB⟩ := box_grouping hlay
  have hsum : (us.map fun _ => r).sum ≤ k * r := by
    rw [List.map_const', List.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul_right r hus.1
  have hD : 12 * (1 + (us.map fun _ => r).sum) ≤ 12 * R := by omega
  have hF' : synthDepth q ((12 * (1 + (us.map fun _ => r).sum)) ^ 2 + 1) ≤ F :=
    (synthDepth_mono (Nat.succ_le_succ (Nat.pow_le_pow_left hD 2))).trans hF
  obtain ⟨l₁, d₁, g₁, e₁⟩ := exists_gates_of_isBoxLayer h₁ hF'
  obtain ⟨l₂, d₂, g₂, e₂⟩ := exists_gates_of_isBoxLayer h₂ hF'
  obtain ⟨l₃, d₃, g₃, e₃⟩ := exists_gates_of_isBoxLayer h₃ hF'
  have hall : ∀ l ∈ [l₁, l₂, l₃], DisjointLayer l ∧ ∀ g ∈ l, DiamLE g.supp (24 * R) ∧ g.IsUnitary ∧
      DepthOn g.supp (F * 1) g.op := by
    have h4 : 2 * (12 * (1 + (us.map fun _ => r).sum)) ≤ 24 * R := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro l (rfl | rfl | rfl)
    · exact ⟨d₁, fun g hg => ⟨(g₁ g hg).1.mono h4, (g₁ g hg).2⟩⟩
    · exact ⟨d₂, fun g hg => ⟨(g₂ g hg).1.mono h4, (g₂ g hg).2⟩⟩
    · exact ⟨d₃, fun g hg => ⟨(g₃ g hg).1.mono h4, (g₃ g hg).2⟩⟩
  refine ⟨[l₁, l₂, l₃], ⟨⟨le_rfl, fun l hl => ⟨(hall l hl).1, fun g hg => ((hall l hl).2 g hg).1⟩⟩,
    fun g hg => ?_⟩, ?_⟩
  · obtain ⟨l, hl, hgl⟩ := List.mem_flatten.mp hg
    exact ((hall l hl).2 g hgl).2
  · rw [gprod_flatten us, hB]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, gprod_append, e₁, e₂, e₃,
      Matrix.mul_assoc]

/-! ### The start -/

/-- **One branch.** Up to a scalar, the product of a branch is a product of layers of weak gates with exact
data and of frame gates. The number `R` bounds the radius of the frame, and all boxes have side `12 R`. -/
theorem exists_branch [NeZero q] (hq : 2 ≤ q) {k r R F : ℕ} {η : ℝ} (hη : 0 < η)
    (hR : 1 + (k + 1) * r = R) (hη1 : ((12 * R) ^ 2 : ℕ) * η ≤ 1)
    (hF : synthDepth q ((12 * R) ^ 2 + 1) ≤ F) {G : List (List (Gate (Site L) q))} (hG : IsBranch k r η G) :
    ∃ (a : ℂ) (ws us : List (List (Gate (Site L) q))), Layered (3 * k + 3) (24 * R) ws ∧
      (∀ g ∈ ws.flatten, g.size ≤ 2 * (((12 * R) ^ 2 : ℕ) * η) ∧
        ExactData F 1 (2 * (((12 * R) ^ 2 : ℕ) * η)) g) ∧
      FrameGates (3 * k + 3) (24 * R) F 1 us ∧
      gprod G.flatten = a • gprod (ws.flatten ++ us.flatten) := by
  classical
  have hR0 : 0 < R := by omega
  obtain ⟨a, -, ha⟩ := BlockEnsemble.gprod_eq_smul_filter G.flatten
  -- the branch without scalar gates
  set ls := G.map (List.filter fun g => decide g.supp.Nonempty) with hls
  have h : IsBranch k r η ls := hG.filter _
  have hne : ∀ g ∈ ls.flatten, g.supp.Nonempty := fun g hg => by
    rw [hls, flatten_map_filter] at hg
    simpa using (List.mem_filter.mp hg).2
  rw [← flatten_map_filter, ← hls] at ha
  -- the weak gates are moved to the left
  have h1 := gprod_eq_marked_layers_mul (S := Gate.supp) (fun g : Gate (Site L) q => ¬ g.IsUnitary)
    (G := id) (fun l hl => (h.1.2 l hl).1) fun _ _ => Subset.rfl
  simp only [List.map_id, not_not, id] at h1
  rw [← flatten_map_filter] at h1
  obtain ⟨us, hus, eus⟩ := exists_frameGates (h.1.filter fun g => decide g.IsUnitary) (fun g hg => by
    rw [flatten_map_filter] at hg
    simpa using (List.mem_filter.mp hg).2) (R := R) (F := F) (by rw [← hR]; gcongr; omega) hF
  have hsize : 0 < 2 * (((12 * R) ^ 2 : ℕ) * η) := by positivity
  obtain ⟨ws, hw1, hw2, hw3, hw4⟩ := exists_regroup (P := fun g : Gate (Site L) q =>
      BoxLE g.supp (12 * R) ∧ g.size ≤ 2 * (((12 * R) ^ 2 : ℕ) * η))
    (Ms := ls.mapIdx fun n l => (l.filter fun g => ¬ g.IsUnitary).map
      (Gate.push ((ls.take n).flatten.filter fun g => g.IsUnitary))) (fun M hM => by
    obtain ⟨n, hn, rfl⟩ := List.mem_mapIdx.mp hM
    set U := (ls.take n).flatten.filter fun g => decide g.IsUnitary with hU
    have hl := h.1.2 ls[n] (List.getElem_mem hn)
    have hUu : ∀ g ∈ U, g.IsUnitary := fun g hg => by simpa using (List.mem_filter.mp hg).2
    have hUs : U.Sublist ls.flatten := List.filter_sublist.trans ((List.take_sublist n ls).flatten)
    have hmem : ∀ g ∈ ls[n].filter fun g => ¬ g.IsUnitary, g ∈ ls[n] ∧ ¬ g.IsUnitary := fun g hg => by
      simpa using List.mem_filter.mp hg
    have e : 1 + (r + k * r) = R := by rw [← hR]; ring
    have h2 := exists_groups (r := r) (ρ := k * r) (η := η) (hl.1.filter fun g => ¬ g.IsUnitary)
      (fun g hg => hne g (List.mem_flatten.mpr ⟨_, List.getElem_mem hn, (hmem g hg).1⟩))
      (fun g hg => hl.2 g (hmem g hg).1) (Gate.push U) (fun g hg => ⟨(cone_sublist hUs.reverse).trans
        (h.1.cone_reverse_subset_nbhd g.supp), ?_⟩)
      ((hl.1.filter _).imp fun hd => Gate.commute_push (Gate.commute hd) U) hη.le (by rw [e]; exact hη1)
    · rw [e] at h2
      exact h2
    · rw [Gate.size_push_of_isUnitary hUu]
      exact (h.2 g (List.mem_flatten.mpr ⟨_, List.getElem_mem hn, (hmem g hg).1⟩)).resolve_left
        (hmem g hg).2)
  refine ⟨a, ws, us, ⟨?_, fun l hl => ⟨hw2 l hl, fun g hg => ?_⟩⟩, fun g hg => ⟨(hw3 g hg).2, ?_⟩,
    ⟨hus.1.mono (by omega) le_rfl, hus.2⟩, ?_⟩
  · rw [hw1, List.length_mapIdx]
    have := h.1.1
    omega
  · exact (hw3 g (List.mem_flatten.mpr ⟨l, hl, hg⟩)).1.diamLE.mono (by omega)
  · refine exactData_of_size_le hq hsize (hw3 g hg).2 (le_trans (synthDepth_mono ?_) hF)
    exact Nat.succ_le_succ (hw3 g hg).1.card_le
  · rw [ha, h1, gprod_append, hw4, eus]

/-- **The start.** A geometric resolution is a resolution with exact circuits and exact data. All gates are
synthesized exactly on boxes of side `12 R`, where `R = 1 + (k + 1) r`. -/
theorem exists_start [NeZero q] (hq : 2 ≤ q) {k r R F : ℕ} {η : ℝ} (hη : 0 < η) (hR : 1 + (k + 1) * r = R)
    (hη1 : ((12 * R) ^ 2 : ℕ) * η ≤ 1) (hF : synthDepth q ((12 * R) ^ 2 + 1) ≤ F) {A : Op (Site L) q}
    (h : BranchSum k r η A) :
    ScaleResolution (3 * k + 3) (24 * R) r (2 * (((12 * R) ^ 2 : ℕ) * η)) F 1 1 A := by
  obtain ⟨Z, _, c, G, w, Rm, hc, hG, hRm, hA⟩ := h
  choose a ws us h1 h2 h3 h4 using fun z => exists_branch hq hη hR hη1 hF (hG z)
  refine ⟨Z, inferInstance, fun z => c z * ‖a z‖ ^ 2, ws, us, w, Rm, fun z => by have := hc z; positivity,
    h1, h2, h3, hRm, ?_⟩
  rw [hA]
  refine sum_congr rfl fun z _ => ?_
  have e : (((c z * ‖a z‖ ^ 2 : ℝ)) : ℂ) = c z * (a z * star (a z)) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  rw [h4, conjTranspose_smul, e]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  ring

/-! ### Resolutions with circuits and exact data -/

theorem scaleResolution_mono [NeZero q] {k k' ρ ρ' r r' F D T : ℕ} {η : ℝ} {A : Op (Site L) q}
    (h : ScaleResolution k ρ r η F D T A) (hk : k ≤ k') (hρ : ρ ≤ ρ') (hr : r ≤ r') :
    ScaleResolution k' ρ' r' η F D T A := by
  obtain ⟨Z, _, c, ws, us, w, R, hc, hw, hd, hu, hR, hA⟩ := h
  refine ⟨Z, inferInstance, c, ws, us, w, R, hc, fun z => (hw z).mono hk hρ, hd,
    fun z => ⟨(hu z).1.mono hk hρ, (hu z).2⟩, fun z x => ?_, hA⟩
  obtain ⟨y, hy, hxy⟩ := hR z x
  exact ⟨y, hy, hxy.trans hr⟩

/-- Forget the ideal data. -/
theorem scaleResolution_of_ideal [NeZero q] {k K ρ r X F D T : ℕ} {η c : ℝ} {A : Op (Site L) q}
    (h : ScaleResolutionI k K ρ r X η c F D T A) : ScaleResolution k ρ r η F D T A := by
  obtain ⟨Z, _, a, hs, ws, us, w, R, ha, hw, hd, hu, hR, -, hA⟩ := h
  exact ⟨Z, inferInstance, a, fun z => hs z ++ ws z, us, w, R, ha, hw, hd, hu, hR, hA⟩

/-! ### The end -/

/-- The frame gates form one circuit. -/
theorem hasDepth_of_frameGates {k ρ F D : ℕ} {us : List (List (Gate (Site L) q))}
    (h : FrameGates k ρ F D us) : HasDepth (k * (F * D)) (gprod us.flatten) := by
  have h1 : ∀ U ∈ us.map gprod, DepthOn univ (F * D) U := fun U hU => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hU
    have h2 := DepthOn.parallel (Λ := univ) (d := F * D) (l := l.map fun g => (g.supp, g.op))
      (by rw [List.pairwise_map]; exact (h.1.2 l hl).1) (fun _ _ => subset_univ _) fun g hg => by
        obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
        exact (h.2 g' (List.mem_flatten.mpr ⟨l, hl, hg'⟩)).2
    rw [List.map_map] at h2
    exact h2
  rw [gprod_flatten]
  refine ((DepthOn.list_prod h1).mono_depth ?_).hasDepth
  rw [List.length_map]
  exact Nat.mul_le_mul_right _ h.1.1

/-- **The end.** The maximally mixed input spins are resolved into letters. A branch `z` gives one branch for
every word that agrees with the input word off the mixed spins. The ideal data are known for these words. -/
theorem circuitResolutionF_of_scale [NeZero q] {k K ρ r X F D T p : ℕ} {c : ℝ} {A : Op (Site L) q}
    (h : ScaleResolutionI k K ρ r X (Real.exp (-(c * (X * Real.log X)))) c F D T A) (hX : X ≤ ρ)
    (hρ : ρ ≤ X ^ p) (hD : k * D ≤ X ^ p) (hT : T ≤ X ^ p) :
    CircuitResolutionF k K X p F c (ExactData F (X ^ p) (Real.exp (-(c * (X * Real.log X))))) A := by
  classical
  obtain ⟨Z, _, a, hs, ws, us, w, R, ha, hw, hd, hu, -, hi, hA⟩ := h
  refine ⟨Σ z, {v : Word (Site L) q // ∀ x, x ∉ R z → v x = w z x}, inferInstance,
    fun i => a i.1 * ((q : ℝ)⁻¹) ^ #(R i.1), fun i => hs i.1, fun i => ws i.1, fun i => us i.1,
    fun i => i.2.1, fun i => mul_nonneg (ha _) (by positivity), fun i => ?_, fun i g hg => ?_, fun i => ?_,
    ?_⟩
  · refine ⟨(hw i.1).mono le_rfl hρ, fun g hg => (hd i.1 g hg).1,
      fun g hg => exactData_mono (hd i.1 g hg).2 hT, (hu i.1).1.mono le_rfl hρ,
      fun g hg => ((hu i.1).2 g hg).1, ?_⟩
    refine ((depthOn_univ.mpr (hasDepth_of_frameGates (hu i.1))).mono_depth ?_).hasDepth
    calc k * (F * D) = F * (k * D) := by ring
      _ ≤ F * X ^ p := Nat.mul_le_mul_left F hD
  · -- the circuits of the single frame gates; there is a layer, so `k` is positive
    have hk : 1 ≤ k := by
      obtain ⟨l, hl, -⟩ := List.mem_flatten.mp hg
      exact (List.length_pos_of_mem hl).trans_le (hu i.1).1.1
    exact ((hu i.1).2 g hg).2.mono_depth (Nat.mul_le_mul_left F ((Nat.le_mul_of_pos_left D hk).trans hD))
  · obtain ⟨vs, ds, h1⟩ := hi i.1 i.2.1 i.2.2
    exact ⟨ρ, vs, ds, hX, hρ, h1⟩
  · rw [hA, Fintype.sum_sigma]
    refine sum_congr rfl fun z _ => ?_
    rw [BlockEnsemble.inputDens_eq_sum, Matrix.mul_sum, Matrix.sum_mul, smul_sum]
    rw [← sum_subtype (univ.filter fun v : Word (Site L) q => ∀ x, x ∉ R z → v x = w z x)
      (fun v => mem_filter_univ v) (fun v => (((a z * ((q : ℝ)⁻¹) ^ #(R z) : ℝ)) : ℂ) •
        ket (gprod ((hs z ++ ws z).flatten ++ (us z).flatten) *ᵥ Pi.single v 1)), sum_filter]
    refine sum_congr rfl fun v _ => ?_
    rw [wordState_eq_ket, ← mul_ket_mul]
    split_ifs with hv
    · rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.ofReal_mul]
    · rw [Complex.ofReal_zero, zero_smul, Matrix.mul_zero, Matrix.zero_mul, smul_zero]

/-! ### Local dimension one -/

/-- For local dimension one a positive operator is a number, and no gates are needed. -/
theorem circuitResolutionF_of_one {k K X p F : ℕ} {c : ℝ} {W : Gate (Site L) 1 → Prop} {A : Op (Site L) 1}
    (hA : A.PosSemidef) (hp : X ≤ X ^ p) : CircuitResolutionF k K X p F c W A := by
  have h0 : ∀ r, Layered (L := L) (q := 1) k r [] := fun r => ⟨Nat.zero_le _, by simp⟩
  have h1 : 0 ≤ A 0 0 := hA.diag_nonneg
  refine ⟨Unit, inferInstance, fun _ => (A 0 0).re, fun _ => [], fun _ => [], fun _ => [], fun _ => 0,
    fun _ => (Complex.nonneg_iff.mp h1).1, fun _ => ⟨h0 _, by simp, by simp, h0 _, by simp, ?_⟩, by simp,
    fun _ => ⟨X, [], [], le_rfl, hp, by simp, by simp, by simp, h0 _, by simp, h0 _, by simp,
      fun J v hv => ⟨v, ?_, by simp⟩⟩, ?_⟩
  · exact (DepthOn.one univ _).hasDepth
  · intro u hu y hy
    refine hv u hu y ((mem_filter_univ y).mp hy (subset_nbhd _ _ (mem_singleton_self y)))
  · ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have h2 : ((A 0 0).re : ℂ) = A 0 0 := (Complex.conj_eq_iff_re.mp
      (Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp h1).2.symm))
    simp [ket, vecMulVec_apply, h2]

end Torus

end ScaleIteration
end GibbsDepth
