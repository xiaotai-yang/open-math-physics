import GibbsDepth.KnownWord
import GibbsDepth.BlankSites

/-!
# Weak gates in a bounded number of groups (Section 26)

At extreme precision there is no room for local updates with errors: all weak gates of an exact resolution at
a length `r` are applied exactly. The paper does this in a bounded number of groups. No free sites are
assumed.

* `circuitState_of_branch`: a branch with at most `k` layers of diameter `r`, whose gates are unitary or weak
  of size at most `η`, applied to a word. If `C (r + 1) ≤ L` and `C L² η ≤ 1`, the vector is a multiple of the
  output of a circuit of depth `C ^ (r + 1)² * L ^ C`. The constant depends on `q` and `k` only.
* `circuitState_weak_unitary`: the form of the paper, weak layers after a unitary frame.
* `circuitSum_of_branchSum`: an exact resolution is a positive combination of such circuit states.

**The proof.** The layers are applied one after the other, the unitary gates of a layer by exact synthesis.
The weak gates of a layer form two groups, by the half of the torus that contains the anchor of the gate. The
paper takes boxes of a fixed side fraction of `L`. With two halves the geometry is one-dimensional
(`exists_work_box`): the gates of one half do not meet a certain square of side `L / 4` in the other half.
1. By Lemma 41 a circuit in this square makes at least `2 L + 2` of its sites blank, exactly. The list of all
   gates applied so far has a total diameter of order `r`, whatever the depth of the circuit that prepares the
   state (`Workspace`, `exists_workspace`).
2. The product `M` of the group has an exact block at a scale between `1` and `5 / 4`. The gates are
   synthesized one by one, and the work spin is used again, with a counter of `log₂ (L²)` spins
   (`hasBlock_gprod`).
3. One angle selects the component with blank work (`CircuitState.update`), since `‖M - 1‖ ≤ 1 / 4`.

A group multiplies the depth by three. There are at most `2 k` groups.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace WeakGroups
open KnownWord WordPhase Blocks GateBlocks LocalUpdates

/-! ### The block of a group -/

section Block
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

theorem restrict_gprod {S : Finset V} {m : List (Gate V q)} (h : ∀ g ∈ m, g.supp ⊆ S) :
    restrict S (gprod m) = (m.map fun g => restrict S g.op).prod := by
  induction m with
  | nil => simp
  | cons g m ih =>
    rw [gprod_cons, restrict_mul_left (g.supp_op.mono (h g List.mem_cons_self)), List.map_cons,
      List.prod_cons, ih fun g' hg' => h g' (List.mem_cons_of_mem g hg')]

/-- **The block of a product of weak gates**, exact and with few work spins. Every gate is synthesized exactly
with one work spin, and the work is used again for the next gate. The counter has `log₂ n` spins for `n`
gates. -/
theorem hasBlock_gprod (hq : 2 ≤ q) {S : Finset V} {m : List (Gate V q)} {η : ℝ} {D : ℕ} (hη : 0 ≤ η)
    (h : ∀ g ∈ m, g.supp ⊆ S ∧ synthDepth q (#g.supp + 1) ≤ D ∧ g.size ≤ η) :
    HasBlock (m.length * D + 2 * m.length * (2 * (1 + Nat.clog 2 m.length) ^ 2 + 2))
      (1 + Nat.clog 2 m.length) ((1 + η) ^ m.length) (restrict S (gprod m)) := by
  rw [restrict_gprod fun g hg => (h g hg).1]
  have h1 : ∀ g ∈ m, HasBlock D 1 (1 + η) (restrict S g.op) := fun g hg => by
    obtain ⟨h2, h3, h4⟩ := h g hg
    have h5 : ‖g.op‖ ≤ 1 + η := by
      have h6 := norm_add_le (g.op - 1) 1
      rw [sub_add_cancel] at h6
      have h7 := g.norm_op_sub_one_le
      have h8 : ‖(1 : Op V q)‖ ≤ 1 := GateCalculus.norm_one_le
      linarith
    have h6 := HasBlock.of_norm_le hq (SupportedOn.univ (restrict g.supp g.op))
      (show 0 < 1 + η by linarith) ((norm_restrict_le _ _).trans h5)
    rw [card_univ, Fintype.card_coe] at h6
    rw [restrict_of_subset h2 g.supp_op]
    exact (h6.extend _).mono h3 le_rfl
  have h2 := HasBlock.list_prod_log hq (l := m) (w := 1) (D := fun _ => D) (β := fun _ => 1 + η) h1
  rwa [List.map_const', List.map_const', List.sum_replicate, List.prod_replicate, smul_eq_mul] at h2

end Block

section Torus
variable {L q : ℕ} [NeZero L] [NeZero q]

/-! ### One group -/

/-- The depth of the block of a group with at most `L ^ 2` gates, as a circuit of the lattice. -/
def blockDepth (L S : ℕ) : ℕ := (L ^ 2 * S + 2 * L ^ 2 * (2 * (1 + 2 * L) ^ 2 + 2)) * (4 * (L + L) + 2)

omit [NeZero L] in
theorem clog_le {n : ℕ} (hn : n ≤ L ^ 2) : Nat.clog 2 n ≤ 2 * L := by
  refine Nat.clog_le_of_le_pow (hn.trans ?_)
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2

/-- **One group of weak gates on a state with a known circuit, exactly.** The gates `m` do not meet the region
`B`. A circuit `K` in `B` makes the sites `Y` of `B` blank on the state `ψ`. These sites are the work of the
block of the product of the gates. -/
theorem group_update (hq : 2 ≤ q) {B Y : Finset (Site L)} {K : Op (Site L) q} {d d₂ S : ℕ} {η : ℝ}
    {m : List (Gate (Site L) q)} {ψ : Word (Site L) q → ℂ} (hψ : CircuitState d ψ) (hK : DepthOn B d₂ K)
    (hY : Y ⊆ B) (hb : Blank Y (K *ᵥ ψ)) (hYc : 2 * L + 2 ≤ #Y) (hη : 0 ≤ η)
    (hm : ∀ g ∈ m, Disjoint g.supp B ∧ synthDepth q (#g.supp + 1) ≤ S ∧ g.size ≤ η)
    (hlen : m.length ≤ L ^ 2) (hs : (L : ℝ) ^ 2 * η ≤ 1 / 8) :
    CircuitState (3 * (d + blockDepth L S + d₂) + d₂ + 2 * (phaseConst q * L ^ 3 + 1)) (gprod m *ᵥ ψ) := by
  have hL : 0 < L := NeZero.pos L
  have hsub : ∀ g ∈ m, g.supp ⊆ Bᶜ := fun g hg => subset_compl_iff_disjoint_right.mpr (hm g hg).1
  have hM : SupportedOn Bᶜ (gprod m) := supportedOn_gprod hsub
  have hblock := hasBlock_gprod hq hη fun g hg => ⟨hsub g hg, (hm g hg).2⟩
  have hbox : box (0 : ZMod L) 0 L L = univ := box_eq_univ
  have hclog := clog_le (L := L) hlen
  -- the work is placed on blank sites
  obtain ⟨Λ, A, x, hBB, hJΛ, hJA, -, -, hins⟩ := KnownWord.exists_place (J := Bᶜ) (F := Y) (a := 0) (b := 0)
    (N := L) hM hblock le_rfl hL Subset.rfl (by rw [hbox]; exact subset_univ _)
    (by rw [hbox]; exact subset_univ _) (disjoint_of_subset_right hY disjoint_compl_left) (by omega)
  obtain ⟨hα, hAΛ, -, W, hW, -, hWA⟩ := hBB
  have hAY : A ⊆ Y := fun y hy => (mem_union.mp (hins (mem_insert_of_mem (hAΛ hy)))).resolve_left
    (Finset.disjoint_right.mp hJA hy)
  have hbA : letterProj A 0 *ᵥ (K *ᵥ ψ) = K *ᵥ ψ :=
    letterProj_mulVec_blank fun v hv y hy => hb v hv y (hAY hy)
  -- the sizes
  set n := m.length with hn
  have hnη : (n : ℝ) * η ≤ 1 / 8 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hη) hs
    exact_mod_cast hlen
  have hnη0 : 0 ≤ (n : ℝ) * η := by positivity
  have hexp : Real.exp (n * η) ≤ 5 / 4 := by
    have h1 := GateCalculus.exp_sub_one_le_two_mul hnη0 (by linarith)
    linarith
  have hαle : (1 + η) ^ n ≤ 5 / 4 := by
    calc (1 + η) ^ n ≤ Real.exp η ^ n :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp η]) n
      _ = Real.exp (n * η) := (Real.exp_nat_mul η n).symm
      _ ≤ 5 / 4 := hexp
  have hM1 : ‖gprod m - 1‖ ≤ 1 - (1 + η) ^ n / 2 := by
    have h1 : (m.map Gate.size).sum ≤ n * η := by
      calc (m.map Gate.size).sum ≤ (m.map fun _ => η).sum := List.sum_le_sum fun g hg => (hm g hg).2.2
        _ = n * η := by rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    have h2 := (norm_gprod_sub_one_le m).trans (sub_le_sub_right (Real.exp_le_exp.mpr h1) 1)
    linarith
  -- the update
  have key := hψ.update (φ := gprod m *ᵥ ψ) (Y := A) (c := 0) hq hK.hasDepth hW.hasDepth hα (by
    calc letterProj A 0 *ᵥ (W *ᵥ (K *ᵥ ψ))
        = (letterProj A 0 * W * letterProj A 0) *ᵥ (K *ᵥ ψ) := by
          rw [← mulVec_mulVec, ← mulVec_mulVec, hbA]
      _ = _ := by
          rw [hWA, smul_mulVec, ← mulVec_mulVec, hbA, mulVec_mulVec, mulVec_mulVec,
            (hM.commute hK.supportedOn disjoint_compl_left).eq]) (half_mul_vnorm_le hM1 ψ)
  refine key.mono ?_
  have h1 : (n * S + 2 * n * (2 * (1 + Nat.clog 2 n) ^ 2 + 2)) * (4 * (L + L) + 2) ≤ blockDepth L S := by
    unfold blockDepth
    gcongr
  omega

/-! ### The two halves of the torus -/

omit [NeZero q] in
/-- **A work square for one half of the torus.** All sites whose first coordinate is in one half have a
distance above `r` from a square of side `L / 4` in the other half. -/
theorem exists_work_box {r : ℕ} (hL : 8 * r + 8 ≤ L) (t : Bool) : ∃ a : ZMod L, ∀ y : Site L,
    decide (y.1.val < L / 2) = t → ∀ x ∈ box a 0 (L / 4) (L / 4), r < Site.dist y x := by
  cases t with
  | true =>
    refine ⟨((L / 2 + r : ℕ) : ZMod L), fun y hy x hx => ?_⟩
    obtain ⟨i, hi, j, -, rfl⟩ := mem_box.mp hx
    have hy := of_decide_eq_true hy
    refine lt_of_lt_of_le ?_ (Site.cyc_fst_le y _)
    have h1 : (((L / 2 + r : ℕ) : ZMod L) + (i : ZMod L)).val = L / 2 + r + i := by
      rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)]
    rw [SeparatedSigns.cyc_sub_comm, SeparatedSigns.cyc_sub_of_le (by rw [h1]; omega), h1]
    omega
  | false =>
    refine ⟨((r : ℕ) : ZMod L), fun y hy x hx => ?_⟩
    obtain ⟨i, hi, j, -, rfl⟩ := mem_box.mp hx
    have hy := of_decide_eq_false hy
    have hy1 := ZMod.val_lt y.1
    refine lt_of_lt_of_le ?_ (Site.cyc_fst_le y _)
    have h1 : (((r : ℕ) : ZMod L) + (i : ZMod L)).val = r + i := by
      rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)]
    rw [SeparatedSigns.cyc_sub_of_le (by rw [h1]; omega), h1]
    omega

/-! ### All layers -/

/-- The conclusion of Lemma 41 that is used here. The product of layers of total diameter at most `D`, applied
to a word, is made blank on many sites of any box of side `N` by a circuit of depth `d₂` in the box. -/
def Workspace (L q : ℕ) [NeZero L] [NeZero q] (N D d₂ : ℕ) : Prop :=
  ∀ (a b : ZMod L) (ls : List (List (Gate (Site L) q))), TotalDiamLE Gate.supp ls D →
    ∀ w : Word (Site L) q, ∃ (K : Op (Site L) q) (Y : Finset (Site L)), DepthOn (box a b N N) d₂ K ∧
      Y ⊆ box a b N N ∧ 2 * L + 2 ≤ #Y ∧ Blank Y (K *ᵥ (gprod ls.flatten *ᵥ Pi.single w 1))

/-- The depth that is added by one group. -/
def groupCost (q L S d₂ : ℕ) : ℕ := 3 * (blockDepth L S + d₂) + d₂ + 2 * (phaseConst q * L ^ 3 + 1)

/-- **The weak gates of one layer whose anchors are in one half of the torus.** The list `ls` contains all
gates that are applied before. -/
theorem half_update (hq : 2 ≤ q) {r D d d₂ : ℕ} {η : ℝ} (hL : 8 * r + 8 ≤ L) (hη : 0 ≤ η)
    (hs : (L : ℝ) ^ 2 * η ≤ 1 / 8) (hw : Workspace L q (L / 4) D d₂) {m : List (Gate (Site L) q)}
    (hm : DisjointLayer m) (hm1 : ∀ g ∈ m, g.supp.Nonempty ∧ DiamLE g.supp r ∧ g.size ≤ η) {t : Bool}
    (ht : ∀ g ∈ m, decide ((BlockGrouping.anchor g.supp).1.val < L / 2) = t)
    {ls : List (List (Gate (Site L) q))} (hls : TotalDiamLE Gate.supp ls D) {w : Word (Site L) q}
    (hψ : CircuitState d (gprod ls.flatten *ᵥ Pi.single w 1)) :
    CircuitState (3 * d + groupCost q L (synthDepth q ((2 * r + 1) ^ 2 + 1)) d₂)
      (gprod m *ᵥ (gprod ls.flatten *ᵥ Pi.single w 1)) := by
  obtain ⟨a, ha⟩ := exists_work_box hL t
  obtain ⟨K, Y, hK, hY, hYc, hb⟩ := hw a 0 ls hls w
  refine (group_update hq hψ hK hY hb hYc hη (S := synthDepth q ((2 * r + 1) ^ 2 + 1)) (fun g hg => ?_) ?_
    hs).mono (by unfold groupCost; omega)
  · obtain ⟨-, h2, h3⟩ := hm1 g hg
    refine ⟨Finset.disjoint_left.mpr fun z hz hzB => ?_, synthDepth_mono
      (Nat.succ_le_succ (GateBlocks.card_le_of_diamLE h2)), h3⟩
    exact absurd (BlockGrouping.dist_anchor_le h2 hz) (not_le.mpr (ha _ (ht g hg) z hzB))
  · have h1 := length_le_card_of_pairwise_disjoint (S := Gate.supp) (Z := (univ : Finset (Site L))) hm
      fun g hg => by
        obtain ⟨x, hx⟩ := (hm1 g hg).1
        exact not_disjoint_iff.mpr ⟨x, hx, mem_univ x⟩
    refine h1.trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_prod, ZMod.card, sq]

/-- **One layer.** The unitary gates are synthesized exactly, and the weak gates are applied in two groups. -/
theorem layer_update (hq : 2 ≤ q) {r D d d₂ T : ℕ} {η : ℝ} (hL : 8 * r + 8 ≤ L) (hη : 0 ≤ η)
    (hs : (L : ℝ) ^ 2 * η ≤ 1 / 8) (hw : Workspace L q (L / 4) (D + 2 * r) d₂)
    (hT₁ : 3 * (144 * q ^ 2) ^ (12 * (1 + r)) ^ 2 ≤ T)
    (hT₂ : groupCost q L (synthDepth q ((2 * r + 1) ^ 2 + 1)) d₂ ≤ T) {l : List (Gate (Site L) q)}
    (hl : DisjointLayer l)
    (hl1 : ∀ g ∈ l, g.supp.Nonempty ∧ DiamLE g.supp r ∧ (g.IsUnitary ∨ g.size ≤ η))
    {ls : List (List (Gate (Site L) q))} (hls : TotalDiamLE Gate.supp ls D) {w : Word (Site L) q}
    (hψ : CircuitState d (gprod ls.flatten *ᵥ Pi.single w 1)) :
    CircuitState (9 * d + 13 * T) (gprod (l :: ls).flatten *ᵥ Pi.single w 1) := by
  classical
  -- the unitary gates `u`, and the weak gates `s true`, `s false` of the two halves
  let p : Gate (Site L) q → Bool := fun g => decide ((BlockGrouping.anchor g.supp).1.val < L / 2)
  set u := l.filter fun g => decide g.IsUnitary with hu
  set s := l.filter fun g => !decide g.IsUnitary with hsdef
  have hus : ∀ g ∈ u, g ∈ l ∧ g.IsUnitary := fun g hg => by simpa [hu] using hg
  have hss : ∀ g ∈ s, g ∈ l ∧ g.size ≤ η := fun g hg => by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hg
    exact ⟨h1, (hl1 g h1).2.2.resolve_left (by simpa using h2)⟩
  have hdiam : ∀ m : List (Gate (Site L) q), m.Sublist l → LayerDiam Gate.supp m r := fun m hm =>
    ⟨hl.sublist hm, fun g hg => (hl1 g (hm.subset hg)).2.1⟩
  have hsl : s.Sublist l := List.filter_sublist
  have hcomm : ∀ m : List (Gate (Site L) q), DisjointLayer m → ∀ p : Gate (Site L) q → Bool,
      gprod m = gprod (m.filter p) * gprod (m.filter fun g => !p g) := fun m hm p => by
    have h1 := gprod_eq_filter_mul_filter p id m (hm.imp fun h _ _ => Gate.commute h)
    simpa only [List.map_id] using h1
  have hprod : gprod l = gprod (s.filter p) * (gprod (s.filter fun g => !p g) * gprod u) := by
    rw [← Matrix.mul_assoc, ← hcomm s (hl.sublist hsl) p, hcomm l hl fun g => !decide g.IsUnitary]
    simp only [Bool.not_not]
    rfl
  -- the unitary gates
  have hU : HasDepth (3 * (144 * q ^ 2) ^ (12 * (1 + r)) ^ 2) (gprod u) := by
    have h1 := hasDepth_of_blockLayers (NeZero.pos q) (Us := [gprod u]) (d := [r]) (.cons
      (BlockEnsemble.isBlockLayer_gprod (hl.sublist List.filter_sublist)
        (fun g hg => (hl1 g (hus g hg).1).2.1) fun g hg => (hus g hg).2) .nil)
    simpa using h1
  have h1 : CircuitState (T + d) (gprod (u :: ls).flatten *ᵥ Pi.single w 1) := by
    have h2 := hψ.circuit_mulVec (hU.mono hT₁)
    rwa [mulVec_mulVec, ← gprod_append] at h2
  have hd1 := (hls.cons (hdiam u List.filter_sublist))
  -- the two groups
  have hgroup : ∀ t : Bool, ∀ g ∈ s.filter (fun g => p g == t),
      g.supp.Nonempty ∧ DiamLE g.supp r ∧ g.size ≤ η := fun t g hg => by
      obtain ⟨h2, h3⟩ := hss g (List.mem_filter.mp hg).1
      exact ⟨(hl1 g h2).1, (hl1 g h2).2.1, h3⟩
  have hmem : ∀ t : Bool, ∀ g ∈ s.filter (fun g => p g == t), p g = t := fun t g hg => by
    simpa using (List.mem_filter.mp hg).2
  have ef : (s.filter fun g => !p g) = s.filter fun g => p g == false :=
    List.filter_congr fun g _ => by cases p g <;> rfl
  have et : s.filter p = s.filter fun g => p g == true :=
    List.filter_congr fun g _ => by cases p g <;> rfl
  have h2 := half_update hq hL hη hs hw ((hl.sublist hsl).filter _) (hgroup false) (hmem false)
    (hd1.mono (by omega)) h1
  rw [mulVec_mulVec, ← gprod_append, ← List.flatten_cons] at h2
  have hd2 := hd1.cons (hdiam (s.filter fun g => p g == false) (List.filter_sublist.trans hsl))
  have h3 := half_update hq hL hη hs hw ((hl.sublist hsl).filter _) (hgroup true) (hmem true)
    (hd2.mono (by omega)) h2
  rw [mulVec_mulVec, ← gprod_append, ← List.flatten_cons] at h3
  have e : gprod (l :: ls).flatten = gprod ((s.filter fun g => p g == true) ::
      (s.filter fun g => p g == false) :: u :: ls).flatten := by
    simp only [List.flatten_cons, gprod_append]
    rw [hprod, ef, et]
    simp only [Matrix.mul_assoc]
  rw [e]
  exact h3.mono (by omega)

/-- **All layers.** Every layer multiplies the depth by at most `23`. -/
theorem layers_update (hq : 2 ≤ q) {k r d₂ T : ℕ} {η : ℝ} (hL : 8 * r + 8 ≤ L) (hη : 0 ≤ η)
    (hs : (L : ℝ) ^ 2 * η ≤ 1 / 8) (hw : Workspace L q (L / 4) ((k + 2) * r) d₂)
    (hT₁ : 3 * (144 * q ^ 2) ^ (12 * (1 + r)) ^ 2 ≤ T)
    (hT₂ : groupCost q L (synthDepth q ((2 * r + 1) ^ 2 + 1)) d₂ ≤ T) (w : Word (Site L) q)
    {ls : List (List (Gate (Site L) q))} (hls : IsBranch k r η ls)
    (hne : ∀ g ∈ ls.flatten, g.supp.Nonempty) :
    CircuitState (23 ^ ls.length * T) (gprod ls.flatten *ᵥ Pi.single w 1) := by
  have hT1 : 1 ≤ T :=
    le_trans (Nat.mul_pos (by norm_num) (pow_pos (by have := NeZero.pos q; positivity) _)) hT₁
  induction ls with
  | nil =>
    obtain ⟨X, hX, hXw⟩ := exists_word_layer w
    have h1 := (CircuitState.of_circuit hX.hasDepth).mono (show 1 ≤ 23 ^ 0 * T by simpa using hT1)
    rw [hXw] at h1
    rw [List.flatten_nil, gprod_nil, one_mulVec, List.length_nil]
    exact h1
  | cons l ls ih =>
    obtain ⟨⟨hk, hlay⟩, hsize⟩ := hls
    rw [List.length_cons] at hk ⊢
    have hsub : ∀ g ∈ ls.flatten, g ∈ (l :: ls).flatten := fun g hg => by
      rw [List.flatten_cons]; exact List.mem_append_right l hg
    have h1 := ih ⟨⟨by omega, fun l' hl' => hlay l' (List.mem_cons_of_mem l hl')⟩, fun g hg =>
      hsize g (hsub g hg)⟩ fun g hg => hne g (hsub g hg)
    have hmem : ∀ g ∈ l, g ∈ (l :: ls).flatten := fun g hg => by
      rw [List.flatten_cons]; exact List.mem_append_left _ hg
    obtain ⟨h2, h3⟩ := hlay l List.mem_cons_self
    have hls' : TotalDiamLE Gate.supp ls (k * r) := TotalDiamLE.of_le (by omega) fun l' hl' =>
      hlay l' (List.mem_cons_of_mem l hl')
    refine (layer_update hq hL hη hs (D := k * r) (by rwa [← add_mul]) hT₁ hT₂ h2
      (fun g hg => ⟨hne g (hmem g hg), h3 g hg, hsize g (hmem g hg)⟩) hls' h1).mono ?_
    have h4 : T ≤ 23 ^ ls.length * T := Nat.le_mul_of_pos_left T (by positivity)
    rw [pow_succ]
    nlinarith

end Torus

/-! ### Lemma 41 and the bound for the depth -/

/-- Lemma 41 for a square of side `L / 4`. The work of the blocks needs `2 L + 2` sites, which is less than a
fixed fraction of the area. -/
theorem exists_workspace (q : ℕ) [NeZero q] : ∃ C₀ : ℕ, ∀ (L : ℕ) [NeZero L] (D : ℕ), C₀ * (1 + D) ≤ L →
    Workspace L q (L / 4) D (C₀ ^ (1 + D) ^ 2 + C₀ * L) := by
  obtain ⟨κ, c, hκ, hc, h⟩ := short_preparation_workspace
  obtain ⟨C, hC⟩ := h q
  refine ⟨4 * C + ⌈256 / κ⌉₊ + 8, fun L _ D hL a b ls hls w => ?_⟩
  set C₀ := 4 * C + ⌈256 / κ⌉₊ + 8 with hC₀
  have hCL : C₀ ≤ L := (Nat.le_mul_of_pos_right C₀ (by omega)).trans hL
  have hN : C * (1 + D) ≤ L / 4 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc C * (1 + D) * 4 = 4 * C * (1 + D) := by ring
      _ ≤ C₀ * (1 + D) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ L := hL
  obtain ⟨K, Y, hK, hY, hYc, hb⟩ := hC L a b (L / 4) D (Nat.div_le_self L 4) hN ls hls w
  refine ⟨K, Y, hK.mono_depth (Nat.add_le_add (Nat.pow_le_pow_left (by omega) _)
    (Nat.mul_le_mul (by omega) (Nat.div_le_self L 4))), hY, ?_, fun v hv => ?_⟩
  · have h1 : (L : ℝ) / 8 ≤ ((L / 4 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (show L ≤ L / 4 * 8 by omega)
    have h2 : 256 ≤ κ * L := by
      have h3 : 256 / κ ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈256 / κ⌉₊ ≤ L by omega))
      rw [div_le_iff₀ hκ] at h3
      linarith
    have h4 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    have h5 : (2 * L + 2 : ℝ) ≤ #Y := by
      calc (2 * L + 2 : ℝ) ≤ 256 * L / 64 := by linarith
        _ ≤ κ * L * L / 64 := by gcongr
        _ = κ * ((L : ℝ) / 8) ^ 2 := by ring
        _ ≤ κ * ((L / 4 : ℕ) : ℝ) ^ 2 := by gcongr
        _ ≤ #Y := hYc
    exact_mod_cast h5
  · refine hb (Pi.single w 1) 1 (fun v hv x _ => ?_) (Submodule.subset_span ⟨∅, empty_subset _, ?_,
      SupportedOn.one _⟩) v (by rwa [one_mulVec])
    · by_contra h1
      refine hv (Pi.single_eq_of_ne (fun h2 => h1 (by rw [h2])) 1)
    · rw [card_empty, Nat.cast_zero]
      positivity

/-- The depth is bounded by `C ^ ((r + 1) ^ 2) * L ^ C`. -/
theorem exists_cost (q k C₀ : ℕ) [NeZero q] : ∃ C : ℕ, ∀ L r : ℕ, 1 ≤ L →
    23 ^ k * (3 * (144 * q ^ 2) ^ (12 * (1 + r)) ^ 2 + groupCost q L (synthDepth q ((2 * r + 1) ^ 2 + 1))
      (C₀ ^ (1 + (k + 2) * r) ^ 2 + C₀ * L)) ≤ C ^ (r + 1) ^ 2 * L ^ C := by
  obtain ⟨A, hA⟩ : ∃ A, A = 144 * q ^ 2 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    rw [hA]
    exact Nat.mul_pos (by norm_num) (pow_pos (NeZero.pos q) 2)
  obtain ⟨B, hB⟩ : ∃ B, B = A ^ 144 * (C₀ + 1) ^ (k + 2) ^ 2 := ⟨_, rfl⟩
  have hA144 : 1 ≤ A ^ 144 := Nat.one_le_pow _ _ hA1
  have hC1 : 1 ≤ (C₀ + 1) ^ (k + 2) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hB1 : 1 ≤ B := by rw [hB]; exact Nat.mul_pos hA144 hC1
  obtain ⟨M, hM⟩ : ∃ M, M = 1240 + 4 * C₀ + 2 * phaseConst q := ⟨_, rfl⟩
  refine ⟨23 ^ k * M * B + 5, fun L r hL => ?_⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (r + 1) ^ 2 := ⟨_, rfl⟩
  have hR1 : R ≠ 0 := by rw [hR]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = B ^ R := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact Nat.one_le_pow _ _ hB1
  -- the three exponential terms
  have hAQ : A ^ (144 * R) ≤ Q := by
    rw [hQ, pow_mul]
    exact Nat.pow_le_pow_left (by rw [hB]; exact Nat.le_mul_of_pos_right _ hC1) R
  have h1 : (144 * q ^ 2) ^ (12 * (1 + r)) ^ 2 ≤ Q := by
    rw [← hA, show (12 * (1 + r)) ^ 2 = 144 * R by rw [hR]; ring]
    exact hAQ
  have h2 : synthDepth q ((2 * r + 1) ^ 2 + 1) ≤ Q := by
    rw [synthDepth, ← hA]
    refine (Nat.pow_le_pow_right hA1 ?_).trans hAQ
    have e1 : (2 * r + 1) ^ 2 ≤ (2 * (r + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e2 : (2 * (r + 1)) ^ 2 = 4 * (r + 1) ^ 2 := by ring
    have e3 : 1 ≤ (r + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos r)
    rw [hR]
    omega
  have h3 : C₀ ^ (1 + (k + 2) * r) ^ 2 ≤ Q := by
    have h4 : (1 + (k + 2) * r) ^ 2 ≤ (k + 2) ^ 2 * R := by
      rw [hR, ← mul_pow]
      exact Nat.pow_le_pow_left (by ring_nf; omega) 2
    calc C₀ ^ (1 + (k + 2) * r) ^ 2 ≤ (C₀ + 1) ^ (1 + (k + 2) * r) ^ 2 :=
          Nat.pow_le_pow_left (Nat.le_succ C₀) _
      _ ≤ (C₀ + 1) ^ ((k + 2) ^ 2 * R) := Nat.pow_le_pow_right (Nat.succ_pos _) h4
      _ = ((C₀ + 1) ^ (k + 2) ^ 2) ^ R := pow_mul _ _ _
      _ ≤ Q := by
          rw [hQ]
          exact Nat.pow_le_pow_left (by rw [hB]; exact Nat.le_mul_of_pos_left _ hA144) R
  -- polynomials in `L`
  obtain ⟨P, hP⟩ : ∃ P, P = L ^ 5 * Q := ⟨_, rfl⟩
  have hp : ∀ n ≤ 5, L ^ n ≤ L ^ 5 := fun n hn => Nat.pow_le_pow_right hL hn
  have hPL : ∀ n ≤ 5, L ^ n ≤ P := fun n hn => by
    rw [hP]
    exact (hp n hn).trans (Nat.le_mul_of_pos_right _ hQ1)
  have hPQ : Q ≤ P := by
    rw [hP]
    exact Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hL)
  have h5 : blockDepth L (synthDepth q ((2 * r + 1) ^ 2 + 1)) ≤ 410 * P := by
    unfold blockDepth
    have e1 : 2 * (1 + 2 * L) ^ 2 + 2 ≤ 20 * L ^ 2 := by nlinarith
    have e2 : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right hL (by norm_num)
    calc _ ≤ (L ^ 4 * Q + 2 * L ^ 2 * (20 * L ^ 2)) * (10 * L) := by
          refine Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul e2 h2) (Nat.mul_le_mul_left _ e1)) (by omega)
      _ = (L ^ 4 * Q + 40 * (L ^ 4 * 1)) * (10 * L) := by ring
      _ ≤ (L ^ 4 * Q + 40 * (L ^ 4 * Q)) * (10 * L) := by gcongr
      _ = 410 * P := by rw [hP]; ring
  have h6 : C₀ ^ (1 + (k + 2) * r) ^ 2 + C₀ * L ≤ (1 + C₀) * P := by
    have h7 := hPL 1 (by norm_num)
    rw [pow_one] at h7
    calc _ ≤ P + C₀ * P := Nat.add_le_add (h3.trans hPQ) (Nat.mul_le_mul_left _ h7)
      _ = _ := by ring
  have h7 : 3 * (144 * q ^ 2) ^ (12 * (1 + r)) ^ 2 + groupCost q L (synthDepth q ((2 * r + 1) ^ 2 + 1))
      (C₀ ^ (1 + (k + 2) * r) ^ 2 + C₀ * L) ≤ M * P := by
    have h8 := Nat.mul_le_mul_left (phaseConst q) (hPL 3 (by norm_num))
    have h9 := hPL 0 (by norm_num)
    rw [pow_zero] at h9
    have h10 := h1.trans hPQ
    unfold groupCost
    rw [hM]
    have e : (1240 + 4 * C₀ + 2 * phaseConst q) * P =
        1240 * P + 4 * (C₀ * P) + 2 * (phaseConst q * P) := by ring
    rw [show (1 + C₀) * P = P + C₀ * P by ring] at h6
    rw [e]
    omega
  have hM1 : 1 ≤ 23 ^ k * M := Nat.mul_pos (by positivity) (by omega)
  calc _ ≤ 23 ^ k * (M * P) := Nat.mul_le_mul_left _ h7
    _ = 23 ^ k * M * B ^ R * L ^ 5 := by rw [hP, hQ]; ring
    _ ≤ (23 ^ k * M) ^ R * B ^ R * L ^ 5 := by
        gcongr
        exact Nat.le_self_pow hR1 _
    _ = (23 ^ k * M * B) ^ R * L ^ 5 := by rw [← mul_pow]
    _ ≤ (23 ^ k * M * B + 5) ^ (r + 1) ^ 2 * L ^ (23 ^ k * M * B + 5) := by
        rw [← hR]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right _ _) R)
          (Nat.pow_le_pow_right hL (Nat.le_add_left _ _))

end WeakGroups

open WeakGroups LocalUpdates

/-! ### The theorems -/

/-- **Weak gates in a bounded number of groups (Section 26).** For `q ≥ 2` and a number `k` of layers there is
a constant `C` with the following property. Let `ls` be a branch with at most `k` layers of diameter `r`, in
which every gate is unitary or a weak change of size at most `η`. If `C (r + 1) ≤ L` and `C L² η ≤ 1`, then
the vector `gprod ls.flatten |w⟩` is, up to a factor, the output of a nearest-neighbor circuit of depth
`C ^ (r + 1)² * L ^ C`, exactly. No free sites are assumed. -/
theorem circuitState_of_branch (q : ℕ) [NeZero q] (hq : 2 ≤ q) (k : ℕ) : ∃ C : ℕ, ∀ (L : ℕ) [NeZero L]
    (r : ℕ) (η : ℝ) (ls : List (List (Gate (Site L) q))) (w : Word (Site L) q), C * (r + 1) ≤ L →
    C * (L : ℝ) ^ 2 * η ≤ 1 → IsBranch k r η ls →
    CircuitState (C ^ (r + 1) ^ 2 * L ^ C) (gprod ls.flatten *ᵥ Pi.single w 1) := by
  obtain ⟨C₀, hwork⟩ := exists_workspace q
  obtain ⟨C₁, hcost⟩ := exists_cost q k C₀
  refine ⟨C₁ + C₀ * (k + 2) + 8, fun L _ r η ls w hL hη hls => ?_⟩
  set C := C₁ + C₀ * (k + 2) + 8 with hC
  have hL1 : 1 ≤ L := NeZero.one_le
  have hCL : ∀ {n : ℕ}, n ≤ C → n * (r + 1) ≤ L := fun hn => (Nat.mul_le_mul_right _ hn).trans hL
  have hL8 : 8 * r + 8 ≤ L := by have := hCL (n := 8) (by omega); omega
  -- the sizes are nonnegative
  have hη' : (L : ℝ) ^ 2 * max η 0 ≤ 1 / 8 := by
    rcases le_total η 0 with h | h
    · rw [max_eq_right h, mul_zero]; norm_num
    · rw [max_eq_left h]
      have h1 : (8 : ℝ) ≤ C := by exact_mod_cast (show 8 ≤ C by omega)
      have h2 : 0 ≤ (L : ℝ) ^ 2 * η := by positivity
      have h3 := mul_le_mul_of_nonneg_right h1 h2
      nlinarith
  -- the scalar gates
  obtain ⟨c, -, hc⟩ := BlockEnsemble.gprod_eq_smul_filter ls.flatten
  rw [hc, smul_mulVec, ← flatten_map_filter]
  refine CircuitState.smul ?_ c
  have hbr := (hls.mono le_rfl le_rfl (le_max_left η 0)).filter fun g => decide g.supp.Nonempty
  have hD : C₀ * (1 + (k + 2) * r) ≤ L := by
    refine le_trans ?_ (hCL (n := C₀ * (k + 2)) (by omega))
    rw [mul_assoc]
    exact Nat.mul_le_mul_left C₀ (by ring_nf; omega)
  refine (layers_update hq hL8 (le_max_right η 0) hη' (hwork L _ hD) (Nat.le_add_right _ _)
    (Nat.le_add_left _ _) w hbr fun g hg => ?_).mono ?_
  · rw [flatten_map_filter] at hg
    simpa using (List.mem_filter.mp hg).2
  · rw [List.length_map]
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hls.1.1)).trans
      ((hcost L r hL1).trans ?_)
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right hL1 (by omega))

/-- **Weak layers after a unitary frame.** The form of the paper: at most `k` layers `ws` of weak gates of
size at most `η`, applied after at most `k` layers `us` of unitary gates, all of diameter at most `r`. -/
theorem circuitState_weak_unitary (q : ℕ) [NeZero q] (hq : 2 ≤ q) (k : ℕ) : ∃ C : ℕ, ∀ (L : ℕ) [NeZero L]
    (r : ℕ) (η : ℝ) (ws us : List (List (Gate (Site L) q))) (w : Word (Site L) q), C * (r + 1) ≤ L →
    C * (L : ℝ) ^ 2 * η ≤ 1 → Layered k r ws → (∀ g ∈ ws.flatten, g.size ≤ η) → Layered k r us →
    (∀ g ∈ us.flatten, g.IsUnitary) →
    CircuitState (C ^ (r + 1) ^ 2 * L ^ C) (gprod ws.flatten *ᵥ (gprod us.flatten *ᵥ Pi.single w 1)) := by
  obtain ⟨C, h⟩ := circuitState_of_branch q hq (k + k)
  refine ⟨C, fun L _ r η ws us w hL hη hws hs hus hu => ?_⟩
  have h1 := h L r η (ws ++ us) w hL hη ⟨hws.append hus, fun g hg => by
    rw [List.flatten_append] at hg
    exact (List.mem_append.mp hg).elim (fun h => .inr (hs g h)) fun h => .inl (hu g h)⟩
  rwa [List.flatten_append, gprod_append, ← mulVec_mulVec] at h1

/-- **Exact resolutions and circuits.** An exact positive resolution at a length `r` with sufficiently weak
changes is a positive combination of states of circuits of depth `C ^ (r + 1)² * L ^ C`. -/
theorem circuitSum_of_branchSum (q : ℕ) [NeZero q] (hq : 2 ≤ q) (k : ℕ) : ∃ C : ℕ, ∀ (L : ℕ) [NeZero L]
    (r : ℕ) (η : ℝ) (A : Op (Site L) q), C * (r + 1) ≤ L → C * (L : ℝ) ^ 2 * η ≤ 1 → BranchSum k r η A →
    CircuitSum (C ^ (r + 1) ^ 2 * L ^ C) A := by
  obtain ⟨C, h⟩ := circuitState_of_branch q hq k
  refine ⟨C, fun L _ r η A hL hη hA => ?_⟩
  obtain ⟨ι, _, a, G, v, ha, hG, hsum⟩ := exists_word_branches hA []
  rw [gprod_nil, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hsum
  rw [hsum]
  refine CircuitSum.sum fun z _ => ?_
  rw [List.nil_append]
  exact (h L r η (G z) (v z) hL hη (hG z)).circuitSum.smul (ha z)

end GibbsDepth
