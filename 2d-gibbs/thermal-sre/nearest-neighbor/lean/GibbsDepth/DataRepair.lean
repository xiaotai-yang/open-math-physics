import GibbsDepth.GateBlocks
import GibbsDepth.MakingRoomAux

/-!
# Lemma 35: repair on the data (Section 19.2)

Let `V Vᴴ = ∑ c_z ϱ_z`, and suppose that rounding has changed every summand to `D_z ϱ_z D_zᴴ`, where `D_z` is
a product of weak changes. Then there are positive weights and products `H_y` of weak changes such that `V Vᴴ`
is exactly a sum of the matrices `H_y D_z ϱ_z D_zᴴ H_yᴴ`, Eq. (501).

**The statement** is `data_repair`. The length `X` is at least a constant that depends on `a`, `C` and `q`.
The power `p = 2 a + 6` in the errors depends only on `a`.
* `CommonAmplitude (C * X) (X ^ a) (X ^ a) V`: the common amplitude is an ordered list of gates. Its cones
  have radius at most `C X`, at most `X ^ a` gates act on any site, and the logarithmic costs of the gates are
  at most `X ^ a`. `LengthSteps.Facts.commonAmplitude` proves this for the amplitudes of the thermal list.
* `Gate.Approx`: the gates of `V'` approximate the gates of `V` with errors at most `e^{-X^p}` in both
  directions. The supports are the same.
* `WeakProduct`: the factors of `D_z` have diameter at most `C X` and size at most `e^{-X^p}`, and at most
  `X ^ a` of them act on any site.
* The corrections `H_y` have at most `442` layers of gates of diameter at most `6 C X` and size at most
  `e^{-X²}`. They depend only on the label `y`. Only the weights depend on `z`.
* Exact blocks: if the gates of `V'` and their inverses have exact blocks whose logarithmic scales are at most
  `X ^ a`, then `g - 1` and `g⁻¹ - 1` have exact blocks at the scale `e^{-X²}` for every gate `g` of `H_y`.
  The cost is polynomial in `X` and in the cost of the given blocks.

**The proof.**
1. `exists_weights`, Eqs. (502)-(506). At the input of `V'` the changed branch is
   `Y_z = V'⁻¹ D_z ϱ_z D_zᴴ V'⁻ᴴ`. The matrix `M_z = V⁻¹ D_z⁻¹ V'` takes it back to `X_z = V⁻¹ ϱ_z V⁻ᴴ`, and
   `∑ c_z X_z = 1`. Both `M_z` and `A = V'⁻¹ V` are products of local matrices close to the identity, since
   every factor is moved through one cone only (`spread_conj`, `spread_ratioList`). Lemma 24 in the form
   `noise_cancellation_congruence` gives positive weights for the congruences with the products `K_y` of
   one-site matrices. The correction is `H_y = V' K_y V'⁻¹`.
2. `exists_repairLayers`: the sites are grouped by squares of side comparable to `C X`. The groups of `H_y`
   commute, and each of them meets at most `441` of these groups.
3. `exists_blockGate`: the change of a group is a sum of products with exact blocks. The conjugation by the
   `n` gates in a cone costs a factor `α ^ (2 n)` in the scale.
4. `numerics`: the one-site matrices are within `O(t)` of the identity for `t = e^{-X^(2 a + 3)}`.

**Remarks.** The matrices `ϱ_z` are arbitrary, so they may be singular or not normalized. In the paper Lemma
34 provides approximate gates with exact blocks. Here these blocks are a hypothesis. The paper also asks for
blocks that are finite. This is not a part of the statement, since `HasBlock` allows arbitrary gates on pairs
of spins.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### The hypotheses -/

section Defs
variable {L q : ℕ} [NeZero L]

/-- **The common amplitude `V` of Lemma 35** as an ordered list of gates. All cones have radius at most `ρ`,
at most `N` gates act on any site, and every gate has logarithmic cost at most `K`. -/
structure CommonAmplitude (ρ N : ℕ) (K : ℝ) (l : List (Gate (Site L) q)) : Prop where
  cone_subset : ∀ Z, cone l Z ⊆ nbhd Z ρ
  cone_reverse_subset : ∀ Z, cone l.reverse Z ⊆ nbhd Z ρ
  count : ∀ x, l.countP (fun g => x ∈ g.supp) ≤ N
  cost : ∀ g ∈ l, g.CostLE K

/-- **A product `D_z` of weak changes**, Lemma 35. The supports have diameter at most `r`, at most `N` gates
act on any site, and the sizes are at most `ε`. -/
structure WeakProduct (r N : ℕ) (ε : ℝ) (l : List (Gate (Site L) q)) : Prop where
  diam : ∀ g ∈ l, DiamLE g.supp r
  count : ∀ x, l.countP (fun g => x ∈ g.supp) ≤ N
  size : ∀ g ∈ l, g.size ≤ ε

/-- The gate `g'` approximates `g` in both directions, with the same support. -/
def Gate.Approx {V : Type*} [Fintype V] [DecidableEq V] (ε : ℝ) (g g' : Gate V q) : Prop :=
  g'.supp = g.supp ∧ ‖g'.op - g.op‖ ≤ ε ∧ ‖g'.inv - g.inv‖ ≤ ε

/-- All gates of a list and their inverses have exact blocks at the scale `α`, as operators on the spins of
the gate. The number `T` bounds the depth and the work. -/
def ExactBlocks {V : Type*} [Fintype V] [DecidableEq V] [NeZero q] (T : ℕ) (α : ℝ)
    (l : List (Gate V q)) : Prop :=
  ∀ g ∈ l, HasBlock T T α (restrict g.supp g.op) ∧ HasBlock T T α (restrict g.supp g.inv)

end Defs

namespace DataRepair

/-! ### Lists of transported gates -/

section Lists
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {ι : Type*}

/-- The relative changes `G⁻¹ G'` of all gates of a list, each moved to the right through the later gates `G`,
Eq. (505). -/
def ratioList (G G' : ι → Gate V q) (l : List ι) : List (Gate V q) :=
  moveRight (fun _ => True) G (fun i => (G i).symm.mul (G' i)) l

theorem gprod_ratioList (G G' : ι → Gate V q) (l : List ι) :
    gprod (l.map G') = gprod (l.map G) * gprod (ratioList G G' l) :=
  gprod_eq_mul_moveRight (fun i _ _ => (Gate.op_mul_symm_mul_op (G i) (G' i)).symm)
    fun _ _ h => absurd trivial h

theorem mem_ratioList {G G' : ι → Gate V q} {l : List ι} {g : Gate V q} : g ∈ ratioList G G' l ↔
    ∃ l₁ i l₂, l = l₁ ++ i :: l₂ ∧ g = Gate.conj (l₂.map G) ((G i).symm.mul (G' i)) := by
  rw [ratioList, mem_moveRight]
  simp only [true_and]

theorem countP_ratioList_le {G G' : ι → Gate V q} {l : List ι} {P : Gate V q → Prop} [DecidablePred P]
    {Q : ι → Prop} [DecidablePred Q]
    (h : ∀ l₁ i l₂, l = l₁ ++ i :: l₂ → P (Gate.conj (l₂.map G) ((G i).symm.mul (G' i))) → Q i) :
    (ratioList G G' l).countP (fun g => P g) ≤ l.countP fun i => Q i := by
  induction l with
  | nil => simp [ratioList]
  | cons i l ih =>
    have h₁ := ih fun l₁ j l₂ h₁ h₂ => h (i :: l₁) j l₂ (by rw [h₁, List.cons_append]) h₂
    have h₂ := h [] i l rfl
    rw [ratioList, moveRight_cons, if_pos trivial, List.singleton_append, List.countP_cons, List.countP_cons]
    refine Nat.add_le_add h₁ ?_
    by_cases hP : P (Gate.conj (l.map G) ((G i).symm.mul (G' i)))
    · simp [hP, h₂ hP]
    · simp [hP]

end Lists

section Torus
variable {L q : ℕ} [NeZero L] {ρ N : ℕ} {K ε a : ℝ} {l m : List (Gate (Site L) q)}

omit [NeZero L] in
/-- At most `#W N` gates meet `W`. -/
theorem countP_meet_le {ι : Type*} {S : ι → Finset (Site L)} {l : List ι}
    (h : ∀ x, l.countP (fun i => x ∈ S i) ≤ N) (W : Finset (Site L)) :
    l.countP (fun i => ¬ Disjoint (S i) W) ≤ #W * N := by
  have h₁ := length_filter_not_disjoint_le (S := S) (l := l) (b := N)
    (fun x => by rw [← List.countP_eq_length_filter]; exact h x) W
  rwa [← List.countP_eq_length_filter] at h₁

/-- A set of diameter at most `r` is contained in a ball of radius `r`. -/
theorem exists_ball {Z : Finset (Site L)} {r : ℕ} (h : DiamLE Z r) : ∃ x, Z ⊆ nbhd {x} r := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, empty_subset _⟩
  · exact ⟨x, h.subset_nbhd_singleton hx⟩

theorem card_ball_le {Z : Finset (Site L)} {x : Site L} {r : ℕ} (h : Z ⊆ nbhd {x} r) :
    #Z ≤ (2 * r + 1) ^ 2 := (card_le_card h).trans (card_nbhd_singleton_le x r)

theorem nbhd_ball {Z : Finset (Site L)} {x : Site L} {r s : ℕ} (h : Z ⊆ nbhd {x} r) :
    nbhd Z s ⊆ nbhd {x} (r + s) := by
  rw [← nbhd_nbhd]; exact nbhd_mono h le_rfl

end Torus

end DataRepair

namespace CommonAmplitude
open DataRepair
variable {L q : ℕ} [NeZero L] {ρ N : ℕ} {K K' ε : ℝ} {l l' : List (Gate (Site L) q)}

/-- A list of disjoint layers satisfies the hypotheses. The radius is the sum of the diameters of the layers.
-/
theorem of_layers {ls : List (List (Gate (Site L) q))} (h : TotalDiamLE Gate.supp ls ρ) (hN : ls.length ≤ N)
    (hK : ∀ g ∈ ls.flatten, g.CostLE K) : CommonAmplitude ρ N K ls.flatten where
  cone_subset := h.cone_subset
  cone_reverse_subset := h.cone_reverse_subset
  count x := by
    obtain ⟨ds, hd, -⟩ := h
    refine le_trans ?_ hN
    clear hN hK
    induction hd with
    | nil => simp
    | @cons m d ls ds hm _ ih =>
      rw [List.flatten_cons, List.countP_append, List.length_cons, add_comm]
      refine Nat.add_le_add ih ?_
      rw [List.countP_eq_length_filter]
      have h₁ : (m.filter fun g => x ∈ g.supp).Pairwise fun g g' => Disjoint g.supp g'.supp :=
        hm.1.sublist List.filter_sublist
      by_contra h₂
      obtain ⟨g, g', m', e⟩ : ∃ g g' m', (m.filter fun g => x ∈ g.supp) = g :: g' :: m' := by
        match hm' : m.filter fun g => decide (x ∈ g.supp) with
        | [] => rw [hm'] at h₂; simp at h₂
        | [g] => rw [hm'] at h₂; simp at h₂
        | g :: g' :: m' => exact ⟨g, g', m', hm'⟩
      rw [e] at h₁
      have h₃ := List.rel_of_pairwise_cons h₁ (List.mem_cons_self (a := g') (l := m'))
      have h₄ : ∀ g₀ ∈ g :: g' :: m', x ∈ g₀.supp := fun g₀ hg₀ => by
        rw [← e] at hg₀; simpa using (List.mem_filter.mp hg₀).2
      exact disjoint_left.mp h₃ (h₄ g List.mem_cons_self)
        (h₄ g' (List.mem_cons_of_mem _ List.mem_cons_self))
  cost := hK

theorem sublist (h : CommonAmplitude ρ N K l) (hs : l'.Sublist l) : CommonAmplitude ρ N K l' where
  cone_subset Z := (cone_sublist hs).trans (h.cone_subset Z)
  cone_reverse_subset Z := (cone_sublist hs.reverse).trans (h.cone_reverse_subset Z)
  count x := hs.countP_le.trans (h.count x)
  cost g hg := h.cost g (hs.subset hg)

theorem mono (h : CommonAmplitude ρ N K l) (hK : K ≤ K') : CommonAmplitude ρ N K' l :=
  ⟨h.cone_subset, h.cone_reverse_subset, h.count, fun g hg => (h.cost g hg).mono hK⟩

/-- The supports of the gates have diameter at most `ρ`. -/
theorem diam (h : CommonAmplitude ρ N K l) {g : Gate (Site L) q} (hg : g ∈ l) : DiamLE g.supp ρ :=
  fun x hx y hy => by
    have h₁ : g ∈ hit l {x} := mem_hit_of_not_disjoint hg (by simpa using hx)
    exact mem_nbhd_singleton.mp (h.cone_subset {x} (supp_subset_cone h₁ hy))

/-- **The approximants** have the same cones and counts, and nearly the same costs. -/
theorem approx (h : CommonAmplitude ρ N K l) (hK : 0 ≤ K) (hε : ε ≤ 1)
    (h' : List.Forall₂ (Gate.Approx ε) l l') : CommonAmplitude ρ N (K + 1) l' := by
  have hs : l.map Gate.supp = l'.map Gate.supp := by
    clear h
    induction h' with
    | nil => rfl
    | cons hg _ ih => rw [List.map_cons, List.map_cons, ih, hg.1]
  have hs' : l.reverse.map Gate.supp = l'.reverse.map Gate.supp := by
    rw [List.map_reverse, List.map_reverse, hs]
  refine ⟨fun Z => ?_, fun Z => ?_, fun x => ?_, fun g' hg' => ?_⟩
  · rw [← cone_congr hs]; exact h.cone_subset Z
  · rw [← cone_congr hs']; exact h.cone_reverse_subset Z
  · have h₁ : ∀ m : List (Gate (Site L) q), m.countP (fun g => x ∈ g.supp) =
        (m.map Gate.supp).countP fun S => x ∈ S := fun m => by rw [List.countP_map]; rfl
    rw [h₁, ← hs, ← h₁]; exact h.count x
  · obtain ⟨g, hg, h₁⟩ : ∃ g ∈ l, Gate.Approx ε g g' := by
      clear h hs hs'
      induction h' with
      | nil => simp at hg'
      | cons hg _ ih =>
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exact ⟨_, List.mem_cons_self, hg⟩
        · obtain ⟨g, h₂, h₃⟩ := ih hg'
          exact ⟨g, List.mem_cons_of_mem _ h₂, h₃⟩
    have h₂ : Real.exp K + 1 ≤ Real.exp (K + 1) := by
      have := Real.one_le_exp hK
      have := Real.add_one_le_exp 1
      rw [Real.exp_add]; nlinarith
    have h₃ : ∀ {A B : Op (Site L) q}, ‖A‖ ≤ Real.exp K → ‖B - A‖ ≤ ε → ‖B‖ ≤ Real.exp (K + 1) :=
      fun {A B} hA hB => by
        have : ‖B‖ ≤ ‖B - A‖ + ‖A‖ := by simpa using norm_add_le (B - A) A
        linarith
    exact ⟨h₃ (h.cost g hg).1 h₁.2.1, h₃ (h.cost g hg).2 h₁.2.2⟩

/-- The number of gates in the cone of a set in a ball of radius `r`. -/
theorem length_hit_le (h : CommonAmplitude ρ N K l) {Z : Finset (Site L)} {x : Site L} {r : ℕ}
    (hZ : Z ⊆ nbhd {x} r) : (hit l Z).length ≤ (2 * (r + ρ) + 1) ^ 2 * N := by
  have h₁ : cone l Z ⊆ nbhd {x} (r + ρ) := (h.cone_subset Z).trans (nbhd_ball hZ)
  refine (hit_sublist_filter h₁).length_le.trans ?_
  rw [← List.countP_eq_length_filter]
  exact (countP_meet_le h.count _).trans (Nat.mul_le_mul_right _ (card_nbhd_singleton_le x _))

theorem reverse (h : CommonAmplitude ρ N K l) : CommonAmplitude ρ N K l.reverse where
  cone_subset := h.cone_reverse_subset
  cone_reverse_subset Z := by rw [List.reverse_reverse]; exact h.cone_subset Z
  count x := by rw [List.countP_reverse]; exact h.count x
  cost g hg := h.cost g (List.mem_reverse.mp hg)

/-- The size of a gate in a ball of radius `r` after the conjugation by a sublist of the common amplitude. -/
theorem size_conj_le (h : CommonAmplitude ρ N K l) (hK : 0 ≤ K) {g : Gate (Site L) q} {x : Site L} {r : ℕ}
    (hg : g.supp ⊆ nbhd {x} r) :
    (Gate.conj l g).size ≤ g.size * Real.exp (2 * (((2 * (r + ρ) + 1) ^ 2 * N : ℕ) * K)) := by
  refine (Gate.size_conj_le (c := fun _ => K) fun g' hg' => h.cost g' (mem_of_mem_hit hg')).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) g.size_nonneg
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hK) zero_le_two
  exact_mod_cast h.length_hit_le hg

theorem size_push_le (h : CommonAmplitude ρ N K l) (hK : 0 ≤ K) {g : Gate (Site L) q} {x : Site L} {r : ℕ}
    (hg : g.supp ⊆ nbhd {x} r) :
    (Gate.push l g).size ≤ g.size * Real.exp (2 * (((2 * (r + ρ) + 1) ^ 2 * N : ℕ) * K)) := by
  refine (Gate.size_push_le (c := fun _ => K) fun g' hg' =>
    h.reverse.cost g' (mem_of_mem_hit hg')).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) g.size_nonneg
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hK) zero_le_two
  exact_mod_cast h.reverse.length_hit_le hg

end CommonAmplitude

namespace DataRepair

/-! ### Local perturbations -/

section Spread
variable {L q : ℕ} [NeZero L] {ρ N N₁ N₂ : ℕ} {K ε a : ℝ}

/-- A list of gates close to the identity, in balls of radius `2 ρ`, such that at most `#(nbhd W ρ) N` of them
meet any region `W`. -/
structure Spread (ρ N : ℕ) (a : ℝ) (m : List (Gate (Site L) q)) : Prop where
  supp : ∀ g ∈ m, ∃ x, g.supp ⊆ nbhd {x} (2 * ρ)
  close : ∀ g ∈ m, ‖g.op - 1‖ ≤ a
  count : ∀ W, m.countP (fun g => ¬ Disjoint W g.supp) ≤ #(nbhd W ρ) * N

theorem Spread.append {m₁ m₂ : List (Gate (Site L) q)} (h₁ : Spread ρ N₁ a m₁) (h₂ : Spread ρ N₂ a m₂) :
    Spread ρ (N₁ + N₂) a (m₁ ++ m₂) where
  supp g hg := (List.mem_append.mp hg).elim (h₁.supp g) (h₂.supp g)
  close g hg := (List.mem_append.mp hg).elim (h₁.close g) (h₂.close g)
  count W := by
    rw [List.countP_append, Nat.mul_add]
    exact Nat.add_le_add (h₁.count W) (h₂.count W)

/-- A gate as a pair of its support and its matrix. -/
def toPair (g : Gate (Site L) q) : Finset (Site L) × Op (Site L) q := (g.supp, g.op)

theorem prod_toPair (m : List (Gate (Site L) q)) : ((m.map toPair).map Prod.snd).prod = gprod m := by
  rw [List.map_map]; rfl

/-- The hypotheses of `noise_cancellation_congruence`. -/
theorem Spread.pairs {m : List (Gate (Site L) q)} (h : Spread ρ N a m) : ∀ p ∈ m.map toPair,
    SupportedOn p.1 p.2 ∧ ‖p.2 - 1‖ ≤ a ∧ #p.1 ≤ (4 * ρ + 1) ^ 2 ∧
      (m.map toPair).countP (fun p' => ¬ Disjoint p.1 p'.1) ≤ (6 * ρ + 1) ^ 2 * N := by
  intro p hp
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
  obtain ⟨x, hx⟩ := h.supp g hg
  refine ⟨g.supp_op, h.close g hg, (card_ball_le hx).trans_eq (by ring), ?_⟩
  rw [List.countP_map]
  refine (h.count g.supp).trans (Nat.mul_le_mul_right _ ?_)
  exact ((card_le_card (nbhd_ball hx)).trans (card_nbhd_singleton_le x _)).trans_eq (by ring)

/-- Two sets, one of them moved by at most `ρ`. -/
theorem not_disjoint_nbhd {W S T : Finset (Site L)} (hT : T ⊆ nbhd S ρ) (h : ¬ Disjoint W T) :
    ¬ Disjoint S (nbhd W ρ) := fun hd =>
  h (disjoint_of_subset_right hT (disjoint_nbhd_comm.mpr hd).symm)

/-- **The factors of `D_z`** and their inverses, moved through the common amplitude. -/
theorem spread_conj {l m : List (Gate (Site L) q)} (hl : CommonAmplitude ρ N K l) (hK : 0 ≤ K)
    (hm : WeakProduct ρ N ε m) (ha : ε * Real.exp (2 * (((4 * ρ + 1) ^ 2 * N : ℕ) * K)) ≤ a) :
    Spread ρ N a (m.map (Gate.conj l)) where
  supp g hg := by
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    obtain ⟨x, hx⟩ := exists_ball (hm.diam g₀ hg₀)
    exact ⟨x, by rw [two_mul]; exact (hl.cone_subset _).trans (nbhd_ball hx)⟩
  close g hg := by
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    obtain ⟨x, hx⟩ := exists_ball (hm.diam g₀ hg₀)
    refine ((Gate.norm_op_sub_one_le _).trans (hl.size_conj_le hK hx)).trans (le_trans ?_ ha)
    rw [show 2 * (ρ + ρ) + 1 = 4 * ρ + 1 by ring]
    exact mul_le_mul_of_nonneg_right (hm.size g₀ hg₀) (Real.exp_pos _).le
  count W := by
    rw [List.countP_map]
    refine le_trans (List.countP_mono_left fun g _ hg => ?_) (countP_meet_le hm.count (nbhd W ρ))
    simp only [Function.comp_apply, decide_eq_true_eq] at hg ⊢
    exact not_disjoint_nbhd (hl.cone_subset _) hg

/-- **The factors of the ratio of the common amplitude and its approximation.** -/
theorem spread_ratioList {ι : Type*} {G G' : ι → Gate (Site L) q} {l : List ι}
    (h : CommonAmplitude ρ N K (l.map G)) (h' : CommonAmplitude ρ N K (l.map G')) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hs : ∀ i ∈ l, (G' i).supp = (G i).supp) (hd : ∀ i ∈ l, ‖(G' i).op - (G i).op‖ ≤ ε)
    (ha : 2 * ε * Real.exp K * Real.exp (2 * (((4 * ρ + 1) ^ 2 * N : ℕ) * K)) ≤ a) :
    Spread ρ N a (ratioList G G' l) := by
  have hE : ∀ i ∈ l, ((G i).symm.mul (G' i)).supp = (G i).supp := fun i hi => by
    change (G i).supp ∪ (G' i).supp = _
    rw [hs i hi, union_self]
  have hcone : ∀ l₁ i l₂, l = l₁ ++ i :: l₂ → CommonAmplitude ρ N K (l₂.map G) := fun l₁ i l₂ e =>
    h.sublist (by rw [e]; exact ((List.sublist_cons_self i l₂).trans
      (List.sublist_append_right l₁ _)).map G)
  have hmem : ∀ l₁ i l₂, l = l₁ ++ i :: l₂ → i ∈ l := fun l₁ i l₂ e => by rw [e]; simp
  have hball : ∀ i ∈ l, ∃ x, (G i).supp ⊆ nbhd {x} ρ := fun i hi =>
    exists_ball (h.diam (List.mem_map_of_mem hi))
  refine ⟨fun g hg => ?_, fun g hg => ?_, fun W => ?_⟩
  · obtain ⟨l₁, i, l₂, e, rfl⟩ := mem_ratioList.mp hg
    obtain ⟨x, hx⟩ := hball i (hmem _ _ _ e)
    refine ⟨x, ?_⟩
    rw [Gate.conj_supp, hE i (hmem _ _ _ e), two_mul]
    exact ((hcone _ _ _ e).cone_subset _).trans (nbhd_ball hx)
  · obtain ⟨l₁, i, l₂, e, rfl⟩ := mem_ratioList.mp hg
    have hi := hmem _ _ _ e
    obtain ⟨x, hx⟩ := hball i hi
    rw [← hE i hi] at hx
    refine ((Gate.norm_op_sub_one_le _).trans ((hcone _ _ _ e).size_conj_le hK hx)).trans (le_trans ?_ ha)
    rw [show 2 * (ρ + ρ) + 1 = 4 * ρ + 1 by ring]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h₁ := (h.cost _ (List.mem_map_of_mem hi)).2
    have h₂ := (h'.cost _ (List.mem_map_of_mem hi)).2
    calc _ ≤ ‖(G' i).op - (G i).op‖ * (‖(G i).inv‖ + ‖(G' i).inv‖) := Gate.size_symm_mul_le _ _
      _ ≤ ε * (Real.exp K + Real.exp K) := mul_le_mul (hd i hi) (add_le_add h₁ h₂) (by positivity) hε
      _ = _ := by ring
  · have h₁ : ∀ x, l.countP (fun i => x ∈ (G i).supp) ≤ N := fun x => by
      have := h.count x
      rwa [List.countP_map] at this
    refine le_trans (countP_ratioList_le fun l₁ i l₂ e hg => ?_) (countP_meet_le h₁ (nbhd W ρ))
    refine not_disjoint_nbhd ?_ hg
    rw [Gate.conj_supp, hE i (hmem _ _ _ e)]
    exact (hcone _ _ _ e).cone_subset _

/-- The adjoint order and the inverses of the factors of `D_z`. -/
theorem weakProduct_inv {m : List (Gate (Site L) q)} (hm : WeakProduct ρ N ε m) :
    WeakProduct ρ N ε (m.reverse.map Gate.symm) where
  diam g hg := by
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact hm.diam g₀ (List.mem_reverse.mp hg₀)
  count x := by
    rw [List.countP_map, List.countP_reverse]; exact hm.count x
  size g hg := by
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact (add_comm _ _).trans_le (hm.size g₀ (List.mem_reverse.mp hg₀))

end Spread

/-! ### The weights -/

section Weights
variable {L q : ℕ} [NeZero L] [NeZero q] {κ : Type*} [Fintype κ] {ρ N : ℕ} {K ε t : ℝ}
  {V V' : List (Gate (Site L) q)} {D : κ → List (Gate (Site L) q)} {c : κ → ℝ} {ϱ : κ → Op (Site L) q}

/-- The bound for the local perturbations: the errors `ε`, moved through one cone of the common amplitude. -/
def defect (ρ N : ℕ) (K ε : ℝ) : ℝ :=
  2 * ε * Real.exp (K + 1) * Real.exp (2 * (((4 * ρ + 1) ^ 2 * N : ℕ) * (K + 1)))

/-- **Eqs. (502)-(506).** The weights of Lemma 35 with explicit conditions. The repair of the branch `z` with
the label `y` is `V' K_y V'⁻¹`, where `K_y` is the product of the one-site matrices of Eq. (411). -/
theorem exists_weights (hV : CommonAmplitude ρ N K V) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hV' : List.Forall₂ (Gate.Approx ε) V V') (hD : ∀ z, WeakProduct ρ N ε (D z))
    (hsum : gprod V * (gprod V)ᴴ = ∑ z, (c z : ℂ) • ϱ z) (h0 : 0 < t) (h1 : t ≤ 1)
    (hdef : defect ρ N K ε ≤ 1)
    (hsmall : (stabilityConst q / t ^ 2) ^ ((4 * ρ + 1) ^ 2) * (3 * defect ρ N K ε) ≤
      1 / (1000 * (((6 * ρ + 1) ^ 2 * (3 * N) + 2 : ℕ) : ℝ))) :
    ∃ w : κ → (Site L → NoiseIndex q) → ℝ, (∀ z y, 0 < w z y) ∧
      gprod V * (gprod V)ᴴ = ∑ z, ∑ y, ((c z * w z y : ℝ) : ℂ) •
        ((gprod V' * noiseAll t y * ginv V') * (gprod (D z) * ϱ z * (gprod (D z))ᴴ) *
          (gprod V' * noiseAll t y * ginv V')ᴴ) := by
  obtain ⟨hlen, hzip⟩ := List.forall₂_iff_zip.mp hV'
  have hK1 : 0 ≤ K + 1 := by linarith
  have c₁ := hV.mono (show K ≤ K + 1 by linarith)
  have c₂ := hV.approx hK hε1 hV'
  set l := V.zip V' with hl
  have e₁ : l.map Prod.fst = V := List.map_fst_zip hlen.le
  have e₂ : l.map Prod.snd = V' := List.map_snd_zip hlen.ge
  -- the two ratios
  have r₁ := gprod_ratioList (Prod.snd : _ × Gate (Site L) q → _) Prod.fst l
  have r₂ := gprod_ratioList (Prod.fst : Gate (Site L) q × _ → _) Prod.snd l
  rw [e₁, e₂] at r₁ r₂
  have s₁ : Spread ρ N (defect ρ N K ε) (ratioList Prod.snd Prod.fst l) :=
    spread_ratioList (by rw [e₂]; exact c₂) (by rw [e₁]; exact c₁) hK1 hε
      (fun p hp => (hzip hp).1.symm) (fun p hp => by rw [norm_sub_rev]; exact (hzip hp).2.1) le_rfl
  have s₂ : Spread ρ N (defect ρ N K ε) (ratioList Prod.fst Prod.snd l) :=
    spread_ratioList (by rw [e₁]; exact c₁) (by rw [e₂]; exact c₂) hK1 hε
      (fun p hp => (hzip hp).1) (fun p hp => (hzip hp).2.1) le_rfl
  have s₃ : ∀ z, Spread ρ N (defect ρ N K ε) (((D z).reverse.map Gate.symm).map (Gate.conj V)) := fun z =>
    spread_conj c₁ hK1 (weakProduct_inv (hD z)) (by
      rw [defect]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      nlinarith [Real.one_le_exp hK1])
  set A := ratioList Prod.snd Prod.fst l with hA
  set B := ratioList Prod.fst Prod.snd l with hB
  set M : κ → List (Gate (Site L) q) := fun z => ((D z).reverse.map Gate.symm).map (Gate.conj V) ++ B with hM
  have hMprod : ∀ z, gprod (M z) = ginv V * ginv (D z) * gprod V' := fun z => by
    rw [hM, gprod_append, gprod_map_conj, ← ginv_eq_gprod, r₂]
    simp only [Matrix.mul_assoc]
  -- the branches at the input of the common amplitude
  have hX : ∑ z, (c z : ℂ) • (ginv V * ϱ z * (ginv V)ᴴ) = 1 := by
    have e : ginv V * (gprod V * (gprod V)ᴴ) * (ginv V)ᴴ = 1 := by
      rw [← Matrix.mul_assoc, ginv_mul_gprod, Matrix.one_mul, ← conjTranspose_mul, ginv_mul_gprod,
        conjTranspose_one]
    rw [hsum, Matrix.mul_sum, Matrix.sum_mul] at e
    rw [← e]
    exact sum_congr rfl fun z _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
  have hY : ∀ z, (((M z).map toPair).map Prod.snd).prod *
      (ginv V' * (gprod (D z) * ϱ z * (gprod (D z))ᴴ) * (ginv V')ᴴ) *
        (((M z).map toPair).map Prod.snd).prodᴴ = ginv V * ϱ z * (ginv V)ᴴ := fun z => by
    have e : gprod (M z) * ginv V' * gprod (D z) = ginv V := by
      rw [hMprod, mul_gprod_mul_ginv, mul_ginv_mul_gprod]
    rw [prod_toPair]
    calc _ = (gprod (M z) * ginv V' * gprod (D z)) * ϱ z * (gprod (M z) * ginv V' * gprod (D z))ᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [e]
  obtain ⟨w, hw, h⟩ := noise_cancellation_congruence h0 h1 hX (A.map toPair) (fun z => (M z).map toPair) hY
    hdef (s := (4 * ρ + 1) ^ 2) (d := (6 * ρ + 1) ^ 2 * (3 * N) + 2) (by omega)
    (fun z p hp => by
      rw [← List.map_append] at hp ⊢
      obtain ⟨h₁, h₂, h₃, h₄⟩ := (s₁.append ((s₃ z).append s₂)).pairs p hp
      exact ⟨h₁, h₂, h₃, h₄.trans (le_trans (le_of_eq (by ring)) (Nat.le_add_right _ 2))⟩) hsmall
  refine ⟨w, hw, ?_⟩
  rw [prod_toPair] at h
  calc gprod V * (gprod V)ᴴ = gprod V' * (gprod A * (gprod A)ᴴ) * (gprod V')ᴴ := by
        rw [r₁]; simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
        rw [← h, Matrix.mul_sum, Matrix.sum_mul]
        refine sum_congr rfl fun z _ => ?_
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine sum_congr rfl fun y _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul]
        simp only [conjTranspose_mul, Matrix.mul_assoc]

end Weights

/-! ### The layers of the repair -/

section Layers
variable {L q : ℕ} [NeZero L] [NeZero q] {ρ N : ℕ} {K t : ℝ} {V : List (Gate (Site L) q)}

/-- **A gate of the repair.** It is a group of one-site matrices, within `9 t` of the identity, on a tile of
diameter at most `4 ρ`, moved through the common amplitude. -/
def IsRepairGate (ρ : ℕ) (t : ℝ) (V : List (Gate (Site L) q)) (g : Gate (Site L) q) : Prop :=
  ∃ (B : Finset (Site L)) (l : List (Gate (Site L) q)) (hl : ∀ g ∈ l, g.supp ⊆ B), DiamLE B (4 * ρ) ∧
    l.length ≤ (8 * ρ + 1) ^ 2 ∧ (∀ g ∈ l, #g.supp ≤ 1 ∧ g.size ≤ 9 * t) ∧ g = Gate.push V (Gate.group B l hl)

/-- **The grouping of the sites by squares** of side comparable to `ρ`. The operator `V K_y V⁻¹` is a product
of at most `442` layers of gates of diameter at most `6 ρ`. -/
theorem exists_repairLayers (hρ : 1 ≤ ρ) (hV : CommonAmplitude ρ N K V) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 6)
    (y : Site L → NoiseIndex q) : ∃ H : List (List (Gate (Site L) q)), Layered 442 (6 * ρ) H ∧
      gprod H.flatten = gprod V * noiseAll t y * ginv V ∧ ∀ g ∈ H.flatten, IsRepairGate ρ t V g := by
  classical
  obtain ⟨n₀, hs, hsize, hprod⟩ := MakingRoom.exists_noiseGates ht0 ht1 y
  have hL : 1 ≤ L := NeZero.one_le
  obtain ⟨w, hw⟩ : ∃ w, w = min ρ L := ⟨_, rfl⟩
  have hw1 : 1 ≤ w := by omega
  obtain ⟨n, hn, -, hwn, hnw⟩ := exists_arc_number hw1 (show w ≤ L by omega)
  have hdiam : ∀ k, DiamLE (tile L n k) (4 * w) := fun k => (tile_diamLE hn k).mono (by omega)
  -- the group of a tile
  have hZ : ∀ x ∈ (univ : Finset (Site L)).toList, (n₀ x).supp ⊆ tile L n (tileIdx n x) := fun x _ => by
    rw [hs, singleton_subset_iff]; exact mem_tile_self n x
  set T : ℕ × ℕ → Gate (Site L) q := fun k => Gate.group (tile L n k)
    (((univ : Finset (Site L)).toList.filter fun x => tileIdx n x = k).map n₀)
    (GateCalculus.supp_subset_of_mem_block hZ k) with hT
  have e₁ : noiseAll t y = gprod ((tileIndices n).toList.map T) := by
    rw [hprod]
    refine gprod_eq_blocks (tileIdx n) (tileIndices n).toList (nodup_toList _) (tile L n) n₀ _
      (fun x _ => mem_toList.mpr (tileIdx_mem hn x)) hZ ?_
    refine (nodup_toList _).imp fun hne _ => Gate.commute ?_
    rw [hs, hs]; exact disjoint_singleton.mpr hne
  have hcone : ∀ k, cone V.reverse (tile L n k) ⊆ nbhd (tile L n k) ρ := fun k => hV.cone_reverse_subset _
  -- the layers
  obtain ⟨ls, h₁, h₂, h₃, h₄⟩ := exists_index_layers_of_commute (l := (tileIndices n).toList) (D := 441)
    (fun k => cone V.reverse (tile L n k)) (nodup_toList _) fun k _ => by
      refine (card_le_card fun k' hk' => ?_).trans ((card_tiles_meeting_le hn hw1 hwn (hdiam k) (2 * w)).trans
        (le_of_eq ?_))
      · rw [mem_filter, List.mem_toFinset, mem_toList] at hk'
        obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.mp hk'.2.2
        obtain ⟨x, hx, hx'⟩ := mem_nbhd.mp (hcone k hz)
        obtain ⟨x₁, hx₁, hx₁'⟩ := mem_nbhd.mp (hcone k' hz')
        refine mem_filter.mpr ⟨hk'.1, x₁, hx₁, x, hx, ?_⟩
        have g₁ := Site.dist_triangle x₁ z x
        rw [Site.dist_comm z x] at g₁
        have g₂ := Site.dist_le x₁ x
        omega
      · rw [show 2 * w + 4 * w = 6 * w by ring, Nat.mul_div_cancel _ hw1]; norm_num
  have hc : (tileIndices n).toList.Pairwise fun k k' =>
      Commute (Gate.push V (T k)).op (Gate.push V (T k')).op := (nodup_toList _).imp fun hne =>
    Gate.commute_push (Gate.commute (disjoint_tile hne)) V
  have e₂ : (ls.map (List.map fun k => Gate.push V (T k))).flatten =
      ls.flatten.map fun k => Gate.push V (T k) := (List.map_flatten ..).symm
  refine ⟨ls.map (List.map fun k => Gate.push V (T k)), ⟨by rw [List.length_map, h₁], fun m hm => ?_⟩, ?_,
    fun g hg => ?_⟩
  · obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
    refine ⟨List.pairwise_map.mpr (h₂ m₀ hm₀).1, fun g hg => ?_⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hg
    exact GateCalculus.diamLE_mono ((hdiam k).nbhd ρ) (hcone k) (by omega)
  · rw [e₂, (h₄ _ hc).1, e₁]
    have := gprod_map_push V ((tileIndices n).toList.map T)
    rwa [List.map_map] at this
  · rw [e₂] at hg
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hg
    refine ⟨_, _, GateCalculus.supp_subset_of_mem_block hZ k, (hdiam k).mono (by omega), ?_, fun g hg => ?_,
      rfl⟩
    · rw [List.length_map]
      have g₁ : ((univ : Finset (Site L)).toList.filter fun x => tileIdx n x = k).length = #(tile L n k) := by
        rw [← List.countP_eq_length_filter, LocalStability.countP_toList]; rfl
      rw [g₁]
      obtain ⟨x, hx⟩ := exists_ball (hdiam k)
      refine (card_ball_le hx).trans (Nat.pow_le_pow_left ?_ 2)
      omega
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hg
      exact ⟨by rw [hs, card_singleton], hsize x⟩

omit [NeZero q] in
/-- The size of a gate of the repair. -/
theorem IsRepairGate.size_le {g : Gate (Site L) q} (h : IsRepairGate ρ t V g) (hV : CommonAmplitude ρ N K V)
    (hK : 0 ≤ K) (ht : 0 ≤ t) (hsmall : ((8 * ρ + 1) ^ 2 : ℕ) * (9 * t) ≤ 1) :
    g.size ≤ 18 * ((8 * ρ + 1) ^ 2 : ℕ) * t * Real.exp (2 * (((10 * ρ + 1) ^ 2 * N : ℕ) * K)) := by
  obtain ⟨B, l, hl, hB, hlen, hg, rfl⟩ := h
  obtain ⟨x, hx⟩ := exists_ball hB
  have h₁ : (l.map Gate.size).sum ≤ ((8 * ρ + 1) ^ 2 : ℕ) * (9 * t) := by
    refine (List.sum_le_card_nsmul _ (9 * t) fun s hs => ?_).trans ?_
    · obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hs
      exact (hg g hg').2
    · rw [List.length_map, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) (by linarith)
  have h₂ := Gate.size_group_le_two_mul hl (h₁.trans hsmall)
  refine (hV.size_push_le hK (g := Gate.group B l hl) hx).trans ?_
  rw [show 2 * (4 * ρ + ρ) + 1 = 10 * ρ + 1 by ring]
  exact mul_le_mul_of_nonneg_right (h₂.trans (by linarith)) (Real.exp_pos _).le

end Layers

end DataRepair

open Blocks WordPhase

/-- Error zero means an exact block. -/
theorem nearBlock_zero {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {T : ℕ} {a : ℝ}
    {A : Op V q} : NearBlock T 0 a A ↔ HasBlock T T a A := by
  refine ⟨fun ⟨B, h, h'⟩ => ?_, NearBlock.of_hasBlock⟩
  rwa [← sub_eq_zero.mp (norm_le_zero_iff.mp h')]

namespace DataRepair

/-! ### Exact blocks for the repair -/

section Conj
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {l : List (Gate V q)} {g : Gate V q}
  {T T' n m : ℕ} {α a : ℝ}

/-- **Conjugation keeps exact blocks.** If at most `n` gates with exact blocks at the scale `α` are in the
cone, the scale grows by the factor `α ^ (2 n)`. -/
theorem blockGate_conj (hq : 2 ≤ q) (hα : 1 ≤ α) (hg : BlockGate T' 0 a g)
    (hl : ∀ g' ∈ hit l g.supp, HasBlock T T α (restrict g'.supp g'.op) ∧
      HasBlock T T α (restrict g'.supp g'.inv)) (hn : (hit l g.supp).length ≤ n) (hm : #(cone l g.supp) ≤ m) :
    BlockGate (2 * (n * T) + T' + m + 1) 0 (α ^ (2 * n) * a) (Gate.conj l g) := by
  have key : ∀ {A : Op V q}, SupportedOn g.supp A → NearBlock T' 0 a (restrict g.supp A) →
      NearBlock (2 * (n * T) + T' + m + 1) 0 (α ^ (2 * n) * a)
        (restrict (cone l g.supp) (ginv l * A * gprod l)) := fun {A} hA h => by
    have h₁ := h.mono_region (subset_cone l g.supp) hA
    have h₂ := GateBlocks.nearBlock_conj (S := cone l g.supp) (m := hit l g.supp) (T := T) (δ := 0) (α := α)
      (a := a) (k := 0) (T' := T') (A := A)
      (fun g' hg' => ⟨supp_subset_cone hg',
        (NearBlock.of_hasBlock (hl g' hg').1).mono_region (supp_subset_cone hg') g'.supp_op,
        (NearBlock.of_hasBlock (hl g' hg').2).mono_region (supp_subset_cone hg') g'.supp_inv⟩)
      (by simpa using h₁) (hA.mono (subset_cone l _))
    simp only [add_zero, sub_self] at h₂
    rw [conj_eq_hit l hA]
    refine (h₂.mono_scale hq ?_).mono ?_ le_rfl
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hα (Nat.mul_le_mul_left 2 hn)) h.pos.le
    · have := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right T hn)
      omega
  refine ⟨hm.trans (by omega), ?_, ?_⟩
  · rw [Gate.conj_op_sub_one]
    exact key (g.supp_op.sub (SupportedOn.one _)) hg.op
  · rw [Gate.conj_inv_sub_one]
    exact key (g.supp_inv.sub (SupportedOn.one _)) hg.inv

/-- The same for the conjugation in the other direction. -/
theorem blockGate_push (hq : 2 ≤ q) (hα : 1 ≤ α) (hg : BlockGate T' 0 a g) (hl : ExactBlocks T α l)
    (hn : (hit l.reverse g.supp).length ≤ n) (hm : #(cone l.reverse g.supp) ≤ m) :
    BlockGate (2 * (n * T) + T' + m + 1) 0 (α ^ (2 * n) * a) (Gate.push l g) := by
  rw [Gate.push_eq_conj]
  refine blockGate_conj hq hα hg (fun g' hg' => ?_) ?_ ?_
  · rw [hit_map_of_supp_eq Gate.symm fun _ => rfl] at hg'
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg'
    exact (hl g₀ (List.mem_reverse.mp (mem_of_mem_hit hg₀))).symm
  · rwa [hit_map_of_supp_eq Gate.symm fun _ => rfl, List.length_map]
  · rwa [cone_map_of_supp_eq Gate.symm fun _ => rfl]

end Conj

/-- **Exact blocks for the gates of the repair**, for a common amplitude whose gates have exact blocks at the
scale `α`. The cost is polynomial in the cost `T` of these blocks, in the radius and in the number of gates
per site. -/
theorem exists_blockGate (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K₀ : ℕ, ∀ {L : ℕ} [NeZero L] {ρ N T : ℕ}
    {K t α : ℝ} {V : List (Gate (Site L) q)} {g : Gate (Site L) q}, IsRepairGate ρ t V g →
      CommonAmplitude ρ N K V → 1 ≤ α → ExactBlocks T α V → 0 < t → ((8 * ρ + 1) ^ 2 : ℕ) * (9 * t) ≤ 1 →
      BlockGate (C * (T + ρ + N + 1) ^ K₀) 0
        (α ^ (2 * ((10 * ρ + 1) ^ 2 * N)) * (27 * ((8 * ρ + 1) ^ 2 : ℕ) * t)) g := by
  obtain ⟨C₁, K₁, h₁⟩ := BlockGate.exists_group_uniform.{0} q hq
  have key : PolyBound (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2) fun p =>
      2 * ((10 * p.2.1 + 1) ^ 2 * p.2.2 * p.1) + C₁ * ((synthDepth q 2 + (8 * p.2.1 + 1) ^ 2) +
        (8 * p.2.1 + 1) ^ 2 + 1) ^ K₁ + (10 * p.2.1 + 1) ^ 2 + 1 := by
    have a₁ : PolyBound (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2) fun p => p.1 := .of_le fun p => by omega
    have a₂ : PolyBound (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2) fun p => p.2.1 := .of_le fun p => by omega
    have a₃ : PolyBound (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2) fun p => p.2.2 := .of_le fun p => by omega
    have b₁ := (((PolyBound.const 10).mul a₂).add (.const 1)).pow 2
    have b₂ := (((PolyBound.const 8).mul a₂).add (.const 1)).pow 2
    have b₃ := (PolyBound.const C₁).mul (((((PolyBound.const (synthDepth q 2)).add b₂).add b₂).add
      (.const 1)).pow K₁)
    exact ((((PolyBound.const 2).mul ((b₁.mul a₃).mul a₁)).add b₃).add b₁).add (.const 1)
  obtain ⟨C, K₀, key⟩ := key
  refine ⟨C, K₀, fun {L} _ {ρ N T K t α V g} hg hV hα hb ht hsmall => ?_⟩
  obtain ⟨B, l, hl, hB, hlen, hg, rfl⟩ := hg
  obtain ⟨x, hx⟩ := exists_ball hB
  have h₂ := h₁ (V := Site L) hl (T := synthDepth q 2 + (8 * ρ + 1) ^ 2) (n := (8 * ρ + 1) ^ 2) (a := 9 * t)
    (δ := 0)
    (fun g' hg' => by
      have h₃ := BlockGate.of_size_le hq (hg g' hg').1 (by linarith : (0 : ℝ) < 9 * t) (hg g' hg').2
      exact ⟨h₃.card_le.trans (Nat.le_add_right _ _), h₃.op.mono (Nat.le_add_right _ _) le_rfl,
        h₃.inv.mono (Nat.le_add_right _ _) le_rfl⟩)
    ((card_ball_le hx).trans (le_trans (le_of_eq (by ring)) (Nat.le_add_left _ _))) hlen
    (Nat.one_le_pow _ _ (by omega)) (by linarith) le_rfl (by rw [add_zero]; exact hsmall)
  rw [mul_zero] at h₂
  have h₃ := blockGate_push (T := T) (n := (10 * ρ + 1) ^ 2 * N) (m := (10 * ρ + 1) ^ 2) hq hα h₂ hb
    ((hV.reverse.length_hit_le (Z := B) hx).trans (le_of_eq (by ring)))
    ((card_ball_le ((hV.cone_reverse_subset B).trans (nbhd_ball hx))).trans (le_of_eq (by ring)))
  have e : 3 * (((8 * ρ + 1) ^ 2 : ℕ) : ℝ) * (9 * t) = 27 * ((8 * ρ + 1) ^ 2 : ℕ) * t := by ring
  rw [e] at h₃
  have h₄ := key (T, ρ, N)
  exact ⟨h₃.card_le.trans h₄, h₃.op.mono h₄ le_rfl, h₃.inv.mono h₄ le_rfl⟩

/-! ### The numbers -/

/-- The conditions for `x = X`, `b = X ^ a`, `t = exp (-b² x³)` and `ε = exp (-b² x⁶)`. The counts of sites
are `S ≤ P x²`, and those of gates are `M ≤ P x² b`. -/
theorem exponents {x b P k : ℝ} (hb : 1 ≤ b) (hP : 1 ≤ P) (hk : 0 ≤ k) (hx : P * (k + 30006) + 2 ≤ x) :
    6 ≤ b ^ 2 * x ^ 3 ∧ 9 * (P * x ^ 2) ≤ b ^ 2 * x ^ 3 ∧
      27 * (P * x ^ 2) + 2 * (P * x ^ 2 * b * (b + 1)) + x ^ 2 ≤ b ^ 2 * x ^ 3 ∧
      P * x ^ 2 * (k + 2 * (b ^ 2 * x ^ 3)) + (b + 1) + 2 * (P * x ^ 2 * b * (b + 1)) +
        30000 * (P * x ^ 2 * b) ≤ b ^ 2 * x ^ 6 := by
  have hPk : 0 ≤ P * k := by positivity
  have hx1 : 1 ≤ x := by nlinarith
  have hb2 : b ≤ b ^ 2 := by nlinarith
  have hb1 : 1 ≤ b ^ 2 := hb.trans hb2
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
  have hx3 : x ^ 2 ≤ x ^ 5 := pow_le_pow_right₀ hx1 (by norm_num)
  obtain ⟨u, hu⟩ : ∃ u, u = b ^ 2 * x ^ 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = b ^ 2 * x ^ 5 := ⟨_, rfl⟩
  have e₁ : b ^ 2 * x ^ 3 = x * u := by rw [hu]; ring
  have e₂ : b ^ 2 * x ^ 6 = x * v := by rw [hv]; ring
  have u₁ : x ^ 2 ≤ u := by rw [hu]; exact le_mul_of_one_le_left (by positivity) hb1
  have u₂ : x ^ 2 * b ≤ u := by rw [hu, mul_comm]; exact mul_le_mul_of_nonneg_right hb2 (by positivity)
  have u₃ : x ^ 2 * b * b = u := by rw [hu]; ring
  have u₀ : 1 ≤ u := hx2.trans u₁
  have huv : u ≤ v := by rw [hu, hv]; exact mul_le_mul_of_nonneg_left hx3 (by positivity)
  have hbu : b ≤ u := by nlinarith
  have hPu : ∀ y, y ≤ u → P * y ≤ P * u := fun y hy => mul_le_mul_of_nonneg_left hy (by linarith)
  have hPv : P * u ≤ P * v := mul_le_mul_of_nonneg_left huv (by linarith)
  have p₁ := hPu _ u₁
  have p₂ := hPu _ u₂
  have p₃ : P * x ^ 2 * b * (b + 1) = P * u + P * (x ^ 2 * b) := by rw [← u₃]; ring
  have p₄ : P * x ^ 2 * b = P * (x ^ 2 * b) := by ring
  have hxu : (P * (k + 30006) + 2) * u ≤ x * u := mul_le_mul_of_nonneg_right hx (by linarith)
  have hxv : (P * (k + 30006) + 2) * v ≤ x * v := mul_le_mul_of_nonneg_right hx (by linarith)
  have hPu0 : u ≤ P * u := le_mul_of_one_le_left (by linarith) hP
  have hku : 0 ≤ P * k * u := mul_nonneg hPk (by linarith)
  have hx' : (P * (k + 30006) + 2) * u = P * k * u + 30006 * (P * u) + 2 * u := by ring
  have hx'' : (P * (k + 30006) + 2) * v = P * k * v + 30006 * (P * v) + 2 * v := by ring
  rw [hx'] at hxu
  rw [hx''] at hxv
  rw [e₁, e₂, p₃, p₄]
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have p₅ : P * x ^ 2 * (k + 2 * (x * u)) = P * k * x ^ 2 + 2 * (P * v) := by
    rw [hu, hv]; ring
  have p₆ : P * k * x ^ 2 ≤ P * k * v := mul_le_mul_of_nonneg_left (u₁.trans huv) hPk
  rw [p₅]
  linarith

/-- A number is at most its exponential. -/
theorem le_exp_self (y : ℝ) : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]

/-- **The numerical conditions of Lemma 35.** Here `S`, `n` are numbers of sites, `M`, `M'` are numbers of
gates in a cone, and `d` is a number of overlaps. -/
theorem numerics {x b P k S M M' d : ℝ} (hb : 1 ≤ b) (hP : 1 ≤ P) (hk : 1 ≤ k)
    (hx : P * (k + 30006) + 2 ≤ x) (hS0 : 0 ≤ S) (hS : S ≤ P * x ^ 2) (hM0 : 0 ≤ M) (hM : M ≤ P * x ^ 2 * b)
    (hM' : M' ≤ P * x ^ 2 * b) (hd0 : 0 < d) (hd : d ≤ 5 * (P * x ^ 2 * b)) {n : ℕ}
    (hn : (n : ℝ) ≤ P * x ^ 2) :
    Real.exp (-(b ^ 2 * x ^ 3)) ≤ 1 / 6 ∧ S * (9 * Real.exp (-(b ^ 2 * x ^ 3))) ≤ 1 ∧
      27 * S * Real.exp (-(b ^ 2 * x ^ 3)) * Real.exp (2 * (M * (b + 1))) ≤ Real.exp (-x ^ 2) ∧
      2 * Real.exp (-(b ^ 2 * x ^ 6)) * Real.exp (b + 1) * Real.exp (2 * (M' * (b + 1))) ≤ 1 ∧
      (k / Real.exp (-(b ^ 2 * x ^ 3)) ^ 2) ^ n *
        (3 * (2 * Real.exp (-(b ^ 2 * x ^ 6)) * Real.exp (b + 1) * Real.exp (2 * (M' * (b + 1))))) ≤
          1 / (1000 * d) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := exponents hb hP (by linarith : (0 : ℝ) ≤ k) hx
  have hx0 : 0 ≤ P * x ^ 2 := hS0.trans hS
  have hb0 : 0 ≤ b + 1 := by linarith
  have m₁ : 2 * (M * (b + 1)) ≤ 2 * (P * x ^ 2 * b * (b + 1)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM hb0) zero_le_two
  have m₂ : 2 * (M' * (b + 1)) ≤ 2 * (P * x ^ 2 * b * (b + 1)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM' hb0) zero_le_two
  have q₀ : 0 ≤ P * x ^ 2 * b := hM0.trans hM
  have q₁ : 0 ≤ P * x ^ 2 * b * (b + 1) := mul_nonneg q₀ hb0
  have q₂ : 0 ≤ P * x ^ 2 * (k + 2 * (b ^ 2 * x ^ 3)) := mul_nonneg hx0 (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (h₁.trans (le_exp_self _))
  · calc S * (9 * Real.exp (-(b ^ 2 * x ^ 3))) = 9 * S * Real.exp (-(b ^ 2 * x ^ 3)) := by ring
      _ ≤ Real.exp (9 * (P * x ^ 2)) * Real.exp (-(b ^ 2 * x ^ 3)) :=
          mul_le_mul_of_nonneg_right ((by linarith : 9 * S ≤ 9 * (P * x ^ 2)).trans (le_exp_self _))
            (Real.exp_pos _).le
      _ ≤ 1 := by rw [← Real.exp_add, Real.exp_le_one_iff]; linarith
  · calc _ ≤ Real.exp (27 * (P * x ^ 2)) * Real.exp (-(b ^ 2 * x ^ 3)) *
          Real.exp (2 * (P * x ^ 2 * b * (b + 1))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right ((by linarith :
            27 * S ≤ 27 * (P * x ^ 2)).trans (le_exp_self _)) (Real.exp_pos _).le) (Real.exp_le_exp.mpr m₁)
            (Real.exp_pos _).le (by positivity)
      _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; linarith
  · calc _ ≤ Real.exp 2 * Real.exp (-(b ^ 2 * x ^ 6)) * Real.exp (b + 1) *
          Real.exp (2 * (P * x ^ 2 * b * (b + 1))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_exp_self 2)
            (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_le_exp.mpr m₂) (Real.exp_pos _).le
            (by positivity)
      _ ≤ 1 := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
          have : 2 ≤ P * x ^ 2 * (k + 2 * (b ^ 2 * x ^ 3)) := by
            have h₅ : 1 ≤ x := by
              have : 0 ≤ P * (k + 30006) := mul_nonneg (by linarith) (by linarith)
              linarith
            have h₆ : 1 ≤ P * x ^ 2 := one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ h₅)
            calc (2 : ℝ) ≤ 1 * (k + 2 * (b ^ 2 * x ^ 3)) := by linarith
              _ ≤ _ := mul_le_mul_of_nonneg_right h₆ (by linarith)
          linarith
  · have hk' : k / Real.exp (-(b ^ 2 * x ^ 3)) ^ 2 ≤ Real.exp (k + 2 * (b ^ 2 * x ^ 3)) := by
      rw [div_le_iff₀ (by positivity), ← Real.exp_nat_mul, ← Real.exp_add]
      refine (le_exp_self k).trans (Real.exp_le_exp.mpr (le_of_eq ?_))
      push_cast; ring
    have hpow : (k / Real.exp (-(b ^ 2 * x ^ 3)) ^ 2) ^ n ≤
        Real.exp (P * x ^ 2 * (k + 2 * (b ^ 2 * x ^ 3))) := by
      refine (pow_le_pow_left₀ (by positivity) hk' n).trans ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn (by linarith))
    rw [le_div_iff₀ (by positivity)]
    have hd' : 6000 * d ≤ Real.exp (30000 * (P * x ^ 2 * b)) :=
      (by linarith : 6000 * d ≤ 30000 * (P * x ^ 2 * b)).trans (le_exp_self _)
    calc _ = (k / Real.exp (-(b ^ 2 * x ^ 3)) ^ 2) ^ n * Real.exp (-(b ^ 2 * x ^ 6)) * Real.exp (b + 1) *
          Real.exp (2 * (M' * (b + 1))) * (6000 * d) := by ring
      _ ≤ Real.exp (P * x ^ 2 * (k + 2 * (b ^ 2 * x ^ 3))) * Real.exp (-(b ^ 2 * x ^ 6)) * Real.exp (b + 1) *
          Real.exp (2 * (P * x ^ 2 * b * (b + 1))) * Real.exp (30000 * (P * x ^ 2 * b)) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow
            (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_le_exp.mpr m₂) (Real.exp_pos _).le
            (by positivity)) hd' (by positivity) (by positivity)
      _ ≤ 1 := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
          linarith

end DataRepair

/-! ### Lemma 35 -/

open DataRepair

/-- **Lemma 35 (repair on the data)**, Eqs. (500)-(501). Let the common amplitude `V` have cones of radius at
most `C X`, with at most `X ^ a` gates at any site and logarithmic costs at most `X ^ a`. Let `V'` approximate
`V` gate by gate, with errors at most `e^{-X^p}` in both directions, and let every `D_z` be a product of weak
changes of diameter at most `C X` and size at most `e^{-X^p}`, at most `X ^ a` of them at any site. Here
`p = 2 a + 6`, and `X` is at least a constant that depends on `a`, `C` and `q`.

If `V Vᴴ = ∑ c_z ϱ_z`, then the changed summands `D_z ϱ_z D_zᴴ` can be repaired exactly: there are positive
weights `w z y` and products `H_y` with `V Vᴴ = ∑ c_z w_{z,y} H_y (D_z ϱ_z D_zᴴ) H_yᴴ`. Every `H_y` has at
most `442` layers of gates of diameter at most `6 C X` and size at most `e^{-X²}`. If the gates of `V'` and
their inverses have exact blocks with cost `T` and logarithmic scale at most `X ^ a`, then for every gate `g`
of `H_y` the changes `g - 1` and `g⁻¹ - 1` have exact blocks at the scale `e^{-X²}`, with a cost polynomial in
`T` and `X`. The error `0` in `BlockGate` means that the blocks are exact, `nearBlock_zero`. -/
theorem data_repair (q : ℕ) [NeZero q] (a C : ℕ) (hC : 1 ≤ C) : ∃ A X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∀ {L : ℕ} [NeZero L] {κ : Type*} [Fintype κ] {V V' : List (Gate (Site L) q)}
      {D : κ → List (Gate (Site L) q)} {c : κ → ℝ} {ϱ : κ → Op (Site L) q},
      CommonAmplitude (C * X) (X ^ a) ((X : ℝ) ^ a) V →
      List.Forall₂ (Gate.Approx (Real.exp (-(X : ℝ) ^ (2 * a + 6)))) V V' →
      (∀ z, WeakProduct (C * X) (X ^ a) (Real.exp (-(X : ℝ) ^ (2 * a + 6))) (D z)) →
      gprod V * (gprod V)ᴴ = ∑ z, (c z : ℂ) • ϱ z →
      ∃ (Y : Type) (_ : Fintype Y) (w : κ → Y → ℝ) (H : Y → List (List (Gate (Site L) q))),
        (∀ z y, 0 < w z y) ∧
        gprod V * (gprod V)ᴴ = ∑ z, ∑ y, ((c z * w z y : ℝ) : ℂ) •
          (gprod (H y).flatten * (gprod (D z) * ϱ z * (gprod (D z))ᴴ) * (gprod (H y).flatten)ᴴ) ∧
        ∀ y, Layered 442 (6 * (C * X)) (H y) ∧
          (∀ g ∈ (H y).flatten, g.size ≤ Real.exp (-(X : ℝ) ^ 2)) ∧
          ∀ T : ℕ, 2 ≤ q → ExactBlocks T (Real.exp ((X : ℝ) ^ a)) V' →
            ∀ g ∈ (H y).flatten, BlockGate (A * (T + X + 1) ^ A) 0 (Real.exp (-(X : ℝ) ^ 2)) g := by
  classical
  -- the constants
  obtain ⟨C₁, K₁, hblock⟩ : ∃ C₁ K₁ : ℕ, 2 ≤ q → ∀ {L : ℕ} [NeZero L] {ρ N T : ℕ} {K t α : ℝ}
      {V : List (Gate (Site L) q)} {g : Gate (Site L) q}, IsRepairGate ρ t V g → CommonAmplitude ρ N K V →
      1 ≤ α → ExactBlocks T α V → 0 < t → ((8 * ρ + 1) ^ 2 : ℕ) * (9 * t) ≤ 1 →
      BlockGate (C₁ * (T + ρ + N + 1) ^ K₁) 0
        (α ^ (2 * ((10 * ρ + 1) ^ 2 * N)) * (27 * ((8 * ρ + 1) ^ 2 : ℕ) * t)) g := by
    by_cases hq : 2 ≤ q
    · obtain ⟨C₁, K₁, h⟩ := exists_blockGate q hq
      exact ⟨C₁, K₁, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hq⟩
  set P : ℝ := (((10 * C + 1) ^ 2 : ℕ) : ℝ) with hP
  have hk := one_le_stabilityConst q
  refine ⟨C₁ * (C + 2) ^ K₁ + (a + 1) * K₁ + 1, ⌈P * (stabilityConst q + 30006) + 2⌉₊,
    fun X hX L _ κ _ V V' D c ϱ hV hV' hD hsum => ?_⟩
  have hx : P * (stabilityConst q + 30006) + 2 ≤ X := (Nat.le_ceil _).trans (by exact_mod_cast hX)
  have hP1 : 1 ≤ P := by rw [hP]; exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hX1 : 1 ≤ X := by
    have h : (1 : ℝ) ≤ X := by
      have : 0 ≤ P * (stabilityConst q + 30006) := mul_nonneg (by linarith) (by linarith)
      linarith
    exact_mod_cast h
  have hb : (1 : ℝ) ≤ (X : ℝ) ^ a := one_le_pow₀ (by exact_mod_cast hX1)
  -- the numbers of sites and of gates
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = C * X := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = X ^ a := ⟨_, rfl⟩
  have hNr : ((N : ℕ) : ℝ) = (X : ℝ) ^ a := by rw [hN]; push_cast; rfl
  have hρ1 : 1 ≤ ρ := by rw [hρ]; exact Nat.mul_pos hC hX1
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_pow _ _ hX1
  rw [← hρ, ← hN] at hV
  rw [← hρ, ← hN] at hD
  have sq : ∀ m ≤ 10, (m * ρ + 1) ^ 2 ≤ (10 * C + 1) ^ 2 * X ^ 2 := fun m hm => by
    rw [← mul_pow]
    refine Nat.pow_le_pow_left ?_ 2
    calc m * ρ + 1 ≤ 10 * ρ + 1 := by gcongr
      _ = 10 * C * X + 1 := by rw [hρ]; ring
      _ ≤ (10 * C + 1) * X := by nlinarith
  have sqr : ∀ m ≤ 10, (((m * ρ + 1) ^ 2 : ℕ) : ℝ) ≤ P * (X : ℝ) ^ 2 := fun m hm => by
    rw [hP]; exact_mod_cast sq m hm
  have sqN : ∀ m ≤ 10, (((m * ρ + 1) ^ 2 * N : ℕ) : ℝ) ≤ P * (X : ℝ) ^ 2 * (X : ℝ) ^ a := fun m hm => by
    rw [Nat.cast_mul, hNr]; exact mul_le_mul_of_nonneg_right (sqr m hm) (by linarith)
  have hd : (((6 * ρ + 1) ^ 2 * (3 * N) + 2 : ℕ) : ℝ) ≤ 5 * (P * (X : ℝ) ^ 2 * (X : ℝ) ^ a) := by
    have h₁ := sqN 6 (by norm_num)
    have h₂ : (1 : ℝ) ≤ ((6 * ρ + 1) ^ 2 * N : ℕ) := by
      exact_mod_cast Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) hN1
    have h₃ : (((6 * ρ + 1) ^ 2 * (3 * N) + 2 : ℕ) : ℝ) = 3 * ((6 * ρ + 1) ^ 2 * N : ℕ) + 2 := by
      push_cast; ring
    rw [h₃]; linarith
  have e₁ : ((X : ℝ) ^ a) ^ 2 * (X : ℝ) ^ 6 = (X : ℝ) ^ (2 * a + 6) := by
    rw [← pow_mul, ← pow_add, mul_comm a 2]
  obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := numerics hb hP1 hk hx (Nat.cast_nonneg ((8 * ρ + 1) ^ 2))
    (sqr 8 (by norm_num))
    (Nat.cast_nonneg ((10 * ρ + 1) ^ 2 * N)) (sqN 10 le_rfl) (sqN 4 (by norm_num))
    (by exact_mod_cast Nat.succ_pos _) hd (n := (4 * ρ + 1) ^ 2) (sqr 4 (by norm_num))
  rw [e₁] at n₄ n₅
  set t := Real.exp (-(((X : ℝ) ^ a) ^ 2 * (X : ℝ) ^ 3)) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have hK : (0 : ℝ) ≤ (X : ℝ) ^ a := by linarith
  have hε1 : Real.exp (-(X : ℝ) ^ (2 * a + 6)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  obtain ⟨w, hw, hres⟩ := exists_weights hV hK (Real.exp_pos _).le hε1 hV' hD hsum ht0 (by linarith) n₄ n₅
  have hVa := hV.approx hK hε1 hV'
  choose H h₁ h₂ h₃ using fun y => exists_repairLayers hρ1 hVa ht0.le n₁ y
  refine ⟨Site L → NoiseIndex q, inferInstance, w, H, hw, ?_, fun y => ⟨?_, fun g hg => ?_, ?_⟩⟩
  · simp only [h₂]; exact hres
  · rw [← hρ]; exact h₁ y
  · have h₄ := (h₃ y g hg).size_le hVa (by linarith) ht0.le n₂
    refine h₄.trans (le_trans ?_ n₃)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ht0.le) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  · intro T hq hT g hg
    have h₄ := hblock hq (h₃ y g hg) hVa (Real.one_le_exp hK) hT ht0 n₂
    refine (h₄.mono_scale hq (le_trans ?_ n₃)).mono ?_ le_rfl
    · rw [← Real.exp_nat_mul, mul_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      push_cast
      rw [mul_assoc (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) zero_le_two
    · obtain ⟨s, hs⟩ : ∃ s, s = T + X + 1 := ⟨_, rfl⟩
      have hs1 : 1 ≤ s := by omega
      have g₁ : T + ρ + N + 1 ≤ (C + 2) * s ^ (a + 1) := by
        have g₂ : s ≤ s ^ (a + 1) := Nat.le_self_pow (Nat.succ_ne_zero a) s
        have g₃ : ρ ≤ C * s ^ (a + 1) := by
          rw [hρ]; exact Nat.mul_le_mul_left C ((by omega : X ≤ s).trans g₂)
        have g₄ : N ≤ s ^ (a + 1) := by
          rw [hN]
          exact (Nat.pow_le_pow_left (by omega : X ≤ s) a).trans (Nat.pow_le_pow_right hs1 (Nat.le_succ a))
        have g₅ : (C + 2) * s ^ (a + 1) = C * s ^ (a + 1) + s ^ (a + 1) + s ^ (a + 1) := by ring
        omega
      rw [← hs]
      set A := C₁ * (C + 2) ^ K₁ + (a + 1) * K₁ + 1 with hA
      have g₆ : C₁ * (T + ρ + N + 1) ^ K₁ ≤ C₁ * (C + 2) ^ K₁ * s ^ A := by
        calc _ ≤ C₁ * ((C + 2) * s ^ (a + 1)) ^ K₁ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g₁ _)
          _ = C₁ * (C + 2) ^ K₁ * s ^ ((a + 1) * K₁) := by rw [mul_pow, ← pow_mul]; ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (by omega))
      calc _ ≤ C₁ * (C + 2) ^ K₁ * s ^ A + s ^ A := Nat.add_le_add g₆ (Nat.one_le_pow _ _ hs1)
        _ = (C₁ * (C + 2) ^ K₁ + 1) * s ^ A := by ring
        _ ≤ A * s ^ A := Nat.mul_le_mul_right _ (by omega)

open LengthSteps

/-- **The common amplitudes satisfy the hypotheses of Lemma 35.** This is the amplitude `V` of the thermal
list with all corrections through the length `X`, for `X` at least the cell size, `512`, `C + 1` and `1 + b`.
-/
theorem LengthSteps.Facts.commonAmplitude {L q r₀ : ℕ} [NeZero L] {b : ℝ} {C : ℕ} {c : ℝ} {G : Scales L r₀}
    {H : Interaction L q r₀ b} (h : Facts C c G H) (hc : 0 ≤ c) {n X : ℕ} (hn : n ≤ G.p) (hs : G.s ≤ X)
    (hlen : ∀ j < n, G.len j ≤ X) (hX : 512 ≤ X) (hCX : C + 1 ≤ X) (hb : 1 + b ≤ X) :
    CommonAmplitude (768 * C * X) (X ^ 4) ((X : ℝ) ^ 4) (ampLayers G H n).flatten := by
  have hb0 := H.strength_nonneg
  have hl : ∀ j < n, Layered 256 (C * G.len j) (G.lengthLayers H j) := fun j hj =>
    h.layered j (hj.trans_le hn)
  refine .of_layers ((totalDiam_ampLayers G H h.init hl).mono ?_) ?_ fun g hg => ?_
  · have h₁ := sum_len_le_of G hlen
    calc 256 * (C * (G.s + ∑ j ∈ range n, G.len j)) ≤ 256 * (C * (X + 2 * X)) := by gcongr
      _ = 768 * C * X := by ring
  · refine (length_ampLayers_le G H h.init.1 fun j hj => (hl j hj).1).trans ?_
    calc 256 * (n + 1) ≤ 256 * (X + 1) :=
          Nat.mul_le_mul_left _ (Nat.succ_le_succ (le_of_len_le G hlen))
      _ ≤ X * X := by nlinarith
      _ = X ^ 2 := (sq X).symm
      _ ≤ X ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  · have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    have hC : (C : ℝ) + 1 ≤ X := by exact_mod_cast hCX
    have h₀ : (1 : ℝ) ≤ (1 + b) * (X : ℝ) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hX1)
    have h₁ : (C : ℝ) * (1 + b) * (X : ℝ) ^ 2 + 1 ≤ (X : ℝ) ^ 4 := by
      calc (C : ℝ) * (1 + b) * (X : ℝ) ^ 2 + 1 ≤ (C + 1) * ((1 + b) * (X : ℝ) ^ 2) := by linarith
        _ ≤ X * (X * (X : ℝ) ^ 2) := by gcongr
        _ = _ := by ring
    have h₂ : (0 : ℝ) ≤ C * (1 + b) * (X : ℝ) ^ 2 := by positivity
    rcases mem_ampLayers G H hg with hg | ⟨j, hj, hg⟩
    · refine (h.init_cost g hg).mono (le_trans ?_ h₁)
      have : (G.s : ℝ) ≤ X := by exact_mod_cast hs
      have : (C : ℝ) * (1 + b) * (G.s : ℝ) ^ 2 ≤ C * (1 + b) * (X : ℝ) ^ 2 := by gcongr
      linarith
    · refine g.costLE_size.mono ((h.size j (hj.trans_le hn) g hg).trans (le_trans ?_
        ((le_add_of_nonneg_left h₂).trans h₁)))
      rw [Real.exp_le_one_iff]
      have h₃ : (1 : ℝ) ≤ G.len j := by exact_mod_cast G.len_pos j
      have h₄ : 0 ≤ (G.len j : ℝ) * Real.log (G.len j) := mul_nonneg (by linarith) (Real.log_nonneg h₃)
      nlinarith

end GibbsDepth
