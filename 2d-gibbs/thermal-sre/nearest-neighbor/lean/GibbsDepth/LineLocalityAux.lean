import GibbsDepth.NestedRegions
import GibbsDepth.WeightedEvolution

/-!
# Tools for locality near a line

The results are in `GibbsDepth/LineLocality.lean`.

* `LineLocality.norm_evo_sub_le_of_levels`: a chain of walls between the levels of a function. The terms that
  cross from one level to the next are bounded, all other terms are arbitrary.
* `Interaction.norm_dev_far_add_le`: the bound for many far cells of `Interaction.norm_dev_far_le`, for a
  Hamiltonian with an additional operator of arbitrary norm away from these cells.
* `LineLocality.norm_conj_le_mul_wnorm`: a similarity that is paid by a weight on supports.
* `LineScale`, `lineConst`, `lineRate`: the parameters. `LineScale.step_small`, `LineScale.margin_small` and
  `LineScale.walls_small` are the resulting bounds for one step between nested regions, for the margin around
  a far cell and for many walls.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### Walls between the levels of a function -/

section Levels
variable {V I : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- **Walls between levels.** A level function `τ` changes by at most one on the support of every nonzero
term, and vanishes on the support of `P`. For `j < k` the terms that meet both levels `j` and `j + 1` have
total norm at most `g`. Then the terms that reach the level `k` change the evolution of `P` by at most
`‖P‖ (2 g |t|)^k / k!`. The norms of the other terms do not enter. -/
theorem LineLocality.norm_evo_sub_le_of_levels (K : Finset I) {h : I → Op V q} {S : I → Finset V}
    (hh : ∀ a ∈ K, (h a).IsHermitian) (hS : ∀ a ∈ K, SupportedOn (S a) (h a)) {τ : V → ℕ}
    (hτ : ∀ a ∈ K, h a ≠ 0 → ∀ x ∈ S a, ∀ y ∈ S a, τ x ≤ τ y + 1) {k : ℕ} (hk : 1 ≤ k) {g : ℝ}
    (hg : ∀ j < k, ∑ a ∈ K with (∃ x ∈ S a, τ x = j) ∧ ∃ y ∈ S a, τ y = j + 1, ‖h a‖ ≤ g)
    {X : Finset V} (hX : ∀ x ∈ X, τ x = 0) {P : Op V q} (hP : SupportedOn X P) (t : ℝ) :
    ‖evo (∑ a ∈ K, h a) t P - evo (∑ a ∈ K with ∀ x ∈ S a, τ x < k, h a) t P‖ ≤
      ‖P‖ * ((2 * g * |t|) ^ k / k.factorial) := by
  classical
  have hg0 : 0 ≤ g := (sum_nonneg fun _ _ => norm_nonneg _).trans (hg 0 hk)
  -- the wall between the levels `i - 1` and `i`
  let W : ℕ → I → Prop := fun i a => (∃ x ∈ S a, τ x + 1 = i) ∧ ∃ y ∈ S a, τ y = i
  let J : ℕ → Op V q := fun i => if 1 ≤ i ∧ i ≤ k then ∑ a ∈ K with W i a, h a else 0
  let A : ℕ → Finset V := fun j => {x | τ x ≤ j}
  have hA : ∀ {j x}, x ∈ A j ↔ τ x ≤ j := fun {j x} => mem_filter_univ x
  have hXA : ∀ j, X ⊆ A j := fun j x hx => hA.mpr ((hX x hx).trans_le (Nat.zero_le j))
  have hKH : (∑ a ∈ K, h a).IsHermitian := EvoAux.isHermitian_sum hh
  have hJH : ∀ i, (J i).IsHermitian := fun i => by
    simp only [J]
    split_ifs
    · exact EvoAux.isHermitian_sum fun a ha => hh a (mem_filter.mp ha).1
    · exact isHermitian_zero
  have hJg : ∀ i, ‖J i‖ ≤ g := fun i => by
    simp only [J]
    split_ifs with hi
    · refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) (hg (i - 1) (by omega)))
      refine sum_congr (filter_congr fun a _ => ?_) fun _ _ => rfl
      simp only [W, show i - 1 + 1 = i by omega]
      refine and_congr_left' (exists_congr fun x => and_congr_right fun _ => ?_)
      omega
    · rwa [norm_zero]
  -- the terms outside of a set of low levels do not touch it, if the walls above are open
  have hout : ∀ j < k, SupportedOn (A j)ᶜ (openWalls (∑ a ∈ K, h a) J k j -
      ∑ a ∈ K with ∀ x ∈ S a, τ x ≤ j, h a) := by
    intro j hj
    have e1 : ∑ i ∈ Ioc j k, J i = ∑ a ∈ K, ∑ i ∈ Ioc j k, if W i a then h a else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_Ioc.mp hi
      simp only [J]
      rw [if_pos ⟨by omega, hi.2⟩, sum_filter]
    rw [openWalls, e1, sum_filter, ← sum_sub_distrib, ← sum_sub_distrib]
    refine SupportedOn.sum fun a ha => ?_
    by_cases h0 : h a = 0
    · simp only [h0, ite_self, sum_const_zero, sub_zero]
      exact supportedOn_zero _
    have hτa := hτ a ha h0
    by_cases hin : ∀ x ∈ S a, τ x ≤ j
    · rw [if_pos hin, sum_eq_zero fun i hi => ?_, sub_zero, sub_self]
      · exact supportedOn_zero _
      · rw [if_neg]
        rintro ⟨-, y, hy, hyi⟩
        have := hin y hy
        have := (mem_Ioc.mp hi).1
        omega
    · rw [if_neg hin, sub_zero]
      push Not at hin
      obtain ⟨x, hx, hxj⟩ := hin
      by_cases hw : ∃ i ∈ Ioc j k, W i a
      · obtain ⟨i, hi, hW⟩ := hw
        rw [sum_eq_single_of_mem i hi fun i' _ hne => if_neg ?_, if_pos hW, sub_self]
        · exact supportedOn_zero _
        · rintro ⟨⟨x₁, hx₁, h1⟩, y₁, hy₁, h2⟩
          obtain ⟨⟨x₂, hx₂, h3⟩, y₂, hy₂, h4⟩ := hW
          have h5 := hτa y₁ hy₁ x₂ hx₂
          have h6 := hτa y₂ hy₂ x₁ hx₁
          omega
      · push Not at hw
        rw [sum_eq_zero fun i hi => if_neg (hw i hi), sub_zero]
        refine (hS a ha).mono fun y hy => mem_compl.mpr fun hyA => ?_
        have h1 := hA.mp hyA
        have h2 := hτa x hx y hy
        exact hw (j + 1) (mem_Ioc.mpr ⟨by omega, by omega⟩) ⟨⟨y, hy, by omega⟩, x, hx, by omega⟩
  have hin : ∀ j, SupportedOn (A j) (∑ a ∈ K with ∀ x ∈ S a, τ x ≤ j, h a) := fun j =>
    SupportedOn.sum fun a ha => (hS a (mem_filter.mp ha).1).mono fun x hx =>
      hA.mpr ((mem_filter.mp ha).2 x hx)
  have hevo : ∀ j < k, ∀ s : ℝ, evo (openWalls (∑ a ∈ K, h a) J k j) s P =
      evo (∑ a ∈ K with ∀ x ∈ S a, τ x ≤ j, h a) s P := by
    intro j hj s
    have h1 := hout j hj
    have e := evo_add_eq_left (H₁ := ∑ a ∈ K with ∀ x ∈ S a, τ x ≤ j, h a) (X := P) s
      (h1.commute (hin j) disjoint_compl_left) (h1.commute (hP.mono (hXA j)) disjoint_compl_left)
    rwa [add_sub_cancel] at e
  have hc : ∀ j, j + 2 ≤ k → ∀ s : ℝ, Commute (J (j + 2)) (evo (openWalls (∑ a ∈ K, h a) J k j) s P) := by
    intro j hj s
    rw [hevo j (by omega) s]
    have h1 : SupportedOn (A j)ᶜ (J (j + 2)) := by
      simp only [J]
      rw [if_pos ⟨by omega, hj⟩]
      refine SupportedOn.sum fun a ha => ?_
      obtain ⟨haK, -, y, hy, hyj⟩ := mem_filter.mp ha
      by_cases h0 : h a = 0
      · rw [h0]; exact supportedOn_zero _
      refine (hS a haK).mono fun x hx => mem_compl.mpr fun hxA => ?_
      have h2 := hτ a haK h0 y hy x hx
      have h3 := hA.mp hxA
      omega
    exact h1.commute (WeightedEvolution.supportedOn_evo (hin j) (hP.mono (hXA j)) s) disjoint_compl_left
  have h1 := norm_evo_sub_le_of_walls hk hKH hJH hJg hc t
  have e1 : (∑ a ∈ K, h a) - J k = openWalls (∑ a ∈ K, h a) J k (k - 1) := by
    have h3 := openWalls_succ (∑ a ∈ K, h a) J (show k - 1 < k by omega)
    rw [show k - 1 + 1 = k by omega, openWalls_self] at h3
    rw [← h3]; abel
  have e2 : (∑ a ∈ K with ∀ x ∈ S a, τ x < k, h a) = ∑ a ∈ K with ∀ x ∈ S a, τ x ≤ k - 1, h a := by
    refine sum_congr (filter_congr fun a _ => forall₂_congr fun x _ => ?_) fun _ _ => rfl
    omega
  rwa [e1, hevo (k - 1) (by omega) t, ← e2] at h1

end Levels

/-! ### Far cells -/

section Far
variable {L q r₀ : ℕ} [NeZero L] {b : ℝ}

/-- **Many far cells, with a large term elsewhere.** This is `Interaction.norm_dev_far_le` for a Hamiltonian
with an additional Hermitian operator `R₀` of arbitrary norm. Its support `X₀` has to miss the
`w`-neighborhoods of the cells in `J`. -/
theorem Interaction.norm_dev_far_add_le (H : Interaction L q r₀ b) (F : Finset (Finset (Site L)))
    {n m w : ℕ} (hw : (m + 1) * r₀ ≤ w) (hwρ : 2 * w + r₀ < L / n) {J : Finset (Fin n × Fin n)}
    (hJ : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ x ∈ tileCell L n i, ∀ y ∈ tileCell L n j, L / n < Site.dist x y)
    {S₀ X₀ : Finset (Site L)} (hS₀ : ∀ i ∈ J, Disjoint (thicken (tileCell L n i) w) S₀)
    (hX₀ : ∀ i ∈ J, Disjoint (thicken (tileCell L n i) w) X₀) {O R₀ : Op (Site L) q}
    (hO : SupportedOn S₀ O) (hR : R₀.IsHermitian) (hR₀ : SupportedOn X₀ R₀) {t T : ℝ} (ht : |t| ≤ T) :
    ‖dev (tileCell L n) J (evo (∑ Z ∈ F, H.term Z + R₀) t O)‖ ≤
      (Real.exp (2 * farRate r₀ b (L / n) m T * T) - 1) ^ #J * ‖O‖ := by
  have hb : 0 ≤ b := WeightedEvolution.strength_nonneg H
  have hn : 1 ≤ n := (Nat.div_pos_iff.mp (Nat.zero_lt_of_lt hwρ)).1
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have hε0 : 0 ≤ farRate r₀ b (L / n) m T := farRate_nonneg hb r₀ _ m hT
  -- the enlarged cells
  let C : J → Finset (Site L) := fun i => tileCell L n i
  let Λ : J → Finset (Site L) := fun i => thicken (tileCell L n i) w
  have hCΛ : ∀ i, C i ⊆ Λ i := fun i => subset_thicken _ _
  let F' : Finset (Finset (Site L)) := {Z ∈ F | H.term Z ≠ 0}
  have hF' : ∀ Z ∈ F', H.term Z ≠ 0 := fun Z hZ => (mem_filter.mp hZ).2
  -- a nonzero term meets at most one enlarged cell
  have hone : ∀ Z ∈ F', ∀ i j : J, i ≠ j → ¬ Disjoint Z (Λ i) → Disjoint Z (Λ j) := by
    intro Z hZ i j hij hi
    by_contra hj
    obtain ⟨x, hxZ, hx⟩ := not_disjoint_iff.mp hi
    obtain ⟨y, hyZ, hy⟩ := not_disjoint_iff.mp hj
    obtain ⟨x', hx', h1⟩ := mem_thicken.mp hx
    obtain ⟨y', hy', h2⟩ := mem_thicken.mp hy
    have h3 := hJ i i.2 j j.2 (fun e => hij (Subtype.ext e)) x' hx' y' hy'
    have h4 := H.range Z (hF' Z hZ) x hxZ y hyZ
    have h5 := Site.dist_triangle x' x y'
    have h6 := Site.dist_triangle x y y'
    rw [Site.dist_comm x' x] at h5
    omega
  have hΛ : ∀ i j, i ≠ j → Disjoint (Λ i) (Λ j) := by
    intro i j hij
    refine disjoint_thicken fun x hx y hy => ?_
    have h3 := hJ i i.2 j j.2 (fun e => hij (Subtype.ext e)) x hx y hy
    omega
  -- a term that leaves an enlarged cell stays away from the cell
  have hfar : ∀ Z ∈ F', ∀ i : J, ¬ Z ⊆ Λ i → ∀ x ∈ Z, ∀ y ∈ C i, m * r₀ < Site.dist x y := by
    intro Z hZF i hZ x hx y hy
    obtain ⟨z, hz, hzΛ⟩ := not_subset.mp hZ
    have h1 : w < Site.dist z y := by
      by_contra hle
      exact hzΛ (mem_thicken.mpr ⟨y, hy, not_lt.mp hle⟩)
    have h2 := H.range Z (hF' Z hZF) z hz x hx
    have h3 := Site.dist_triangle z x y
    rw [add_mul, one_mul] at hw
    omega
  -- split the terms
  let FR : Finset (Finset (Site L)) := {Z ∈ F' | ∀ i, Disjoint Z (Λ i)}
  let FB : J → Finset (Finset (Site L)) := fun i => {Z ∈ F' | ¬ Disjoint Z (Λ i) ∧ ¬ Z ⊆ Λ i}
  let FH : J → Finset (Finset (Site L)) := fun i => {Z ∈ F' | ¬ Disjoint Z (Λ i) ∧ Z ⊆ Λ i}
  let P : J → Finset (Site L) := fun i => (univ.biUnion C ∪ (univ.erase i).biUnion Λ)ᶜ
  have hherm : ∀ G : Finset (Finset (Site L)), (∑ Z ∈ G, H.term Z).IsHermitian := fun G =>
    EvoAux.isHermitian_sum fun Z _ => H.hermitian Z
  have hsplit : ∑ Z ∈ F, H.term Z + R₀ =
      (∑ Z ∈ FR, H.term Z + R₀) + ∑ i, (∑ Z ∈ FB i, H.term Z + ∑ Z ∈ FH i, H.term Z) := by
    rw [add_right_comm, ← sum_filter_ne_zero]
    exact congrArg (· + R₀) (WeightedEvolution.sum_split F' H.term Λ hone)
  -- the exterior terms
  have sR : SupportedOn (univ.biUnion Λ)ᶜ (∑ Z ∈ FR, H.term Z + R₀) := by
    refine (SupportedOn.sum fun Z hZ => (H.support Z).compl_of_disjoint ?_).add
      (hR₀.compl_of_disjoint ?_)
    · rw [disjoint_biUnion_right]
      exact fun i _ => (mem_filter.mp hZ).2 i
    · rw [disjoint_biUnion_right]
      exact fun i _ => (hX₀ i i.2).symm
  have sH : ∀ i, SupportedOn (Λ i) (∑ Z ∈ FH i, H.term Z) := fun i =>
    SupportedOn.sum fun Z hZ => (H.support Z).mono (mem_filter.mp hZ).2.2
  have hΛc : ∀ i, Disjoint (univ.biUnion Λ)ᶜ (Λ i) := fun i =>
    disjoint_compl_left.mono_right fun x hx => mem_biUnion.mpr ⟨i, mem_univ i, hx⟩
  -- the perimeter terms move only a little when seen from the cell
  have hcomm : ∀ i, ∀ U ∈ unitary (Op (Site L) q), SupportedOn (C i) U → ∀ v, |v| ≤ |t| →
      ‖evo (∑ Z ∈ FR, H.term Z + R₀ + ∑ Z ∈ FH i, H.term Z) v (∑ Z ∈ FB i, H.term Z) * U -
        U * evo (∑ Z ∈ FR, H.term Z + R₀ + ∑ Z ∈ FH i, H.term Z) v (∑ Z ∈ FB i, H.term Z)‖ ≤
          farRate r₀ b (L / n) m T := by
    intro i U hU hUs v hv
    have h5 : #(Λ i) ≤ (6 * (L / n) + 1) ^ 2 := by
      have h6 : DiamLE (Λ i) (3 * (L / n)) := ((tile_diamLE hn _).thicken w).mono (by omega)
      exact (EvoAux.card_le_of_diamLE h6).trans_eq (by ring)
    -- only the terms inside the enlarged cell move the unitary
    have e : evo (∑ Z ∈ FR, H.term Z + R₀ + ∑ Z ∈ FH i, H.term Z) (-v) U =
        evo (∑ Z ∈ FH i, H.term Z) (-v) U := by
      rw [add_comm]
      exact evo_add_eq_left _ (sR.commute (sH i) (hΛc i))
        (sR.commute (hUs.mono (hCΛ i)) (hΛc i))
    rw [norm_commutator_evo (((hherm _).add hR).add (hherm _)) v, e,
      ← norm_commutator_evo (hherm _) v]
    refine (WeightedEvolution.norm_commutator_perimeter_le H (Λ := Λ i)
      (fun Z hZ => hF' Z (mem_filter.mp hZ).1) (fun Z hZ => (mem_filter.mp hZ).2.1) h5
      (fun Z hZ => hfar Z (mem_filter.mp hZ).1 i (mem_filter.mp hZ).2.2) hU hUs
      (hv.trans ht)).trans_eq ?_
    rw [farRate]; push_cast; ring
  have hmain := norm_dev_evo_le (C := C) (Λ := Λ) (P := P) hCΛ hΛ (R := ∑ Z ∈ FR, H.term Z + R₀) (O := O)
    (B := fun i => ∑ Z ∈ FB i, H.term Z) (Hin := fun i => ∑ Z ∈ FH i, H.term Z) ((hherm _).add hR)
    (fun i => hherm _) (fun i => hherm _) sR ?_ ?_ sH ?_ ?_ (ε := fun _ => farRate r₀ b (L / n) m T)
    (fun _ => hε0) (t := t) hcomm
  · rw [WeightedEvolution.dev_eq_univ, hsplit]
    refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [altBound, prod_const, card_univ, Fintype.card_coe]
    have h1 : 2 * farRate r₀ b (L / n) m T * |t| ≤ 2 * farRate r₀ b (L / n) m T * T :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    exact pow_le_pow_left₀ (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
      (sub_le_sub_right (Real.exp_le_exp.mpr h1) 1) _
  · refine hO.compl_of_disjoint ?_
    rw [disjoint_biUnion_right]
    exact fun i _ => (hS₀ i i.2).symm
  · -- the perimeter terms
    intro i
    refine SupportedOn.sum fun Z hZ => (H.support Z).compl_of_disjoint ?_
    obtain ⟨hZF, hZd, hZΛ⟩ := mem_filter.mp hZ
    rw [disjoint_union_right, disjoint_biUnion_right, disjoint_biUnion_right]
    refine ⟨fun j _ => ?_, fun j hj => hone Z hZF i j (ne_of_mem_erase hj).symm hZd⟩
    rcases eq_or_ne j i with rfl | hji
    · refine disjoint_left.mpr fun x hx hx' => ?_
      have := hfar Z hZF j hZΛ x hx x hx'
      rw [Site.dist_self] at this
      exact Nat.not_lt_zero _ this
    · exact (hone Z hZF i j hji.symm hZd).mono_right (hCΛ j)
  · exact fun i j => disjoint_compl_right.mono_left fun x hx =>
      mem_union_left _ (mem_biUnion.mpr ⟨j, mem_univ j, hx⟩)
  · exact fun i j hij => disjoint_compl_right.mono_left fun x hx =>
      mem_union_right _ (mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hij.symm, mem_univ j⟩, hx⟩)

end Far

/-! ### Weights on supports -/

namespace LineLocality
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- If a weight on supports pays for a similarity up to a constant factor, the norm after the similarity is at
most the weighted norm times this factor. -/
theorem norm_conj_le_mul_wnorm (ω : SupportWeight V) {M Mi : Op V q} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ (X : Finset V) (D : Op V q), SupportedOn X D → ‖Mi * D * M‖ ≤ a * (ω.w X * ‖D‖)) (D : Op V q) :
    ‖Mi * D * M‖ ≤ a * ω.wnorm D := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have ha' : 0 < a + 1 := by linarith
  obtain ⟨F, ⟨h1, h2⟩, h3⟩ := ω.exists_decomp (A := D) (r := ω.wnorm D + ε / (a + 1))
    (by have := div_pos hε ha'; linarith)
  have h4 : a * (ε / (a + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ ha']; nlinarith
  have h5 : ‖Mi * D * M‖ ≤ a * ω.cost F := by
    conv_lhs => rw [← h2, Finset.mul_sum, Finset.sum_mul]
    rw [SupportWeight.cost, mul_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun X _ => h X (F X) (h1 X))
  calc _ ≤ a * ω.cost F := h5
    _ ≤ a * (ω.wnorm D + ε / (a + 1)) := mul_le_mul_of_nonneg_left h3.le ha
    _ ≤ _ := by rw [mul_add]; linarith

/-- A deviation depends only on the selected cells. -/
theorem dev_congr {I : Type*} [DecidableEq I] {C C' : I → Finset V} {J : Finset I}
    (h : ∀ i ∈ J, C i = C' i) (A : Op V q) : dev C J A = dev C' J A :=
  sum_congr rfl fun T hT => by
    rw [biUnion_congr rfl fun i hi => h i (mem_powerset.mp hT hi)]

end LineLocality

/-! ### The parameters -/

/-- The error for one term that has to be reached by a chain of `M` terms. -/
def LineLocality.tail (r₀ : ℕ) (b T : ℝ) (M : ℕ) : ℝ :=
  (2 * r₀ + 1) ^ 2 * ((2 * (2 * r₀ + 1) ^ 2 * b * T) ^ M / M.factorial *
    Real.exp (2 * (2 * r₀ + 1) ^ 2 * b * T))

theorem LineLocality.tail_nonneg {r₀ : ℕ} {b T : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T) (M : ℕ) :
    0 ≤ LineLocality.tail r₀ b T M := by
  unfold LineLocality.tail; positivity

/-- The constant `C₀` in `CoreHam.line_locality`. It depends only on the range. -/
def lineConst (r₀ : ℕ) : ℝ := 200000 * ((r₀ : ℝ) + 1) ^ 2

/-- The rate `c₀` in `CoreHam.line_locality`. It depends only on the range. -/
def lineRate (r₀ : ℕ) : ℝ := 1 / (64 * ((r₀ : ℝ) + 1))

/-- **The parameters.** The ordinary terms have strength `b`, the times are at most `T`, the gates along a
line cost `κ` per unit length, the region has `v` sites, and `l₀` is the length of the first cut. In the
results the constant is `C₀ = lineConst r₀`. -/
structure LineScale (C₀ b T κ : ℝ) (l₀ v : ℕ) : Prop where
  time_ge : 1 ≤ T
  cost_nonneg : 0 ≤ κ
  time_le : (C₀ * (1 + b) * T) ^ 2 ≤ l₀
  cost_le : C₀ * (1 + κ) ≤ Real.log l₀
  volume_le : Real.log (v + 2) ≤ l₀

theorem lineConst_pos (r₀ : ℕ) : 0 < lineConst r₀ := by unfold lineConst; positivity

theorem lineRate_pos (r₀ : ℕ) : 0 < lineRate r₀ := by unfold lineRate; positivity

theorem LineLocality.one_le_range (r₀ : ℕ) : (1 : ℝ) ≤ (r₀ : ℝ) + 1 := by
  have : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg r₀
  linarith

namespace LineScale
variable {r₀ l₀ v : ℕ} {b T κ : ℝ}

/-- The number of sites does not have to be known exactly. -/
theorem mono {C₀ : ℝ} {v' : ℕ} (hs : LineScale C₀ b T κ l₀ v) (h : v' ≤ v) : LineScale C₀ b T κ l₀ v' :=
  { hs with
    volume_le := (Real.log_le_log (by positivity) (by
      have : (v' : ℝ) ≤ v := by exact_mod_cast h
      linarith)).trans hs.volume_le }

/-- Without gates the cost is zero. -/
theorem no_cost {C₀ : ℝ} (hC : 0 ≤ C₀) (hs : LineScale C₀ b T κ l₀ v) : LineScale C₀ b T 0 l₀ v :=
  { hs with
    cost_nonneg := le_rfl
    cost_le := (mul_le_mul_of_nonneg_left (by linarith [hs.cost_nonneg]) hC).trans hs.cost_le }

variable (hs : LineScale (lineConst r₀) b T κ l₀ v)
include hs

theorem rate_ge : 200000 * (1 + κ) ≤ Real.log l₀ / ((r₀ : ℝ) + 1) := by
  have hr := LineLocality.one_le_range r₀
  have h1 := hs.cost_le
  have hκ := hs.cost_nonneg
  rw [le_div_iff₀ (by linarith)]
  refine le_trans ?_ h1
  rw [lineConst]
  have h2 : (r₀ : ℝ) + 1 ≤ ((r₀ : ℝ) + 1) ^ 2 := by nlinarith
  calc 200000 * (1 + κ) * ((r₀ : ℝ) + 1) ≤ 200000 * (1 + κ) * ((r₀ : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = _ := by ring

theorem log_ge : 200000 * ((r₀ : ℝ) + 1) ^ 2 ≤ Real.log l₀ := by
  refine le_trans ?_ hs.cost_le
  rw [lineConst]
  exact le_mul_of_one_le_right (by positivity) (by linarith [hs.cost_nonneg])

theorem size_ge : 200000 * ((r₀ : ℝ) + 1) ^ 2 ≤ l₀ :=
  hs.log_ge.trans (Real.log_le_self (Nat.cast_nonneg l₀))

theorem size_pos : 0 < l₀ := by
  have h1 := hs.size_ge
  have h2 : (0 : ℝ) < 200000 * ((r₀ : ℝ) + 1) ^ 2 := by positivity
  exact_mod_cast h2.trans_le h1

theorem range_le : r₀ ≤ l₀ := by
  have h1 := hs.size_ge
  have h2 := LineLocality.one_le_range r₀
  have h3 : (r₀ : ℝ) ≤ l₀ := by nlinarith
  exact_mod_cast h3

theorem exp_log : Real.exp (Real.log l₀) = l₀ :=
  Real.exp_log (by exact_mod_cast hs.size_pos)

theorem exp_half_le : Real.exp (Real.log l₀ / 2) ≤ l₀ := by
  have h1 := hs.log_ge
  have h2 : (0 : ℝ) < 200000 * ((r₀ : ℝ) + 1) ^ 2 := by positivity
  conv_rhs => rw [← hs.exp_log]
  exact Real.exp_le_exp.mpr (by linarith)

theorem const_mul_le : lineConst r₀ * (1 + b) * T ≤ Real.exp (Real.log l₀ / 2) := by
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  refine hs.time_le.trans_eq ?_
  rw [← Real.exp_nat_mul]
  conv_lhs => rw [← hs.exp_log]
  congr 1
  push_cast; ring

theorem speed_nonneg (hb : 0 ≤ b) : 0 ≤ 2 * (2 * (r₀ : ℝ) + 1) ^ 2 * b * T := by
  have hT := hs.time_ge
  have : 0 ≤ T := by linarith
  positivity

theorem speed_le (hb : 0 ≤ b) :
    2 * (2 * (r₀ : ℝ) + 1) ^ 2 * b * T ≤ Real.exp (Real.log l₀ / 2) := by
  refine le_trans ?_ hs.const_mul_le
  have hT : 0 ≤ T := by linarith [hs.time_ge]
  have hr : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg r₀
  refine mul_le_mul_of_nonneg_right ?_ hT
  refine mul_le_mul ?_ (by linarith) hb (lineConst_pos r₀).le
  rw [lineConst]
  nlinarith [sq_nonneg ((r₀ : ℝ))]

/-- The factorial decay. -/
theorem pow_div_factorial_le {x : ℝ} (hx : 0 ≤ x) (hxl : x ≤ Real.exp (Real.log l₀ / 2)) (M : ℕ) :
    x ^ M / M.factorial ≤ Real.exp (l₀ - M * (Real.log l₀ / 2)) := by
  rcases M.eq_zero_or_pos with rfl | hM
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Nat.cast_zero, zero_mul, sub_zero]
    exact Real.one_le_exp (Nat.cast_nonneg l₀)
  refine (EvoAux.pow_div_factorial_le_decay hx hM (Real.log l₀ / 2)).trans ?_
  have h1 : Real.exp (Real.log l₀ / 2) * x ≤ l₀ := by
    calc Real.exp (Real.log l₀ / 2) * x ≤ Real.exp (Real.log l₀ / 2) * Real.exp (Real.log l₀ / 2) :=
          mul_le_mul_of_nonneg_left hxl (Real.exp_pos _).le
      _ = l₀ := by rw [← Real.exp_add, add_halves, hs.exp_log]
  calc Real.exp (-(Real.log l₀ / 2) * M) * (Real.exp (Real.exp (Real.log l₀ / 2) * x) - 1)
      ≤ Real.exp (-(Real.log l₀ / 2) * M) * Real.exp l₀ := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        linarith [Real.exp_le_exp.mpr h1]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem volume_le_exp : (v : ℝ) + 2 ≤ Real.exp l₀ :=
  (Real.log_le_iff_le_exp (by positivity)).mp hs.volume_le

/-- **One step** from the radius `l` on has a small error. -/
theorem step_small (hb : 0 ≤ b) {l : ℕ} (hl : l₀ ≤ l) : ∃ m : ℕ, (m + 2) * r₀ ≤ l ∧
    2 * T * (v * b) * LineLocality.tail r₀ b T (m + 2) ≤
      Real.exp (5 * l₀ - l * (Real.log l₀ / ((r₀ : ℝ) + 1)) / 4) := by
  have hr := LineLocality.one_le_range r₀
  have hT := hs.time_ge
  have hsize := hs.size_ge
  have hlog := hs.log_ge
  have hll : (l₀ : ℝ) ≤ l := by exact_mod_cast hl
  set r : ℝ := (r₀ : ℝ) + 1 with hrdef
  set Λ := Real.log l₀ with hΛ
  have hr2 : r ≤ r ^ 2 := by nlinarith
  have h2r : 2 * (r₀ + 1) ≤ l := by
    have h1 : (2 * r : ℝ) ≤ l := by linarith
    rw [hrdef] at h1
    exact_mod_cast h1
  set M := l / (r₀ + 1) with hM
  have hM1 : 2 ≤ M := (Nat.le_div_iff_mul_le (by omega)).mpr h2r
  have hM2 : M * (r₀ + 1) ≤ l := Nat.div_mul_le_self _ _
  have hM3 : l < M * (r₀ + 1) + (r₀ + 1) := Nat.lt_div_mul_add (by omega)
  obtain ⟨m, hm⟩ : ∃ m, m + 2 = M := ⟨M - 2, by omega⟩
  refine ⟨m, ?_, ?_⟩
  · rw [hm]
    exact (Nat.mul_le_mul_left M (Nat.le_succ r₀)).trans hM2
  have hMr : (l : ℝ) ≤ 2 * M * r := by
    have h1 : (l : ℝ) < M * r + r := by rw [hrdef]; exact_mod_cast hM3
    have h2 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    nlinarith
  have hexp : (l : ℝ) * (Λ / r) / 4 ≤ M * (Λ / 2) := by
    have hΛ0 : 0 ≤ Λ := le_trans (by positivity) hlog
    have h1 : (l : ℝ) * (Λ / r) / 4 = l * Λ / (4 * r) := by field_simp
    rw [h1, div_le_iff₀ (by positivity)]
    nlinarith
  -- the factors
  set x := 2 * (2 * (r₀ : ℝ) + 1) ^ 2 * b * T with hx
  have hx0 : 0 ≤ x := hs.speed_nonneg hb
  have hx1 : x ≤ Real.exp (Λ / 2) := hs.speed_le hb
  have hl0 : (l₀ : ℝ) ≤ Real.exp l₀ := by linarith [Real.add_one_le_exp (l₀ : ℝ)]
  have b1 : 2 * T * b ≤ Real.exp l₀ := by
    refine le_trans ?_ (hs.const_mul_le.trans (hs.exp_half_le.trans hl0))
    have h1 : (2 : ℝ) ≤ lineConst r₀ := by rw [lineConst]; nlinarith
    calc 2 * T * b = 2 * b * T := by ring
      _ ≤ lineConst r₀ * (1 + b) * T := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        exact mul_le_mul h1 (by linarith) hb (by linarith)
  have b2 : (v : ℝ) ≤ Real.exp l₀ := by linarith [hs.volume_le_exp]
  have b3 : (2 * (r₀ : ℝ) + 1) ^ 2 ≤ Real.exp l₀ := by
    refine le_trans ?_ hl0
    have h0 : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg r₀
    rw [hrdef] at hsize
    nlinarith
  have b4 : Real.exp x ≤ Real.exp l₀ := Real.exp_le_exp.mpr (hx1.trans hs.exp_half_le)
  have b5 := hs.pow_div_factorial_le hx0 hx1 M
  rw [hm, LineLocality.tail]
  calc 2 * T * (v * b) * ((2 * (r₀ : ℝ) + 1) ^ 2 * (x ^ M / M.factorial * Real.exp x))
      = (2 * T * b) * v * ((2 * (r₀ : ℝ) + 1) ^ 2 * (x ^ M / M.factorial * Real.exp x)) := by ring
    _ ≤ Real.exp l₀ * Real.exp l₀ * (Real.exp l₀ * (Real.exp (l₀ - M * (Λ / 2)) * Real.exp l₀)) := by
        gcongr
    _ = Real.exp (5 * l₀ - M * (Λ / 2)) := by
        simp only [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- **The margin at a far cell.** -/
theorem margin_small (hb : 0 ≤ b) {l₁ ρ : ℕ} (hl : l₀ ≤ l₁) (h1 : l₁ ≤ 64 * ρ) (h2 : 5 * ρ ≤ l₁) :
    ∃ m : ℕ, 2 * ((m + 1) * r₀) + r₀ < ρ ∧ Real.exp (2 * farRate r₀ b ρ m T * T) - 1 ≤
      Real.exp (-(2 + 2 * (κ * ρ) + Real.log ((v : ℝ) + 2))) ^ 32 := by
  have hr := LineLocality.one_le_range r₀
  have hT := hs.time_ge
  have hκ := hs.cost_nonneg
  have hsize := hs.size_ge
  have hlog := hs.log_ge
  have hrate := hs.rate_ge
  have hvol := hs.volume_le
  have hll : (l₀ : ℝ) ≤ l₁ := by exact_mod_cast hl
  have h1' : (l₁ : ℝ) ≤ 64 * ρ := by exact_mod_cast h1
  have h2' : (5 : ℝ) * ρ ≤ l₁ := by exact_mod_cast h2
  set r : ℝ := (r₀ : ℝ) + 1 with hrdef
  set Λ := Real.log l₀ with hΛ
  have hΛ0 : 0 ≤ Λ := le_trans (by positivity) hlog
  have hr2 : r ≤ r ^ 2 := by nlinarith
  have hρ5 : 5 * (r₀ + 1) ≤ ρ := by
    have h3 : (5 * r : ℝ) ≤ ρ := by linarith
    rw [hrdef] at h3
    exact_mod_cast h3
  set M := ρ / (5 * (r₀ + 1)) with hM
  have hM1 : 1 ≤ M := (Nat.one_le_div_iff (by omega)).mpr hρ5
  have hM2 : M * (5 * (r₀ + 1)) ≤ ρ := Nat.div_mul_le_self _ _
  have hM3 : ρ < M * (5 * (r₀ + 1)) + 5 * (r₀ + 1) := Nat.lt_div_mul_add (by omega)
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = M := ⟨M - 1, by omega⟩
  refine ⟨m, ?_, ?_⟩
  · rw [hm]
    have h3 : M * r₀ ≤ M * (r₀ + 1) := Nat.mul_le_mul_left M (Nat.le_succ r₀)
    have h4 : r₀ + 1 ≤ M * (r₀ + 1) := Nat.le_mul_of_pos_left _ hM1
    have h5 : M * (5 * (r₀ + 1)) = 5 * (M * (r₀ + 1)) := by ring
    omega
  have hMr : (ρ : ℝ) ≤ 10 * M * r := by
    have h3 : (ρ : ℝ) < M * (5 * r) + 5 * r := by rw [hrdef]; exact_mod_cast hM3
    have h4 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    nlinarith
  have hexp : (l₁ : ℝ) * (Λ / r) / 1280 ≤ M * (Λ / 2) := by
    have h3 : (l₁ : ℝ) * (Λ / r) / 1280 = l₁ * Λ / (1280 * r) := by field_simp
    rw [h3, div_le_iff₀ (by positivity)]
    nlinarith
  set x := 2 * (2 * (r₀ : ℝ) + 1) ^ 2 * b * T with hx
  have hx0 : 0 ≤ x := hs.speed_nonneg hb
  have hx1 : x ≤ Real.exp (Λ / 2) := hs.speed_le hb
  have hl0 : (l₀ : ℝ) ≤ Real.exp l₀ := by linarith [Real.add_one_le_exp (l₀ : ℝ)]
  set X := 2 * farRate r₀ b ρ m T * T with hX
  have e1 : X = 2 * x * (6 * ρ + 1) ^ 2 * (x ^ M / M.factorial) := by
    rw [hX, farRate, hm, hx]; ring
  have hX0 : 0 ≤ X := by rw [e1]; positivity
  have b1 : (6 * (ρ : ℝ) + 1) ^ 2 ≤ Real.exp (12 * ρ) := by
    calc (6 * (ρ : ℝ) + 1) ^ 2 ≤ Real.exp (6 * ρ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) 2
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have b2 := hs.pow_div_factorial_le hx0 hx1 M
  have b3 : X ≤ 2 * Real.exp (2 * l₀ + 12 * ρ - l₁ * (Λ / r) / 1280) := by
    rw [e1]
    calc 2 * x * (6 * ρ + 1) ^ 2 * (x ^ M / M.factorial)
        ≤ 2 * Real.exp l₀ * Real.exp (12 * ρ) * Real.exp (l₀ - M * (Λ / 2)) := by
          have h3 := hx1.trans (hs.exp_half_le.trans hl0)
          gcongr
      _ = 2 * Real.exp (2 * l₀ + 12 * ρ - M * (Λ / 2)) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
  -- the exponent
  have hl1 : (1 : ℝ) ≤ l₁ := by nlinarith
  have c1 : 200000 * (1 + κ) * l₁ ≤ Λ / r * l₁ := mul_le_mul_of_nonneg_right hrate (by linarith)
  have c2 : κ * (5 * ρ) ≤ κ * l₁ := mul_le_mul_of_nonneg_left h2' hκ
  have c3 : 0 ≤ κ * l₁ := by positivity
  have b4 : 4 * Real.exp (2 * l₀ + 12 * ρ - l₁ * (Λ / r) / 1280) ≤
      Real.exp (-(2 + 2 * (κ * ρ) + Real.log ((v : ℝ) + 2))) ^ 32 := by
    calc 4 * Real.exp (2 * l₀ + 12 * ρ - l₁ * (Λ / r) / 1280)
        ≤ Real.exp 2 * Real.exp (2 * l₀ + 12 * ρ - l₁ * (Λ / r) / 1280) :=
          mul_le_mul_of_nonneg_right WeightedEvolution.four_le_exp_two (Real.exp_pos _).le
      _ = Real.exp (2 + (2 * l₀ + 12 * ρ - l₁ * (Λ / r) / 1280)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((32 : ℕ) * -(2 + 2 * (κ * ρ) + Real.log ((v : ℝ) + 2))) := by
          refine Real.exp_le_exp.mpr ?_
          push_cast
          linarith
      _ = _ := Real.exp_nat_mul _ _
  have b5 : Real.exp (-(2 + 2 * (κ * ρ) + Real.log ((v : ℝ) + 2))) ^ 32 ≤ 1 := by
    refine pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr ?_)
    have h3 : 0 ≤ Real.log ((v : ℝ) + 2) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ v := Nat.cast_nonneg v
      linarith)
    have h4 : 0 ≤ κ * ρ := by positivity
    linarith
  have b6 := Real.abs_exp_sub_one_le (x := X) (by rw [abs_of_nonneg hX0]; linarith)
  rw [abs_of_nonneg hX0] at b6
  linarith [le_abs_self (Real.exp X - 1)]

/-- **Many walls.** -/
theorem walls_small {g : ℝ} (hg : 0 ≤ g) {k : ℕ} (hk : lineConst r₀ * (1 + g) * T * l₀ ≤ k) {t : ℝ}
    (ht : |t| ≤ T) : 1 ≤ k ∧
      (2 * g * |t|) ^ k / k.factorial ≤ Real.exp (-(l₀ * Real.log l₀ / 4)) := by
  have hr := LineLocality.one_le_range r₀
  have hT := hs.time_ge
  have hlog := hs.log_ge
  have hl0 : (0 : ℝ) < l₀ := by exact_mod_cast hs.size_pos
  have hC : (4 : ℝ) ≤ lineConst r₀ := by rw [lineConst]; nlinarith
  have h4Λ : 4 ≤ Real.log l₀ := by nlinarith
  have hk1 : (l₀ : ℝ) ≤ k ∧ 2 * g * T * l₀ ≤ k := by
    have h1 : lineConst r₀ * (1 + g) * T * l₀ = lineConst r₀ * (T * l₀) + lineConst r₀ * (g * T * l₀) := by
      ring
    have h2 : (l₀ : ℝ) ≤ T * l₀ := le_mul_of_one_le_left hl0.le hT
    have h3 : 0 ≤ g * T * l₀ := by positivity
    have h4 : 4 * (T * l₀) ≤ lineConst r₀ * (T * l₀) := mul_le_mul_of_nonneg_right hC (by linarith)
    have h5 : 4 * (g * T * l₀) ≤ lineConst r₀ * (g * T * l₀) := mul_le_mul_of_nonneg_right hC h3
    constructor <;> linarith
  have hk0 : 1 ≤ k := by
    have h1 : (0 : ℝ) < k := hl0.trans_le hk1.1
    exact_mod_cast h1
  refine ⟨hk0, ?_⟩
  have h1 : (2 * g * |t|) ^ k / k.factorial ≤ (2 * g * T) ^ k / k.factorial := by gcongr
  refine h1.trans ((EvoAux.pow_div_factorial_le_decay (by positivity) hk0 (Real.log l₀ / 2)).trans ?_)
  have h2 : Real.exp (Real.log l₀ / 2) * (2 * g * T) ≤ k := by
    refine le_trans ?_ hk1.2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hs.exp_half_le (by positivity)
  calc Real.exp (-(Real.log l₀ / 2) * k) * (Real.exp (Real.exp (Real.log l₀ / 2) * (2 * g * T)) - 1)
      ≤ Real.exp (-(Real.log l₀ / 2) * k) * Real.exp k := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        linarith [Real.exp_le_exp.mpr h2]
    _ = Real.exp (-(Real.log l₀ / 2) * k + k) := (Real.exp_add _ _).symm
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have h3 : 0 ≤ (Real.log l₀ / 4 - 1) * k := mul_nonneg (by linarith) (Nat.cast_nonneg k)
        have h5 : (l₀ : ℝ) * Real.log l₀ ≤ k * Real.log l₀ :=
          mul_le_mul_of_nonneg_right hk1.1 (by linarith)
        nlinarith

end LineScale

end GibbsDepth
