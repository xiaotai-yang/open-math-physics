import LocalExpectations.Normalize

/-!
# Sorting the layers of a branch into classes

Section 7.4 of the paper begins with a new order: every layer of short gates is sorted into classes, such that
the enlarged squares of the gates in one class are disjoint. This file shows that nothing else changes.

* `exists_layer_classes`: every layer can be sorted into at most `m₀ (4 r + 1)² + 1` classes in which the
  balls of radius `r` are disjoint. Here `m₀` bounds the number of the sets of one layer that contain a given
  site. The choice depends only on the sets of sites, not on the gates.
* `Rearranged Ls' Ls`: the layers of `Ls'` have the entries of the layers of `Ls` in another order. Then the
  product is the same (`Layers.gprod_rearranged`), and `Layers` and `BranchList` hold with the same constants
  (`Layers.rearranged`, `BranchList.rearranged`).
* `Layers.reach_subset`: the cones in a list of layers have radii at most the sum of the diameters.

So the hypotheses of `Normal.TorusList.normal_form` can be checked for the sorted list of a branch.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LocalExpectations
open BranchDecay

/-! ### Layers whose entries are rearranged -/

section Rearranged
variable {V ι : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {reg : ι → Finset V}
  {G : ι → Gate V q} {Ls Ls' : List (ℕ × List ι)}

/-- **The cones of layers** have radii at most the sum of the diameters. -/
theorem Layers.reach_subset (hd : IsDist dist) (h : Layers dist reg G Ls) (i : V) :
    reach ((allOf Ls).map G) {i} ⊆ distBall dist i (Ls.map Prod.fst).sum := by
  induction Ls with
  | nil =>
    intro x hx
    obtain rfl : x = i := by simpa [allOf, reach] using hx
    rw [mem_distBall, hd.self]; exact Nat.zero_le _
  | cons p Ls ih =>
    rw [allOf_cons, List.map_append, List.map_cons, List.sum_cons, add_comm]
    refine reach_layer_subset hd (h.disjoint p List.mem_cons_self) (fun g hg x hx y hy => ?_) (ih h.tail)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    exact h.diam p List.mem_cons_self j hj x (h.supp p List.mem_cons_self j hj hx) y
      (h.supp p List.mem_cons_self j hj hy)

/-- The same layers with the entries of every layer in another order. -/
def Rearranged (Ls' Ls : List (ℕ × List ι)) : Prop :=
  List.Forall₂ (fun p' p => p'.1 = p.1 ∧ p'.2.Perm p.2) Ls' Ls

theorem Rearranged.map_fst (h : Rearranged Ls' Ls) : Ls'.map Prod.fst = Ls.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, h.1, ih]

theorem Rearranged.exists_mem (h : Rearranged Ls' Ls) : ∀ p' ∈ Ls', ∃ p ∈ Ls, p'.1 = p.1 ∧ p'.2.Perm p.2 := by
  induction h with
  | nil => simp
  | @cons p' p _ _ h _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨p, List.mem_cons_self, h⟩
    · obtain ⟨p₁, h1, h2⟩ := ih r hr
      exact ⟨p₁, List.mem_cons_of_mem _ h1, h2⟩

theorem Layers.rearranged (h : Layers dist reg G Ls) (hp : Rearranged Ls' Ls) : Layers dist reg G Ls' := by
  refine ⟨fun p' hp' => ?_, fun p' hp' i hi => ?_, fun p' hp' i hi => ?_⟩ <;>
    obtain ⟨p, h1, h2, h3⟩ := hp.exists_mem p' hp'
  · exact (h.disjoint p h1).perm (h3.map G).symm
  · exact h.supp p h1 i (h3.subset hi)
  · rw [h2]; exact h.diam p h1 i (h3.subset hi)

/-- **The product does not change** if the gates of every layer are rearranged. -/
theorem Layers.gprod_rearranged (h : Layers dist reg G Ls) (hp : Rearranged Ls' Ls) :
    gprod ((allOf Ls').map G) = gprod ((allOf Ls).map G) := by
  induction hp with
  | nil => rfl
  | @cons p' p _ _ h1 _ ih =>
    rw [allOf_cons, allOf_cons, List.map_append, List.map_append, gprod_append, gprod_append, ih h.tail,
      (h.disjoint p List.mem_cons_self).gprod_perm (h1.2.map G).symm]

/-- **A branch list with rearranged layers** is a branch list with the same constants. -/
theorem BranchList.rearranged {K M k s R : ℕ} {c η : ℝ} {Ts Ts' : List (ℕ × List ι)} {Bs Bs' : List (List ι)}
    (h : BranchList dist K M k s R c η (Ts.map fun p => (p.1, p.2.map G)) (Bs.map fun l => l.map G))
    (hT : Rearranged Ts' Ts) (hB : List.Forall₂ List.Perm Bs' Bs) :
    BranchList dist K M k s R c η (Ts'.map fun p => (p.1, p.2.map G)) (Bs'.map fun l => l.map G) := by
  have h1 : ∀ p' ∈ Ts'.map (fun p => (p.1, p.2.map G)), ∃ p ∈ Ts.map (fun p => (p.1, p.2.map G)),
      p'.1 = p.1 ∧ p'.2.Perm p.2 := fun p' hp' => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp'
    obtain ⟨b, hb, h2, h3⟩ := hT.exists_mem a ha
    exact ⟨_, List.mem_map_of_mem hb, h2, h3.map G⟩
  have h2 : ∀ l' ∈ Bs'.map (fun l => l.map G), ∃ l ∈ Bs.map (fun l => l.map G), l'.Perm l := by
    clear h h1 hT
    induction hB with
    | nil => simp
    | @cons l' l _ _ h _ ih =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨_, List.mem_cons_self, h.map G⟩
      · obtain ⟨l₁, h3, h4⟩ := ih r hr
        exact ⟨l₁, List.mem_cons_of_mem _ h3, h4⟩
  have e : (Ts'.map fun p => (p.1, p.2.map G)).map Prod.fst =
      (Ts.map fun p => (p.1, p.2.map G)).map Prod.fst := by
    rw [List.map_map, List.map_map]; exact hT.map_fst
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.corrections
  refine ⟨⟨fun p' hp' => ?_, fun p' hp' => ?_, fun p' hp' g hg => ?_, ?_, fun r hr => ?_,
    fun p' hp' g hg => ?_⟩, fun p' hp' g hg => ?_, ?_, fun l' hl' => ?_, fun l' hl' g hg => ?_,
    fun l' hl' g hg => ?_⟩
  · obtain ⟨p, h3, -, h5⟩ := h1 p' hp'; exact (a1 p h3).perm h5.symm
  · obtain ⟨p, h3, h4, -⟩ := h1 p' hp'; rw [h4]; exact a2 p h3
  · obtain ⟨p, h3, h4, h5⟩ := h1 p' hp'; rw [h4]; exact a3 p h3 g (h5.subset hg)
  · have a4' : ((Ts.map fun p => (p.1, p.2.map G)).map Prod.fst).Pairwise fun a b => b ≤ a :=
      List.pairwise_map.mpr a4
    rw [← e] at a4'
    exact List.pairwise_map.mp a4'
  · rw [e]; exact a5 r hr
  · obtain ⟨p, h3, h4, h5⟩ := h1 p' hp'; rw [h4]; exact a6 p h3 g (h5.subset hg)
  · obtain ⟨p, h3, h4, h5⟩ := h1 p' hp'; rw [h4]; exact h.weak p h3 g (h5.subset hg)
  · rw [List.length_map, hB.length_eq]
    have := h.length_le
    rwa [List.length_map] at this
  · obtain ⟨l, h3, h4⟩ := h2 l' hl'; exact (h.disjoint l h3).perm h4.symm
  · obtain ⟨l, h3, h4⟩ := h2 l' hl'; exact h.diam l h3 g (h4.subset hg)
  · obtain ⟨l, h3, h4⟩ := h2 l' hl'; exact h.gates l h3 g (h4.subset hg)

end Rearranged

namespace Normal

/-! ### The classes of the layers -/

section Classes
variable {L : ℕ} [NeZero L] {ι : Type*} {sites : ι → Finset (Site L)}

/-- In one layer few balls meet a given ball, if few of the sets contain a given site. -/
theorem length_conflicts_le {l : List ι} {m₀ : ℕ}
    (hm : ∀ x : Site L, (l.filter fun i => x ∈ sites i).length ≤ m₀) (r : ℕ) (j : ι) :
    (l.filter fun i => ¬ Disjoint (nbhd (core (sites j)) r) (nbhd (core (sites i)) r)).length ≤
      m₀ * (4 * r + 1) ^ 2 := by
  have key : ∀ Z : Finset (Site L), (l.filter fun i => ¬ Disjoint (sites i) Z).length ≤ m₀ * #Z := fun Z => by
    have h1 := length_nearLayers_le (dist := Site.dist) (reg := sites) (Ls := [(0, l)]) (m := m₀)
      (fun p hp y => by rw [List.mem_singleton.mp hp]; exact hm y) Z 0
    have e : distNbhd Site.dist Z 0 = Z := by rw [← nbhd_eq_distNbhd, nbhd_zero]
    simpa [nearLayers, allOf, e] using h1
  rcases (core (sites j)).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · have e : (l.filter fun i => ¬ Disjoint (nbhd (core (sites j)) r) (nbhd (core (sites i)) r)) = [] :=
      List.filter_eq_nil_iff.mpr fun i _ => by rw [h0]; simp
    rw [e]; exact Nat.zero_le _
  · refine (List.Sublist.length_le (List.monotone_filter_right l fun i hi => ?_)).trans
      ((key (nbhd {x} (2 * r))).trans (Nat.mul_le_mul_left _ ?_))
    · have hi' : ¬ Disjoint (nbhd (core (sites j)) r) (nbhd (core (sites i)) r) := by simpa using hi
      obtain ⟨y, hy1, hy2⟩ := Finset.not_disjoint_iff.mp hi'
      obtain ⟨a, ha, h1⟩ := mem_nbhd.mp hy1
      obtain ⟨b, hb, h2⟩ := mem_nbhd.mp hy2
      obtain rfl := card_le_one.mp (card_core_le (sites j)) a ha x hx
      have h3 : ¬ Disjoint (sites i) (nbhd {a} (2 * r)) :=
        Finset.not_disjoint_iff.mpr ⟨b, core_subset _ hb, mem_nbhd_singleton.mpr (by
          have := Site.dist_triangle a y b
          rw [Site.dist_comm y] at this; omega)⟩
      simpa using h3
    · refine (card_le_card fun y hy => ?_).trans ((Site.card_ball_le x (2 * r)).trans_eq (by ring))
      exact mem_filter.mpr ⟨mem_univ y, mem_nbhd_singleton.mp hy⟩

/-- **Sorting into classes** (the first sentence of Section 7.4). Every layer is rearranged into at most `m₀
(4 r + 1)² + 1` classes, in which the balls of radius `r` are disjoint. The choice depends only on the sets of
sites. -/
theorem exists_layer_classes (Ls : List (ℕ × List ι)) {m₀ : ℕ}
    (hm : ∀ p ∈ Ls, ∀ x : Site L, (p.2.filter fun i => x ∈ sites i).length ≤ m₀) (r : ℕ) :
    ∃ (Ls' : List (ℕ × List ι)) (cs : List (List ι)), Rearranged Ls' Ls ∧ cs.flatten = allOf Ls' ∧
      cs.length = Ls.length * (m₀ * (4 * r + 1) ^ 2 + 1) ∧ ∀ m ∈ cs, m.Pairwise fun i j =>
        Disjoint (nbhd (core (sites i)) r) (nbhd (core (sites j)) r) := by
  induction Ls with
  | nil => exact ⟨[], [], .nil, rfl, by simp, by simp⟩
  | cons p Ls ih =>
    obtain ⟨Ls', cs, h1, h2, h3, h4⟩ := ih fun p' hp' => hm p' (List.mem_cons_of_mem _ hp')
    obtain ⟨cs₀, h5, h6, h7⟩ := exists_classes
      (fun j i => ¬ Disjoint (nbhd (core (sites j)) r) (nbhd (core (sites i)) r)) p.2
      (N := m₀ * (4 * r + 1) ^ 2) fun l₁ j l₂ e => by
        have hsub : l₂.Sublist p.2 := e ▸ (List.sublist_cons_self j l₂).trans (List.sublist_append_right l₁ _)
        exact length_conflicts_le (fun x => ((hsub.filter _).length_le).trans (hm p List.mem_cons_self x)) r j
    refine ⟨(p.1, cs₀.flatten) :: Ls', cs₀ ++ cs, .cons ⟨rfl, h6⟩ h1, ?_, ?_, fun m hmem => ?_⟩
    · rw [List.flatten_append, h2, allOf_cons]
    · rw [List.length_append, h5, h3, List.length_cons]; ring
    · rcases List.mem_append.mp hmem with hmem | hmem
      · exact (h7 m hmem).imp fun h => not_not.mp h
      · exact h4 m hmem

end Classes

end Normal
end LocalExpectations
