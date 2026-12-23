import GibbsDepth.ThermalList

/-!
# Locality of the thermal gates

The gates of the thermal list are explicit functions of the interaction. This file shows that every gate
depends only on the terms of the interaction inside its support. Let `H` and `H'` be two interactions with
the same range. Their bounds may differ.

* `stepGate_congr`: a step of the restoration depends only on the terms in its region.
* `corr_supp_congr`, `corr_congr`: the support of a correction does not depend on the interaction, and the
  correction depends only on the terms in its support. The later steps outside of the cone cancel.
* `SameTerms H H' g g'`: the two gates have the same support, and they are equal if `H` and `H'` have the
  same terms in this support.
* `corrLayers_sameTerms`, `lengthLayers_sameTerms`, `firstLayers_sameTerms`, `initLayers_sameTerms`: the
  lists for `H` and for `H'` have the same shape, and their gates are related by `SameTerms`.

The namespace `ThermalFamilies` contains technical lemmas.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LocalExpectations

section Locality
variable {L q r₀ : ℕ} [NeZero L] (G : Scales L r₀) {b b' : ℝ} {H : Interaction L q r₀ b}
  {H' : Interaction L q r₀ b'} {ν : ℝ → ℂ} (hν : RapidKernel ν) {j : ℕ} {Z : Finset (Site L)}

namespace ThermalFamilies

omit [NeZero L] in
/-- Conjugations by lists that agree on the cone. -/
theorem conj_map_congr {ι V : Type*} [Fintype V] [DecidableEq V] {l : List ι} {f f' : ι → Gate V q}
    {g g' : Gate V q} (hs : ∀ i ∈ l, (f i).supp = (f' i).supp) (hg : g = g')
    (h : ∀ i ∈ l, (f i).supp ⊆ cone (l.map f) g.supp → f i = f' i) :
    Gate.conj (l.map f) g = Gate.conj (l.map f') g' := by
  subst hg
  have e : hit (l.map f) g.supp = hit (l.map f') g.supp := by
    rw [hit_map, hit_map, ← reached_congr (S := fun i => (f i).supp) (S' := fun i => (f' i).supp)
      (D := fun _ => False) (D' := fun _ => False) hs fun _ _ => Iff.rfl]
    refine List.map_congr_left fun i hi => h i ((reached_sublist _ _ l _).subset hi) ?_
    rw [cone_map]
    exact (subset_suppUnion (S := fun i => (f i).supp) hi).trans subset_union_right
  refine Gate.ext ?_ ?_ ?_
  · rw [Gate.conj_supp, Gate.conj_supp, cone_eq_union, cone_eq_union, e]
  · rw [Gate.conj_op, Gate.conj_op, conj_eq_hit (l.map f) g.supp_op, conj_eq_hit (l.map f') g.supp_op, e]
  · rw [Gate.conj_inv, Gate.conj_inv, conj_eq_hit (l.map f) g.supp_inv, conj_eq_hit (l.map f') g.supp_inv, e]

theorem term_eq_of_not_diamLE (hZ : ¬ DiamLE Z r₀) : H.term Z = 0 := by
  by_contra h
  exact hZ (H.range Z h)

theorem ham_congr (h : ∀ Y ⊆ G.region j Z, H.term Y = H'.term Y) : G.ham H j Z = G.ham H' j Z :=
  sum_congr rfl fun Y hY => h Y (mem_filter.mp hY).2

end ThermalFamilies

open ThermalFamilies

/-- **A step depends only on the terms in its region.** -/
theorem stepGate_congr (h : ∀ Y ⊆ G.region j Z, H.term Y = H'.term Y) :
    G.stepGate H hν j Z = G.stepGate H' hν j Z := by
  have h1 : H.term Z = H'.term Z := by
    by_cases hZ : DiamLE Z r₀
    · exact h Z (G.subset_region j hZ)
    · rw [term_eq_of_not_diamLE hZ, term_eq_of_not_diamLE hZ]
  have e : G.gen H ν j Z = G.gen H' ν j Z := by
    rw [Scales.gen, Scales.gen, ham_congr G h, h1]
  refine Gate.ext rfl ?_ ?_
  · change prop _ 1 = prop _ 1
    rw [e]
  · change propInv _ 1 = propInv _ 1
    rw [e]

theorem ThermalFamilies.stepGate_supp (H : Interaction L q r₀ b) (j : ℕ) (Z : Finset (Site L)) :
    (G.stepGate H hν j Z).supp = G.region j Z := rfl

theorem ThermalFamilies.ratio_supp (H : Interaction L q r₀ b) (j : ℕ) (Z : Finset (Site L)) :
    ((G.stepGate H hν j Z).symm.mul (G.stepGate H hν (j + 1) Z)).supp =
      G.region j Z ∪ G.region (j + 1) Z := rfl

/-- The support of a correction does not depend on the interaction. -/
theorem corr_supp_congr (H : Interaction L q r₀ b) (H' : Interaction L q r₀ b') (j : ℕ)
    (Z : Finset (Site L)) : (G.corr H hν j Z).supp = (G.corr H' hν j Z).supp := by
  have e : ((Restoration.after (G.late j) Z).map (G.stepGate H hν j)).map Gate.supp =
      ((Restoration.after (G.late j) Z).map (G.stepGate H' hν j)).map Gate.supp := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun Y _ => (stepGate_supp G hν H j Y).trans (stepGate_supp G hν H' j Y).symm
  rw [Scales.corr, Scales.corr, Gate.conj_supp, Gate.conj_supp, ratio_supp, ratio_supp]
  exact cone_congr e

/-- **A correction depends only on the terms in its support.** -/
theorem corr_congr (h : ∀ Y ⊆ (G.corr H hν j Z).supp, H.term Y = H'.term Y) :
    G.corr H hν j Z = G.corr H' hν j Z := by
  have h1 : G.region j Z ∪ G.region (j + 1) Z ⊆ (G.corr H hν j Z).supp := subset_cone _ _
  have h2 := stepGate_congr G hν (H := H) (H' := H') (j := j) (Z := Z)
    fun Y hY => h Y (hY.trans (subset_union_left.trans h1))
  have h3 := stepGate_congr G hν (H := H) (H' := H') (j := j + 1) (Z := Z)
    fun Y hY => h Y (hY.trans (subset_union_right.trans h1))
  refine conj_map_congr (fun _ _ => rfl) (by rw [h2, h3]) fun Y _ hY => ?_
  exact stepGate_congr G hν fun X hX => h X (hX.trans hY)

/-- Two gates with the same support that are equal if the interactions have the same terms in the support. -/
def SameTerms (H : Interaction L q r₀ b) (H' : Interaction L q r₀ b') (g g' : Gate (Site L) q) : Prop :=
  g.supp = g'.supp ∧ ((∀ Y ⊆ g.supp, H.term Y = H'.term Y) → g = g')

namespace ThermalFamilies

theorem sameTerms_adj {g g' : Gate (Site L) q} (h : SameTerms H H' g g') : SameTerms H H' g.adj g'.adj :=
  ⟨h.1, fun h1 => by rw [h.2 h1]⟩

theorem forall₂_blockLayers {κ : Type*} [DecidableEq κ] {l : List (Finset (Site L))}
    {g g' : Finset (Site L) → Gate (Site L) q} {β : Finset (Site L) → κ} {W : κ → Finset (Site L)}
    (hW : ∀ i ∈ l, (g i).supp ⊆ W (β i)) (hW' : ∀ i ∈ l, (g' i).supp ⊆ W (β i)) (f : κ → ℕ) (N : ℕ)
    (h : ∀ i ∈ l, SameTerms H H' (g i) (g' i)) :
    List.Forall₂ (List.Forall₂ (SameTerms H H')) (Restoration.blockLayers l g β W hW f N)
      (Restoration.blockLayers l g' β W hW' f N) := by
  rw [Restoration.blockLayers, Restoration.blockLayers, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same]
  intro a _
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  refine fun k _ => ⟨rfl, fun h1 => ?_⟩
  have e : ((l.filter fun i => decide (β i = k)).map g) = (l.filter fun i => decide (β i = k)).map g' :=
    List.map_congr_left fun i hi => by
      obtain ⟨h2, h3⟩ := List.mem_filter.mp hi
      refine (h i h2).2 fun Y hY => h1 Y (hY.trans ?_)
      rw [← of_decide_eq_true h3]
      exact hW i h2
  exact Gate.ext rfl (congrArg gprod e) (congrArg ginv e)

theorem forall₂_adjLayers {ls ls' : List (List (Gate (Site L) q))}
    (h : List.Forall₂ (List.Forall₂ (SameTerms H H')) ls ls') :
    List.Forall₂ (List.Forall₂ (SameTerms H H')) (Restoration.adjLayers ls) (Restoration.adjLayers ls') := by
  rw [Restoration.adjLayers, Restoration.adjLayers]
  refine List.rel_reverse ?_
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine h.imp fun l l' hl => List.rel_reverse ?_
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact hl.imp fun _ _ => sameTerms_adj

end ThermalFamilies

/-- **Every gate of the corrections depends only on the terms in its support**, for both kernels. -/
theorem corrLayers_sameTerms (H : Interaction L q r₀ b) (H' : Interaction L q r₀ b') (hj : j + 1 ≤ G.p) :
    List.Forall₂ (List.Forall₂ (SameTerms H H')) (G.corrLayers H hν hj) (G.corrLayers H' hν hj) :=
  forall₂_blockLayers _ _ _ _ fun Z _ => ⟨corr_supp_congr G hν H H' j Z, corr_congr G hν⟩

/-- **Every gate of `lengthLayers` depends only on the terms in its support.** -/
theorem lengthLayers_sameTerms (H : Interaction L q r₀ b) (H' : Interaction L q r₀ b') (j : ℕ) :
    List.Forall₂ (List.Forall₂ (SameTerms H H')) (G.lengthLayers H j) (G.lengthLayers H' j) := by
  rw [Scales.lengthLayers, Scales.lengthLayers]
  split_ifs with hj
  · exact forall₂_adjLayers (corrLayers_sameTerms G rapid_F H H' hj)
  · exact .nil

/-- **Every gate of `firstLayers` depends only on the terms in its support.** -/
theorem firstLayers_sameTerms (H : Interaction L q r₀ b) (H' : Interaction L q r₀ b') :
    List.Forall₂ (List.Forall₂ (SameTerms H H')) (G.firstLayers H hν) (G.firstLayers H' hν) :=
  forall₂_blockLayers _ _ _ _ fun _ _ => ⟨rfl, stepGate_congr G hν⟩

namespace ThermalFamilies

/-- The Hamiltonian of a cell depends only on the terms in the cell. -/
theorem cellSum_congr {k : ℕ × ℕ} (h : ∀ Y ⊆ tile L (G.num 0) k, H.term Y = H'.term Y) :
    G.cellSum H k = G.cellSum H' k := by
  refine sum_congr rfl fun Z hZ => h Z fun x hx => ?_
  obtain ⟨h₁, -, h₂⟩ := mem_filter.mp hZ
  rw [mem_tile]
  exact (G.idx_eq_anchor (G.mem_internal.mp h₁).le hx).trans h₂

theorem rootGate_congr {V : Type*} [Fintype V] [DecidableEq V] {Z : Finset V} {K K' : Op V q}
    (hK : SupportedOn Z K) (hK' : SupportedOn Z K') (h : K = K') :
    Restoration.rootGate Z K hK = Restoration.rootGate Z K' hK' := by
  subst h; rfl

end ThermalFamilies

/-- **Every gate of `initLayers` depends only on the terms in its support.** -/
theorem initLayers_sameTerms (H : Interaction L q r₀ b) (H' : Interaction L q r₀ b') :
    List.Forall₂ (List.Forall₂ (SameTerms H H')) (G.initLayers H) (G.initLayers H') := by
  rw [Scales.initLayers, Scales.initLayers]
  refine List.rel_append (forall₂_adjLayers (firstLayers_sameTerms G rapid_F H H')) (.cons ?_ .nil)
  rw [Scales.cellLayer, Scales.cellLayer]
  refine .cons ⟨rfl, fun h => rootGate_congr _ _ (h ∅ Subset.rfl)⟩ ?_
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun k _ => ⟨rfl, fun h => rootGate_congr _ _ (cellSum_congr G h)⟩

end Locality

end LocalExpectations
