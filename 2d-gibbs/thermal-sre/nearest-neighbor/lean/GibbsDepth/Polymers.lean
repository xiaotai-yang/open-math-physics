import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Lemma 3: positive sums on an overlap graph

Let `G` be a finite graph of maximal degree at most `d ≥ 2`. Two connected sets are compatible if
they are disjoint and no edge joins them. For real weights `a_S` with `|a_S| ≤ λ^|S|` and
`0 < λ ≤ 1/(1000 d)`, the sum `Z(F)` of `∏ a_S` over the compatible collections inside `F` obeys
`Z(F) ≥ (1 - 1/(2d)) Z(F \ v) > 0`.

* `polymerSum_rec`: the recursion (64).
* `sum_connThrough_le`: the total weight of the connected sets through a vertex, used in (66).
* `polymerSum_pos`, `polymerSum_pos'`: **Lemma 3**.
* `polymer_expansion`, `polymerCoef_pos`: the expansion described under "Matrix consequence",
  Eq. (67), with its positive coefficients.
* `prod_one_add_eq_sum_polymers`: a product of `1 + z_i` is a sum over compatible collections,
  because every vertex set is in exactly one way a union of components.
-/

noncomputable section
open Finset

namespace GibbsDepth

section Definitions
variable {α : Type*} (G : SimpleGraph α)

/-- A compatible collection: nonempty connected sets, pairwise disjoint and with no edge between
them. -/
def Compatible (P : Finset (Finset α)) : Prop :=
  (∀ S ∈ P, S.Nonempty ∧ (G.induce (S : Set α)).Connected) ∧
  ∀ S ∈ P, ∀ T ∈ P, S ≠ T → Disjoint S T ∧ ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y

open scoped Classical in
/-- The compatible collections of subsets of `F`, including the empty one. -/
def polymers (F : Finset α) : Finset (Finset (Finset α)) :=
  F.powerset.powerset.filter (Compatible G)

open scoped Classical in
/-- `Z(F)` of Eq. (62). -/
def polymerSum (a : Finset α → ℝ) (F : Finset α) : ℝ :=
  ∑ P ∈ F.powerset.powerset.filter (Compatible G), ∏ S ∈ P, a S

open scoped Classical in
/-- The connected subsets of `F` through `v`. -/
def connThrough (F : Finset α) (v : α) : Finset (Finset α) :=
  F.powerset.filter fun S => v ∈ S ∧ (G.induce (S : Set α)).Connected

/-- `U ⊆ S` and no edge inside `S` leaves `U`. -/
def ClosedIn (S U : Finset α) : Prop := U ⊆ S ∧ ∀ x ∈ U, ∀ y ∈ S, G.Adj x y → y ∈ U

/-- `A ⊆ S`, and every component of `S` contains a point of `A`. -/
def Rooted (A S : Finset α) : Prop := A ⊆ S ∧ ∀ U, ClosedIn G S U → U.Nonempty → ∃ a ∈ A, a ∈ U

open scoped Classical in
/-- The component of `v` in `A`: the points that lie in every closed subset of `A` through `v`. -/
def connComponent (A : Finset α) (v : α) : Finset α :=
  A.filter fun u => ∀ U, ClosedIn G A U → v ∈ U → u ∈ U

theorem polymerSum_eq (a : Finset α → ℝ) (F : Finset α) :
    polymerSum G a F = ∑ P ∈ polymers G F, ∏ S ∈ P, a S := rfl

variable {G}

theorem mem_polymers {F : Finset α} {P : Finset (Finset α)} :
    P ∈ polymers G F ↔ (∀ S ∈ P, S ⊆ F) ∧ Compatible G P := by
  classical
  rw [polymers, mem_filter, mem_powerset, subset_iff]
  simp only [mem_powerset]

theorem mem_connThrough {F S : Finset α} {v : α} :
    S ∈ connThrough G F v ↔ S ⊆ F ∧ v ∈ S ∧ (G.induce (S : Set α)).Connected := by
  classical
  rw [connThrough, mem_filter, mem_powerset]

theorem mem_connComponent {A : Finset α} {v u : α} :
    u ∈ connComponent G A v ↔ u ∈ A ∧ ∀ U, ClosedIn G A U → v ∈ U → u ∈ U := by
  classical
  rw [connComponent, mem_filter]

theorem Compatible.mono {P Q : Finset (Finset α)} (hP : Compatible G P) (h : Q ⊆ P) :
    Compatible G Q :=
  ⟨fun S hS => hP.1 S (h hS), fun S hS T hT => hP.2 S (h hS) T (h hT)⟩

theorem Compatible.eq_of_mem {P : Finset (Finset α)} (hP : Compatible G P) {S T : Finset α}
    (hS : S ∈ P) (hT : T ∈ P) {x : α} (hxS : x ∈ S) (hxT : x ∈ T) : S = T := by
  by_contra h
  exact disjoint_left.mp (hP.2 S hS T hT h).1 hxS hxT

variable (G) in
/-- The base case `Z(∅) = 1`. -/
theorem polymerSum_empty (a : Finset α → ℝ) : polymerSum G a ∅ = 1 := by
  have h : polymers G ∅ = {∅} := by
    ext P
    rw [mem_polymers, mem_singleton]
    constructor
    · rintro ⟨h, hc⟩
      by_contra hne
      obtain ⟨S, hS⟩ := nonempty_iff_ne_empty.mpr hne
      obtain ⟨x, hx⟩ := (hc.1 S hS).1
      exact notMem_empty x (h S hS hx)
    · rintro rfl
      exact ⟨by simp, by simp, by simp⟩
  rw [polymerSum_eq, h, sum_singleton, prod_empty]

/-! ### Connectedness through closed subsets -/

/-- A nonempty subset of a connected set that no edge leaves is everything. -/
theorem ClosedIn.eq_of_connected {S U : Finset α} (hU : ClosedIn G S U) (hne : U.Nonempty)
    (hS : (G.induce (S : Set α)).Connected) : U = S := by
  obtain ⟨u, hu⟩ := hne
  refine Subset.antisymm hU.1 fun s hs => ?_
  have key : ∀ a b : (S : Set α), (G.induce (S : Set α)).Walk a b → (a : α) ∈ U → (b : α) ∈ U := by
    intro a b p
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun ha => ih (hU.2 _ ha _ (Subtype.property _) h)
  obtain ⟨p⟩ := hS.preconnected ⟨u, hU.1 hu⟩ ⟨s, hs⟩
  exact key _ _ p hu

/-- Conversely this property characterizes connected sets. -/
theorem connected_of_closedIn {S : Finset α} (hne : S.Nonempty)
    (h : ∀ U, ClosedIn G S U → U.Nonempty → U = S) : (G.induce (S : Set α)).Connected := by
  classical
  obtain ⟨v, hv⟩ := hne
  set U : Finset α := S.filter fun u =>
    ∃ hu : u ∈ S, (G.induce (S : Set α)).Reachable ⟨v, hv⟩ ⟨u, hu⟩ with hUdef
  have hU : U = S := by
    refine h U ⟨filter_subset _ _, fun x hx y hy hxy => ?_⟩ ⟨v, ?_⟩
    · obtain ⟨hxS, hr⟩ := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨hy, hy, hr.trans ?_⟩
      exact SimpleGraph.Adj.reachable (by simpa using hxy)
    · exact mem_filter.mpr ⟨hv, hv, SimpleGraph.Reachable.refl _⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨v, hv⟩, fun w => ?_⟩
  have hw : (w : α) ∈ U := by rw [hU]; exact w.2
  exact (mem_filter.mp hw).2.2

theorem rooted_of_connected {S : Finset α} {v : α} (hv : v ∈ S)
    (hS : (G.induce (S : Set α)).Connected) : Rooted G {v} S :=
  ⟨singleton_subset_iff.mpr hv, fun _ hU hne =>
    ⟨v, mem_singleton_self v, (hU.eq_of_connected hne hS).symm ▸ hv⟩⟩

theorem connComponent_closedIn (A : Finset α) (v : α) : ClosedIn G A (connComponent G A v) :=
  ⟨fun _ hu => (mem_connComponent.mp hu).1, fun x hx y hy hxy => mem_connComponent.mpr
    ⟨hy, fun U hU hv => hU.2 x ((mem_connComponent.mp hx).2 U hU hv) y hy hxy⟩⟩

theorem mem_connComponent_self {A : Finset α} {v : α} (hv : v ∈ A) : v ∈ connComponent G A v :=
  mem_connComponent.mpr ⟨hv, fun _ _ h => h⟩

/-- A connected closed subset is the component of each of its points. -/
theorem ClosedIn.connComponent_eq {A S : Finset α} {v : α} (hS : ClosedIn G A S) (hv : v ∈ S)
    (hc : (G.induce (S : Set α)).Connected) : connComponent G A v = S := by
  have hC := connComponent_closedIn (G := G) A v
  have hsub : connComponent G A v ⊆ S := fun u hu => (mem_connComponent.mp hu).2 S hS hv
  exact ClosedIn.eq_of_connected ⟨hsub, fun x hx y hy hxy => hC.2 x hx y (hS.1 hy) hxy⟩
    ⟨v, mem_connComponent_self (hS.1 hv)⟩ hc

end Definitions

/-! ### Every vertex set is the union of exactly one compatible collection -/

section Components
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}

theorem connComponent_connected {A : Finset α} {v : α} (hv : v ∈ A) :
    (G.induce (connComponent G A v : Set α)).Connected := by
  have hC := connComponent_closedIn (G := G) A v
  refine connected_of_closedIn ⟨v, mem_connComponent_self hv⟩ fun U hU hne => ?_
  refine Subset.antisymm hU.1 ?_
  by_cases hvU : v ∈ U
  · exact fun u hu => (mem_connComponent.mp hu).2 U ⟨hU.1.trans hC.1, fun x hx y hy hxy =>
      hU.2 x hx y (hC.2 x (hU.1 hx) y hy hxy) hxy⟩ hvU
  · obtain ⟨x, hx⟩ := hne
    have hclosed : ClosedIn G A (connComponent G A v \ U) := by
      refine ⟨sdiff_subset.trans hC.1, fun x hx y hy hxy => ?_⟩
      obtain ⟨hxC, hxU⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨hC.2 x hxC y hy hxy, fun hyU => hxU (hU.2 y hyU x hxC hxy.symm)⟩
    have := (mem_connComponent.mp (hU.1 hx)).2 _ hclosed
      (mem_sdiff.mpr ⟨mem_connComponent_self hv, hvU⟩)
    exact absurd hx (mem_sdiff.mp this).2

theorem Compatible.closedIn {P : Finset (Finset α)} (hP : Compatible G P) {S : Finset α}
    (hS : S ∈ P) : ClosedIn G (P.biUnion id) S := by
  refine ⟨subset_biUnion_of_mem id hS, fun x hx y hy hxy => ?_⟩
  obtain ⟨T, hT, hyT⟩ := mem_biUnion.mp hy
  by_cases h : S = T
  · exact h ▸ hyT
  · exact absurd hxy ((hP.2 S hS T hT h).2 x hx y hyT)

theorem Compatible.prod_biUnion {R : Type*} [CommMonoid R] {P : Finset (Finset α)}
    (hP : Compatible G P) (z : α → R) : ∏ i ∈ P.biUnion id, z i = ∏ S ∈ P, ∏ i ∈ S, z i :=
  Finset.prod_biUnion fun S hS T hT hne => (hP.2 S hS T hT hne).1

variable (G) in
/-- Summing over the vertex sets inside `F` is summing over the compatible collections in `F`. -/
theorem sum_powerset_eq_sum_polymers {M : Type*} [AddCommMonoid M] (F : Finset α)
    (f : Finset α → M) : ∑ A ∈ F.powerset, f A = ∑ P ∈ polymers G F, f (P.biUnion id) := by
  symm
  refine sum_nbij' (fun P => P.biUnion id) (fun A => A.image (connComponent G A)) ?_ ?_ ?_ ?_ ?_
  · intro P hP
    exact mem_powerset.mpr (biUnion_subset.mpr (mem_polymers.mp hP).1)
  · intro A hA
    refine mem_polymers.mpr ⟨fun S hS => ?_, fun S hS => ?_, fun S hS T hT hne => ?_⟩
    · obtain ⟨v, _, rfl⟩ := mem_image.mp hS
      exact (connComponent_closedIn A v).1.trans (mem_powerset.mp hA)
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hS
      exact ⟨⟨v, mem_connComponent_self hv⟩, connComponent_connected hv⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hS
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hT
      have hdisj : ∀ x ∈ connComponent G A v, x ∉ connComponent G A w := fun x hx hx' => hne <|
        ((connComponent_closedIn A v).connComponent_eq hx (connComponent_connected hv)).symm.trans
          ((connComponent_closedIn A w).connComponent_eq hx' (connComponent_connected hw))
      refine ⟨disjoint_left.mpr hdisj, fun x hx y hy hxy => hdisj y ?_ hy⟩
      exact (connComponent_closedIn A v).2 x hx y ((connComponent_closedIn A w).1 hy) hxy
  · intro P hP
    have hc := (mem_polymers.mp hP).2
    ext S
    rw [mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp hv
      rwa [(hc.closedIn hT).connComponent_eq hvT (hc.1 T hT).2]
    · intro hS
      obtain ⟨v, hv⟩ := (hc.1 S hS).1
      exact ⟨v, mem_biUnion.mpr ⟨S, hS, hv⟩, (hc.closedIn hS).connComponent_eq hv (hc.1 S hS).2⟩
  · intro A _
    ext x
    simp only [mem_biUnion, mem_image, id]
    constructor
    · rintro ⟨_, ⟨v, _, rfl⟩, hx⟩
      exact (mem_connComponent.mp hx).1
    · exact fun hx => ⟨_, ⟨x, hx, rfl⟩, mem_connComponent_self hx⟩
  · intro P _
    rfl

variable (G) in
/-- Expanding `∏ (1 + z_i)` and grouping each term into its components. -/
theorem prod_one_add_eq_sum_polymers {R : Type*} [CommSemiring R] (F : Finset α) (z : α → R) :
    ∏ i ∈ F, (1 + z i) = ∑ P ∈ polymers G F, ∏ S ∈ P, ∏ i ∈ S, z i := by
  rw [prod_one_add, sum_powerset_eq_sum_polymers G]
  exact sum_congr rfl fun P hP => (mem_polymers.mp hP).2.prod_biUnion z

end Components

section Recursion
variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

/-- The closed neighbourhood `N[X]`: the set `X` together with its neighbours. -/
def closedNbhd (X : Finset α) : Finset α := X.biUnion fun x => insert x (G.neighborFinset x)

variable {G}

theorem mem_closedNbhd {X : Finset α} {y : α} :
    y ∈ closedNbhd G X ↔ ∃ x ∈ X, y = x ∨ G.Adj x y := by
  simp [closedNbhd]

theorem card_closedNbhd_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) (X : Finset α) :
    (closedNbhd G X).card ≤ X.card * (d + 1) := by
  refine card_biUnion_le_card_mul _ _ _ fun x _ => (card_insert_le _ _).trans ?_
  rw [SimpleGraph.card_neighborFinset_eq_degree]
  exact Nat.succ_le_succ (hdeg x)

/-! ### The recursion of Eq. (64) -/

/-- A set of `R` cannot belong to `Q` when `R` lives outside `N[⋃ Q]`. -/
theorem disjoint_of_mem_polymers {F : Finset α} {Q R : Finset (Finset α)}
    (hR : R ∈ polymers G (F \ closedNbhd G (Q.biUnion id))) : Disjoint Q R := by
  rw [disjoint_left]
  intro S hSQ hSR
  obtain ⟨hsub, hc⟩ := mem_polymers.mp hR
  obtain ⟨x, hx⟩ := (hc.1 S hSR).1
  exact (mem_sdiff.mp (hsub S hSR hx)).2
    (mem_closedNbhd.mpr ⟨x, mem_biUnion.mpr ⟨S, hSQ, hx⟩, Or.inl rfl⟩)

/-- The compatible collections that contain `Q` are `Q` together with a compatible collection
outside the closed neighbourhood of its union. -/
theorem sum_polymers_superset {M : Type*} [AddCommMonoid M] {F : Finset α}
    {Q : Finset (Finset α)} (hQ : Q ∈ polymers G F) (f : Finset (Finset α) → M) :
    ∑ P ∈ polymers G F with Q ⊆ P, f P =
      ∑ R ∈ polymers G (F \ closedNbhd G (Q.biUnion id)), f (Q ∪ R) := by
  obtain ⟨hQF, hQc⟩ := mem_polymers.mp hQ
  refine sum_nbij' (fun P => P \ Q) (fun R => Q ∪ R) ?_ ?_ ?_ ?_ ?_
  · intro P hP
    obtain ⟨hP, hQP⟩ := mem_filter.mp hP
    obtain ⟨hPF, hPc⟩ := mem_polymers.mp hP
    refine mem_polymers.mpr ⟨fun S hS x hx => ?_, hPc.mono sdiff_subset⟩
    obtain ⟨hSP, hSQ⟩ := mem_sdiff.mp hS
    refine mem_sdiff.mpr ⟨hPF S hSP hx, fun hN => ?_⟩
    obtain ⟨y, hy, hxy⟩ := mem_closedNbhd.mp hN
    obtain ⟨T, hT, hyT⟩ := mem_biUnion.mp hy
    have hne : T ≠ S := fun h => hSQ (h ▸ hT)
    have h2 := hPc.2 T (hQP hT) S hSP hne
    rcases hxy with rfl | hadj
    · exact disjoint_left.mp h2.1 hyT hx
    · exact h2.2 y hyT x hx hadj
  · intro R hR
    obtain ⟨hRF, hRc⟩ := mem_polymers.mp hR
    have cross : ∀ S ∈ Q, ∀ T ∈ R, Disjoint S T ∧ ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y := by
      intro S hS T hT
      have hnot : ∀ x ∈ S, ∀ y ∈ T, ¬ (y = x ∨ G.Adj x y) := fun x hx y hy h =>
        (mem_sdiff.mp (hRF T hT hy)).2
          (mem_closedNbhd.mpr ⟨x, mem_biUnion.mpr ⟨S, hS, hx⟩, h⟩)
      exact ⟨disjoint_left.mpr fun x hx hy => hnot x hx x hy (Or.inl rfl),
        fun x hx y hy h => hnot x hx y hy (Or.inr h)⟩
    refine mem_filter.mpr ⟨mem_polymers.mpr ⟨fun S hS => ?_, fun S hS => ?_, ?_⟩, subset_union_left⟩
    · rcases mem_union.mp hS with h | h
      · exact hQF S h
      · exact (hRF S h).trans sdiff_subset
    · rcases mem_union.mp hS with h | h
      · exact hQc.1 S h
      · exact hRc.1 S h
    · intro S hS T hT hne
      rcases mem_union.mp hS with h | h <;> rcases mem_union.mp hT with h' | h'
      · exact hQc.2 S h T h' hne
      · exact cross S h T h'
      · have := cross T h' S h
        exact ⟨this.1.symm, fun x hx y hy hxy => this.2 y hy x hx hxy.symm⟩
      · exact hRc.2 S h T h' hne
  · intro P hP
    exact union_sdiff_of_subset (mem_filter.mp hP).2
  · intro R hR
    exact union_sdiff_cancel_left (disjoint_of_mem_polymers hR)
  · intro P hP
    rw [union_sdiff_of_subset (mem_filter.mp hP).2]

/-- **Eq. (64)** for an arbitrary function of the collection: separate the collections according to
the unique set, if any, through `v`. -/
theorem sum_polymers_rec {M : Type*} [AddCommMonoid M] {F : Finset α} {v : α}
    (f : Finset (Finset α) → M) :
    ∑ P ∈ polymers G F, f P = ∑ P ∈ polymers G (F.erase v), f P +
      ∑ S ∈ connThrough G F v, ∑ R ∈ polymers G (F \ closedNbhd G S), f (insert S R) := by
  classical
  have h1 : (polymers G F).filter (fun P => ¬ ∃ S ∈ P, v ∈ S) = polymers G (F.erase v) := by
    ext P
    rw [mem_filter, mem_polymers, mem_polymers]
    constructor
    · rintro ⟨⟨h, hc⟩, hn⟩
      exact ⟨fun S hS => subset_erase.mpr ⟨h S hS, fun hvS => hn ⟨S, hS, hvS⟩⟩, hc⟩
    · rintro ⟨h, hc⟩
      exact ⟨⟨fun S hS => (h S hS).trans (erase_subset _ _), hc⟩,
        fun ⟨S, hS, hvS⟩ => (mem_erase.mp (h S hS hvS)).1 rfl⟩
  have h2 : (polymers G F).filter (fun P => ∃ S ∈ P, v ∈ S) =
      (connThrough G F v).biUnion fun S => (polymers G F).filter ({S} ⊆ ·) := by
    ext P
    simp only [mem_filter, mem_biUnion, singleton_subset_iff]
    constructor
    · rintro ⟨hP, S, hS, hvS⟩
      have hP' := mem_polymers.mp hP
      exact ⟨S, mem_connThrough.mpr ⟨hP'.1 S hS, hvS, (hP'.2.1 S hS).2⟩, hP, hS⟩
    · rintro ⟨S, hS, hP, hSP⟩
      exact ⟨hP, S, hSP, (mem_connThrough.mp hS).2.1⟩
  rw [← sum_filter_add_sum_filter_not (polymers G F) (fun P => ∃ S ∈ P, v ∈ S) f, h1, add_comm, h2,
    sum_biUnion]
  · congr 1
    refine sum_congr rfl fun S hS => ?_
    obtain ⟨hSF, hvS, hSc⟩ := mem_connThrough.mp hS
    have hmem : {S} ∈ polymers G F := by
      refine mem_polymers.mpr ⟨by simpa using hSF, ?_, ?_⟩
      · simpa using ⟨⟨v, hvS⟩, hSc⟩
      · intro A hA B hB hne
        exact absurd ((mem_singleton.mp hA).trans (mem_singleton.mp hB).symm) hne
    rw [sum_polymers_superset hmem, singleton_biUnion, id]
    exact sum_congr rfl fun R _ => by rw [singleton_union]
  · intro S hS T hT hne
    refine disjoint_left.mpr fun P hPS hPT => hne ?_
    obtain ⟨hP, hSP⟩ := mem_filter.mp hPS
    obtain ⟨_, hTP⟩ := mem_filter.mp hPT
    exact (mem_polymers.mp hP).2.eq_of_mem (singleton_subset_iff.mp hSP)
      (singleton_subset_iff.mp hTP) (mem_connThrough.mp hS).2.1 (mem_connThrough.mp hT).2.1

/-- **Eq. (64).** `Z(F) = Z(F \ v) + ∑_{v ∈ S ⊆ F} a_S Z(F \ N[S])`. -/
theorem polymerSum_rec (a : Finset α → ℝ) (F : Finset α) (v : α) :
    polymerSum G a F = polymerSum G a (F.erase v) +
      ∑ S ∈ connThrough G F v, a S * polymerSum G a (F \ closedNbhd G S) := by
  rw [polymerSum_eq, polymerSum_eq, sum_polymers_rec (v := v)]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  rw [polymerSum_eq, mul_sum]
  refine sum_congr rfl fun R hR => prod_insert fun hSR => ?_
  have h : Disjoint {S} R := disjoint_of_mem_polymers (G := G) (F := F) (by simpa using hR)
  exact disjoint_left.mp h (mem_singleton_self S) hSR

/-! ### The weighted number of connected sets through a vertex

Instead of counting walks around spanning trees we explore a set from its roots. The sets `S` all of
whose components contain a point of `A` have total weight at most `y ^ |A|` once
`x (1 + y) ^ d ≤ y`: remove one root and declare its other neighbours in `S` to be new roots. -/

/-- Removing a root `v` and adding its neighbours in `S` to the roots. -/
theorem Rooted.erase {A S B : Finset α} {v : α} (hS : Rooted G A S) (hv : v ∈ A)
    (hB : (G.neighborFinset v \ A) ∩ S = B) : Rooted G (A.erase v ∪ B) (S.erase v) := by
  constructor
  · refine union_subset (erase_subset_erase v hS.1) fun x hx => ?_
    rw [← hB, mem_inter, mem_sdiff] at hx
    exact mem_erase.mpr ⟨fun h => hx.1.2 (h ▸ hv), hx.2⟩
  · intro U hU hne
    by_cases h : ∃ u ∈ U, G.Adj v u
    · obtain ⟨u, hu, huv⟩ := h
      obtain ⟨huv', huS⟩ := mem_erase.mp (hU.1 hu)
      refine ⟨u, ?_, hu⟩
      by_cases huA : u ∈ A
      · exact mem_union_left _ (mem_erase.mpr ⟨huv', huA⟩)
      · refine mem_union_right _ ?_
        rw [← hB, mem_inter, mem_sdiff, SimpleGraph.mem_neighborFinset]
        exact ⟨⟨huv, huA⟩, huS⟩
    · obtain ⟨a, haA, haU⟩ := hS.2 U ⟨hU.1.trans (erase_subset _ _), fun x hx y hy hxy =>
        hU.2 x hx y (mem_erase.mpr ⟨fun e => h ⟨x, hx, (e ▸ hxy).symm⟩, hy⟩) hxy⟩ hne
      exact ⟨a, mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp (hU.1 haU)).1, haA⟩), haU⟩

open scoped Classical in
theorem sum_rooted_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x * (1 + y) ^ d ≤ y) (F A : Finset α) :
    ∑ S ∈ F.powerset with Rooted G A S, x ^ S.card ≤ y ^ A.card := by
  induction F using Finset.strongInduction generalizing A with
  | H F ih =>
  rcases A.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · have h : (F.powerset.filter fun S => Rooted G ∅ S) ⊆ {∅} := by
      intro S hS
      rw [mem_singleton]
      by_contra hne
      obtain ⟨a, ha, _⟩ := (mem_filter.mp hS).2.2 S ⟨Subset.refl _, fun _ _ _ hy _ => hy⟩
        (nonempty_iff_ne_empty.mpr hne)
      exact notMem_empty a ha
    refine (sum_le_sum_of_subset_of_nonneg h fun _ _ _ => pow_nonneg hx _).trans ?_
    simp
  by_cases hvF : v ∈ F
  swap
  · refine (sum_eq_zero fun S hS => ?_).trans_le (pow_nonneg hy _)
    obtain ⟨hSF, hS⟩ := mem_filter.mp hS
    exact absurd (mem_powerset.mp hSF (hS.1 hv)) hvF
  set N := G.neighborFinset v \ A with hN
  have hNcard : N.card ≤ d :=
    (card_le_card sdiff_subset).trans ((G.card_neighborFinset_eq_degree v).trans_le (hdeg v))
  have hAcard : A.card - 1 + 1 = A.card := Nat.sub_add_cancel (card_pos.mpr ⟨v, hv⟩)
  -- the sets `S` whose new roots are exactly `B`
  have hfib : ∀ B ∈ N.powerset,
      ∑ S ∈ F.powerset.filter (fun S => Rooted G A S) with N ∩ S = B, x ^ S.card ≤
        x * y ^ (A.card - 1) * y ^ B.card := by
    intro B hB
    have hcard : (A.erase v ∪ B).card = A.card - 1 + B.card := by
      rw [card_union_of_disjoint, card_erase_of_mem hv]
      refine disjoint_left.mpr fun b hb hbB => ?_
      exact (mem_sdiff.mp (mem_powerset.mp hB hbB)).2 (mem_erase.mp hb).2
    have hv' : ∀ S ∈ (F.powerset.filter fun S => Rooted G A S).filter fun S => N ∩ S = B, v ∈ S :=
      fun S hS => (mem_filter.mp (mem_filter.mp hS).1).2.1 hv
    calc ∑ S ∈ F.powerset.filter (fun S => Rooted G A S) with N ∩ S = B, x ^ S.card
        = ∑ S ∈ F.powerset.filter (fun S => Rooted G A S) with N ∩ S = B,
            x * x ^ (S.erase v).card := by
          refine sum_congr rfl fun S hS => ?_
          rw [← pow_succ', card_erase_add_one (hv' S hS)]
      _ = ∑ T ∈ ((F.powerset.filter fun S => Rooted G A S).filter fun S => N ∩ S = B).image
            (fun S => S.erase v), x * x ^ T.card := by
          refine (sum_image (f := fun T : Finset α => x * x ^ T.card) ?_).symm
          intro S hS T hT (h : S.erase v = T.erase v)
          rw [← insert_erase (hv' S hS), ← insert_erase (hv' T hT), h]
      _ ≤ ∑ T ∈ (F.erase v).powerset with Rooted G (A.erase v ∪ B) T, x * x ^ T.card := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => mul_nonneg hx (pow_nonneg hx _)
          intro T hT
          obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
          obtain ⟨hS1, hS2⟩ := mem_filter.mp hS
          obtain ⟨hSF, hSr⟩ := mem_filter.mp hS1
          exact mem_filter.mpr ⟨mem_powerset.mpr (erase_subset_erase v (mem_powerset.mp hSF)),
            hSr.erase hv hS2⟩
      _ ≤ x * y ^ (A.card - 1) * y ^ B.card := by
          rw [← mul_sum, mul_assoc, ← pow_add, ← hcard]
          exact mul_le_mul_of_nonneg_left (ih _ (erase_ssubset hvF) _) hx
  have hmaps : ∀ S ∈ F.powerset.filter (fun S => Rooted G A S), N ∩ S ∈ N.powerset :=
    fun S _ => mem_powerset.mpr inter_subset_left
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc _ ≤ ∑ B ∈ N.powerset, x * y ^ (A.card - 1) * y ^ B.card := sum_le_sum hfib
    _ = x * y ^ (A.card - 1) * (1 + y) ^ N.card := by
        rw [← mul_sum, add_comm 1 y, ← sum_pow_mul_eq_add_pow y 1 N]
        simp
    _ ≤ x * y ^ (A.card - 1) * (1 + y) ^ d := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hNcard) ?_
        exact mul_nonneg hx (pow_nonneg hy _)
    _ = y ^ (A.card - 1) * (x * (1 + y) ^ d) := by ring
    _ ≤ y ^ (A.card - 1) * y := mul_le_mul_of_nonneg_left hxy (pow_nonneg hy _)
    _ = y ^ A.card := by rw [← pow_succ, hAcard]

/-- The total weight of the connected sets through `v`, the bound needed in Eq. (66). -/
theorem sum_connThrough_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hxy : x * (1 + y) ^ d ≤ y) (F : Finset α) (v : α) :
    ∑ S ∈ connThrough G F v, x ^ S.card ≤ y := by
  classical
  have h := sum_rooted_le hdeg hx hy hxy F {v}
  rw [card_singleton, pow_one] at h
  refine (sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun _ _ _ => pow_nonneg hx _).trans h
  obtain ⟨hSF, hvS, hSc⟩ := mem_connThrough.mp hS
  exact mem_filter.mpr ⟨mem_powerset.mpr hSF, rooted_of_connected hvS hSc⟩

/-! ### Lemma 3 -/

omit [Fintype α] in
/-- Iterating a one-vertex comparison, as before Eq. (65). -/
theorem pow_mul_le_of_erase {Z : Finset α → ℝ} {q : ℝ} (hq : 0 ≤ q) {E D : Finset α} (hD : D ⊆ E)
    (h : ∀ F ⊆ E, ∀ v ∈ F, q * Z (F.erase v) ≤ Z F) : q ^ (E \ D).card * Z D ≤ Z E := by
  have key : ∀ X : Finset α, X ⊆ E \ D → q ^ X.card * Z D ≤ Z (D ∪ X) := by
    intro X
    induction X using Finset.induction_on with
    | empty => intro _; simp
    | insert v X hv ih =>
      intro hX
      obtain ⟨hvE, hXE⟩ := insert_subset_iff.mp hX
      obtain ⟨hvE, hvD⟩ := mem_sdiff.mp hvE
      have h1 : (D ∪ insert v X).erase v = D ∪ X := by
        rw [union_insert, erase_insert]
        simp [hvD, hv]
      have h2 := h (D ∪ insert v X)
        (union_subset hD (hX.trans sdiff_subset)) v (by simp)
      rw [h1] at h2
      calc q ^ (insert v X).card * Z D = q * (q ^ X.card * Z D) := by
            rw [card_insert_of_notMem hv, pow_succ']; ring
        _ ≤ q * Z (D ∪ X) := mul_le_mul_of_nonneg_left (ih hXE) hq
        _ ≤ _ := h2
  have := key (E \ D) (Subset.refl _)
  rwa [union_sdiff_of_subset hD] at this

/-- The two halves of Lemma 3, by induction on the vertex set. -/
theorem polymerSum_pos_and {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) {a : Finset α → ℝ}
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / (1000 * d)) (ha : ∀ S, |a S| ≤ lam ^ S.card)
    (F : Finset α) : 0 < polymerSum G a F ∧
      ∀ v ∈ F, (1 - 1 / (2 * d)) * polymerSum G a (F.erase v) ≤ polymerSum G a F := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hld : lam * d ≤ 1 / 1000 := by
    calc lam * d ≤ 1 / (1000 * d) * d := mul_le_mul_of_nonneg_right h1 hd0.le
      _ = 1 / 1000 := by field_simp
  set r : ℝ := 1 / (2 * d) with hr
  have hrd : r * d = 1 / 2 := by rw [hr]; field_simp
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / 4 := by nlinarith
  -- deleting `N[S]` costs a factor `4 ^ |S|`
  have hq : (1 / 4 : ℝ) ≤ (1 - r) ^ (d + 1) := by
    have h := one_add_mul_le_pow (a := -r) (by linarith) (d + 1)
    push_cast at h
    rw [← sub_eq_add_neg] at h
    nlinarith
  -- the hypothesis of `sum_connThrough_le` with `x = 4 λ`, `y = 8 λ`
  have hy : (1 + 8 * lam) ^ d ≤ 2 := by
    have h2 : (1 / 2 : ℝ) ≤ (1 - 8 * lam) ^ d := by
      have h := one_add_mul_le_pow (a := -(8 * lam)) (by nlinarith) d
      rw [← sub_eq_add_neg] at h
      nlinarith
    have h3 : (1 + 8 * lam) ^ d * (1 - 8 * lam) ^ d ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by nlinarith) (by nlinarith [sq_nonneg lam])
    have h4 : 0 ≤ (1 + 8 * lam) ^ d := by positivity
    nlinarith
  induction F using Finset.strongInduction with
  | H F ih =>
  have main : ∀ v ∈ F, 0 < polymerSum G a (F.erase v) ∧
      (1 - r) * polymerSum G a (F.erase v) ≤ polymerSum G a F := by
    intro v hv
    set E := F.erase v with hE
    have hEF : E ⊂ F := erase_ssubset hv
    have hE0 : 0 < polymerSum G a E := (ih E hEF).1
    refine ⟨hE0, ?_⟩
    have hterm : ∀ S ∈ connThrough G F v,
        |a S * polymerSum G a (F \ closedNbhd G S)| ≤ (4 * lam) ^ S.card * polymerSum G a E := by
      intro S hS
      obtain ⟨_, hvS, _⟩ := mem_connThrough.mp hS
      have hDE : F \ closedNbhd G S ⊆ E := by
        intro x hx
        obtain ⟨hxF, hxN⟩ := mem_sdiff.mp hx
        exact mem_erase.mpr ⟨fun h => hxN (mem_closedNbhd.mpr ⟨v, hvS, Or.inl h⟩), hxF⟩
      have hD0 : 0 < polymerSum G a (F \ closedNbhd G S) :=
        (ih _ (hDE.trans_ssubset hEF)).1
      have hchain := pow_mul_le_of_erase (Z := polymerSum G a) (q := 1 - r) (by linarith) hDE
        fun F' hF' w hw => (ih F' (hF'.trans_ssubset hEF)).2 w hw
      have hcard : (E \ (F \ closedNbhd G S)).card ≤ (d + 1) * S.card := by
        refine (card_le_card fun x hx => ?_).trans
          ((card_closedNbhd_le hdeg S).trans_eq (mul_comm _ _))
        obtain ⟨hxE, hxD⟩ := mem_sdiff.mp hx
        by_contra hxN
        exact hxD (mem_sdiff.mpr ⟨(erase_subset _ _) hxE, hxN⟩)
      have hpow : (1 / 4 : ℝ) ^ S.card ≤ (1 - r) ^ (E \ (F \ closedNbhd G S)).card := by
        calc (1 / 4 : ℝ) ^ S.card ≤ ((1 - r) ^ (d + 1)) ^ S.card :=
              pow_le_pow_left₀ (by norm_num) hq _
          _ = (1 - r) ^ ((d + 1) * S.card) := (pow_mul _ _ _).symm
          _ ≤ _ := pow_le_pow_of_le_one (by linarith) (by linarith) hcard
      have h5 : polymerSum G a (F \ closedNbhd G S) ≤ 4 ^ S.card * polymerSum G a E := by
        have h6 : (1 / 4 : ℝ) ^ S.card * polymerSum G a (F \ closedNbhd G S) ≤ polymerSum G a E :=
          (mul_le_mul_of_nonneg_right hpow hD0.le).trans hchain
        have h7 : (4 : ℝ) ^ S.card * (1 / 4) ^ S.card = 1 := by rw [← mul_pow]; norm_num
        calc polymerSum G a (F \ closedNbhd G S)
            = 4 ^ S.card * ((1 / 4) ^ S.card * polymerSum G a (F \ closedNbhd G S)) := by
              rw [← mul_assoc, h7, one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
      rw [abs_mul, abs_of_pos hD0, mul_pow]
      calc |a S| * polymerSum G a (F \ closedNbhd G S)
          ≤ lam ^ S.card * (4 ^ S.card * polymerSum G a E) :=
            mul_le_mul (ha S) h5 hD0.le (by positivity)
        _ = _ := by ring
    have hsum : |∑ S ∈ connThrough G F v, a S * polymerSum G a (F \ closedNbhd G S)| ≤
        r * polymerSum G a E := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ hE0.le
      refine (sum_connThrough_le hdeg (x := 4 * lam) (y := 8 * lam) (by positivity) (by positivity)
        (by nlinarith) F v).trans ?_
      nlinarith
    rw [polymerSum_rec a F v, ← hE]
    have := (abs_le.mp hsum).1
    linarith
  refine ⟨?_, fun v hv => (main v hv).2⟩
  rcases F.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · rw [polymerSum_empty]; exact one_pos
  · obtain ⟨h2, h3⟩ := main v hv
    exact lt_of_lt_of_le (mul_pos (by linarith) h2) h3

variable (G)

/-- **Lemma 3.** `Z(F) ≥ (1 - 1/(2d)) Z(F \ v)` and `Z(F) > 0`, Eq. (63). -/
theorem polymerSum_pos {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) {a : Finset α → ℝ}
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / (1000 * d)) (ha : ∀ S, |a S| ≤ lam ^ S.card)
    (F : Finset α) {v : α} (hv : v ∈ F) :
    (1 - 1 / (2 * d)) * polymerSum G a (F.erase v) ≤ polymerSum G a F ∧ 0 < polymerSum G a F :=
  ⟨(polymerSum_pos_and hd hdeg h0 h1 ha F).2 v hv, (polymerSum_pos_and hd hdeg h0 h1 ha F).1⟩

/-- Positivity in Lemma 3 for every vertex set, the empty one included. -/
theorem polymerSum_pos' {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) {a : Finset α → ℝ}
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / (1000 * d)) (ha : ∀ S, |a S| ≤ lam ^ S.card)
    (F : Finset α) : 0 < polymerSum G a F :=
  (polymerSum_pos_and hd hdeg h0 h1 ha F).1

/-! ### Matrix consequence, Eq. (67) -/

/-- The coefficient of a retained collection `P` after Eq. (67): the retained powers of `λ` times
`Z`, with `a_S = -λ^|S|`, on the vertices that are neither in `⋃ P` nor adjacent to it. -/
def polymerCoef (lam : ℝ) (F : Finset α) (P : Finset (Finset α)) : ℝ :=
  (∏ S ∈ P, lam ^ S.card) *
    polymerSum G (fun S => -lam ^ S.card) (F \ closedNbhd G (P.biUnion id))

/-- The coefficients of the expansion are positive, by Lemma 3. -/
theorem polymerCoef_pos {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) {lam : ℝ} (h0 : 0 < lam)
    (h1 : lam ≤ 1 / (1000 * d)) (F : Finset α) (P : Finset (Finset α)) :
    0 < polymerCoef G lam F P := by
  refine mul_pos (prod_pos fun S _ => pow_pos h0 _)
    (polymerSum_pos' G hd hdeg h0 h1 (fun S => ?_) _)
  rw [abs_neg, abs_of_pos (pow_pos h0 _)]

/-- **Eq. (67), expanded.** The sum over compatible collections of `∏ y_S` is the combination, with
the coefficients `polymerCoef`, of the products of `1 + λ^{-|S|} y_S` over such collections. -/
theorem polymer_expansion {R : Type*} [CommRing R] [Algebra ℝ R] {lam : ℝ} (h0 : lam ≠ 0)
    (y : Finset α → R) (F : Finset α) :
    ∑ P ∈ polymers G F, ∏ S ∈ P, y S =
      ∑ P ∈ polymers G F, polymerCoef G lam F P • ∏ S ∈ P, (1 + (lam ^ S.card)⁻¹ • y S) := by
  classical
  have hy : ∀ S, y S = lam ^ S.card • (1 + (lam ^ S.card)⁻¹ • y S) +
      algebraMap ℝ R (-lam ^ S.card) := by
    intro S
    rw [smul_add, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ h0), one_smul, map_neg,
      Algebra.algebraMap_eq_smul_one]
    abel
  calc ∑ P ∈ polymers G F, ∏ S ∈ P, y S
      = ∑ P ∈ polymers G F, ∑ Q ∈ P.powerset,
          (∏ S ∈ Q, lam ^ S.card • (1 + (lam ^ S.card)⁻¹ • y S)) *
            ∏ S ∈ P \ Q, algebraMap ℝ R (-lam ^ S.card) := by
        refine sum_congr rfl fun P _ => ?_
        rw [← prod_add]
        exact prod_congr rfl fun S _ => hy S
    _ = ∑ Q ∈ polymers G F, ∑ P ∈ polymers G F with Q ⊆ P,
          (∏ S ∈ Q, lam ^ S.card • (1 + (lam ^ S.card)⁻¹ • y S)) *
            ∏ S ∈ P \ Q, algebraMap ℝ R (-lam ^ S.card) := by
        refine sum_comm' fun P Q => ?_
        rw [mem_powerset, mem_filter]
        constructor
        · rintro ⟨hP, hQ⟩
          have := mem_polymers.mp hP
          exact ⟨⟨hP, hQ⟩, mem_polymers.mpr ⟨fun S hS => this.1 S (hQ hS), this.2.mono hQ⟩⟩
        · rintro ⟨h, _⟩
          exact h
    _ = _ := by
        refine sum_congr rfl fun Q hQ => ?_
        rw [sum_polymers_superset hQ, polymerCoef, polymerSum_eq, mul_sum, sum_smul]
        refine sum_congr rfl fun T hT => ?_
        rw [union_sdiff_cancel_left (disjoint_of_mem_polymers hT), prod_smul, ← map_prod,
          mul_comm, ← Algebra.smul_def, smul_smul, mul_comm]

end Recursion

end GibbsDepth
