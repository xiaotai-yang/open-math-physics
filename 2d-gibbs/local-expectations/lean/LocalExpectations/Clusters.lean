import LocalExpectations.LocalRules
import LocalExpectations.ConvertInput
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Observables on distant sites, and clusters of sites

A query asks for the mean of an observable on `k` sites, which can be far apart. The local rules give means
of matrix units for sets of sites of diameter at most `D`, and means over two sets at a distance of more
than `D / k` factorize.

* `observable_eq_sum`: an observable is a sum of matrix units on its sites.
* `Cluster.near D x` is the relation "at a distance of at most `D / k`" for the sites `x 0, …, x (k - 1)`.
  The clusters are the connected components of this relation, `Cluster.Is`. A cluster has diameter at most
  `D` (`Cluster.Is.dist_le`), and different clusters are at a distance of more than `D / k`
  (`Cluster.Is.lt_dist`).
* `Cluster.norm_mean_sub_prod_le`: the mean of a matrix unit is the product of the means over the clusters,
  up to `2^k η`.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator

namespace LocalExpectations

variable {L k : ℕ} [NeZero L] {x : Fin k → Site L}

/-! ### An observable as a sum of matrix units -/

/-- The word with the letter `α i` at the site `x i`, for `i ∈ g`, and the letter zero at the other sites.
-/
def place (g : Finset (Fin k)) (x : Fin k → Site L) (α : Fin k → Fin 2) : Word (Site L) 2 :=
  open Classical in fun y => if h : ∃ i, i ∈ g ∧ x i = y then α h.choose else 0

omit [NeZero L] in
theorem place_apply {g : Finset (Fin k)} (hx : Set.InjOn x g) (α : Fin k → Fin 2) {i : Fin k} (hi : i ∈ g) :
    place g x α (x i) = α i := by
  have h : ∃ j, j ∈ g ∧ x j = x i := ⟨i, hi, rfl⟩
  rw [place, dif_pos h]
  exact congrArg α (hx h.choose_spec.1 hi h.choose_spec.2)

theorem matrixUnit_congr {S : Finset (Site L)} {a b a' b' : Word (Site L) 2} (ha : ∀ y ∈ S, a y = a' y)
    (hb : ∀ y ∈ S, b y = b' y) : matrixUnit S a b = matrixUnit S a' b' := by
  ext u v
  rw [matrixUnit_apply, matrixUnit_apply]
  exact if_congr (and_congr (forall₂_congr fun y hy => by rw [ha y hy, hb y hy]) Iff.rfl) rfl rfl

/-- **An observable is a sum of matrix units** on its sites. -/
theorem observable_eq_sum (hx : Function.Injective x) (A : Op (Fin k) 2) :
    observable x A = ∑ α, ∑ β, A α β • matrixUnit (univ.image x) (place univ x α) (place univ x β) := by
  ext u v
  rw [observable, Matrix.of_apply, Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, matrixUnit_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hmem {y : Site L} : y ∉ univ.image x ↔ y ∉ Set.range x := by simp
  have hword (u : Word (Site L) 2) (α : Fin k → Fin 2) (h : ∀ y ∈ univ.image x, u y = place univ x α y) :
      α = fun i => u (x i) := funext fun i => by
    rw [h _ (mem_image_of_mem x (mem_univ i)), place_apply hx.injOn α (mem_univ i)]
  have hword' (u : Word (Site L) 2) : ∀ y ∈ univ.image x, u y = place univ x (fun i => u (x i)) y :=
      fun y hy => by
    obtain ⟨i, -, rfl⟩ := mem_image.mp hy
    rw [place_apply hx.injOn _ (mem_univ i)]
  rw [sum_eq_single fun i => u (x i)]
  · rw [sum_eq_single fun i => v (x i)]
    · by_cases h : ∀ y, y ∉ Set.range x → u y = v y
      · rw [if_pos h, if_pos ⟨fun y hy => ⟨hword' u y hy, hword' v y hy⟩, fun y hy => h y (hmem.mp hy)⟩]
      · rw [if_neg h, if_neg fun h' => h fun y hy => h'.2 y (hmem.mpr hy)]
    · exact fun β _ hβ => if_neg fun h => hβ (hword v β fun y hy => (h.1 y hy).2)
    · exact fun h => absurd (mem_univ _) h
  · exact fun α _ hα => sum_eq_zero fun β _ => if_neg fun h => hα (hword u α fun y hy => (h.1 y hy).1)
  · exact fun h => absurd (mem_univ _) h

/-! ### Clusters of sites -/

namespace Cluster

/-- The graph on the indices for the relation `c`. -/
def graph (c : Fin k × Fin k → Bool) : SimpleGraph (Fin k) := SimpleGraph.fromRel fun i j => c (i, j) = true

/-- The cluster of an index: all indices that are connected with it. -/
def of (c : Fin k × Fin k → Bool) (i : Fin k) : Finset (Fin k) :=
  open Classical in univ.filter fun j => (graph c).Reachable i j

/-- `g` is a cluster for the relation `c`. -/
def Is (c : Fin k × Fin k → Bool) (g : Finset (Fin k)) : Prop := ∃ i, g = of c i

/-- The relation "at a distance of at most `D / k`". -/
def near (D : ℕ) (x : Fin k → Site L) : Fin k × Fin k → Bool := fun q =>
  decide (k * Site.dist (x q.1) (x q.2) ≤ D)

variable {c : Fin k × Fin k → Bool} {g g' : Finset (Fin k)} {i j : Fin k} {D : ℕ}

theorem mem_of : j ∈ of c i ↔ (graph c).Reachable i j := by
  classical
  rw [of, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ j, h⟩⟩

theorem self_mem (c : Fin k × Fin k → Bool) (i : Fin k) : i ∈ of c i :=
    mem_of.mpr (SimpleGraph.Reachable.refl i)

theorem Is.nonempty (h : Is c g) : g.Nonempty := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨i, self_mem c i⟩

theorem Is.eq_of (h : Is c g) (hi : i ∈ g) : g = of c i := by
  obtain ⟨j, rfl⟩ := h
  ext l
  rw [mem_of] at hi
  rw [mem_of, mem_of]
  exact ⟨fun h => hi.symm.trans h, fun h => hi.trans h⟩

omit [NeZero L] in
theorem dist_le_of_adj (h : (graph (near D x)).Adj i j) : k * Site.dist (x i) (x j) ≤ D := by
  rw [graph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · exact of_decide_eq_true h
  · rw [Site.dist_comm]
    exact of_decide_eq_true h

omit [NeZero L] in
/-- **A cluster has diameter at most `D`.** -/
theorem Is.dist_le (h : Is (near D x) g) (hi : i ∈ g) (hj : j ∈ g) : Site.dist (x i) (x j) ≤ D := by
  rw [h.eq_of hi, mem_of] at hj
  obtain ⟨p, hp⟩ := hj.exists_isPath
  have h1 : p.length < k := by simpa using hp.length_lt
  have h2 : ∀ {i j : Fin k} (p : (graph (near D x)).Walk i j), k * Site.dist (x i) (x j) ≤ p.length * D := by
    intro _ _ p
    induction p with
    | nil => rw [Site.dist_self]; simp
    | @cons i l j hadj p ih =>
      rw [SimpleGraph.Walk.length_cons]
      have h3 := Nat.mul_le_mul_left k (Site.dist_triangle (x i) (x l) (x j))
      have h4 := dist_le_of_adj hadj
      nlinarith
  have h3 := (h2 p).trans (Nat.mul_le_mul_right D h1.le)
  exact Nat.le_of_mul_le_mul_left h3 i.pos

omit [NeZero L] in
/-- Different clusters are at a distance of more than `D / k`. -/
theorem Is.lt_dist (h : Is (near D x) g) (h' : Is (near D x) g') (hne : g ≠ g') (hi : i ∈ g) (hj : j ∈ g') :
    D < k * Site.dist (x i) (x j) := by
  by_contra h1
  refine hne ?_
  rw [h.eq_of hi, h'.eq_of hj]
  have h2 : (graph (near D x)).Reachable i j := by
    rcases eq_or_ne i j with rfl | hij
    · exact SimpleGraph.Reachable.refl i
    · refine SimpleGraph.Adj.reachable ?_
      rw [graph, SimpleGraph.fromRel_adj]
      exact ⟨hij, Or.inl (decide_eq_true (not_lt.mp h1))⟩
  ext l
  rw [mem_of, mem_of]
  exact ⟨fun h => h2.symm.trans h, fun h => h2.trans h⟩

theorem Is.disjoint (h : Is c g) (h' : Is c g') (hne : g ≠ g') : Disjoint g g' :=
  Finset.disjoint_left.mpr fun _ hi hi' => hne ((h.eq_of hi).trans (h'.eq_of hi').symm)

open scoped Classical in
/-- **The mean of a matrix unit is nearly the product over the clusters.** -/
theorem norm_mean_sub_prod_le {mean : Op (Site L) 2 → ℂ} {η : ℝ} (h1 : mean 1 = 1) (hn : ∀ O, ‖mean O‖ ≤ ‖O‖)
    (hη : 0 ≤ η)
    (hsplit : ∀ S T : Finset (Site L), #S + #T ≤ k → (∀ y ∈ S, ∀ z ∈ T, D < k * Site.dist y z) →
      ∀ a b, ‖mean (matrixUnit (S ∪ T) a b) - mean (matrixUnit S a b) * mean (matrixUnit T a b)‖ ≤ η)
    (x : Fin k → Site L) (a b : Word (Site L) 2) :
    ‖mean (matrixUnit (univ.image x) a b) -
      ∏ g ∈ univ.filter (Is (near D x)), mean (matrixUnit (g.image x) a b)‖ ≤ 2 ^ k * η := by
  have key : ∀ 𝒬 : Finset (Finset (Fin k)), (∀ g ∈ 𝒬, Is (near D x) g) →
      ‖mean (matrixUnit ((𝒬.biUnion id).image x) a b) - ∏ g ∈ 𝒬,
      mean (matrixUnit (g.image x) a b)‖ ≤ #𝒬 * η := by
    intro 𝒬
    induction 𝒬 using Finset.induction_on with
    | empty =>
      intro _
      rw [biUnion_empty, image_empty, matrixUnit_empty, h1, prod_empty, sub_self, norm_zero, card_empty,
          Nat.cast_zero,
        zero_mul]
    | insert g 𝒬 hg ih =>
      intro h
      have hgc := h g (mem_insert_self g 𝒬)
      have h𝒬 := fun g' hg' => h g' (mem_insert_of_mem hg')
      have hdisj : Disjoint g (𝒬.biUnion id) := (disjoint_biUnion_right _ _ _).mpr fun g' hg' =>
        hgc.disjoint (h𝒬 g' hg') fun e => hg (e ▸ hg')
      rw [biUnion_insert, id, image_union, prod_insert hg, card_insert_of_notMem hg]
      have h2 := hsplit (g.image x) ((𝒬.biUnion id).image x) (by
        calc _ ≤ #g + #(𝒬.biUnion id) := Nat.add_le_add card_image_le card_image_le
          _ = #(g ∪ 𝒬.biUnion id) := (card_union_of_disjoint hdisj).symm
          _ ≤ k := (card_le_univ _).trans_eq (Fintype.card_fin k)) (fun y hy z hz => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
        obtain ⟨g', hg', hj⟩ := mem_biUnion.mp hj
        exact hgc.lt_dist (h𝒬 g' hg') (fun e => hg (e ▸ hg')) hi hj) a b
      have h3 := ih h𝒬
      set m₁ := mean (matrixUnit (g.image x) a b)
      set m₂ := mean (matrixUnit ((𝒬.biUnion id).image x) a b)
      set P := ∏ g ∈ 𝒬, mean (matrixUnit (g.image x) a b)
      have h4 : ‖m₁‖ ≤ 1 := (hn _).trans (norm_matrixUnit_le _ _ _)
      calc _ = ‖(mean (matrixUnit (g.image x ∪ (𝒬.biUnion id).image x) a b) - m₁ * m₂) + m₁ * (m₂ - P)‖ := by
            congr 1; ring
        _ ≤ η + 1 * (#𝒬 * η) := (norm_add_le _ _).trans (add_le_add h2 (by
            rw [norm_mul]
            exact mul_le_mul h4 h3 (norm_nonneg _) zero_le_one))
        _ = ((#𝒬 + 1 : ℕ) : ℝ) * η := by push_cast; ring
  have h2 := key (univ.filter (Is (near D x))) fun g hg => (mem_filter.mp hg).2
  have h3 : (univ.filter (Is (near D x))).biUnion id = univ := by
    ext i
    refine ⟨fun _ => mem_univ i, fun _ => mem_biUnion.mpr
        ⟨of (near D x) i, mem_filter.mpr ⟨mem_univ _, i, rfl⟩, ?_⟩⟩
    exact self_mem _ i
  rw [h3] at h2
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ hη)
  have h4 : #(univ.filter (Is (near D x))) ≤ 2 ^ k := by
    calc _ ≤ #(univ : Finset (Finset (Fin k))) := card_filter_le _ _
      _ = 2 ^ k := by rw [card_univ, Fintype.card_finset, Fintype.card_fin]
  exact_mod_cast h4

end Cluster

end LocalExpectations
