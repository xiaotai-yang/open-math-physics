import Gibbs.Marked.Batch

/-! # Connected boxes survive an arbitrary separation intact -/
noncomputable section
open Finset Gibbs.Mask Gibbs.Dilute Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical
namespace Gibbs.Marked
variable {d r R k b : ℕ} {Λ X Y U T : Region d} {D V : Interaction d}
  {A B : Op (Bits Λ)} {J δ t : ℝ} {I : Finset (Region d)} {box : Region d → Region d}

abbrev space (d k : ℕ) := Polymer.grid (id : Site d → Site d) k

lemma reach (c : IsCube X) (p : 1 ≤ k) (q : Closed (space d k) X T)
    {x y : Site d} (a : x ∈ T) (u : x ∈ X) (v : y ∈ X)
    {n : ℕ} (l : Near n x y) : y ∈ T := by
  obtain ⟨z,w,rfl⟩ := c
  induction n generalizing x with
  | zero =>
    suffices y = x by rwa [this]
    funext i; have := l i; omega
  | succ n ih =>
    let h : Site d := fun i => max (x i - 1) (min (y i) (x i+1))
    have b : h ∈ cube z w := by
      apply mem_cube.mpr
      intro i
      have := mem_cube.mp u i
      have := mem_cube.mp v i
      unfold h;omega
    have e : Near k x h := by intro i;unfold h;omega
    exact ih (q _ a _ b e) (by intro i;have := l i;unfold h;omega) b

lemma cube_linked (c : IsCube X) (p : 1 ≤ k) : Linked (space d k) X := by
  refine ⟨c.nonempty,?_⟩
  rintro T u ⟨x,a⟩ q y v
  obtain ⟨n,g⟩ := exists_near x y
  exact reach c p q a (u a) v g

lemma small_linked (h : Small X k) (n : X.Nonempty) : Linked (space d k) X := by
  refine ⟨n,?_⟩
  rintro T u ⟨x,a⟩ q y v
  exact q _ a _ v (h _ (u a) _ v)

lemma only_one (h : Linked (space d k) T) (g : Remote (space d k) X Y)
    (s : T ⊆ X ∪ Y) : T ⊆ X ∨ T ⊆ Y := by
  by_cases t : (T ∩ X).Nonempty
  · exact Or.inl (h.sub (g.closed.shrink s) t)
  · exact Or.inr fun z i => (mem_union.mp (s i)).resolve_left
      fun a => t ⟨z,mem_inter.mpr ⟨i,a⟩⟩

lemma batch_split (h : ∀ U ∈ I, Linked (space d k) (box U))
    (g : Remote (space d k) X Y) (Λ : Region d) (D : Interaction d) :
    batch Λ D I box (X ∪ Y) = batch Λ D I box X + batch Λ D I box Y := by
  have j : eligible I box (X ∪ Y) = eligible I box X ∪ eligible I box Y := by
    ext U
    simp only [eligible,mem_union,mem_filter]
    refine ⟨fun ⟨i,s⟩ => ?_,?_⟩
    · exact (only_one (h _ i) g s).imp (fun e => ⟨i,e⟩) (fun e => ⟨i,e⟩)
    · rintro (⟨a,b⟩|⟨a,b⟩)
      · exact ⟨a,b.trans subset_union_left⟩
      · exact ⟨a,b.trans subset_union_right⟩
  have u : Disjoint (eligible I box X) (eligible I box Y) := by
    refine disjoint_left.mpr fun U i v => ?_
    obtain ⟨x,a⟩ := (h _ (mem_filter.mp i).1).1
    exact disjoint_left.mp g.disjoint ((mem_filter.mp i).2 a) ((mem_filter.mp v).2 a)
  rw [batch,j,sum_union u]
  rfl


end Gibbs.Marked
