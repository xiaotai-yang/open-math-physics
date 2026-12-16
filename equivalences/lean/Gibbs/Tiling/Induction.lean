import Gibbs.Tiling.Packing

/-! # Adding one scale reduces the uncovered fraction uniformly -/
noncomputable section
open Finset
namespace Gibbs.Tiling
variable {r s n t l h N R q a b m L w : ℕ} {Λ I W S D U V Z : Region 2}
  {x y z o : Site 2} {p c ε δ : ℝ}
open Screen Pieces Response Density
variable {A : ℕ} {G : Site 2 → Prop} {l₀ l₁ : List (Region 2)}
lemma smaller (k : V ⊆ W) (e : L ≤ n) (h : Thin W a n) : Thin V a L := by
  intro z i u v
  exact (card_le_card (inter_subset_inter k (Subset.refl _))).trans (h z i u (v.trans e))

theorem Uniform.next (t : Uniform a b r N L p) (z : 0 < p) :
    ∃ n, Uniform a b r N n (p*ratio b) := by
  let m := b*L + 2*r
  obtain ⟨n,h,-,k,f⟩ := scale b (N+L+r) m z
  have l : L ≤ n := by omega
  refine ⟨n,?_⟩
  intro U W G c y g
  obtain ⟨o,v⟩ := f W
  obtain ⟨d,u,e,q⟩ := grid k (by omega : r ≤ n) (by omega : N ≤ n) c y g b o
  have j : rest W n m (period b n) o ⊆ W := sdiff_subset
  obtain ⟨l',a',s,D,x,w,o'⟩ := t (smaller j l c) (j.trans y) (fun i z => g i (j z))
  have i : Apart (b*L) (cover l') (cover d) := fun _ f _ v => margins
    (show b*L + 2*r ≤ m from le_rfl) _ (s f) _ (e v)
  obtain ⟨h₁,h₂⟩ := leftover x w v
  refine ⟨l' ++ d,join a' u l i,?_,_,h₁,h₂,covers_join q o'⟩
  rw [support_append]
  exact union_subset (s.trans (extend j)) (e.trans (extend hit_subset))

lemma rounds (a b r N k : ℕ) : ∃ L, Uniform a b r N L (ratio b ^ k) := by
  induction k with
  | zero => exact ⟨0,by rw [pow_zero];exact empty a b r N⟩
  | succ k ih =>
    obtain ⟨L,v⟩ := ih
    rw [pow_succ]
    exact v.next (pow_pos (ratio_pos _) _)

end Gibbs.Tiling
