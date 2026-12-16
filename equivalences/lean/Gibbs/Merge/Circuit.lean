import Gibbs.Merge.Walk

/-! # Join the tours by an out-and-back step -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open scoped Classical
namespace Gibbs.Merge
variable {α : Type} [DecidableEq α] {d b k n m : ℕ} {loc : α → Site d}
  {x y : α} {S T A B C : Finset α} {P Q : Finset (Finset α)} {X Y : Region d}
variable {K : Site d → Site d → ℝ} {z : Site d} {l t : List α} {u : ℝ}

variable {v a : ℝ} {w : α}

lemma Circuit.branch (i : Circuit loc K A x (u^2)) (j : Circuit loc K B y (v^2))
    (o : w ∈ A) (e : 0 ≤ a) (l : a ≤ K (loc w) (loc y)) (r : a ≤ K (loc y) (loc w)) :
    Circuit loc K (A ∪ B) x ((u*v*a)^2) := by
  obtain ⟨L,hL,sL,cL⟩ := i
  obtain ⟨T,hT,sT,cT⟩ := j
  let t := y::(T ++ [w])
  have h : stop loc (loc w) t = loc w := by simp [t,stop,stop_append]
  obtain ⟨V,H,U,C⟩ := splice_at (K := K) h (show w ∈ insert x L.toFinset by rwa [sL])
  refine ⟨V,H.trans hL,?_,?_⟩
  · rw [U,sL,← sT]
    ext z
    simp [t]
    grind
  · rw [C]
    simp only [t,cost,cost_append,hT,mul_one]
    rw [show (u*v*a)^2 = u^2*(a*(v^2*a)) by ring]
    exact mul_le_mul cL (mul_le_mul l (mul_le_mul cT r e ((sq_nonneg _).trans cT))
      (by positivity) (e.trans l)) (by positivity) ((sq_nonneg _).trans cL)

lemma Circuit.both (i : ∀ x ∈ A, Circuit loc K A x (u^2))
    (j : ∀ y ∈ B, Circuit loc K B y (v^2))
    (o : x ∈ A) (p : y ∈ B) (e : 0 ≤ a)
    (l : a ≤ K (loc x) (loc y)) (r : a ≤ K (loc y) (loc x)) :
    ∀ w ∈ A ∪ B, Circuit loc K (A ∪ B) w ((u*v*a)^2) := by
  intro w t
  rcases mem_union.mp t with s|s
  · exact (i _ s).branch (j _ p) o e l r
  · rw [union_comm,mul_comm u]
    exact (j _ s).branch (i _ o) p e r l

lemma Circuit.shrink (h : Circuit loc K A x u) (h' : v ≤ u) : Circuit loc K A x v := by
  obtain ⟨l,a,b,c⟩ := h
  exact ⟨l,a,b,h'.trans c⟩


end Gibbs.Merge
