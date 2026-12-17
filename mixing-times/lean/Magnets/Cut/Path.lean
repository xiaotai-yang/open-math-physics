import Magnets.Cut.Flip

/-! # Restoring the bonds across a cut with a common strength -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Filter Topology
variable {Λ S T : Region 2} {x y z w : Λ} {A B C : Op (Bits Λ)} {s : Site 2 → ℝ}
  {u v r t : ℝ} {D : Energy (Bits Λ)} {R : ℕ} {J : ℝ}
  {p q : Direction} {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
open Ward
open Interpolate
variable {H W : Op (Bits Λ)} {K δ b m : ℝ}
variable {n N c : ℕ} {a : Aligned D R J E j s}

def weaken (j : Edge 2 → ℝ) (S : Region 2) (r : ℝ) (e : Edge 2) :=
  if cut S e then r * j e else j e

def path (Λ : Region 2) (E : Finset (Edge 2)) (j : Edge 2 → ℝ) (S : Region 2) (r : ℝ) :=
  Energy.ofHermitian (total Λ (exchange E (uniformBond (weaken j S r))))
    (exchange_herm _ _).total

lemma path_eq (Λ : Region 2) (E : Finset (Edge 2)) (j : Edge 2 → ℝ) (S : Region 2) (r : ℝ) :
    (path Λ E j S r).mat = total Λ (exchange E (uniformBond (weaken j S r))) :=
  Energy.ofHermitian_mat _ _

lemma Aligned.along (p : Aligned D R J E j s) (S : Region 2) (h : r ∈ Set.Icc (0:ℝ) 1) :
    Aligned (Lee.path Λ E j S r) R J E (weaken j S r) s where
  nonneg := p.nonneg
  inside := p.inside
  short := p.short
  bound e m := by
    rw [weaken]
    split
    · rw [abs_mul,abs_of_nonneg h.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) h.2).trans (p.bound e m)
    exact p.bound e m
  total_eq := path_eq _ _ _ _ _
  signs := p.signs
  diff := p.diff
  ferro e m := by
    rw [weaken]
    split
    · rw [abs_mul,abs_of_nonneg h.1]
      linarith only [congrArg (r*·) (p.ferro e m)]
    exact p.ferro e m

lemma Aligned.end_mat (p : Aligned D R J E j s) (S : Region 2) :
    (path Λ E j S 1).mat = D.mat := by
  have e : weaken j S 1 = j := by funext i;simp [weaken]
  rw [path_eq,e,p.total_eq]

lemma Aligned.start (p : Aligned D R J E j s) (i : x.val ∈ S) (l : y.val ∉ S)
    (w : t ∈ Set.Icc (0:ℝ) 1) : corr (path Λ E j S 0) s x y t = 0 :=
  (p.along S (r:=0) (by simp)).disconnected
    (fun e _ (u : cut S e) => by simp [weaken,u]) i l w

lemma corr_same {F : Energy (Bits Λ)} (h : F.mat = D.mat)
    (s : Site 2 → ℝ) (x y : Λ) (t : ℝ) : corr F s x y t = corr D s x y t := by
  apply neg_injective
  rw [← corr_read,← corr_read,h]

end Magnets.Lee
