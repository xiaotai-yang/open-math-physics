import Magnets.Cut.Compare

/-!
# Independent sign reversal on a disconnected region

There is no need to diagonalize the two components. The correlation
and its negative are both nonnegative by Rayleigh.
-/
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

def flip (s : Site 2 → ℝ) (S : Region 2) (x : Site 2) := if x ∈ S then -s x else s x
def cut (S : Region 2) (e : Edge 2) := ¬ (e.1 ∈ S ↔ e.2 ∈ S)
instance (S : Region 2) (e : Edge 2) : Decidable (cut S e) :=
  inferInstanceAs (Decidable (¬ (e.1 ∈ S ↔ e.2 ∈ S)))

lemma Aligned.relabel (p : Aligned D R J E j s)
    (h : ∀ e ∈ E, cut S e → j e = 0) : Aligned D R J E j (flip s S) where
  toIsotropic := p.toIsotropic
  signs i := by unfold flip;split;exact (p.signs i).flip;exact p.signs i
  diff := p.diff
  ferro e m := by
    by_cases u : cut S e
    · simp [h _ m u]
    have q : e.1 ∈ S ↔ e.2 ∈ S := not_not.mp u
    rw [flip,flip,if_congr q rfl rfl]
    split
    · rw [mul_neg,mul_neg,neg_mul,neg_neg];exact p.ferro _ m
    exact p.ferro _ m

theorem Aligned.disconnected (p : Aligned D R J E j s)
    (h : ∀ e ∈ E, cut S e → j e = 0) (i : x.val ∈ S) (l : y.val ∉ S)
    (w : t ∈ Set.Icc (0:ℝ) 1) : corr D s x y t = 0 := by
  have q := p.relabel h
  have k := q.corr_spin x y t
  rw [flip,flip,if_pos i,if_neg l,neg_mul,neg_mul,← p.corr_spin] at k
  linarith only [k,p.corr_pos x y w,q.corr_pos x y w]

end Magnets.Lee
