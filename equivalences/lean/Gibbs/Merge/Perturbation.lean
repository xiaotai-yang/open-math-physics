import Gibbs.Merge.Peeling
import Gibbs.Merge.Clearing

/-! # Zero-freeness from local clearing under complex matrix perturbations -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Bicolor Gibbs.Parity Gibbs.Marked
open scoped Classical symmDiff Matrix.Norms.L2Operator
namespace Gibbs.Merge
variable {d b k n r : ℕ} {Λ X Y A B : Region d} {L : Code Λ}
  {U V : Flags d} {p J : ℝ} {D W : Interaction d} {F : Region d → Op (Bits Λ)}
local infixl:64 " ⊻ " => combine

lemma Clearing.peel (h : Clearing L b) (t : r ≤ b) (e : b+1 ≤ k)
    (a : Expansion Λ D W r p F) :
    Peel loc b k (flagset L) (Bicolor.weight L p F) := by
  intro U o V j w
  obtain ⟨i,u⟩ := belonging.mp o
  have n := u.some
  have m := card_pos.mpr n
  have q := apart_of w
  have d : Disjoint (cell U) (cell V) :=
    disjoint_left.mpr fun _ i j => q _ i _ j (near_self _ _)
  have g : Disjoint U V := disjoint_left.mpr fun _ x y => w _ x _ y (near_self _ _)
  have z := h.split (within i) (n.image loc) (pow_pos m k)
    (u.small e) (within j) q (pick_cell false U) (pick_cell false V)
  have l : r ≤ reach b k U.card := t.trans (Nat.le_mul_of_pos_right _ (pow_pos m _))
  have x := (Bicolor.split_sub i).2
  have y := (Bicolor.split_sub j).2
  have c : Remote (space _ r) (mask U) (mask V) :=
    fun _ i _ j v => q _ (pick_cell _ _ i) _ (pick_cell _ _ j) (Near.mono v l)
  have f := z.mul (d.mono (pick_cell _ _) (pick_cell _ _)) (within i) (within j) d
    ((a.local_op _ x).weaken (pick_cell _ _)) ((a.local_op _ y).weaken (pick_cell _ _))
  rw [Bicolor.weight,Bicolor.weight,Bicolor.weight,card_union_of_disjoint g,pow_add,
    mask,pick_join,defects,pick_join]
  rw [a.factors _ x _ y c,f,mul_mul_mul_comm]

theorem Clearing.safe (h : Clearing L b) (t : r ≤ b) (e : b+1 ≤ k)
    (a : Expansion Λ D W r p F) (v : 0 < p) (g : p*2 ≤ activity d b k)
    (j : coded L (total Λ D) p) : partition (total Λ D + total Λ W) ≠ 0 := by
  have w := weight_bound L v.le (by norm_num : (1:ℝ) ≤ 2) a.bound
  have x := zero_free (Bicolor.sparse _) (h.peel t e a) (initial L p a.empty)
    (decrease (by positivity) g w)
  intro z
  have y := partition_sum j a
  rw [z,mul_zero] at y
  exact mul_ne_zero x (Complex.ofReal_ne_zero.mpr (multiplicity_pos L).ne') y

theorem uniform {G : Family d} (v : 0 < p) (t : r ≤ b) (e : b+1 ≤ k)
    (g : p*2 ≤ activity d b k)
    (a : ∀ S ∈ G, Base S.sites S.D r J ∧
      ∃ L : Code S.sites, coded L (total S.sites S.D) p ∧ Clearing L b) :
    ZeroFree G := by
  intro m
  obtain ⟨δ,o,x⟩ := Marked.uniform d r J v m
  refine ⟨δ,o,?_⟩
  intro S i W w y
  obtain ⟨u,L,c,h⟩ := a S i
  obtain ⟨F,f⟩ := x u w y
  rw [S.energy_mat]
  exact h.safe t e f v g c


end Gibbs.Merge
