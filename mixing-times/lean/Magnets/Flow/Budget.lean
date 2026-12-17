import Magnets.Flow.Change

/-!
# Removing a site pays for all increases of the other entries

The sum of a row runs only over unused sites. Removing k frees B i k,
of which at most half is used to update all remaining pairs.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open Filter Topology
variable {a b c d u v w x y z t m h r f g δ ε : ℝ}

variable {ι : Type} [DecidableEq ι] {L : Finset ι} {i j k : ι}
    {B : ι → ι → ℝ} {C : ℝ}

def row (L : Finset ι) (B : ι → ι → ℝ) (i : ι) := ∑ j ∈ L, B i j

def update (δ : ℝ) (B : ι → ι → ℝ) (k i j : ι) := B i j + 2*δ*B i k*B k j

structure Budget (C : ℝ) (L : Finset ι) (B : ι → ι → ℝ) : Prop where
  pos : ∀ i j, 0 ≤ B i j
  sym : ∀ i j, B i j = B j i
  total : ∀ i ∈ L, row L B i ≤ C

structure Tiny (δ C : ℝ) : Prop where
  pos : 0 < δ
  bound : δ*C ≤ 1/4
  cap : 1 ≤ C

namespace Budget

omit [DecidableEq ι] in
lemma entry (b : Budget C L B) (h : i ∈ L) (p : j ∈ L) : B i j ≤ C :=
  (single_le_sum (fun k _ => b.pos i k) p).trans (b.total _ h)

omit [DecidableEq ι] in
lemma nonneg (b : Budget C L B) (i : ι) : 0 ≤ row L B i :=
  sum_nonneg fun _ _ => b.pos _ _

lemma spend (b : Budget C L B) (h : Tiny δ C) (u : k ∈ L) (i : ι) :
    row (L.erase k) (update δ B k) i + B i k / 2 ≤ row L B i := by
  have e (j : ι) : row (L.erase k) B j + B j k = row L B j :=
    sum_erase_add _ _ u
  have v : row (L.erase k) B k ≤ C := by
    linarith only [e k,b.pos k k,b.total _ u]
  have z : 2*δ*B i k*row (L.erase k) B k ≤ B i k / 2 := by
    have a := h.pos
    have w := b.pos i k
    apply (mul_le_mul_of_nonneg_left v (show 0 ≤ 2*δ*B i k by positivity)).trans
    linarith only [mul_le_mul_of_nonneg_left h.bound w]
  unfold row at *
  simp only [update,sum_add_distrib,← mul_sum]
  linarith only [z,e i]

theorem remove (b : Budget C L B) (h : Tiny δ C) (u : k ∈ L) :
    Budget C (L.erase k) (update δ B k) where
  pos i j := add_nonneg (b.pos _ _) (mul_nonneg
    (mul_nonneg (by have := h.pos;positivity) (b.pos _ _)) (b.pos _ _))
  sym i j := by
    simp only [update,b.sym j i,b.sym k j,b.sym k i]
    ring
  total i l := (le_add_of_nonneg_right (div_nonneg (b.pos i k) (by norm_num : (0:ℝ) ≤ 2))).trans
    ((b.spend h u i).trans (b.total _ (mem_erase.mp l).2))

end Budget
end Magnets.Lee.Flow
