import Gibbs.Open3.Measured
import Gibbs.Open3.Profile

/-! # Locality of arbitrary off-diagonal probes in a paid column -/
noncomputable section
open Finset Matrix Gibbs.Dilute Gibbs.Bicolor Gibbs.Mask Gibbs.Marked
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Gibbs.Open3
variable {d k n : ℕ} {Λ X Y A B : Region d} {s t : Bits Λ}
  {V D : Interaction d} {p q b J : ℝ} {w : ℂ} {M N : Op (Bits Λ)}
  {F G : Region d → Op (Bits Λ)} {v : Bits Λ → ℂ} {box : Region d → Region d}

lemma column_support (h : Spread Λ 2 50 F) (i : A ⊆ Λ) (m : Supported X M) :
    Supported (window Λ A X 2) (probe F M A) := by
  have u := (h.local_op A i).weaken (show hood Λ A 2 ⊆ window Λ A X 2 from subset_union_left)
  exact (u.adj.mul (m.weaken subset_union_right)).mul u

lemma column_local (h : Spread Λ 2 50 F) (j : X ⊆ Λ) (m : Supported X M) (p : ℝ) :
    Profile.Local (measured p (probe F M)) Λ X 2 :=
  fun _ i => measured_reads _ (window_sub j) (column_support h i m)

lemma column_joint (h : Spread Λ 2 50 F) (j : X ⊆ Λ) (k : Y ⊆ Λ)
    (m : Supported X M) (n : Supported Y N) (e : Apart 50 X Y) (p : ℝ) :
    Profile.PairAt (measured p (probe F M)) (measured p (probe F N))
      (measured p (probe F (M*N))) Λ X Y 50 := by
  intro A i B l v u f s
  have t := separate_windows (Λ := Λ) (by decide : 2+2 ≤ 50) e v u f
  have a := (h.local_op _ i).weaken (show hood Λ A 2 ⊆ window Λ A X 2 from subset_union_left)
  have b := (h.local_op _ l).weaken (show hood Λ B 2 ⊆ window Λ B Y 2 from subset_union_left)
  have y : Remote (space d 50) A B := v
  refine measured_product _ (window_sub j) (window_sub k) t y.disjoint
    (column_support h i m) (column_support h l n) ?_ s
  rw [probe,h.factors _ i _ l y]
  exact Bicolor.product (window_sub j) (window_sub k) t a b
    (m.weaken subset_union_right) (n.weaken subset_union_right)

lemma column_pair (h : Spread Λ 2 50 F) (j : X ⊆ Λ) (m : Supported X M) (p : ℝ) :
    Profile.PairAt (measured p (probe F M)) (measured p (probe F 1))
      (measured p (probe F M)) Λ X ∅ 50 := by
  simpa only [Matrix.mul_one] using column_joint h j (empty_subset _) m (Supported.one _)
    (by simp [Apart]) p

lemma column_simple (h : Spread Λ 2 50 F) (p : ℝ) :
    Profile.Pair (measured p (probe F 1)) (measured p (probe F 1))
      (measured p (probe F 1)) Λ 50 := by
  intro A i B j v
  exact column_pair h (empty_subset _) (Supported.one _) p _ i _ j v
    (by simp [Apart]) (by simp [Apart])

lemma regular_local (h : Masked Λ D V 2 p F) : Profile.Local (measured p F) Λ ∅ 2 :=
  fun _ i => measured_reads _ (window_sub (empty_subset _))
    ((h.local_op _ i).weaken ((sub_hood i).trans subset_union_left))

lemma regular_pair (h : Masked Λ D V 2 p F) :
    Profile.Pair (measured p F) (measured p F) (measured p F) Λ 50 := by
  intro A i B j v s
  have r : Remote (space d 2) A B :=
    fun _ m _ l u => v _ m _ l ((show Near 2 _ _ from u).mono (by decide))
  exact measured_product _ i j r.disjoint r.disjoint (h.local_op _ i) (h.local_op _ j)
    (h.factors _ i _ j r) s

end Gibbs.Open3
