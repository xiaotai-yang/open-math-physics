import Gibbs.Density.Count
import Gibbs.Analysis.Absorb

/-! # Translated square lattices and their admissible offsets -/
noncomputable section
open Finset
namespace Gibbs.Tiling
variable {r s n t l h N R q a b m L w : ℕ} {Λ I W S D U V Z : Region 2}
  {x y z o : Site 2} {p c ε δ : ℝ}
def offset (q : ℕ) (z : Site 2) : Site 2 := fun i => z i % q

def offsets (q : ℕ) : Region 2 := cube (fun _ => 0) (q-1)

lemma offset_mem (k : 0 < q) (z : Site 2) : offset q z ∈ offsets q := by
  have p : 0 < (q:ℤ) := by omega
  refine mem_cube.mpr fun i => ⟨Int.emod_nonneg _ p.ne',?_⟩
  have a := Int.emod_lt_of_pos (z i) p
  unfold offset
  omega

lemma offsets_card (k : 0 < q) : (offsets q).card = q^2 := by
  rw [offsets,cube_card,Nat.sub_add_cancel k]

lemma residue_le (e : offset q x = offset q y) (r : Near n x y)
    (h : n < q) (i : Fin 2) : y i ≤ x i := by
  by_contra! k
  have d : (q:ℤ) ∣ y i - x i := Int.ModEq.dvd (congrFun e i)
  have p := Int.le_of_dvd (sub_pos.mpr k) d
  have u := r i
  omega

lemma unique (e : offset q x = offset q y) (r : Near n x y)
    (h : n < q) : x = y := by
  funext i
  exact le_antisymm (residue_le e.symm r.symm h i) (residue_le e r h i)

lemma same_square (h : 2*n < q) (z : Site 2) :
    Set.InjOn (offset q) ↑(ball z n) := by
  intro x p y r k
  exact unique k ((mem_ball.mp p).symm.trans (mem_ball.mp r)) (by omega)

end Gibbs.Tiling
