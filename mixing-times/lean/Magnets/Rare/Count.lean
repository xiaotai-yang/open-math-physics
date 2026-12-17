import Magnets.Columns.Project
import Magnets.Contour.Accumulate

/-! # Counting independent draws, with vertical translates sharing a key -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

open Filter Percolation
variable {n : ℕ} {K g β p A m C c : ℝ} {l : Law} {r : Anisotropy}

namespace Rare
variable {i j k M D L : ℕ} {a : Site d} {b v α : ℝ}

open Columns

lemma shifted (x : Site d) (i : Fin d) :
    anchor x (step x i) = step (anchor x x) i := by
  funext j
  simp only [anchor,step]
  split_ifs <;> omega

lemma base_key (z : Site (d+1)) (i : Fin (d+1)) :
    key .column (z,step z i) = (up (base z) 0,step (up (base z) 0) i) := by
  rw [key,shifted,anchor_eq (z:=z) rfl]

lemma column_count (a : Site (d+1)) (k : ℕ) :
    (keys (cube a k) .column).card ≤ (k+1)^d * (d+1) := by
  let s := cube (base a) k ×ˢ (univ : Finset (Fin (d+1)))
  have h : keys (cube a k) .column ⊆ s.image
      (fun x => (up x.1 0,step (up x.1 0) x.2)) := by
    intro e m
    obtain ⟨⟨x,y⟩,b,rfl⟩ := mem_image.mp m
    obtain ⟨⟨f,_⟩,i,j⟩ := mem_axial.mp b
    change y = step x i at j
    subst y
    have t : base x ∈ cube (base a) k := mem_cube.mpr fun l => mem_cube.mp f l.castSucc
    exact mem_image.mpr ⟨(base x,i),mem_product.mpr ⟨t,mem_univ _⟩,(base_key _ _).symm⟩
  exact (card_le_card h).trans (card_image_le.trans (by simp [s,cube_card]))

lemma key_count (u : 2 ≤ d) (a : Site d) (k : ℕ) (l : Law) :
    (keys (cube a k) l).card ≤ (k+1)^(directions l d) * d := by
  cases l with
  | iid =>
    rw [keys_iid,directions,←cube_card a k]
    exact Contour.axial_count _
  | column =>
    cases d with
    | zero => omega
    | succ d => exact column_count a k

lemma keys_mono {I : Region d} (h : I ⊆ Λ) (l : Law) :
    keys I l ⊆ keys Λ l := image_mono _ (axial_mono h)

lemma retained_cube {I : Region d} (h : I ⊆ Λ) (w : keys I l ⊆ E) :
    axial I ⊆ retained Λ l E :=
  fun _ m => mem_retained.mpr ⟨axial_mono h m,w (mem_image_of_mem _ m)⟩

end Rare
end Magnets
