import Magnets.Percolation.Reach
import Magnets.Spin.Model

/-! # Horizontal edges of a column sample project to independent bonds -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Columns
variable {n : ℕ} {F : Finset (Edge (d+1))} {G : Finset (Edge d)}
  {z y' : Site (d+1)} {p a : ℝ}

def base (z : Site (d+1)) : Site d := fun i => z i.castSucc

def up (x : Site d) (v : ℤ) : Site (d+1) :=
  Fin.snoc (α:=fun _ => ℤ) x v

@[simp] lemma up_base (x : Site d) (v : ℤ) : base (up x v) = x :=
  funext fun i => Fin.snoc_castSucc (α:=fun _ => ℤ) v x i

@[simp] lemma up_last (x : Site d) (v : ℤ) : up x v (Fin.last d) = v :=
  Fin.snoc_last _ _

lemma site_ext (h : base z = base y') (k : z (Fin.last d) = y' (Fin.last d)) : z = y' := by
  funext i
  induction i using Fin.lastCases with
  | last => exact k
  | cast i => exact congrFun h i

@[simp] lemma recover (z : Site (d+1)) : up (base z) (z (Fin.last d)) = z :=
  site_ext (up_base ..) (up_last ..)

def liftEdge (e : Edge d) : Edge (d+1) := (up e.1 0, up e.2 0)

lemma liftEdge_inj (d : ℕ) : Function.Injective (@liftEdge d) :=
  Function.LeftInverse.injective (g:=fun e => (base e.1,base e.2))
    (fun x => by simp [liftEdge])

lemma on_box (h : z ∈ box (d+1) n) : base z ∈ box d n :=
  mem_cube.mpr fun i => mem_cube.mp h i.castSucc

lemma anchor_eq (h : y' (Fin.last d) = z (Fin.last d)) :
    anchor z y' = up (base y') 0 := by
  apply site_ext
  · rw [up_base]
    funext i
    simp only [base,anchor,Fin.val_castSucc,if_neg (by omega : ¬i.val + 1 = d+1)]
  simp [anchor,h]

lemma horiz (z : Site (d+1)) (i : Fin d) :
    base (step z i.castSucc) = step (base z) i := by
  funext j
  simp [base,step]

lemma vert (z : Site (d+1)) :
    base (step z (Fin.last d)) = base z := by
  funext j
  simp [base,step,(Fin.castSucc_ne_last j).symm]

lemma projected (m : F ∩ (axial (box d n)).image liftEdge ⊆ G.image liftEdge)
    {e : Edge (d+1)} (a : e ∈ retained (box (d+1) n) .column F) :
    linked G (base e.1) (base e.2) := by
  obtain ⟨k,w⟩ := mem_retained.mp a
  obtain ⟨⟨u,v⟩,i,h⟩ := mem_axial.mp k
  induction i using Fin.lastCases with
  | last => rw [h,vert];exact .refl
  | cast i =>
    have l : (base e.1,base e.2) ∈ axial (box d n) := mem_axial.mpr
      ⟨⟨on_box u,on_box v⟩,i,by dsimp; rw [h,horiz]⟩
    have j : e.2 (Fin.last d) = e.1 (Fin.last d) := by rw [h];simp [step]
    have t : key .column e = liftEdge (base e.1,base e.2) :=
      Prod.ext (anchor_eq rfl) (anchor_eq j)
    rw [t] at w
    have b := m (mem_inter.mpr ⟨w,mem_image_of_mem _ l⟩)
    obtain ⟨e',a,b⟩ := mem_image.mp b
    have r := liftEdge_inj d b
    exact .single (.inl (r ▸ a))

end Columns
end Magnets
