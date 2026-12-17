import Magnets.Percolation.Witness
import Magnets.Coins.Relabel

/-! # Translating the witness to an arbitrary site of a truncated graph -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Percolation
variable {I Q W U V T : Region d} {F G K L : Finset (Edge d)}
  {p q a b z : ℝ} {n r : ℕ}

def shift (Q : Region d) (x : Site d) := Q.image (x+·)
def back (x : Site d) (e : Edge d) := (e.1-x,e.2-x)

lemma mem_shift : y ∈ shift Q x ↔ y-x ∈ Q := by
  rw [shift,mem_image]
  constructor
  · rintro ⟨w,h,rfl⟩
    rwa [add_sub_cancel_left]
  exact fun a => ⟨_,a,add_sub_cancel _ _⟩

lemma shift_card (Q : Region d) (x : Site d) : (shift Q x).card = Q.card :=
  card_image_of_injective _ (add_right_injective _)

lemma back_inj (x : Site d) : Function.Injective (back x) := by
  intro e f h
  have u := congrArg Prod.fst h
  have v := congrArg Prod.snd h
  exact Prod.ext (sub_left_inj.mp u) (sub_left_inj.mp v)

lemma shift_ends : ends (back x e) ⊆ Q ↔ ends e ⊆ shift Q x := by
  simp only [ends,insert_subset_iff,singleton_subset_iff,back,mem_shift]

lemma back_axial (v : e ∈ axial Λ) (x : Site d) :
    ∃ i, (back x e).2 = step (back x e).1 i := by
  obtain ⟨i,k⟩ := (mem_axial.mp v).2
  refine ⟨i,?_⟩
  funext j
  simp only [back,k,step,Pi.sub_apply]
  omega

lemma transfer_edge (t : Q ⊆ ball 0 r) (f : F ⊆ axial Λ)
    (h : F.image (back x) ∩ frame d r ⊆ G) (m : e ∈ F) (v : touches (shift Q x) e) :
    back x e ∈ G := by
  refine h (mem_inter.mpr ⟨mem_image_of_mem _ m,frame_contains t (back_axial (f m) x) ?_⟩)
  exact v.imp mem_shift.mp mem_shift.mp

lemma shift_inside (t : Q ⊆ ball 0 r) (f : F ⊆ axial Λ)
    (h : F.image (back x) ∩ frame d r ⊆ G) (m : e ∈ inside F (shift Q x)) :
    back x e ∈ inside G Q := by
  obtain ⟨a,b⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨transfer_edge t f h a (.inl (b (left_in _))),shift_ends.mpr b⟩

lemma shift_cluster (t : Q ⊆ ball 0 r) (f : F ⊆ axial Λ)
    (h : F.image (back x) ∩ frame d r ⊆ G) (m : y ∈ cluster (shift Q x) F x) :
    y-x ∈ cluster Q G 0 := by
  refine mem_cluster.mpr ⟨mem_shift.mp (cluster_sub m),?_⟩
  have a : ∀ i j, stepIn (inside F (shift Q x)) i j →
      stepIn (inside G Q) (i-x) (j-x) := fun _ _ e =>
    e.imp (shift_inside t f h) (shift_inside t f h)
  simpa only [sub_self] using Relation.ReflTransGen.lift (· - x) a (mem_cluster.mp m).2

lemma shift_exits (t : Q ⊆ ball 0 r) (f : F ⊆ axial Λ)
    (h : F.image (back x) ∩ frame d r ⊆ G) :
    children (shift Q x) x F ≤ children Q 0 G := by
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (back x) _ (back_inj x).injOn
  intro e m
  obtain ⟨a,b,c⟩ := mem_doors.mp m
  exact mem_doors.mpr ⟨transfer_edge t f h a (touch_mono cluster_sub c),
    mt shift_ends.mp b,c.imp (shift_cluster t f h) (shift_cluster t f h)⟩

end Percolation
end Magnets
