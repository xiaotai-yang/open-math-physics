import Magnets.AxisOrder.Compare

/-!
# Local tests, equality rewards and perturbations

An incident perturbation can disturb a bounded number of tests. Conversely
only a bounded number of perturbations affect each test.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Magnets.AxisOrder
variable {μ ι : Type} [Fintype μ] [DecidableEq μ]
  {A B H P X Y : Op μ} {r t a b K g q : ℝ}

variable {F : Frame μ} {G T U : Op μ} {n D : ℕ} {s : ℝ}

variable {κ : Type} [DecidableEq ι] [DecidableEq κ]
  {I E : Finset ι} {L J : Finset κ} {j : κ} {w : ℝ}

structure Model (F : Frame μ) (E : Finset ι) (L : Finset κ) (D : ℕ) where
  pin : ι → Op μ
  jump : κ → Op μ
  mask : Finset ι → Op μ
  near : ι → Finset κ
  pin_ok : ∀ i ∈ E, Bright F (pin i)
  jump_ok : ∀ j ∈ L, Bright F (jump j)
  pin_lower : ∀ i ∈ E, ∀ {X}, Bright F X → tr X ≤ tr (pin i * X)
  jump_upper : ∀ j ∈ L, ∀ {X}, Bright F X → tr (jump j * X) ≤ 4 * tr X
  mask_ok : ∀ I ⊆ E, Pos (1 - mask I)
  mono : ∀ I ⊆ E, ∀ J ⊆ I, Pos (mask J - mask I)
  killed : ∀ I ⊆ E, ∀ i ∈ I, mask I * pin i = 0
  fixed : ∀ I ⊆ E, ∀ i ∈ E, Commute (mask I) (pin i)
  far : ∀ I ⊆ E, ∀ j ∈ L, (∀ i ∈ I, j ∉ near i) → Commute (mask I) (jump j)
  faces : ∀ i ∈ E, (near i).card ≤ D
  sites : ∀ j ∈ L, (E.filter fun i => j ∈ near i).card ≤ D

namespace Model
variable (M : Model F E L D)

def part (I : Finset ι) (J : Finset κ) (w g : ℝ) :=
  (w:ℂ) • (∑ i ∈ I, M.pin i) + (g:ℂ) • (∑ j ∈ J, M.jump j)

def all (w g : ℝ) := M.part E L w g

def hit (I : Finset ι) := L ∩ I.biUnion M.near

def keep (I : Finset ι) (j : κ) := I.filter fun i => j ∉ M.near i

omit [DecidableEq ι] in
lemma hit_le (h : I ⊆ E) : (M.hit I).card ≤ I.card * D :=
  (card_le_card inter_subset_right).trans
    (card_biUnion_le_card_mul I M.near D fun i m => M.faces i (h m))

omit [DecidableEq ι] in
lemma hit_sub (I : Finset ι) : M.hit I ⊆ L := inter_subset_left

omit [DecidableEq ι] in
lemma keep_lt (v : j ∈ M.hit I) : M.keep I j ⊂ I := by
  obtain ⟨i,a,b⟩ := mem_biUnion.mp (mem_inter.mp v).2
  exact ⟨filter_subset _ _,fun s => (mem_filter.mp (s a)).2 b⟩

lemma removed_le (h : I ⊆ E) (v : j ∈ L) : (I \ M.keep I j).card ≤ D := by
  refine le_trans (card_le_card ?_) (M.sites j v)
  intro i m
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  exact mem_filter.mpr ⟨h a,by_contra fun u => b (mem_filter.mpr ⟨a,u⟩)⟩

lemma split (h : I ⊆ E) (w g : ℝ) :
    M.all w g = M.part (E \ I) (L \ M.hit I) w g + M.part I (M.hit I) w g := by
  rw [all,part,part,part,add_add_add_comm,←smul_add,←smul_add,
    sum_sdiff h,sum_sdiff (M.hit_sub I)]

lemma outside (h : I ⊆ E) (w g : ℝ) :
    Commute (M.mask I) (M.part (E \ I) (L \ M.hit I) w g) :=
  ((Commute.sum_right _ _ _ (fun i m => M.fixed I h i (mem_sdiff.mp m).1)).smul_right _).add_right
    ((Commute.sum_right _ _ _ (fun j m => M.far I h j (mem_sdiff.mp m).1
      (fun i b a => (mem_sdiff.mp m).2 (mem_inter.mpr ⟨(mem_sdiff.mp m).1,
        mem_biUnion.mpr ⟨i,b,a⟩⟩)))).smul_right _)

omit [DecidableEq ι] in
lemma part_ok (h : I ⊆ E) (v : J ⊆ L) (b : 0 ≤ w) (r : 0 ≤ g) :
    Bright F (M.part I J w g) :=
  ((Bright.sum I fun i m => M.pin_ok i (h m)).scale b).add
    ((Bright.sum J fun j m => M.jump_ok j (v m)).scale r)

end Model
end Magnets.AxisOrder
