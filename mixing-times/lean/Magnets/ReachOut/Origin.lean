import Magnets.ReachOut.Stop
import Magnets.Percolation.Translate
import Magnets.Coins.Fair

/-! # Translation invariance of a finite arm probability -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Percolation
variable {I Q W U V T : Region d} {F G K L : Finset (Edge d)}
  {p q a b z : ℝ} {n r : ℕ}

namespace ReachOut
variable {z : Site d} {M : ℕ} {ε δ : ℝ}

lemma backward (x : Site d) (h : stepIn F y z) :
    stepIn (F.image (back x)) (y-x) (z-x) :=
  h.imp (fun m => mem_image_of_mem _ m) (fun m => mem_image_of_mem _ m)

lemma go {x : Site d} (h : stepIn (F.image (back x)) y z) :
    stepIn F (y+x) (z+x) := by
  have e {u v} (l : (u,v) ∈ F.image (back x)) : (u+x,v+x) ∈ F := by
    obtain ⟨⟨a,b⟩,m,h⟩ := mem_image.mp l
    simp only [back,Prod.mk.injEq] at h
    rw [←h.1,←h.2,sub_add_cancel,sub_add_cancel]
    exact m
  exact h.imp e e

lemma shift_long (x : Site d) (r : ℕ) (F : Finset (Edge d)) :
    arm r (F.image (back x)) ↔ Long x r F := by
  constructor
  · rintro ⟨y,h,m⟩
    have k := Relation.ReflTransGen.lift (· + x) (fun _ _ => go) h
    simp only [zero_add] at k
    refine ⟨_,k,fun b => m (fun i => ?_)⟩
    have t := b i
    simp only [Pi.add_apply,Pi.zero_apply] at t ⊢
    omega
  rintro ⟨y,h,m⟩
  have k := Relation.ReflTransGen.lift (· - x) (fun _ _ => backward x) h
  simp only [sub_self] at k
  refine ⟨_,k,fun b => m (fun i => ?_)⟩
  have t := b i
  simp only [Pi.sub_apply,Pi.zero_apply] at t ⊢
  omega

lemma frame_back (x : Site d) (r : ℕ) :
    (axial (ball x (r+1))).image (back x) = frame d r := by
  have h (z : Site d) : z-x ∈ ball 0 (r+1) ↔ z ∈ ball x (r+1) := by
    rw [mem_ball,mem_ball]
    unfold Near
    exact forall_congr' fun i => by simp only [Pi.sub_apply,Pi.zero_apply];omega
  ext e
  constructor
  · intro m
    obtain ⟨e,k,rfl⟩ := mem_image.mp m
    have l := (mem_axial.mp k).1
    exact mem_axial.mpr ⟨⟨(h _).mpr l.1,(h _).mpr l.2⟩,back_axial k x⟩
  intro m
  have y : back x (e.1+x,e.2+x) = e := by simp [back]
  refine mem_image.mpr ⟨_,?_,y⟩
  obtain ⟨⟨p,q⟩,i,j⟩ := mem_axial.mp m
  refine mem_axial.mpr ⟨⟨(h _).mp (by simpa using p),(h _).mp (by simpa using q)⟩,i,?_⟩
  funext a
  simp only [j,step,Pi.add_apply]
  omega

def prob (d r : ℕ) := chance half (frame d r) (arm r)

lemma point (l : ball x (r+1) ⊆ Λ) :
    chance half (axial Λ) (Long x r) = prob d r := by
  apply Eq.trans (chance_iff half fun F m => short_arm m x r)
  rw [chance_restrict half (axial_mono l),prob,←frame_back x,chance_eq,chance_eq,
    expect_image (back_inj x).injOn]
  exact (chance_iff half (fun F _ => shift_long x r F)).symm

end ReachOut
end Percolation
end Magnets
