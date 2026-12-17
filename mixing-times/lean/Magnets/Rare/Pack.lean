import Magnets.Rare.Count
import Magnets.Coins.Misses

/-! # A diagonal row of test cubes uses disjoint bond keys in both laws -/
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

def start (d k i : ℕ) : Site d := fun _ => (↑(i*(k+1):ℕ) : ℤ)

lemma fits (h : M*(k+1) ≤ n+1) (j : i < M) :
    cube (start d k i) k ⊆ box d n := by
  intro x v
  apply mem_cube.mpr
  intro a
  have b := mem_cube.mp v a
  have f := (Nat.mul_le_mul_right (k+1) j).trans h
  rw [Nat.succ_mul] at f
  simp only [Pi.zero_apply,start] at b ⊢
  omega

lemma locate (u : 2 ≤ d) (a : Fin d) (r : a.val = 0)
    (b : e ∈ keys (cube (start d k i) k) l) :
    (↑(i*(k+1):ℕ) : ℤ) ≤ e.1 a ∧ e.1 a ≤ (↑(i*(k+1):ℕ):ℤ)+k := by
  obtain ⟨w,h,rfl⟩ := mem_image.mp b
  have s := mem_cube.mp (mem_axial.mp h).1.1 a
  cases l
  · exact s
  simpa only [key,anchor,if_neg (show ¬a.val+1 = d by omega)] using s

lemma separate (u : 2 ≤ d) (k : ℕ) (l : Law) (r : i ≠ j) :
    Disjoint (keys (cube (start d k i) k) l) (keys (cube (start d k j) k) l) := by
  refine disjoint_left.mpr fun e b c => ?_
  have g := locate u ⟨0,by omega⟩ rfl b
  have h := locate u ⟨0,by omega⟩ rfl c
  rcases lt_or_gt_of_ne r with p|p <;>
    have t := Nat.mul_le_mul_right (k+1) p <;> rw [Nat.succ_mul] at t <;> omega

lemma pack_misses (u : 2 ≤ d) (h : p ∈ Set.Icc (0:ℝ) 1) (l : Law)
    (r : M*(k+1) ≤ n+1) (b : v ≤ p^((k+1)^(directions l d)*d))
    {Z : Finset (Edge d) → Prop}
    (m : ∀ F ⊆ keys (box d n) l, ∀ a : Site d, cube a k ⊆ box d n →
      axial (cube a k) ⊆ retained (box d n) l F → ¬ Z F) :
    chance p (keys (box d n) l) Z ≤ exp (-(M:ℝ)*v) := by
  have f (i) (e : i ∈ range M) := fits (d:=d) r (mem_range.mp e)
  have t := misses (s:=range M) h (fun i e => keys_mono (f i e) l)
    (fun _ _ _ _ y => separate u k l y)
    (fun i e => b.trans (pow_le_pow_of_le_one h.1 h.2 (key_count u _ _ _)))
    (A:=Z) (fun F g z i e w => m F g _ (f i e) (retained_cube (f i e) w) z)
  rwa [card_range] at t

end Rare
end Magnets
