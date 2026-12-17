import Gibbs.Open3.Advance
import Gibbs.Open3.CheckEnergy
import Gibbs.Open3.ZField

/-! # Single-site contributions cancel out of mixed differences -/
noncomputable section
open Matrix Finset
open scoped Classical Matrix.Norms.L2Operator
namespace Gibbs.Open3
variable {d n R : ℕ} {Λ E U : Region d} {x y : Λ} {s t : Bits Λ}
  {A B H M N : Op (Bits Λ)} {v : Bits Λ → ℂ} {u : ℂ}
namespace Propagation
variable {i : Fin d} {l : ℤ} {ε : ℝ}
open Function Gibbs.Interval Gibbs.Forms Gibbs.Gauge
open Gibbs.Open3.Slab
variable {W : Box d} {I : Finset (Fin d)} {p q : Site d} {j : Fin d} {c : ℂ}
  {f g : Bits Λ → ℂ}

lemma SameRight.flip (k : SameRight i l s t) (x : Λ) :
    SameRight i l (flipBit x s) (flipBit x t) := by
  intro y h
  by_cases e : y.val = x.val
  · have a := Subtype.ext e
    rw [a] at h ⊢
    rw [flip_here,flip_here,k _ h]
  rw [flip_there e,flip_there e,k _ h]

lemma spin_equal (u : ∀ x : Λ, x.val = p → s x = t x) : spins s p = spins t p := by
  by_cases h : p ∈ Λ
  · rw [spin_at _ h,spin_at _ h,u _ rfl]
  simp [spins,h]

lemma flip_off (k : x.val ≠ p) : spins (flipBit x s) p = spins s p :=
  spin_equal fun z h => flip_there (by rw [h];exact Ne.symm k) _

/-- No dependence of the change at x on spins to the left of x. -/
def Onsite (i : Fin d) (f : Bits Λ → ℂ) :=
  ∀ (l : ℤ) (x : Λ), l < x.val i → ∀ s t, SameRight i l s t → change f x s = change f x t

lemma single (p : Site d) (a : LineValue → ℂ) :
    Onsite i (fun s : Bits Λ => a (spins s p)) := by
  intro l x h s t k
  rw [change,change]
  by_cases e : x.val = p
  · subst p
    rw [spin_at _ x.property,spin_at _ x.property,spin_at _ x.property,spin_at _ x.property]
    change a (Gauge.val (s x)) - a (Gauge.val (flipBit x s x)) =
      a (Gauge.val (t x)) - a (Gauge.val (flipBit x t x))
    rw [flip_here,flip_here,k x h]
  rw [flip_off e,flip_off e,sub_self,sub_self]

lemma Onsite.add (a : Onsite i f) (b : Onsite i g) :
    Onsite i (fun s => f s + g s) := by
  intro l x h s t k
  unfold change
  have u := a _ _ h _ _ k
  have v := b _ _ h _ _ k
  unfold change at u v
  linear_combination u + v

lemma Onsite.scale (a : Onsite i f) (c : ℂ) : Onsite i (fun s => c * f s) := by
  intro l x h s t k
  rw [change,change,← mul_sub,← mul_sub]
  exact congrArg (c * ·) (a l x h _ _ k)

lemma Onsite.sum {α : Type} (P : Finset α) {u : α → Bits Λ → ℂ}
    (a : ∀ p ∈ P, Onsite i (u p)) : Onsite i (fun s => ∑ p ∈ P, u p s) := by
  intro l x h s t k
  rw [change,change,← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun p j => a p j l x h s t k

def penaltyBit (r : LineValue) : ℂ := if r ≠ 0 then 1 else 0

lemma count_filter (E : Region d) (f : Site d → LineValue)
    [k : DecidablePred fun p => f p ≠ 0] :
    ((E.filter (fun p => f p ≠ 0)).card : ℂ) = ∑ p ∈ E, penaltyBit (f p) := by
  calc
    _ = ∑ p ∈ E, @ite ℂ (f p ≠ 0) (k p) 1 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    _ = _ := sum_congr rfl fun p _ => by by_cases h : f p ≠ 0 <;> simp [h,penaltyBit]

lemma onsite_count (E : Region d) : Onsite i (fun s : Bits Λ => ((seen E live s).card:ℂ)) := by
  have e : (fun s : Bits Λ => ((seen E live s).card:ℂ)) =
      fun s => ∑ p ∈ E, penaltyBit (spins s p) := by
    funext s
    exact @count_filter _ E (spins s) (fun p => Classical.propDecidable (live Λ s p))
  rw [e]
  exact Onsite.sum E (u := fun p s => penaltyBit (spins s p))
    (fun p _ => single p penaltyBit)

lemma onsite_moment (E : Region d) : Onsite i (fun s : Bits Λ => moment E s) :=
  Onsite.sum E (u := fun p s => phase s p) (fun p _ => single p sign)

lemma Limited.plus (a : Limited i f) (b : Onsite i g) : Limited i (fun s => f s + g s) := by
  intro l x h s t k
  have u := a l x h s t k
  have v := b l x (by omega) s t k
  unfold change at u v ⊢
  linear_combination u + v

lemma Limited.scale (a : Limited i f) (c : ℂ) : Limited i (fun s => c * f s) := by
  intro l x h s t k
  rw [change,change,← mul_sub,← mul_sub]
  exact congrArg (c * ·) (a l x h _ _ k)

lemma Coupled.plus (a : Coupled i f x y) (b : Onsite i g) (l : x.val i < y.val i) :
    Coupled i (fun s => f s + g s) x y := by
  intro s t k u j
  apply a s t k u
  have q := b _ _ l _ _ k
  unfold change at j q ⊢
  linear_combination j - q

lemma Coupled.scale (a : Coupled i f x y) (k : c ≠ 0) :
    Coupled i (fun s => c * f s) x y := by
  intro s t j e
  rw [change,change,← mul_sub,← mul_sub]
  exact fun h => a s t j e (mul_left_cancel₀ k h)

end Propagation
end Gibbs.Open3
