import Gibbs.Open3.SingleSite

/-! # Horizontal dependence of a plaquette measurement -/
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

lemma input_eq (W : Box d) (I : Finset (Fin d))
    (h : ∀ x : Λ, x.val = p → s x = t x) :
    input W I s p = input W I t p := by
  simp only [input,limit,spin_equal h]

lemma input_flip (W : Box d) (I : Finset (Fin d)) (s : Bits Λ) (k : x.val ≠ p) :
    input W I (flipBit x s) p = input W I s p :=
  input_eq W I (fun _ e => flip_there (by rw [e];exact Ne.symm k) _)

lemma input_bit (k : isEdge W I x.val) (s : Bits Λ) :
    input W I s x.val = Gauge.val (s x) := by
  rw [input,lim_at k,spin_at _ x.property]

lemma input_ne (k : isEdge W I x.val) (h : s x ≠ t x) :
    input W I s x.val ≠ input W I t x.val := by
  rw [input_bit k,input_bit k]
  intro e
  apply h
  simpa only [bit_val] using congrArg bit e

def forward (i : Fin d) (p : Site d) := update p i (p i + 1)
def backward (i : Fin d) (p : Site d) := update p i (p i - 1)

@[simp] lemma forward_pos : forward i p i = p i + 1 := update_self ..
@[simp] lemma backward_pos : backward i p i = p i - 1 := update_self ..

lemma row_equal (h : ∀ y : Λ, y.val i = p i → s y = t y) (k : j ≠ i) :
    dir W j (input W I s) p = dir W j (input W I t) p := by
  unfold dir
  have a : row j (input W I s) p = row j (input W I t) p := by
    funext b
    exact input_eq _ _ fun y e => h y (by rw [e,update_of_ne k.symm])
  rw [a]

lemma flux_after (h : SameRight i l s t) (k : l+1 < p i) :
    flux W I s p = flux W I t p := by
  rw [flux,flux,Forms.diff,Forms.diff,Finset.sum_apply,Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : j = i
  · subst j
    by_cases a : (W i).edge (p i)
    · rw [dir_val a,dir_val a]
      exact congrArg₂ (· + ·)
        (input_eq _ _ (fun y f => h y (by rw [f,update_self];omega)))
        (input_eq _ _ (fun y f => h y (by rw [f,update_self];omega)))
    rw [dir,dir,diff_off a,diff_off a]
  exact row_equal (i := i) (fun y f => h y (by omega)) e

lemma flux_before (h : p i < x.val i) (k : forward i p ≠ x.val) (s : Bits Λ) :
    flux W I (flipBit x s) p = flux W I s p := by
  rw [flux,flux,Forms.diff,Forms.diff,Finset.sum_apply,Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : j = i
  · subst j
    by_cases a : (W i).edge (p i)
    · rw [dir_val a,dir_val a]
      exact congrArg₂ (· + ·)
        (input_flip _ _ _ (fun y => by have f := congrFun y i; rw [update_self] at f; omega))
        (input_flip _ _ _ k.symm)
    rw [dir,dir,diff_off a,diff_off a]
  exact row_equal (i := i) (fun y f => flip_there (fun w => by rw [w] at f;omega) _) e

def transverseSum (W : Box d) (I : Finset (Fin d)) (s : Bits Λ) (p : Site d) (i : Fin d) :=
  ∑ j ∈ I.erase i, dir W j (input W I s) p

lemma transverse_eq (h : ∀ y : Λ, y.val i = p i → s y = t y) :
    transverseSum W I s p i = transverseSum W I t p i :=
  sum_congr rfl fun _ k => row_equal h (mem_erase.mp k).1

lemma flux_split (h : i ∈ I) (a : (W i).edge (p i)) (s : Bits Λ) :
    flux W I s p = input W I s (backward i p) + input W I s (forward i p) +
      transverseSum W I s p i := by
  rw [flux,Forms.diff,Finset.sum_apply,← add_sum_erase _ _ h,dir_val a]
  rfl

lemma left_detect (h : i ∈ I) (a : (W i).edge (p i)) (j : backward i p = x.val)
    (u : isEdge W I x.val) (e : SameRight i (x.val i) s t) (m : s x ≠ t x) :
    flux W I s p ≠ flux W I t p := by
  have l : x.val i = p i-1 := by rw [← j,backward_pos]
  have b : input W I s (forward i p) = input W I t (forward i p) :=
    input_eq _ _ fun y k => e y (by rw [k,forward_pos];omega)
  have w := transverse_eq (W := W) (I := I) (p := p)
    (i := i) (fun y k => e y (by omega))
  rw [flux_split h a,flux_split h a,j,b,w]
  exact fun f => input_ne u m (add_right_cancel (add_right_cancel f))

lemma right_detect (h : i ∈ I) (a : (W i).edge (p i)) (j : forward i p = y.val)
    (u : isEdge W I y.val) (s : Bits Λ) :
    flux W I (flipBit y s) p ≠ flux W I s p := by
  have l : y.val i = p i+1 := by rw [← j,forward_pos]
  have b := input_flip W I s (p := backward i p)
    (show y.val ≠ backward i p from fun e => by have w := congrFun e i;rw [backward_pos] at w;omega)
  have t : ∀ x : Λ, x.val i = p i → flipBit y s x = s x :=
    fun _ k => flip_there (fun w => by rw [w] at k;omega) _
  rw [flux_split h a,flux_split h a,j,b,transverse_eq t]
  exact fun f => input_ne u (by simp : flipBit y s y ≠ s y) (add_left_cancel (add_right_cancel f))

end Propagation
end Gibbs.Open3
