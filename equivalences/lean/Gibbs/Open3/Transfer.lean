import Gibbs.Open3.Commuting
import Gibbs.Open3.Noncommutation
import Gibbs.Locality.BitFlip

/-! # Exact commutator identities for a transverse Hamiltonian -/
noncomputable section
open Matrix Finset
open scoped Classical Matrix.Norms.L2Operator
namespace Gibbs.Open3
variable {d n R : ℕ} {Λ E U : Region d} {x y : Λ} {s t : Bits Λ}
  {A B H M N : Op (Bits Λ)} {v : Bits Λ → ℂ} {u : ℂ}

namespace Propagation
abbrev X (x : Λ) := onsite Λ (x,0)
abbrev Z (x : Λ) := onsite Λ (x,2)
def change (v : Bits Λ → ℂ) (x : Λ) (s : Bits Λ) := v s - v (flipBit x s)

lemma diag_iff : Commute A (diagonal v) ↔ ∀ s t, A s t ≠ 0 → v s = v t := by
  constructor
  · intro h s t j
    have e := congrArg (fun M : Op (Bits Λ) => M s t) h.eq
    dsimp only at e
    rw [mul_diagonal,diagonal_mul,mul_comm (v s)] at e
    exact (mul_left_cancel₀ j e).symm
  intro h
  rw [Commute,SemiconjBy]
  ext s t : 1
  rw [mul_diagonal,diagonal_mul]
  by_cases i : A s t = 0
  · simp [i]
  rw [h s t i,mul_comm]

lemma z_iff : Commute A (Z x) ↔ ∀ s t, A s t ≠ 0 → s x = t x := by
  rw [Z,onsite_z,diag_iff]
  exact forall_congr' fun s => forall_congr' fun t => forall_congr' fun _ => by
    cases s x <;> cases t x <;> norm_num

lemma product_iff (h : Commute A B) (e : B*B = 1) :
    Commute A (M*B) ↔ Commute A M := by
  refine ⟨fun j => ?_,fun k => k.mul_right h⟩
  simpa only [Matrix.mul_assoc,e,Matrix.mul_one] using j.mul_right h

lemma diagonal_x (v : Bits Λ → ℂ) (x : Λ) :
    bracket (diagonal v) (X x) = diagonal (change v x) * X x := by
  ext s t : 1
  rw [bracket,Matrix.sub_apply,diagonal_mul,mul_diagonal,diagonal_mul,X,onsite_x]
  split
  next h => simp [h,change]
  simp

lemma bracket_add (A B M : Op (Bits Λ)) :
    bracket (A+B) M = bracket A M + bracket B M := by
  unfold bracket
  noncomm_ring

lemma bracket_smul (u : ℂ) (A B : Op (Bits Λ)) :
    bracket (u • A) B = u • bracket A B := by
  rw [bracket,bracket,smul_mul_assoc,mul_smul_comm,smul_sub]

lemma x_pair (x y : Λ) : Commute (X x) (X y) := by
  by_cases i : x.val = y.val
  · rw [Subtype.ext i]
  exact onsite_commute i 0 0

lemma xz (x : Λ) : bracket (X x) (Z x) = (2:ℂ) • (X x * Z x) := by
  rw [bracket,X,Z,onsite_anti,sub_neg_eq_add,two_smul]

variable {ε : ℝ}

lemma x_response (i : E ⊆ Λ) (v : Bits Λ → ℂ) (x : Λ) (ε : ℝ) :
    bracket (diagonal v + total Λ (transverse E ε)) (X x) =
      diagonal (change v x) * X x := by
  have e : Commute (total Λ (transverse E ε)) (X x) := by
    rw [transverse,field_total i]
    exact Commute.sum_left _ _ _ (fun _ _ => (x_pair _ _).smul_left _)
  rw [bracket_add,bracket_zero.mpr e,add_zero,diagonal_x]

lemma z_response (i : E ⊆ Λ) (v : Bits Λ → ℂ) (x : Λ) (ε : ℝ) :
    bracket (diagonal v + total Λ (transverse E ε)) (Z x) =
      if x.val ∈ E then (-(ε:ℂ)*2) • (X x * Z x) else 0 := by
  have e : Commute (diagonal v) (Z x) :=
    z_iff.mpr fun s t j => by
      have h : s = t := Classical.byContradiction fun h => j (diagonal_apply_ne _ h)
      rw [h]
  rw [bracket_add,bracket_zero.mpr e,zero_add,transverse,field_total i,bracket_sum]
  split
  next j =>
    let y : E := ⟨x.val,j⟩
    rw [sum_eq_single_of_mem y (mem_univ _),bracket_smul,
      show liftSite i y = x from Subtype.ext rfl,xz,smul_smul]
    intro z _ h
    exact bracket_zero.mpr ((onsite_commute (x := liftSite i z) (y := x)
      (fun l => h (Subtype.ext l)) 0 2).smul_left _)
  next j =>
    exact sum_eq_zero fun z _ => bracket_zero.mpr ((onsite_commute (x := liftSite i z)
      (y := x) (fun l => j (l ▸ z.property)) 0 2).smul_left _)

lemma step_x (e : H = diagonal v + total Λ (transverse E ε)) (i : E ⊆ Λ)
    (p : Commute A (X x)) :
    Commute (bracket H A) (X x) ↔ ∀ s t, A s t ≠ 0 → change v x s = change v x t := by
  rw [jacobi H p,e,x_response i,product_iff p (onsite_square _ _),diag_iff]

lemma step_z (e : H = diagonal v + total Λ (transverse E ε)) (i : E ⊆ Λ)
    (p : Commute A (Z x)) (k : 0 < ε) :
    Commute (bracket H A) (Z x) ↔ (x.val ∈ E → Commute A (X x)) := by
  rw [jacobi H p,e,z_response i]
  split
  next h =>
    rw [Commute.smul_right_iff₀ (by exact mul_ne_zero (neg_ne_zero.mpr
      (Complex.ofReal_ne_zero.mpr k.ne')) (by norm_num) : -(ε:ℂ)*2 ≠ 0),
      product_iff p (onsite_square _ _),imp_iff_right h]
  next h => simp [h]

end Propagation
end Gibbs.Open3
