import Gibbs.Open3.DefectCount

/-! # Matrix equality for the check energy on every cut -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gluing Gibbs.Gauge Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d n T r : ℕ} {S : Slab d} {Λ A B E F P C X Y : Region d}
  {x y z : Site d} {Q : Bath.Index d}
namespace Slab

variable {U : Slab d}

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {K J : ℝ}

def violations (U : Slab d) (E : Region d) (s : Bits U.sites) :=
  ((U.checks E).read s).card + ((U.checks E).read s ∩ U.corners E).card

lemma total_live {A : Site d → Region d} (i : ∀ x ∈ E, x ∈ A x) :
    total Λ (charges E A live K) =
      diagonal fun s => (K:ℂ) * (seen (kept E A Λ) live s).card := by
  refine charges_total (fun _ j => ⟨_,i _ j⟩) ?_
  intro x j h s
  simp only [live,spin_at _ (i x j),spin_at _ (h (i x j)),selectBits]

lemma total_point :
    total Λ (charges E point live K) =
      diagonal fun s => (K:ℂ) * (seen (kept E point Λ) live s).card :=
  total_live fun _ _ => mem_singleton_self _

lemma total_rear :
    total Λ (charges S.credits S.rear live K) =
      diagonal fun s => (K:ℂ) * (seen (kept S.credits S.rear Λ) live s).card :=
  total_live fun _ i => in_back (mem_filter.mp (mem_filter.mp i).1).2

lemma total_tiles :
    total Λ (charges S.tiles cell S.fault K) =
      diagonal fun s => (K:ℂ) * (seen (kept S.tiles cell Λ) S.fault s).card := by
  refine charges_total (fun x _ => ⟨_,center x⟩) ?_
  intro x _ h s
  rw [fault,fault,cell_measure]

namespace Within
variable (u : Within U S)
include u

lemma count (s : Bits U.sites) :
    (seen (kept S.tiles cell U.sites) S.fault s).card +
    (seen (kept (S.across S.edges) point U.sites) live s).card +
    (seen (kept (S.caps S.edges) point U.sites) live s).card =
    U.violations S.edges s + (seen (kept S.credits S.rear U.sites) live s).card := by
  have d : Disjoint (seen (U.face S.edges) live s)
      (seen (kept S.credits S.rear U.sites) live s) :=
    Disjoint.mono (filter_subset _ _) (filter_subset _ _) u.faces_disjoint
  rw [u.retained_flux,u.faces,u.caps_eq,seen_union,card_union_of_disjoint d,violations,
    u.two_faces,u.all_read,card_union_of_disjoint (u.free_of_pins s),Slab.pins,seen_union]
  have h := card_union_add_card_inter (seen (U.face S.edges) live s)
    (seen (U.sites ∩ U.caps S.edges) live s)
  omega

theorem energy (K : ℝ) :
    total U.sites (S.hardware K) =
      diagonal fun s => (K:ℂ) * (U.violations S.edges s : ℂ) := by
  rw [hardware,total_add,total_add,total_add,total_tiles,total_point,total_point,total_rear,
    diagonal_add,diagonal_add,diagonal_add]
  congr 1
  funext s
  have h := congrArg (fun k : ℕ => (k:ℂ)) (u.count s)
  simp only [Nat.cast_add] at h
  rw [Complex.ofReal_neg,← mul_add,← mul_add,h]
  ring

end Within

lemma payment (U : Slab d) (E : Region d) (c : Scales d) (s : Bits U.sites) :
    Complex.exp (-(c.e.K:ℂ) * U.violations E s) =
      ∏ x ∈ (U.checks E).read s, U.price E c x := by
  simp only [price,unitPrice,prod_mul_distrib,prod_const,← prod_filter,Complex.ofReal_exp,
    Complex.ofReal_neg,← Complex.exp_nat_mul,← Complex.exp_add,violations,Nat.cast_add]
  have h : ((U.checks E).read s).filter (· ∈ U.corners E) =
      (U.checks E).read s ∩ U.corners E := by ext;simp
  rw [h]
  congr 1
  ring

end Slab
end Gibbs.Open3
