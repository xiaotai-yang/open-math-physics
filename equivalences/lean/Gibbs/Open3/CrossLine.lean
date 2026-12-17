import Gibbs.Open3.Potential

/-! # The side moment is the change in the number of violations -/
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

open Real Open3.Tube
variable {c : Scales d} {w β : ℂ} {s : Bits U.sites}

open scoped symmDiff
variable {v : Bits S.sites}

lemma side_pinned (S : Slab d) (i : x ∈ S.side S.edges) :
    x ∈ S.pins S.edges ∧ x ∉ S.corners S.edges := by
  obtain ⟨e,j,k⟩ := (S.sheet_read (full S).pins (Subset.refl _) (by decide : (1:ℤ)%2=1)).mp i
  refine ⟨(S.on_pins (Subset.refl _) e).mpr (Or.inl j),?_⟩
  intro u
  have t := (mem_filter.mp (mem_inter.mp u).2).2
  omega

lemma side_phase (i : x ∈ S.side S.edges) (v : Bits S.sites) :
    phase v x = 1 - if x ∈ (S.checks S.edges).read v then (2:ℂ) else 0 := by
  simp only [checks,(full S).pins.read_pin (S.side_pinned i).1,phase,sign]
  by_cases h : spins v x = 0
  · simp [h]
  simp [h]; ring

lemma side_moment (S : Slab d) (v : Bits S.sites) :
    moment (S.side S.edges) v = (↑(S.side S.edges).card:ℂ) -
      2 * (↑((S.checks S.edges).read v ∩ S.side S.edges).card:ℂ) := by
  have h : (S.side S.edges).filter (· ∈ (S.checks S.edges).read v) =
      (S.checks S.edges).read v ∩ S.side S.edges := by ext;simp [and_comm]
  rw [moment,sum_congr rfl (fun _ i => side_phase i v),sum_sub_distrib,← sum_filter,
    h,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_comm _ (2:ℂ)]

lemma toggle_count (A B : Region d) :
    (A ∆ B).card + 2*(A ∩ B).card = A.card+B.card := by
  have e : A ∆ B = (A \ B) ∪ (B \ A) := by
    ext;simp only [mem_symmDiff,mem_union,mem_sdiff]
  have d : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr fun _ i j => (mem_sdiff.mp i).2 (mem_sdiff.mp j).1
  rw [e,card_union_of_disjoint d]
  have l := card_sdiff_add_card_inter A B
  have k := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at k
  omega

theorem flip_count (S : Slab d) (v : Bits S.sites) :
    (↑(S.violations S.edges (v ⊻ S.sheet 1)):ℂ) =
      S.violations S.edges v + moment (S.side S.edges) v := by
  let A := (S.checks S.edges).read v
  let B := S.side S.edges
  have t : (A ∆ B) ∩ S.corners S.edges = A ∩ S.corners S.edges := by
    ext x
    by_cases i : x ∈ S.corners S.edges
    · have l : x ∉ B := fun h => (S.side_pinned h).2 i
      simp [mem_symmDiff,i,l]
    simp [i]
  rw [violations,violations,(S.checks S.edges).plus,S.side_moment]
  change (↑((A ∆ B).card + ((A ∆ B) ∩ S.corners S.edges).card) : ℂ) = _
  rw [t]
  have k := congrArg (fun n : ℕ => (n:ℂ)) (toggle_count A B)
  unfold A B at *
  push_cast at *
  linear_combination k

end Slab
end Gibbs.Open3
