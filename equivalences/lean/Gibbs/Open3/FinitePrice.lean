import Gibbs.Open3.RealBudget

/-! # Counting the two kinds of fixed components -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Bicolor
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d k n R L a c r : ℕ} {Λ C X Y D F P T Ω : Region d}
  {A B : Flags d} {U V : Finset (Region d)} {M N : Sensor Λ} {x : Site d}
  {Z : Code Λ} {s t b : Bits Λ} {p : Site d → ℂ} {μ : ℂ} {γ : ℝ}

namespace Bath
variable {H : Bath Λ} {I J : Sensor Λ} {q : ℝ}

open Real

lemma site_sparse (Ω : Region d) : Sparse id Ω := by
  intro x
  have k : (Ω.filter fun y => id y = x) ⊆ {x} :=
    fun _ i => mem_singleton.mpr (mem_filter.mp i).2
  exact (card_le_card k).trans (by simp)

lemma object_hit (s : Scale d 50 480) (i : U ⊆ H.objects)
    (j : ∀ C ∈ U, ∃ x ∈ X, x ∈ C) :
    ∑ C ∈ U, Polymer.weight s.s C ≤ X.card := by
  refine le_trans ?_ (s.incident (site_sparse H.code.cells) X)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => pow_nonneg s.s0.le _)
  intro C k
  obtain ⟨x,w,l⟩ := j _ k
  exact mem_filter.mpr ⟨large_sub i k,x,w,x,l,near_self _ _⟩

lemma count_objects (s : Scale d 50 480) (i : U ⊆ H.objects) :
    ∑ C ∈ U, Polymer.weight s.s C ≤ Λ.card := by
  apply object_hit s i
  intro C j
  obtain ⟨x,t⟩ := (object_linked (i j)).1
  exact ⟨x,object_sub (i j) t,t⟩

variable {a b K : ℝ}

lemma pay_weight (s : Scale d 50 480) (e : b - log s.s ≤ a) (C : Region d) :
    priceAt a C ≤ exp (-b*C.card) * Polymer.weight s.s C := by
  rw [priceAt,Polymer.weight,← Real.exp_log s.s0,← Real.exp_nat_mul,← exp_add,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) C.card)]

lemma count_heavy (s : Scale d 50 480) (e : b - log s.s ≤ a)
    (h : 0 ≤ b) (i : U ⊆ H.objects) (k : ∀ C ∈ U, H.n+1 ≤ C.card) :
    ∑ C ∈ U, priceAt a C ≤ exp (-b*(H.n+1 : ℕ)) * Λ.card := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (count_objects s i) (exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun C j => (pay_weight s e C).trans ?_
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg s.s0.le _)
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (k _ j)) (neg_nonpos.mpr h))

lemma count_exceptional (s : Scale d 50 480) (e : -log s.s ≤ a) (i : U ⊆ H.objects)
    (j : ∀ C ∈ U, ∃ x ∈ X, x ∈ C) :
    ∑ C ∈ U, priceAt a C ≤ X.card := by
  refine (sum_le_sum fun C _ => ?_).trans (object_hit s i j)
  simpa using pay_weight s (b := 0) (by simpa using e : 0-log s.s ≤ a) C

lemma count_with_side (s : Scale d 50 480) (e : b - log s.s ≤ a) (h : 0 ≤ b)
    (v : H.code.cells ⊆ H.allowedSites ∪ X) :
    ∑ C ∈ H.objects, priceAt a C ≤ exp (-b*(H.n+1 : ℕ)) * Λ.card + X.card := by
  rw [← sum_filter_add_sum_filter_not H.objects (fun C => H.n+1 ≤ C.card)]
  refine add_le_add (count_heavy s e h (filter_subset ..) (fun _ i => (mem_filter.mp i).2))
    (count_exceptional s (by linarith) (filter_subset ..) ?_)
  intro C i
  obtain ⟨j,k⟩ := mem_filter.mp i
  have u := mem_filter.mp j
  have l : ¬ C ⊆ H.allowedSites := fun m => u.2.1 ⟨by omega,m⟩
  obtain ⟨x,y,z⟩ := not_subset.mp l
  exact ⟨x,(mem_union.mp (v ((mem_chunks.mp u.1).1 y))).resolve_left z,y⟩

end Bath
end Gibbs.Open3
