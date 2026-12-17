import Gibbs.Open3.BackgroundMixing

/-! # Enlarging each background footprint by the short-interaction range -/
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

variable {T₀ : ℕ}

def band (T₀ n : ℕ) := 530*(T₀*(n+1))
def radius (T₀ : ℕ) := 600+1060*T₀
def body (Λ : Region d) (T₀ n : ℕ) (C : Region d) :=
  hood Λ (shadow Λ C) (band T₀ n)

lemma in_body (Λ : Region d) (T₀ n : ℕ) (C : Region d) :
    shadow Λ C ⊆ body Λ T₀ n C := sub_hood hood_sub

lemma object_sub (i : C ∈ H.objects) : C ⊆ Λ :=
  (mem_chunks.mp (mem_filter.mp i).1).1.trans H.code.inside

lemma object_linked (i : C ∈ H.objects) : Linked (grid id 50) C :=
  (mem_chunks.mp (mem_filter.mp i).1).2

lemma object_size (z : H.code.cells ⊆ H.allowedSites) (i : C ∈ H.objects) :
    H.n+1 ≤ C.card := by
  have v := (mem_filter.mp i).2.1
  by_contra! h
  exact v ⟨by omega,(mem_chunks.mp (mem_filter.mp i).1).1.trans z⟩

lemma body_small (z : H.code.cells ⊆ H.allowedSites) (i : C ∈ H.objects) (T₀ : ℕ) :
    Small (body Λ T₀ H.n C) (radius T₀ * C.card) := by
  have w : Small C (50*C.card) := fun _ a _ b => width (object_linked i) a b
  have g := small_hood (small_hood w Λ (120*C.card+52)) Λ (band T₀ H.n)
  intro x a y b
  apply (g _ a _ b).mono
  rw [band,radius,Nat.add_mul,Nat.mul_assoc]
  have h := Nat.mul_le_mul_left T₀ (object_size z i)
  have j := object_size z i
  omega

lemma distant (j : F ∈ H.objects)
    (e : ¬(overlap (body Λ T₀ H.n)).edge C F) : Remote (grid id 50) C F := by
  intro x a y b t
  have k : y ∈ Λ := object_sub j b
  have u : Near 50 x y := t
  exact e (.inr ⟨y,in_body _ _ _ _ (mem_hood.mpr
    ⟨k,x,a,u.mono (by omega)⟩),in_body _ _ _ _ (sub_hood (object_sub j) b)⟩)

lemma cost_factors (H : Bath Λ) (T₀ : ℕ) :
    Factors (overlap (body Λ T₀ H.n)) H.objects (fun U => ‖H.cost U‖) := by
  intro U i V j t
  have s := fun C u F v => distant (j v) (t C u F v)
  rw [← norm_mul]
  apply congrArg norm
  by_cases h : Packed (grid id 50) (U ∪ V)
  · simp only [cost,if_pos h,if_pos (h.shrink subset_union_left),
      if_pos (h.shrink subset_union_right),flat_join,prod_union (flat_remote s).disjoint]
  simp only [cost,if_neg h]
  split
  next u =>
    have z : ¬Packed (grid id 50) V := fun v => h (u.join v s)
    rw [if_neg z,mul_zero]
  rw [zero_mul]

end Bath
end Gibbs.Open3
