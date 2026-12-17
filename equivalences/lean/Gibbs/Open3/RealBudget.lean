import Gibbs.Open3.Enlarged

/-!
# Paying the positive background gas with a Peierls estimate

The short logarithm is paid for by half of the bare energy. The remaining
half covers the mass tilt and the total number of large components.
-/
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
variable {β : Type} [DecidableEq β] {L' B' : Finset β} {g : β → ListOf d → ℝ}
  {K : ℝ} {n' : β → ℕ} {T₀ : ℕ} {k' : β → Region d} {b : β → ℝ}

def priceAt (a : ℝ) (C : Region d) := exp (-a*C.card)

lemma product_price (u : Packed (grid id 50) U) (a : ℝ) :
    ∏ C ∈ U, priceAt a C = exp (-a*(flat U).card) := by
  rw [u.count,Nat.cast_sum,mul_sum,exp_sum]
  rfl

lemma cost_le (p : ∀ x ∈ H.code.cells, ‖H.price x‖ ≤ exp (-K)) (u : U ⊆ H.objects)
    (j : Packed (grid id 50) U) :
    ‖H.cost U‖ ≤ exp (-K*(flat U).card) := by
  rw [cost,if_pos j,Complex.norm_prod,mul_comm,exp_nat_mul,← prod_const]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun _ i => p _ (flat_sub (large_sub u) i))

def Peierls (H : Bath Λ) (L' : Finset β) (g : β → ListOf d → ℝ) (K : ℝ) :=
  ∀ U ⊆ H.objects, Packed (grid id 50) U →
    ∑ l ∈ L', g l U ≤ K/2 * (flat U).card

omit [DecidableEq β] in
lemma Peierls.pays (h : Peierls H L' g K)
    (p : ∀ x ∈ H.code.cells, ‖H.price x‖ ≤ exp (-K)) (u : U ⊆ H.objects) :
    exp (∑ C ∈ U, (C.card : ℝ)) *
    |Optional.absorb (fun V => ‖H.cost V‖) g L' U| ≤ ∏ C ∈ U, priceAt (K/2-1) C := by
  rw [Optional.absorb,abs_of_nonneg (mul_nonneg (norm_nonneg _) (exp_pos _).le)]
  by_cases j : Packed (grid id 50) U
  · rw [product_price j,← Nat.cast_sum,← j.count]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul (cost_le p u j) (exp_le_exp.mpr (h U u j)) (exp_pos _).le
        (exp_pos _).le) (exp_pos _).le).trans_eq ?_
    rw [← exp_add,← exp_add]
    congr 1
    ring
  rw [cost,if_neg j,norm_zero,zero_mul,mul_zero]
  exact prod_nonneg fun _ _ => (exp_pos _).le

omit [DecidableEq β] in
lemma individual (v : ∀ U ⊆ H.objects, ∀ x ∈ B', |g x U| ≤ b x)
    (e : ∑ x ∈ B', b x * exp (n' x) ≤ 1) : ∀ x ∈ B', b x ≤ 1 := by
  have h (x) (i : x ∈ B') : 0 ≤ b x :=
    (abs_nonneg _).trans (v _ (empty_subset _) _ i)
  intro x i
  exact (le_mul_of_one_le_right (h _ i) (one_le_exp (Nat.cast_nonneg (n' x)))).trans
    ((single_le_sum (f := fun y => b y * exp (n' y))
      (fun _ j => mul_nonneg (h _ j) (exp_pos _).le) i).trans e)

omit [DecidableEq β] in
def plan (z : H.code.cells ⊆ H.allowedSites)
    (la : Optional.full (fun U => ‖H.cost U‖) g (L' ∪ B') = H.gain M)
    (d' : Disjoint L' B')
    (short : Optional.Reads H.objects L' (shadow Λ) k' g)
    (long : Optional.Reads H.objects B' (shadow Λ) k' g)
    (width : ∀ x ∈ L', Small (k' x) (band T₀ H.n))
    (span : ∀ x ∈ B', Small (k' x) (radius T₀ * n' x))
    (p : ∀ x ∈ H.code.cells, ‖H.price x‖ ≤ exp (-K))
    (h : Peierls H L' g K) (a : ∑ C ∈ H.objects, priceAt (K/2-1) C ≤ 1)
    (v : ∀ U ⊆ H.objects, ∀ x ∈ B', |g x U| ≤ b x)
    (e : ∑ x ∈ B', b x * exp (n' x) ≤ 1) :
    Optional.Plan H.objects (body Λ T₀ H.n) card (radius T₀) (H.gain M) where
  label := β
  B := B'
  base := Optional.absorb (fun U => ‖H.cost U‖) g L'
  logTerm := g
  k := k'
  n := n'
  law := (Optional.absorb_full _ _ d').trans la
  locality := Optional.build (r := band T₀ H.n) (Λ := Λ)
    ⟨width,fun _ _ => hood_sub,fun _ _ => Subset.refl _⟩ short long (cost_factors _ _)
  paid := by
    have s := Optional.tilt_bound (m := fun C => (C.card : ℝ)) (n := fun x => (n' x : ℝ))
      (fun _ _ => (exp_pos _).le) (fun _ u => h.pays p u) v (individual v e) a e
    norm_num at s
    exact s
  width := fun _ i => body_small z i _
  span := span

end Bath
end Gibbs.Open3
