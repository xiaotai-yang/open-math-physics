import Magnets.Ward.Terms

/-! # Uniform bounds from the expansion -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}
variable {e : Term Λ} {α β γ : ℝ} {D : Op (Bits Λ) →ₗ[ℂ] Op (Bits Λ)}


lemma Expansion.collect (E : Expansion X r K) (S : Region 2) (p : 0 ≤ u)
    (F : Term Λ → Op (Bits Λ))
    (out : ∀ i ∈ E.all, Disjoint (E.term i).sites S → F (E.term i) = 0)
    (inside : ∀ i ∈ E.all, ¬Disjoint (E.term i).sites S → ‖F (E.term i)‖ ≤ (E.term i).fee*u) :
    ‖∑ i ∈ E.all, F (E.term i)‖ ≤ K*S.card*u := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (E.budget S) p))
  rw [Finset.sum_mul]
  refine sum_le_sum fun i h => ?_
  split
  · next t => rw [out i h t,norm_zero,zero_mul]
  · next t => exact inside i h t

lemma Expansion.pieces (E : Expansion X r K) (a : Axis) (p : Within S f)
    (h : Lipschitz u f) (i : 0 ≤ u) (v : n ≤ 7) :
    Pieces n (K*S.card*u) (X a f) := by
  intro D y
  rw [E.formula,map_sum]
  refine E.collect S i (fun e => D (e.part a f)) ?_ ?_
  · intro j _ t
    dsimp only
    rw [Term.silent _ _ p t,map_zero]
  · intro j _ _
    exact (y _ _ (((E.term j).support a).cmul _)).trans
      ((E.term j).part_bound a h i v)

lemma Term.turn_bound (e : Term Λ) (p : Lipschitz u f) (i : 0 ≤ u) (h : Supported S B)
    (t : Probe n D) (k : n ≤ 2) (a : Axis) :
    ‖D (e.part a f ◃ₘ B)‖ ≤ e.fee * (u*(cost S^n*‖B‖)) := by
  have q : Supported (e.sites ∪ S) (e.part a f ◃ₘ B) :=
    ((((e.support a).cmul (e.df f)).weaken subset_union_left)).turn (h.weaken subset_union_right)
  refine (t _ _ q).trans ?_
  have c := cost_nonneg (e.sites ∪ S)
  have m := cost_nonneg S
  calc
    _ ≤ (cost e.sites * cost S)^n * (‖e.part a f‖ * ‖B‖) :=
      mul_le_mul (pow_le_pow_left₀ c (union_cost _ _) _) (norm_turn _ _)
        (norm_nonneg _) (pow_nonneg (c.trans (union_cost _ _)) _)
    _ = cost e.sites^n * ‖e.part a f‖ * (cost S^n*‖B‖) := by ring
    _ ≤ e.fee*u*(cost S^n*‖B‖) :=
      mul_le_mul_of_nonneg_right (e.part_bound a p i (by omega)) (by positivity)
    _ = _ := by ring

lemma Expansion.power (E : Expansion X r K) (a : Axis) (q : 0 ≤ K)
    (h : Lipschitz u f) (i : 0 ≤ u) : Power (K*u) (X a f) := by
  intro k t D y B S j
  have c := cost_nonneg S
  rw [E.formula,turn_sumL,map_sum]
  refine (E.collect S (show 0 ≤ u*(cost S^k*‖B‖) by positivity)
    (fun e => D (e.part a f ◃ₘ B)) ?_ ?_).trans ?_
  · intro l _ d
    dsimp only [Term.part]
    rw [turn_comm (separate (((E.term l).support a).cmul _) j d),map_zero]
  · exact fun l _ _ => (E.term l).turn_bound h i j y t a
  calc
    _ ≤ K * cost S * (u * (cost S^k * ‖B‖)) := by
      have h : (S.card:ℝ) ≤ cost S := le_add_of_nonneg_left (by norm_num)
      gcongr
    _ = _ := by ring

lemma Expansion.focus (E : Expansion X r K) (p : Within (ball x s) f) (a : Axis) :
    Supported (ball x (s+r)) (X a f) := by
  rw [E.formula]
  refine supported_sum fun i t => ?_
  by_cases h : Disjoint (E.term i).sites (ball x s)
  · rw [Term.silent _ _ p h]
    exact supported_zero _
  obtain ⟨y,m,v⟩ := not_disjoint_iff.mp h
  exact (((E.term i).support a).weaken (fun z u =>
    mem_ball.mpr ((mem_ball.mp v).trans (E.small i t y m z u)))).cmul _

end Magnets.Ward
