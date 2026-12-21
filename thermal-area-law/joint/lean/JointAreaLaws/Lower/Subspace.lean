import JointAreaLaws.Lower.ClockComparison
import JointAreaLaws.Lower.Boltzmann

/-! Norm conservation and the column bound for zero-extension from
the legal sector. -/
noncomputable section
namespace JointAreaLaws.Lower
open Gibbs Matrix Real Finset

variable {X Y : Type} [Fintype X] [Fintype Y]

def plant (f : X ↪ Y) (v : X → ℂ) := Function.extend f v (fun _ => (0:ℂ))

omit [Fintype X] [Fintype Y] in
@[simp] theorem plant_in (f : X ↪ Y) (v : X → ℂ) (x : X) :
    plant f v (f x) = v x := f.injective.extend_apply _ _ _

omit [Fintype X] [Fintype Y] in
theorem plant_out (f : X ↪ Y) (v : X → ℂ) (y : Y) (h : y ∉ Set.range f) :
    plant f v y = 0 := Function.extend_apply' _ _ _ h

theorem plant_mass (f : X ↪ Y) (v : X → ℂ) : mass (plant f v) = mass v := by
  symm
  refine Fintype.sum_of_injective f f.injective _ _ ?_ ?_
  · intro y hy; simp [plant_out f v y hy]
  · intro x;rw [plant_in]

open Classical in
theorem tagged_sum (f : X ↪ Y) (g : Y → ℝ) :
    ∑ x,g (f x) = ∑ y, if y ∈ Set.range f then g y else 0 := by
  classical
  exact Fintype.sum_of_injective f f.injective _ _ (fun y hy => if_neg hy)
    (fun x => (if_pos (Set.mem_range_self x)).symm)

namespace Tape
variable {m n : ℕ} [NeZero m]

def injectGood (m n : ℕ) : Good m n ↪ Extended m n where
  toFun p := (p.1.val,p.2)
  inj' := fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun p : Extended m n => p.2) h)

omit [NeZero m] in
theorem rangeGood (p : Extended m n) :
    p ∈ Set.range (injectGood m n) ↔ Legal p.1 := by
  constructor
  · rintro ⟨q,rfl⟩;exact (legal_iff _).mp q.1.property
  exact fun h => ⟨(⟨p.1,(legal_iff _).mpr h⟩,p.2),rfl⟩

theorem expand_in (v : Space m n → ℂ) (p : Good m n) :
    expand v (injectGood m n p) = v (code m n p) := if_pos ((legal_iff _).mp p.1.property)

theorem expand_out (v : Space m n → ℂ) (p : Extended m n)
    (h : p ∉ Set.range (injectGood m n)) : expand v p = 0 := if_neg (mt (rangeGood p).mpr h)

theorem expand_mass (v : Space m n → ℂ) : mass (expand v) + off v = mass v := by
  classical
  have he : mass (expand v) = ∑ p : Good m n, ‖v (code m n p)‖^2 := by
    symm
    refine Fintype.sum_of_injective (injectGood m n) (injectGood m n).injective _ _ ?_ ?_
    · intro p hp;simp [expand_out v p hp]
    · intro p; rw [expand_in]
  rw [he,tagged_sum (code m n) (fun y => ‖v y‖^2),off,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem expand_dot (w : Extended m n → ℂ) (v : Space m n → ℂ) :
    star w ⬝ᵥ expand v = star (star v ⬝ᵥ plant (code m n) (w ∘ injectGood m n)) := by
  rw [dotProduct,dotProduct,star_sum]
  let f (p : Good m n) := star (w (injectGood m n p)) * v (code m n p)
  trans ∑ p, f p
  · symm
    refine Fintype.sum_of_injective _ (injectGood m n).injective _ _ ?_ ?_
    · intro p hp; simp [expand_out v p hp]
    · intro p;rw [expand_in];rfl
  · refine Fintype.sum_of_injective _ (code m n).injective _ _ ?_ ?_
    · intro p hp; simp [plant_out _ _ _ hp]
    · intro p;simp [f,star_mul'];exact mul_comm _ _

theorem expand_columns (ρ : State (Space m n)) (R : Energy (Extended m n)) (y : Extended m n) :
    ∑ i, ‖(R.Uᴴ *ᵥ expand (column ρ i)) y‖^2 ≤ 1 := by
  let w := column R.gibbs y
  let z := plant (code m n) (w ∘ injectGood m n)
  have h (i : Space m n) : (R.Uᴴ *ᵥ expand (column ρ i)) y =
      star ((ρ.Uᴴ *ᵥ z) i) := expand_dot w (column ρ i)
  simp only [h,norm_star]
  change mass (ρ.Uᴴ *ᵥ z) ≤ 1
  rw [mass_unitary (show ρ.Uᴴ ∈ unitary _ from Unitary.star_mem ρ.unit),plant_mass]
  apply le_trans _ (norm_column R.gibbs y).le
  exact sum_embed (injectGood m n) (fun _ => sq_nonneg _) (fun _ _ => mem_univ _)
    (injectGood m n).injective.injOn (fun _ _ => le_rfl)

end Tape
end JointAreaLaws.Lower
