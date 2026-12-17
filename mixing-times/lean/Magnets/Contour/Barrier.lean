import Magnets.Contour.Accumulate

/-!
# A surface-order upper bound on the probability of a balanced cube

It suffices to estimate the probability of disagreements on each
prescribed cut. There is no spatial independence hypothesis.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Contour
variable {a z : Site d} {n k m : ℕ} {σ τ : Site d → Bool}
  {C D A B M V : Finset (Edge d)} {i j : Fin d} {b c : Bool}

variable {S₀ Γ Δ : Finset (Finset (Edge d))}

variable {p α B₀ : ℝ}
variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {s : Ω → Site d → Bool}

lemma CutSmall.moment (u : 2 ≤ d) (m : ∀ i, 0 ≤ μ i)
    (g : CutSmall μ s (cube a n) (tolerance d)) :
    ∑ i, μ i * exp ((minority (cube a n) (s i):ℝ)/(n+1:ℝ)) ≤
      exp ((cube a n).card / (8*((n:ℝ)+1))) := by
  let Λ := cube a n
  have r := (tolerance_pos d).le
  refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (expand u a n (s i)) (m i))).trans ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum (fun Δ h => g.one_term r (mem_powerset.mp h) n)).trans ?_
  refine le_trans ?_ (exp_le_exp.mpr (total_cost a n))
  rw [exp_sum,←prod_add_one]
  exact prod_le_prod
    (fun C _ => add_nonneg (mul_nonneg (extra_pos ..) (pow_nonneg r _)) zero_le_one)
    (fun C _ => add_one_le_exp _)

def balanced (Λ : Region d) (σ : Site d → Bool) := Λ.card ≤ 4 * minority Λ σ
instance (Λ : Region d) (σ : Site d → Bool) : Decidable (balanced Λ σ) :=
  inferInstanceAs (Decidable (Λ.card ≤ 4 * minority Λ σ))

def area (d n : ℕ) : ℝ := ((n:ℝ)+1)^(d-1)

lemma area_mul (u : 1 ≤ d) (a : Site d) (n : ℕ) :
    area d n * ((n:ℝ)+1) = (cube a n).card := by
  rw [area,←pow_succ,Nat.sub_add_cancel u,cube_card];push_cast;rfl

theorem CutSmall.barrier (u : 2 ≤ d) (m : ∀ i, 0 ≤ μ i)
    (g : CutSmall μ s (cube a n) (tolerance d)) :
    (∑ ω, if balanced (cube a n) (s ω) then μ ω else 0) ≤ exp (-(area d n)/8) := by
  have w := area_mul (by omega : 1 ≤ d) a n
  have o : 0 < (n:ℝ)+1 := by positivity
  apply le_of_mul_le_mul_right _ (exp_pos (area d n / 4))
  rw [sum_mul,←exp_add]
  refine le_trans ?_ ((g.moment u m).trans_eq ?_)
  · refine sum_le_sum fun i _ => ?_
    split
    · next v =>
      have l : ((cube a n).card:ℝ) ≤ 4 * minority (cube a n) (s i) := by exact_mod_cast
        (show (cube a n).card ≤ 4 * minority (cube a n) (s i) from v)
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ((le_div_iff₀ o).mpr ?_)) (m i)
      linarith only [l,w]
    rw [zero_mul]
    exact mul_nonneg (m i) (exp_nonneg _)
  congr 1
  rw [div_eq_iff (by positivity : (0:ℝ) < 8*(n+1:ℝ)).ne']
  linarith only [w]

theorem Small.barrier (u : 2 ≤ d) (m : ∀ i, 0 ≤ μ i)
    (g : Small μ s (cube a n) (tolerance d)) :
    (∑ ω, if balanced (cube a n) (s ω) then μ ω else 0) ≤ exp (-(area d n)/8) :=
  g.cuts.barrier u m

end Contour
end Magnets
