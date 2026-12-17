import Magnets.Coins.Replace

/-! # Conditional integration on a random set of untouched edges -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}
open Filter
variable {α : Type*} [DecidableEq α] {K F G : Finset α} {p q : ℝ}
variable {i : α} {L U : Finset α} {f g : Finset α → ℝ} {A B : Finset α → Prop}

variable {T : Finset α → Finset α}

lemma partition_average (p : ℝ) (k : ∀ F ⊆ K, T F ⊆ K) (f : Finset α → ℝ) :
    expect p K f =
      ∑ L ∈ K.powerset, expect p K (fun F => if T F = L then f F else 0) := by
  rw [←expect_sum]
  apply expect_congr
  intro F u
  exact (sum_ite_eq_of_mem K.powerset (T F) (fun _ => f F) (mem_powerset.mpr (k F u))).symm

lemma Fresh.resample (k : Fresh K T) (p : ℝ) (f : Finset α → ℝ) :
    expect p K f =
      expect p K (fun F => expect p (T F) (fun G => f (replacePart (T F) F G))) := by
  rw [partition_average p k.1 f,partition_average p k.1
    (fun F => expect p (T F) (fun G => f (replacePart (T F) F G)))]
  refine sum_congr rfl fun L m => ?_
  have a := mem_powerset.mp m
  rw [resample_fixed p a]
  refine expect_congr p fun F u => ?_
  by_cases w : T F = L
  · rw [if_pos w,w]
    exact expect_congr _ fun G v => if_pos ((k.stable u a v).mpr w)
  rw [if_neg w]
  refine (expect_congr p (g:=fun _ => 0) ?_).trans (expect_const p L 0)
  exact fun G v => if_neg (mt (k.stable u a v).mp w)

lemma Fresh.bound (k : Fresh K T) (h : p ∈ Set.Icc (0:ℝ) 1)
    (a : ∀ F ⊆ K, expect p (T F) (fun G => f (replacePart (T F) F G)) ≤ g F) :
    expect p K f ≤ expect p K g :=
  (k.resample p f).trans_le (expect_le h a)

end Magnets
