import Gibbs.Decode.Probability

/-! # Expectations under the binary constraint Hamiltonian -/
noncomputable section
open Finset
open Gibbs.Parity hiding add_zero zero_add add_self
open Gibbs.Decode hiding total
open scoped Classical symmDiff
namespace Gibbs.Signals
local infixl:64 " ⊻ " => combine
variable {d n R r : ℕ} {Λ A B C S X Y : Region d} {Z : Code Λ}
  {p K : ℝ} {s t u : Bits Λ} {f g : Bits Λ → ℝ}

def shift (u : Bits Λ) : Equiv.Perm (Bits Λ) :=
  ⟨(· ⊻ u),(· ⊻ u),fun _ => invol _ _,fun _ => invol _ _⟩

def avg (Z : Code Λ) (p : ℝ) (f : Bits Λ → ℝ) :=
  (∑ s, price Z p s * f s) / Decode.total Z p

def test (f : Bits Λ → ℝ) := ∀ s, |f s| ≤ 1

lemma avg_const (Z : Code Λ) (o : 0 < p) (r : ℝ) : avg Z p (fun _ => r) = r := by
  rw [avg,← sum_mul,mul_comm]
  exact mul_div_cancel_right₀ r (total_pos Z o).ne'

lemma avg_invariant (h : Z.read u = ∅) (p : ℝ) (f : Bits Λ → ℝ) :
    avg Z p (fun s => f (s ⊻ u)) = avg Z p f := by
  rw [avg,avg,← Equiv.sum_comp (shift u) (fun s => price Z p s * f s)]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  have v : Z.read (s ⊻ u) = Z.read s := (Z.plus _ _).trans (by rw [h];exact symmDiff_bot _)
  change _ = price Z p (s ⊻ u) * _
  rw [price,price,v]
  rfl

lemma balanced (h : Z.read u = ∅) (p : ℝ) (k : ∀ s, f (s ⊻ u) = -f s) : avg Z p f = 0 := by
  have e := avg_invariant h p f
  simp only [k,avg,mul_neg,sum_neg_distrib,neg_div] at e
  unfold avg
  linarith

lemma test.mul (a : test f) (b : test g) : test (fun s => f s * g s) := by
  intro s
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (b s)).trans (a s)

lemma test.unit (s : ℝ) (h : |s| ≤ 1) : test (Λ := Λ) (fun _ => s) := fun _ => h


end Gibbs.Signals
