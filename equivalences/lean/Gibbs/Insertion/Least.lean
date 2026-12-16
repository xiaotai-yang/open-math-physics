import Gibbs.Insertion.StripBound

/-! # Using a least scalar bound in place of a maximizing test -/
noncomputable section
open Real Finset
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
variable {f : ℂ → ℂ} {ρ β l₀ τ : ℝ}

lemma improve_bound {P : ℝ → Prop} (p : 0 ≤ a) (q : 0 < u) (v : u < 1)
    (e : ∃ K, P K) (n : ∀ K, P K → 0 ≤ K)
    (y : ∀ K, P K → P (max a (u*K))) (t : ∀ K, P K → b ≤ K) :
    b ≤ a := by
  let S := {K | P K}
  have i : S.Nonempty := e
  have l : BddBelow S := ⟨0,fun K h => n K h⟩
  refine (le_csInf i (fun K k => t K k)).trans ?_
  by_contra! h
  have m : sInf S / u ≤ sInf S := by
    apply le_csInf i
    intro K k
    rw [div_le_iff₀ q,mul_comm]
    exact (le_max_iff.mp (csInf_le l (show max a (u*K) ∈ S from y K k))).resolve_left
      (not_le_of_gt h)
  rw [div_le_iff₀ q] at m
  have g : 0 ≤ sInf S := le_csInf i fun K k => n K k
  have r : 0 < sInf S := by linarith
  exact (mul_lt_of_lt_one_right r v).not_ge m

end Gibbs.Insertion

