import Gibbs.Open3.Indicators

/-! # Exact diagonal entries of the retained checks -/
noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator ComplexOrder
namespace Gibbs.Open3
variable {d k n : ℕ} {Λ X Y E F : Region d} {x : Site d}
  {V D : Interaction d} {K J : ℝ}

variable {U : Site d → Region d} {a : Alarm d}

def kept (E : Region d) (U : Site d → Region d) (Λ : Region d) :=
  E.filter (fun x => U x ⊆ Λ)

def seen (E : Region d) (a : Alarm d) (s : Bits Λ) :=
  E.filter (a Λ s)

lemma seen_congr (e : E = F) (a : Alarm d) (s : Bits Λ) : seen E a s = seen F a s :=
  e ▸ rfl

lemma charge_one (i : (U x).Nonempty)
    (h : ∀ j : U x ⊆ Λ, ∀ s, a (U x) (selectBits j s) x ↔ a Λ s x) :
    total Λ (Assembly.single (U x) (localAlarm U a K x)) =
      diagonal fun s => if U x ⊆ Λ ∧ a Λ s x then (K:ℂ) else 0 := by
  by_cases j : U x ⊆ Λ
  · rw [Assembly.inside j i,localAlarm,localOp_diagonal]
    congr 1
    funext s
    simp [j,h j,apply_ite Complex.ofReal]
  rw [Assembly.outside j]
  simp [j,diagonal_zero]

theorem charges_total (i : ∀ x ∈ E, (U x).Nonempty)
    (h : ∀ x ∈ E, ∀ j : U x ⊆ Λ, ∀ s, a (U x) (selectBits j s) x ↔ a Λ s x) :
    total Λ (charges E U a K) =
      diagonal fun s => (K:ℂ) * (seen (kept E U Λ) a s).card := by
  rw [charges,Assembly.decompose]
  have l := sum_congr (s₁ := univ) (s₂ := univ) rfl
    (fun x (_ : x ∈ (univ : Finset E)) => charge_one (K := K) (i _ x.property) (h _ x.property))
  rw [l,sum_diagonal]
  congr 1
  funext s
  have p : (∑ x : E, if U x ⊆ Λ ∧ a Λ s x then (K:ℂ) else 0) =
      (∑ x ∈ E, if U x ⊆ Λ ∧ a Λ s x then (K:ℂ) else 0) := (sum_subtype E (fun _ => Iff.rfl)
    (fun x => if U x ⊆ Λ ∧ a Λ s x then (K:ℂ) else 0)).symm
  rw [p,← sum_filter,sum_const,nsmul_eq_mul,mul_comm,seen,kept,filter_filter]

end Gibbs.Open3
