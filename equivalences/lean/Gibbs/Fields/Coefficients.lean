import Gibbs.Fields.Generating

/-! # Expand over subsets of the field support -/
noncomputable section
open Finset Filter Gibbs.Continuation
open scoped Topology Classical
namespace Gibbs.Fields
variable {α ι : Type} [Fintype α] {wt : α → ℝ} {b c : α → ι → Bool}
  {A S : Finset ι} {i : ι} {K δ C B p q : ℝ} {z : ℂ} {m n : ℕ}
def moment (wt : α → ℝ) (b : α → ι → Bool) (S : Finset ι) :=
  ∑ s, (wt s : ℂ) * ∏ i ∈ S, signal b s i

lemma expansion (wt : α → ℝ) (b : α → ι → Bool) (A : Finset ι) (z : ℂ) :
    Z wt b A z = ∑ S ∈ A.powerset, activity z ^ S.card * moment wt b S := by
  simp only [Z,term,prod_one_add,prod_mul_distrib,prod_const,moment,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => sum_congr rfl fun s _ => ?_
  ring

def Same (wt : α → ℝ) (b c : α → ι → Bool) (m : ℕ) :=
  ∀ S : Finset ι, S.card < m → moment wt b S = moment wt c S

lemma same_of_symmetry (u : ∀ S : Finset ι, S.card < m →
    ∃ e : Equiv.Perm α, ∀ s, wt (e s) = wt s ∧ ∀ i ∈ S, c (e s) i = b s i) :
    Same wt b c m := by
  intro S h
  obtain ⟨e,a⟩ := u S h
  unfold moment
  rw [← Equiv.sum_comp e (fun s => (wt s:ℂ) * ∏ i ∈ S, signal c s i)]
  apply sum_congr rfl
  intro s _
  rw [(a s).1]
  congr 1
  exact prod_congr rfl fun i l => by rw [signal,signal,(a s).2 _ l]

end Gibbs.Fields
