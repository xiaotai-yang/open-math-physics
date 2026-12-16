import Gibbs.Potential.Loss
import Gibbs.Potential.Minimize

/-! # A deterministic cut with simultaneous local information control -/
noncomputable section
open Finset Real
namespace Gibbs.Potential
open Marginals Transport
variable {d R r s m n w : ℕ} {Λ I S U Q T V P B W X Y Z Ω : Region d}
  {ρ ν : State (Bits Λ)} {x y z : Site d} {J a b c u ε δ t η : ℝ}
open Response
def combined (ρ ν : State (Bits Λ)) (Ω : Region d) (w : ℕ) (W : Region d) :=
  score ρ Ω w W + score ν Ω w W

def cost (d R : ℕ) (η : ℝ) := η / (2*R+1:ℝ)^d

lemma cost_pos (d R : ℕ) (p : 0 < η) : 0 < cost d R η := by unfold cost; positivity

theorem select (a : ρ.Faithful) (b : ν.Faithful) (p : R ≤ w) (h : 0 < η)
    (v : S ⊆ W) (k : W ⊆ Λ) (f : ∀ x ∈ W, ball x w ⊆ Ω) :
    ∃ U, S ⊆ U ∧ U ⊆ W ∧ cost d R η * (W \ U).card ≤
      combined ρ ν Ω w W - combined ρ ν Ω w S ∧
    ∀ x ∈ U, Disjoint S (patch U R x) → loss ρ U R w x ≤ η ∧ loss ν U R w x ≤ η := by
  have m {U V : Region d} (u : U ⊆ V) (r : V ⊆ Λ) :
      combined ρ ν Ω w U ≤ combined ρ ν Ω w V :=
    add_le_add (mono a u r _ _) (mono b u r _ _)
  obtain ⟨U,s,u,l,t⟩ := minimum (combined ρ ν Ω w) (cost d R η) v
    (fun _ j q => m j (q.trans k))
  refine ⟨U,s,u,l,fun x i o => ?_⟩
  have q := u.trans k
  have d' : ((patch U R x).card : ℝ) ≤ (2*R+1:ℝ)^d := by exact_mod_cast size_patch U R x
  have g := (t (patch U R x) hood_sub o).trans (mul_le_mul_of_nonneg_left d' (cost_pos d R h).le)
  rw [cost,div_mul_cancel₀ _ (by positivity)] at g
  unfold combined at g
  have z := f _ (u i)
  exact ⟨(drop a q p z).trans (by
           linarith only [g,mono b (show U \ patch U R x ⊆ U from sdiff_subset) q Ω w]),
         (drop b q p z).trans (by
           linarith only [g,mono a (show U \ patch U R x ⊆ U from sdiff_subset) q Ω w])⟩

end Gibbs.Potential
