import Gibbs.Potential.Monotone

/-! # Selecting a nearly full layer by a finite minimum -/
noncomputable section
open Finset Real
namespace Gibbs.Potential
open Marginals Transport
variable {d R r s m n w : ℕ} {Λ I S U Q T V P B W X Y Z Ω : Region d}
  {ρ ν : State (Bits Λ)} {x y z : Site d} {J a b c u ε δ t η : ℝ}
/-- One minimization simultaneously controls every permissible deletion.
No randomness or distinct arrival times are required. -/
theorem minimum (G : Region d → ℝ) (a : ℝ) (s : S ⊆ W)
    (m : ∀ U, S ⊆ U → U ⊆ W → G S ≤ G U) :
    ∃ U, S ⊆ U ∧ U ⊆ W ∧ a * (W \ U).card ≤ G W - G S ∧
    ∀ X ⊆ U, Disjoint S X → G U - G (U \ X) ≤ a * X.card := by
  let M := W.powerset.filter (fun U => S ⊆ U)
  have mem (U) : U ∈ M ↔ U ⊆ W ∧ S ⊆ U := by simp [M]
  have e : W ∈ M := (mem W).mpr ⟨Subset.refl _,s⟩
  obtain ⟨U,k,h⟩ := M.exists_min_image (fun T => G T - a*T.card) ⟨W,e⟩
  obtain ⟨p,q⟩ := (mem U).mp k
  have count {A B : Region d} (v : A ⊆ B) : ((B \ A).card : ℝ) + A.card = B.card := by
    exact_mod_cast card_sdiff_add_card_eq_card v
  refine ⟨U,q,p,?_,?_⟩
  · linarith only [h W e,congrArg (a * ·) (count p),m U q p]
  · intro X x d
    have t : U \ X ∈ M :=
      (mem _).mpr ⟨sdiff_subset.trans p,subset_sdiff.mpr ⟨q,d⟩⟩
    linarith only [h _ t,congrArg (a * ·) (count x)]

end Gibbs.Potential
