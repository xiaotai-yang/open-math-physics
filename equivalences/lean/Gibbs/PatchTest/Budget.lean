import Gibbs.Separation.Threshold

/-! # One exterior change suffices for the linear cost test -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.PatchTest
open CkgGap Contraction Recovery Separation
variable {d R r s ℓ a : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ : ℝ} {x y z : Site d} {ρ σ : State (Bits Λ)}

open Planar

def Paid (H : Sample d) (I : Region d) (r : ℕ) (b : ℝ) {S : Region d}
    (E : Exterior H.sites S) :=
  ∃ σ : State H.Space, Extends H E (annulus_sub.trans hood_sub :
    annulus H.sites I r ⊆ H.sites) σ ∧ σ.entropy H.target + 2 ≤ b*r

lemma pointwise (u : Bounds F R J) (k : Clusters F) (a : ℕ) (e : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ r : ℕ in atTop, ∀ H ∈ F, ∀ (I : Region d) (i : I ⊆ H.sites),
      I.Nonempty → Small I (a*r) → ∀ s ≥ 4*r, ∀ E : Exterior H.sites (hood H.sites I s),
      Paid H I r β E →
      trNorm ((reduce i (changed H E)).mat - (reduce i H.target).mat) ≤ ε := by
  obtain ⟨C,c,p,q,h⟩ := covariant k
  obtain ⟨K,a',o,t,j⟩ := Separation.decay u a p q
  obtain ⟨β,w,z⟩ := tune o t e
  refine ⟨β,w,?_⟩
  filter_upwards [z] with r l H m I i n y s v E v₁
  obtain ⟨δ,x,d₁,d₂,d₃⟩ := l
  apply distance_tests
  intro X g f
  rw [reduce_mean,changed_mean,reduce_mean]
  let B := E.shrink (hood_mono v) hood_sub
  rw [← E.shrink_value H.energy (hood_mono v) hood_sub]
  rcases (H.sites \ hood H.sites I (4*r)).eq_empty_or_nonempty with a₀|a₀
  · exact full (H := H) B _ (Subset.antisymm hood_sub (sdiff_eq_empty_iff_subset.mp a₀)) e
  obtain ⟨σ,σ₁,σ₂⟩ := v₁
  rw [d₂] at σ₂
  have V : Extends H B (annulus_sub.trans hood_sub :
      annulus H.sites I r ⊆ H.sites) σ := fun Y => (σ₁ Y).trans
        (E.shrink_value H.energy (hood_mono v) hood_sub _).symm
  have v₀ := shell u m i a₀ B V x d₁ (a := ε/8) σ₂ g f
    (u := price H I C c r) (fun _ => annular_covariance h m p i n f)
  refine v₀.trans (le_trans ?_ d₃)
  gcongr
  exact j H m I r i n y

end Gibbs.PatchTest
