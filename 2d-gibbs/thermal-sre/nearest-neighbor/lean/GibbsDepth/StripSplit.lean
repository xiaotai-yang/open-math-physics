import GibbsDepth.FieldsToPressure

/-!
# Completing a partially matched strip without a reference state (Lemma 20)

The paper proves Lemma 20 with a recovery channel that hardly disturbs the overlap on any input, Eq. (285), and
with the locality of the logarithm of a reduced reference density, Eq. (286). Neither is needed. The common
region `C` is the union of `M`, which contains the overlap `J`, the strip next to it and everything near the
vacancies, and of the rest `C'`. The sets `M` and `C'` overlap in a strip that stays away from the vacancies.

A state on `C` with a prescribed marginal on `J` is found by a minimization over fields `P` on `J`. The value of
the minimum is bounded from below with Lemma 8 for the pair `M`, `C'`. The field is a term inside one end of the
buffer `M ∩ C'`, so its size does not matter.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

open Reg

/-- **A strip away from the vacancies.** The common Hamiltonian `Kc` on `C = M ∪ C'` is `KM + K'`. The strip
`M ∩ C'` avoids the overlap `J` and the few registers `D₀` near the vacancies. Eq. (311) holds across this strip
for `KM - P` with every field `P` on `J` of norm at most `H₀`. The part of `KM` that acts on `D₀` has norm at
most `Λ₀`. -/
structure StripSplit {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (R i)] {C M C' J : Finset ι} (hM : M ⊆ C) (hC' : C' ⊆ C) (hJ : J ⊆ M) (D₀ : Finset ι)
    (Kc : Matrix (Part R C) (Part R C) ℂ) (KM : Matrix (Part R M) (Part R M) ℂ)
    (K' : Matrix (Part R C') (Part R C') ℂ) (η' H₀ Λ Λ₀ : ℝ) : Prop where
  cover : C ⊆ M ∪ C'
  avoid : Disjoint (M ∩ C') (J ∪ D₀)
  herm : KM.IsHermitian
  herm' : K'.IsHermitian
  split : Kc = placeSub hM KM + placeSub hC' K'
  /-- Lemma 8 across the strip, with a field on the overlap. -/
  joint : ∀ P : Matrix (Part R J) (Part R J) ℂ, P.IsHermitian → ‖P‖ ≤ H₀ →
    CompatiblePressure (KM - placeSub hJ P) K' η'
  /-- The Hamiltonian near the vacancies is small. -/
  local_ : ∃ (Kf : Matrix (Part R (M \ D₀)) (Part R (M \ D₀)) ℂ), Kf.IsHermitian ∧ ‖Kf‖ ≤ Λ ∧
    ‖KM - placeSub sdiff_subset Kf‖ ≤ Λ₀
  norm_le : ‖KM‖ ≤ Λ
  norm_le' : ‖K'‖ ≤ Λ
  dim_le : ∑ i ∈ C, Real.log (Fintype.card (R i)) ≤ Λ
  dim_near_le : ∑ i ∈ D₀, Real.log (Fintype.card (R i)) ≤ Λ₀

end GibbsDepth
