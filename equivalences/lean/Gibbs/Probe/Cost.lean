import Gibbs.Probe.Fixed

/-! # Charging an arbitrary enlarged set at the endpoint of the Gibbs factor -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Probe
open Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement Insertion Triple
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {A B P Q H : Op μ} {ξ : State ι} {Y : Op (μ × μ)}
  {X U V : Op ((μ × μ) × ι)} {a b c δ ε K J γ θ : ℝ}
variable {d s r t n m R : ℕ} {D G : Layout d} {Λ I S T W Z : Region d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {z : Site d} {M : Sample d} {V₀ : Interaction d}
  {w : Vacuum (D.pair G)} {U₀ : Op (D.V Λ × G.V Λ)}
variable {Ω : Op (Patch.Rep Λ × G.V Λ)}
  {v : Vacuum ((Layout.data d).pair G)} {H₀ : Op (Bits Λ)}

lemma cost_more (h : 0 ≤ δ) (q : δ * vol d s ≤ 1) (Λ I X : Region d) :
    LocalTest.cost δ (I ∪ hood Λ X s) ≤ LocalTest.cost δ I * exp (size Λ X s) := by
  rw [LocalTest.cost,LocalTest.cost,←exp_add]
  apply exp_le_exp.mpr
  have e : ((I ∪ hood Λ X s).card : ℝ) ≤ I.card + ((hood Λ X s).card : ℝ) := by
    exact_mod_cast card_union_le I _
  apply (mul_le_mul_of_nonneg_left e h).trans
  rw [mul_add]
  apply add_le_add le_rfl
  have u := vol_cost Λ X s (le_refl s)
  apply (mul_le_mul_of_nonneg_left u h).trans
  rw [mul_left_comm δ]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr (size_one _ _ _)) q).trans
    (sub_le_self _ zero_le_one)

lemma adj {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} (h : Placed D f i A) : Placed D f i Aᴴ := by
  induction h with
  | @term X B l k =>
    rw [conjTranspose_mul,←embed_star,(k.adjoint _).eq]
    exact .term l.adjoint k.adjoint
  | add _ _ a b => rw [conjTranspose_add]; exact .add a b

end Gibbs.Probe
