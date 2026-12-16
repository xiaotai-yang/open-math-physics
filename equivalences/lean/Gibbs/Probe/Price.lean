import Gibbs.Probe.Endpoints

/-! # The same endpoint estimate after one additional local multiplier -/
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
variable {X₀ : Op (space G Λ)} {Y₀ : Op (Patch.Rep Λ)}

lemma ends_more {F : Op (Bits Λ) →L[ℂ] ℂ} {H : Op (Bits Λ)}
    (v : Ends F H n a) (u : a ≤ b) : Ends F H n b := by
  refine ⟨v.1.trans u,?_⟩
  intro X i A k
  have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u
    (exp_pos (size Λ X (n^4))).le) (norm_nonneg A)
  exact ⟨(v.2 X i A k).1.trans e,(v.2 X i A k).2.trans e⟩

lemma cost_pair (b : 0 ≤ δ) (e : δ*S.card ≤ 1/2) (k : 0 ≤ K) (I : Region d)
    (A : Op μ) (u : ‖B‖ ≤ c) :
    K * LocalTest.cost δ (I ∪ S) * ‖A*B‖ ≤
      2*(K * LocalTest.cost δ I * ‖A‖) * c := by
  have g := LocalTest.cost_pos δ I
  apply (mul_le_mul
    (mul_le_mul_of_nonneg_left (LocalTest.cost_union b e I) k)
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left u (norm_nonneg A)))
    (norm_nonneg _) (by positivity)).trans_eq
  ring

end Gibbs.Probe
