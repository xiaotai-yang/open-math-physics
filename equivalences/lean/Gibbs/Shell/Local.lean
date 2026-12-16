import Gibbs.Front.Outside
import Gibbs.Parent.Localization
import Gibbs.LocalTest.Support

/-! # Hermitian local approximations with no loss in the error -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Shell
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Averaging
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {d R N n r s k : ℕ} {Λ I W S : Region d} {x y : Site d} {h : I.Nonempty}
  {a b c u v C D L J M T : ℝ}
  {A B K H : Op μ}

  {D₀ : Layout d} {U V X : Op (D₀.V Λ)} {i : I ⊆ Λ} {j : W ⊆ Λ}
  {G : Energy (Bits Λ)} {F : Family d} {Z : Sample d} {ε : ℝ}
open Front
open scoped Classical

lemma scale (l : Local D₀ i U) (c : ℂ) : Local D₀ i (c • U) := by
  obtain ⟨X,rfl⟩ := l
  exact ⟨c • X,map_smul _ _ _⟩

lemma difference (l : Local D₀ i U) (w : Local D₀ i V) : Local D₀ i (U-V) := by
  obtain ⟨X,rfl⟩ := l
  obtain ⟨Y,rfl⟩ := w
  exact ⟨X-Y,map_sub _ _ _⟩

lemma symm_local (g : X.IsHermitian) (m : ∃ U, Local D₀ i U ∧ ‖U-X‖ ≤ ε) :
    ∃ V, V.IsHermitian ∧ Local D₀ i V ∧ ‖V-X‖ ≤ ε := by
  obtain ⟨U,l,h⟩ := m
  refine ⟨(2:ℂ)⁻¹ • (U+Uᴴ),?_,scale (l.add l.adjoint) _,?_⟩
  · simp only [IsHermitian,conjTranspose_smul,conjTranspose_add,conjTranspose_conjTranspose]
    rw [add_comm Uᴴ U]
    simp
  have k : (2:ℂ)⁻¹ • (U+Uᴴ)-X = (2:ℂ)⁻¹ • ((U-X)+(U-X)ᴴ) := by
    rw [conjTranspose_sub,g.eq,←add_sub_add_comm,smul_sub,←two_smul ℂ X,
      inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  rw [k,norm_smul,norm_inv,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans
  rw [l2_opNorm_conjTranspose]
  linarith only [h]

end Gibbs.Shell
