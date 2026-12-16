import Gibbs.Resolvent.Local
import Gibbs.Shell.Local

/-! # Preserving positivity in local approximations -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Resolvent
open Direct Purity Register Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {K D L P Q X Y : Op μ} {a b c t ε δ : ℝ}
variable {d n s r R : ℕ} {Λ I S : Region d} {B G : Layout d} {U V : Op (B.V Λ)}
  {i : I ⊆ Λ} {H : Sample d} {z : Site d} {C J e : ℝ}


lemma positive_near (k : U.PosSemidef) (l : ∃ X, Local B i X ∧ ‖X-U‖ ≤ ε) :
    ∃ Y, Local B i Y ∧ Y.PosSemidef ∧ ‖Y-U‖ ≤ 2*ε := by
  obtain ⟨X,h,p,x⟩ := Shell.symm_local k.isHermitian l
  let a := ‖U-X‖
  refine ⟨(a:ℂ) • (1:Op (B.V Λ)) + X,(Shell.scale ⟨_,map_one _⟩ _).add p,?_,?_⟩
  · have v := cap_norm (k.isHermitian.sub h)
    unfold Cap at v
    have y := v.add k
    rwa [show (a:ℂ) • (1:Op (B.V Λ)) + X =
      (a:ℂ) • (1:Op (B.V Λ)) - (U-X) + U by abel]
  rw [add_sub_assoc]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Complex.norm_real,norm_one,mul_one,norm_of_nonneg
    (show 0 ≤ a from norm_nonneg _)]
  unfold a
  rw [norm_sub_rev]
  exact (add_le_add x x).trans_eq (two_mul _).symm

lemma nearby (k : U.PosSemidef) (l : ∃ X, Local B i X ∧ ‖X-U‖ ≤ ε) (p : 0 ≤ b) :
    ∃ Y, Local B i Y ∧ ‖Y‖ ≤ 1 ∧ ‖Y-low U b‖ ≤ b*(2*ε) := by
  obtain ⟨X,v,h,q⟩ := positive_near k l
  exact ⟨_,on_support h v p,bound h p,(diff k h p).trans
    (mul_le_mul_of_nonneg_left q p)⟩

end Gibbs.Resolvent
