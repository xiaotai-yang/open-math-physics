import Gibbs.Transport.Coefficients

/-! # Hermitian exterior coefficients for a crossing term -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transport
open Feedback Pieces Remote Recovery Separation
variable {d R r : ℕ} {Λ I U W V F X Y Z J : Region d} {H : Sample d}
  {i : I ⊆ Λ} {u : U ⊆ Λ} {j : I ⊆ H.sites}
  {ρ σ τ ν : State H.Space} {α β : State (Bits I)}
  {T S : Generator (Bits I)} {a b c t δ ε : ℝ}
theorem expansion (j : I ⊆ Λ) {A : Op (Bits Λ)}
    (h : Supported X A) (a : A.IsHermitian) :
    ∃ P B : Fin (4^(X ∩ I).card) → Op (Bits Λ),
      (∀ i, Letter (X ∩ I) (P i)) ∧
      (∀ i, (B i).IsHermitian ∧ ‖B i‖ ≤ ‖A‖ ∧ ∀ Z, Commute (B i) (localOp j Z)) ∧
      A = ∑ i, P i * B i := by
  have x := (inter_subset_right : X ∩ I ⊆ I)
  have w : Disjoint I (X \ I) := sdiff_disjoint.symm
  have g : Supported ((X ∩ I) ∪ (X \ I)) A := h.weaken (by
    intro z hz
    by_cases o : z ∈ I
    · exact mem_union_left _ (mem_inter.mpr ⟨hz,o⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hz,o⟩))
  obtain ⟨P,B,p,b,n,k⟩ := decompose (x.trans j) (w.mono_left x) g
  have c (i) := central_off (b i) j w
  have u (i) (Z) : Commute (B i)ᴴ (localOp j Z) := by
    apply Commute.star_left
    rw [←map_star]
    exact c i _
  refine ⟨P,fun i => (2:ℂ)⁻¹ • (B i + (B i)ᴴ),p,fun i => ⟨?_,?_,?_⟩,?_⟩
  · simp [Matrix.IsHermitian,add_comm]
  · rw [norm_smul,norm_inv,Complex.norm_ofNat]
    have y := (norm_add_le (B i) (B i)ᴴ)
    rw [l2_opNorm_conjTranspose] at y
    linarith only [y,n i]
  · intro Z
    exact ((c i Z).add_left (u i Z)).smul_left _
  calc
    A = (2:ℂ)⁻¹ • (A+Aᴴ) := by
      rw [a.eq,←two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
    _ = _ := by
      rw [k,conjTranspose_sum,← sum_add_distrib,smul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [conjTranspose_mul,(p i).herm.eq,
        (in_piece j ((p i).supp.weaken x) (u i)).eq,Matrix.mul_smul,Matrix.mul_add]

end Gibbs.Transport
