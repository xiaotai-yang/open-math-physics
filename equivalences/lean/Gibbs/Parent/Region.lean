import Gibbs.Parent.Norm

/-! # The parent on a patch has exactly the energy used in local equilibrium -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CKG CkgGap Double Rows
namespace Parent

variable {x y s t u v ν ω C c K b : ℝ}
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A B Y P : Op μ} {H : Energy κ} {F : Op μ →⋆ₐ[ℂ] Op κ}
open Alignment Register Purity
variable {d R n m : ℕ} {J : ℝ} {Λ I S T : Region d} {M : Sample d}
  {V : Interaction d} {G : Energy (Bits Λ)} {x₀ : Λ}

def termAt (G : Energy (Bits Λ)) (x : Λ) := ∑ a : Axis, seed G (onsite Λ (x,a))

def region (G : Energy (Bits Λ)) (I : Region d) :=
  ∑ x : Λ, if x.val ∈ I then termAt G x else 0

lemma termAt_psd (G : Energy (Bits Λ)) (x : Λ) : (termAt G x).PosSemidef := by
  rw [←Matrix.nonneg_iff_posSemidef]
  exact sum_nonneg (fun _ _ => (seed_psd _ _).nonneg)

lemma region_psd (G : Energy (Bits Λ)) (I : Region d) : (region G I).PosSemidef := by
  rw [←Matrix.nonneg_iff_posSemidef]
  apply sum_nonneg
  intro x _
  split
  · exact (termAt_psd _ _).nonneg
  exact le_rfl

lemma mean_sum {ρ : State μ} (U : ι → Op μ) :
    ρ.mean (∑ i, U i) = ∑ i, ρ.mean (U i) := by
  simp only [State.mean,Finset.mul_sum,trace_sum]

lemma region_mean {ρ : State (Bits Λ × Bits Λ)} {Z : Op (Bits Λ)}
    (G : Energy (Bits Λ)) (I : Region d)
    (v : Recovery.VectorState (idOp _) (idOp _) Z ρ) :
    (ρ.mean (region G I)).re = patch G I Z := by
  rw [region,mean_sum,Complex.re_sum,patch,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  by_cases k : x.val ∈ I
  · simp only [if_pos k,termAt,mean_sum,Complex.re_sum,fun P => seed_mean G P v]
  simp [k,State.mean]

end Parent
end Gibbs
