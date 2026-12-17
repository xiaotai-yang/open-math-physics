import Magnets.Block.Rotate
import Magnets.Relative.Compression

/-! # Relative estimates under any subsequent unitary changes of basis -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets


open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {ρ σ τ ω : State μ} {D : Energy μ} {A B F G U H : Op μ} {z b a p q : ℝ}

variable {L N R T X Y : Op μ} {ε δ c u : ℝ}
open Gibbs.Detector


lemma rotate_charge (u : Gate μ) (ρ : State μ) (H X : Op μ) :
    charge ρ H (u.valᴴ * X) = charge ρ (turn u H) X := by
  rw [charge,charge,conjTranspose_mul,conjTranspose_conjTranspose,
    show 1 + turn u H = turn u (1+H) by rw [map_add,map_one],turn_eq]
  simp only [Matrix.mul_assoc]

lemma Relative.turn (p : Relative H R ε) (u : Gate μ) :
    Relative (Chiral.turn u H) (Chiral.turn u R) ε := by
  intro ρ X Y
  have h := p ρ (u.valᴴ*X) (u.valᴴ*Y)
  rw [rotate_charge,rotate_charge,conjTranspose_mul,conjTranspose_conjTranspose] at h
  simpa only [turn_eq,Matrix.mul_assoc] using h

lemma Relative.sum {ι : Type*} (s : Finset ι) {F : ι → Op μ} {f : ι → ℝ}
    (h : ∀ i ∈ s, Relative H (F i) (f i)) : Relative H (∑ i ∈ s, F i) (∑ i ∈ s, f i) := by
  intro ρ X Y
  rw [Finset.mul_sum,Finset.sum_mul,←State.meanMap_apply,map_sum,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i k => h _ k ρ X Y)

lemma Relative.const {ι : Type*} (s : Finset ι) {F : ι → Op μ}
    (h : ∀ i ∈ s, Relative H (F i) ε) : Relative H (∑ i ∈ s, F i) (s.card*ε) := by
  simpa only [sum_const,nsmul_eq_mul] using Relative.sum s (f:=fun _ => ε) h

lemma turn_state (u : Gate μ) (ρ : State μ) (H : Op μ) :
    avg (ρ.conjBy u.property) (turn u H) = avg ρ H := by rw [avg,turn_mean];rfl

end Chiral
end Magnets
