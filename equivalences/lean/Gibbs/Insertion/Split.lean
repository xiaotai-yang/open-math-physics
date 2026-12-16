import Gibbs.Insertion.Compact

/-! # Derivative control during a local change of evolution -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Weak
variable {D V : Interaction d} {A B H : Op (Bits Λ)} {F : Op (Bits Λ) →L[ℂ] ℂ}
  {μ : Type} [Fintype μ] [DecidableEq μ] {P U : Op μ}

variable {G : Energy (Bits Λ)} {ρ β : ℝ}



structure Split (X : Region d) (H : Op (Bits Λ)) (G : Energy (Bits Λ))
    (R : ℕ) (J ε : ℝ) : Prop where
  source : ∃ D : Interaction d, G.mat = total Λ D ∧ RangeOn Λ D R ∧ Incident Λ D J
  rest : ∃ V : Interaction d, H-G.mat = total Λ V ∧ Residual Λ X V R J ε

lemma Split.nonneg (p : Split X H G R J ε) : 0 ≤ J ∧ 0 ≤ ε := by
  obtain ⟨_,_,v⟩ := p.rest
  exact ⟨v.globalRate,v.localRate⟩

lemma Split.deriv (p : Split X H G R J ε) (g : Short d R J ρ)
    (t : |x| ≤ 1) (l : v ∈ Set.Icc (0:ℝ) u) (w : u ≤ ρ)
    (i : Y ⊆ Λ) (h : Supported (X ∪ Y) A) (n : 0 ≤ K)
    (o : Guard (track F G H x u v) X R J ε K v) :
    ∃ y : ℂ, HasDerivAt (fun r => track F G H x u r A) y v ∧
      ‖y‖ ≤ K/2*‖A‖*(penalty R J ε X Y v*cost R J ε X Y) := by
  obtain ⟨D,a,b,c⟩ := p.source
  obtain ⟨V,e,f⟩ := p.rest
  refine ⟨_,track_deriv _ _ _ _ _ _ _,?_⟩
  rw [norm_smul,vertical_norm]
  apply (mul_le_of_le_one_left (norm_nonneg _) t).trans
  have y : ‖vertical (-(x*(u-v)))‖ ≤ ρ := by
    rw [vertical_norm,abs_neg,abs_mul,abs_of_nonneg (sub_nonneg.mpr l.2)]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr l.2) t).trans
      ((sub_le_self u l.1).trans w)
  rw [e,a]
  exact o.rate n i h f b c l.1 (l.2.trans w) g y

end Gibbs.Insertion

