import Gibbs.Insertion.Allowance

/-! # All signed times on a uniform interval -/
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



lemma orientation (t : ℝ) : ∃ x : ℝ, |x| ≤ 1 ∧ vertical x*↑|t| = vertical t := by
  rcases le_total 0 t with l|l
  · exact ⟨1,by norm_num,by rw [abs_of_nonneg l];simp [vertical,mul_comm]⟩
  · refine ⟨-1,by norm_num,?_⟩
    rw [abs_of_nonpos l]
    unfold vertical
    push_cast
    ring

structure Control (H : Op (Bits Λ)) (n R : ℕ) (J ε ρ : ℝ) : Prop where
  npos : 1 ≤ n
  nonneg : 0 ≤ J
  short : Short d R J ρ
  full : ∃ V, H = total Λ V ∧ RangeOn Λ V R ∧ Incident Λ V J
  split : ∀ X, ∃ G : Energy (Bits Λ), Supported (hood Λ X (n^2)) G.mat ∧ Split X H G R J ε

lemma control (h : HermitianOn Λ D) (r : RangeOn Λ D R) (i : Incident Λ D J)
    (v : RangeOn Λ V R) (e : Incident Λ V ε) (j : 0 ≤ ε) (k : ε ≤ 1) (l : 0 ≤ J)
    (x : R ≤ n) (y : J+1 ≤ 2^n*ε) (u : 1 ≤ n) (w : Short d R (J+1) ρ) :
    Control (total Λ D+total Λ V) n R (J+1) ε ρ :=
  ⟨u,by linarith,w,⟨D+V,(total_add _ _ _).symm,by simpa using r.add v,
    (i.add e).mono (by linarith)⟩,decompose h r i v e j k l x y⟩

lemma Control.shift (g : Control H n R J ε ρ)
    (o : Bound F (n^4) K b) (m : 0 ≤ K) (p : 0 ≤ b) (q : b ≤ 2)
    (t : |x| ≤ ρ) :
    Bound (F.comp (run H (vertical x))) (n^4) K (b+loss d R n ε) := by
  intro X i A h
  obtain ⟨G,u,z⟩ := g.split X
  obtain ⟨y,a,l⟩ := orientation x
  rw [ContinuousLinearMap.comp_apply,←l]
  exact o.move m p q i g.npos u z g.short a (abs_nonneg _) t h

end Gibbs.Insertion

