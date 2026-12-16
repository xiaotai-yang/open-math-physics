import Gibbs.Entropy.Kraus
import Gibbs.Quantum.Columns
import Gibbs.Quantum.Loss

/-! # Completely positive maps in one finite register -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.Feedback
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B C X Y Z V W : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ}
inductive CP (T : Generator μ) : Prop
  | mk {α : Type} [Fintype α] (V : α → Op μ) (apply : ∀ X, T X = Kraus.apply V X)

structure UCP (T : Generator μ) : Prop where
  cp : CP T
  one : T 1 = 1

theorem single (V : Op μ) : CP (sandwich V) := by
  exact .mk (fun _ : Unit => V) fun X => by simp [Kraus.apply]

theorem CP.add (p : CP T) (q : CP S) : CP (T+S) := by
  obtain ⟨V,v⟩ := p
  obtain ⟨W,w⟩ := q
  exact .mk (Sum.elim V W) fun X => by
    simp [v,w,Kraus.apply,Fintype.sum_sum_type]

theorem CP.mul (p : CP T) (q : CP S) : CP (T*S) := by
  cases p with
  | @mk α _ V v =>
  cases q with
  | @mk γ _ W w =>
  refine .mk (fun i : α × γ => W i.2 * V i.1) fun X => ?_
  simp only [ContinuousLinearMap.mul_apply,v,w,Kraus.apply,Fintype.sum_prod_type,
    Matrix.mul_sum, Matrix.sum_mul,conjTranspose_mul,Matrix.mul_assoc]

theorem CP.norm (p : CP T) : ‖T‖ ≤ ‖T 1‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun X => ?_
  obtain ⟨V,v⟩ := p
  rw [v,v]
  apply (column_cauchy V V X).trans
  rw [mul_right_comm,←sq,column_norm]
  simp only [Kraus.apply,mul_one,le_refl]

theorem UCP.norm [Nonempty μ] (p : UCP T) : ‖T‖ ≤ 1 :=
  p.cp.norm.trans (by rw [p.one,norm_one])

theorem UCP.bound [Nonempty μ] (p : UCP T) (X : Op μ) : ‖T X‖ ≤ ‖X‖ :=
  (T.le_of_opNorm_le p.norm X).trans (one_mul _).le

theorem UCP.schwarz (p : UCP T) : Schwarz T := by
  obtain ⟨⟨V,v⟩,h⟩ := p
  have e : ∑ i, (V i)ᴴ * V i = 1 := by simpa only [v,Kraus.apply,mul_one] using h
  rw [show ⇑T = Kraus.apply V from funext v]
  exact Kraus.schwarz V e

end Gibbs.Feedback
