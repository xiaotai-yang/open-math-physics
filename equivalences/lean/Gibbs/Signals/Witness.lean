import Gibbs.Signals.Energy

/-! # A uniform lower bound for each of the two operator witnesses -/
noncomputable section
open Finset
open Gibbs.Parity hiding add_zero zero_add add_self
open Gibbs.Decode hiding total
open scoped Classical symmDiff
namespace Gibbs.Signals
local infixl:64 " ⊻ " => combine
variable {d n R r : ℕ} {Λ A B C S X Y : Region d} {Z : Code Λ}
  {p K : ℝ} {s t u : Bits Λ} {f g : Bits Λ → ℝ}
open Matrix
open scoped Matrix.Norms.L2Operator Kronecker
variable {D E : Energy (Bits Λ)}

lemma cov_eq {f : Bits X → ℝ} {g : Bits Y → ℝ}
    (i : X ⊆ Λ) (j : Y ⊆ Λ) (h : D.mat = cost Z K (zeros Λ)) :
    ‖covariance D.gibbs (localOp i (op f)) (localOp j (op g))‖ =
    |avg Z (Real.exp (-K)) (fun s => observe i f s * observe j g s) -
      avg Z (Real.exp (-K)) (observe i f) * avg Z (Real.exp (-K)) (observe j g)| := by
  have m : op (observe i f) * op (observe j g) = op (fun s => observe i f s * observe j g s) := by
    simp only [op,diagonal_mul_diagonal,Complex.ofReal_mul]
  rw [covariance,observe_op,observe_op,m,mean h,mean h,mean h,
    ← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

theorem correlated (i : X ⊆ Λ) (j : Y ⊆ Λ) (h : D.mat = cost Z K (zeros Λ))
    (e : Accurate Z (Real.exp (-K)) n) (P : Bits Λ → Prop)
    (v : avg Z (Real.exp (-K)) (fun s => sign (P s)) = 0)
    (a : ∀ s t, Good Z 50 n s → Good Z 50 n t → Match X s t → (P s ↔ P t))
    (b : ∀ s t, Good Z 50 n s → Good Z 50 n t → Match Y s t → (P s ↔ P t)) :
    ∃ (A : Op (Bits X)) (B : Op (Bits Y)), ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧
      1/2 ≤ ‖covariance D.gibbs (localOp i A) (localOp j B)‖ := by
  obtain ⟨f,c,k⟩ := readout i P a
  obtain ⟨g,l,t⟩ := readout j P b
  refine ⟨op f,op g,c.op_bound,l.op_bound,?_⟩
  rw [cov_eq i j h]
  exact e.cov (c.observe i) (l.observe j) (fun _ => (sign_abs _).le)
    v (fun _ => sign_square _) k t

theorem visible (i : X ⊆ Λ) (h : D.mat = cost Z K (zeros Λ))
    (e : Accurate Z (Real.exp (-K)) n)
    (a : ∀ s t, Good Z 50 n s → Good Z 50 n t → ¬Match X s (t ⊻ u)) :
    ∃ A : Op (Bits X), ‖A‖ ≤ 1 ∧
      1 ≤ ‖(changed Z K u).gibbs.mean (localOp i A) - D.gibbs.mean (localOp i A)‖ := by
  obtain ⟨f,c,k⟩ := detector i a
  refine ⟨op f,c.op_bound,?_⟩
  rw [observe_op,mean_shift (changed_mat _ _ _),mean h,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  have q := e.lower (c.observe i) fun _ j => (k _ j).1
  have y := e.upper (f := fun s => observe i f (s ⊻ u))
    (fun _ => c _) (fun _ j => (k _ j).2)
  apply le_trans _ (neg_le_abs _)
  linarith


end Gibbs.Signals
