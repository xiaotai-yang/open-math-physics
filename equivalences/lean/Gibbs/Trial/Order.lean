import Gibbs.Trial.Consequences

/-! # Larger denominators decrease the metric -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Trial
open Information
open Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {L P : Energy μ} {R : Energy κ} {Q : Energy ι}
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

lemma step (u : t ∈ Set.Icc (0:ℝ) 1) {a b c x y z : ℝ}
    (e : a = b) (k : x ≤ y) (m : z ≤ c) :
    2*a-(1-t)*y-t*c ≤ 2*b-(1-t)*x-t*z :=
  sub_le_sub (sub_le_sub (by rw [e]) (mul_le_mul_of_nonneg_left k (sub_nonneg.mpr u.2)))
    (mul_le_mul_of_nonneg_left m u.1)

omit [DecidableEq μ] [DecidableEq κ] in
lemma increase (a : D ≤ A) (b : T ≤ N) (Z : Matrix μ κ ℂ) : Better A N Z D T Z := by
  intro t u W
  refine ⟨W,step u rfl ?_ ?_⟩
  · rw [Skew.symm D,Skew.symm A]
    exact mono_pair (posSemidef_self_mul_conjTranspose _).nonneg a
  rw [Skew.symm T,Skew.symm N]
  exact mono_pair (posSemidef_conjTranspose_mul_self _).nonneg b

omit [Fintype μ] [DecidableEq μ] in
lemma enlarge (p : D.PosDef) (a : D ≤ A) : A.PosDef := by
  have k := p.add_posSemidef (Matrix.le_iff.mp a)
  rwa [add_comm,sub_add_cancel] at k

theorem antitone (p : D.PosDef) (q : T.PosDef) (a : D ≤ A) (b : T ≤ N) (Z : Matrix μ κ ℂ) :
    metric A N Z ≤ metric D T Z :=
  (increase a b Z).metric_le (enlarge p a) (enlarge q b) p q

end Gibbs.Trial
