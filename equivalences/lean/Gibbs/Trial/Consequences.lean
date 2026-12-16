import Gibbs.Trial.Compare

/-! # Metric and divergence comparison for arbitrary faithful inputs -/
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

lemma framed (p : D.PosDef) : ∃ L : Energy μ, L.mat = D ∧ L.mat.PosDef := by
  refine ⟨Energy.ofHermitian _ p.isHermitian,Energy.ofHermitian_mat _ _,?_⟩
  rwa [Energy.ofHermitian_mat]

theorem Better.metric_le {A : Op ι} {B : Op ξ} {V : Matrix ι ξ ℂ}
    (h : Better D T Z A B V) (p : D.PosDef) (q : T.PosDef) (k : A.PosDef) (j : B.PosDef) :
    metric D T Z ≤ metric A B V := by
  obtain ⟨L,rfl,l⟩ := framed p
  obtain ⟨R,rfl,r⟩ := framed q
  obtain ⟨M,rfl,m⟩ := framed k
  obtain ⟨N,rfl,n⟩ := framed j
  rw [←metric_area l r,←metric_area m n]
  exact compare l r m n h continuous_const (fun _ _ => zero_le_one)

theorem Better.divergence_le {A B : Op ι}
    (h : Better D S (S-D) A B (B-A)) (p : D.PosDef) (q : S.PosDef) (k : A.PosDef)
    (j : B.PosDef) : Information.divergence S D ≤ Information.divergence B A := by
  obtain ⟨L,rfl,l⟩ := framed p
  obtain ⟨R,rfl,r⟩ := framed q
  obtain ⟨M,rfl,m⟩ := framed k
  obtain ⟨N,rfl,n⟩ := framed j
  rw [←divergence_area l r,←divergence_area m n]
  exact compare l r m n h cont (fun _ u => sub_nonneg.mpr u.2)

end Gibbs.Trial
