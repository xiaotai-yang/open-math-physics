import Gibbs.Marked.Derivative
import Gibbs.Marked.Factors

/-! # Bounded derivatives of the marked relative Gibbs operator -/
noncomputable section
open Finset Gibbs.Mask Gibbs.Dilute Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical
namespace Gibbs.Marked
variable {d r R k b : ℕ} {Λ X Y U T : Region d} {D V : Interaction d}
  {A B : Op (Bits Λ)} {J δ t : ℝ} {I : Finset (Region d)} {box : Region d → Region d}

def path (Λ : Region d) (D V : Interaction d) (box : Region d → Region d)
    (t : ℝ) (U : Region d) := frame (total Λ D) (applied Λ V box U) t
def insertion (Λ : Region d) (D V : Interaction d) (t : ℝ) (X : Region d) :=
  -(move (total Λ D) (t-1/2) (term Λ V X))

theorem dynamics (Λ : Region d) (D V : Interaction d) (box : Region d → Region d) :
    Dynamics Λ (Active Λ V) box (insertion Λ D V) (path Λ D V box) := by
  intro U _ t
  have f := frame_deriv (total Λ D) (applied Λ V box U) t
  have g : -(move (total Λ D) (t-1/2) (applied Λ V box U)) =
      ∑ X ∈ eligible (Active Λ V) box U, insertion Λ D V t X := by
    rw [applied,batch,move_sum,← sum_neg_distrib];rfl
  rw [g,Finset.sum_mul] at f
  exact f

lemma charges (g : Boxes Λ V k b box) (a : Base Λ D k J)
    (v : Incident Λ V δ) (i : U ⊆ Λ) (w : t ∈ Set.Icc (0:ℝ) 1) :
    ∑ X ∈ eligible (Active Λ V) box U, ‖insertion Λ D V t X‖ ≤
      Real.exp (2*(J*b)) * (δ * U.card) := by
  have z : |t-1/2| ≤ 1 := abs_le.mpr (by constructor <;> linarith [w.1,w.2])
  apply le_trans (b := Real.exp (2*(J*b)) * ∑ X ∈ eligible (Active Λ V) box U, ‖V X‖)
  · rw [mul_sum]
    refine sum_le_sum fun X j => ?_
    rw [insertion,norm_neg]
    exact g.cost a (mem_filter.mp j).1 z
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply v.budget i _ ((filter_subset _ _).trans active_sub)
  intro X j
  obtain ⟨_,s,x,p⟩ := box_terms active_sub (fun _ u => g.contain u) j
  exact not_disjoint_iff.mpr ⟨x,p,s p⟩

def tolerance (J : ℝ) (b : ℕ) (r : ℝ) :=
  (1/2) / (Real.exp (2*(J*b)) * ((2:ℝ)^b / r^b))

lemma tolerance_pos (J : ℝ) (b : ℕ) {q : ℝ} (h : 0 < q) : 0 < tolerance J b q := by
  unfold tolerance; positivity

lemma limit {q : ℝ} (g : Boxes Λ V k b box) (a : Base Λ D k J) (l : 0 < q)
    (v : Incident Λ V (tolerance J b q)) :
    SumLimit Λ (Active Λ V) box (insertion Λ D V) b q := by
  intro U i t w
  apply le_trans (mul_le_mul_of_nonneg_right (charges g a v i w) (by positivity))
  let c := Real.exp (2*(J*b)) * ((2:ℝ)^b / q^b)
  have p : 0 < c := by unfold c; positivity
  have e : tolerance J b q * c = 1/2 := div_mul_cancel₀ _ p.ne'
  exact le_of_eq (by rw [show (U.card : ℝ)/2 = U.card * (1/2:ℝ) by ring,← e];unfold c;ring)


end Gibbs.Marked
