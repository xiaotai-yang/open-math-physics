import Gibbs.Insertion.Restriction
import Gibbs.Small.DeviationShells

/-! # An explicit split with a buffer of width n squared -/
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



lemma inside_bound (j : S ⊆ Λ) (e : Incident Λ V ε) (D : Interaction d) :
    Incident S (omitOn D S + V) ε := by
  intro x a
  apply le_trans _ (e.restrict j x a)
  apply sum_le_sum
  intro Z z
  simp only [Pi.add_apply,omitOn,if_pos (mem_supports.mp z).2,zero_add,le_refl]

lemma decompose (h : HermitianOn Λ D) (r : RangeOn Λ D R) (i : Incident Λ D J)
    (v : RangeOn Λ V R) (e : Incident Λ V ε) (j : 0 ≤ ε) (k : ε ≤ 1) (l : 0 ≤ J)
    (x : R ≤ n) (y : J+1 ≤ 2^n*ε) (X : Region d) :
    ∃ G : Energy (Bits Λ), Supported (hood Λ X (n^2)) G.mat ∧
      Split X (total Λ D+total Λ V) G R (J+1) ε := by
  let S := hood Λ X (n^2)
  have a : S ⊆ Λ := hood_sub
  let G := Energy.ofHermitian (total Λ (keep D S)) (keep_self h S).total
  have g : G.mat = total Λ (keep D S) := Energy.ofHermitian_mat _ _
  obtain ⟨m,o⟩ := cut_bounds r i (fun Z => (cut_support D S Z).1)
  obtain ⟨p,q⟩ := cut_bounds r i (fun Z => (cut_support D S Z).2)
  refine ⟨G,?_,⟨_,g,m,o.mono (by linarith)⟩,omitOn D S + V,?_,
    add_nonneg l zero_le_one,j,by simpa using p.add v,(q.add e).mono (by linarith),n,y,?_⟩
  · rw [g,keep_total a]
    exact Supported.of_local _ _
  · have t : total Λ (keep D S) + total Λ (omitOn D S) = total Λ D := by
      rw [←total_add,cut_add]
    rw [g,total_add,←t]
    abel
  · apply (inside_bound a e D).restrict
    exact hood_mono (by rw [sq]; exact Nat.mul_le_mul_left _ x)

end Gibbs.Insertion

