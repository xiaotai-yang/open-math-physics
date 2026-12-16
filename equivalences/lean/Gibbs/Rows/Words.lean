import Gibbs.Rows.Multiply

/-! # From one filtered letter to every Pauli word and its adjoint -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}
open Ordered
variable {d R n : ℕ} {Λ S : Region d} {V : Interaction d} {J r T : ℝ}
  {H : Energy (Bits Λ)} {Z : Op (Bits Λ)}
open Equilibrium
variable {η K L w p c : ℝ} {X : Region d} {U : Op (Bits Λ)}

def Approx (D : Energy μ) (Y P : Op μ) (w K η : ℝ) :=
  ∃ A, ‖A-P‖ ≤ η ∧ Control D Y A w K ∧ Control D Y Aᴴ w K

lemma Approx.one [Nonempty μ] (D : Energy μ) (Y : Op μ) (w : ℝ) (b : 2 ≤ K) (e : 0 ≤ η) :
    Approx D Y 1 w K η := by
  have h := (Control.one D Y w).enlarge b
  exact ⟨1,by simpa using e,h,by rw [conjTranspose_one];exact h⟩

lemma Approx.cons (a : Approx D Y P w K η)
    (b : Approx D Y B w L (3^n*η)) (u : ‖P‖ = 1) (v : ‖B‖ = 1) (e : η ≤ 1) :
    Approx D Y (P*B) w (2*K*L) (3^(n+1)*η) := by
  obtain ⟨A,r,i,j⟩ := a
  obtain ⟨C,f,g,h⟩ := b
  refine ⟨A*C,?_,i.mul g,?_⟩
  · have z : ‖A‖ ≤ 2 := by linarith [norm_le_norm_sub_add A P]
    rw [show A*C-P*B = A*(C-B)+(A-P)*B by noncomm_ring]
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul z f (norm_nonneg _) zero_le_two))
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right r (norm_nonneg _)))).trans ?_)
    rw [v,mul_one,pow_succ]
    linarith [le_mul_of_one_le_left ((norm_nonneg _).trans r)
      (one_le_pow₀ (n := n) (by norm_num : (1:ℝ) ≤ 3))]
  rw [conjTranspose_mul,show 2*K*L = 2*L*K by ring]
  exact h.mul j

lemma word (_g : 2 ≤ K) (e : 0 ≤ η) (m : η ≤ 1)
    (l : ∀ x : Λ, x.val ∈ S → ∀ a, Approx H Z (Recovery.slot x a) w K η)
    (i : X ⊆ S) (b : Product Λ X U) :
    Approx H Z U w (2*(2*K)^X.card) (3^X.card*η) := by
  induction b with
  | nil =>
    simp only [card_empty,pow_zero,mul_one,one_mul]
    exact .one _ _ _ le_rfl e
  | @cons X P x h a b ih =>
    rw [card_insert_of_notMem h,pow_succ' (2*K),mul_left_comm 2 (2*K)]
    exact (l x (i (mem_insert_self _ _)) a).cons (ih ((subset_insert _ _).trans i))
      (unit_norm (Recovery.slot_letter x a).word.unitary) (unit_norm b.letter.word.unitary) m

end Rows
end Gibbs
