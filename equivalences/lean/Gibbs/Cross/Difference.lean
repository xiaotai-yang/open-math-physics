import Gibbs.Cross.Inside

/-! # Two contributions to the local error, from the perturbation and the remote boundary -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Cross
open Insertion CKG CkgGap Double Rows Parent Alignment Register Purity
variable {d R n m s k : ℕ} {Λ X Y S T B : Region d} {M : Sample d}
  {a b c u v x y t r J K L δ ε : ℝ} {V : Interaction d}
  {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A P : Op μ} {H : Energy κ} {Q : Op κ} {F : Op μ →⋆ₐ[ℂ] Op κ}
variable {W : Interaction d} {Z : Region d}

lemma difference_total (i : S ⊆ Λ) (V W : Interaction d) :
    total Λ V + total Λ W - localOp i (total S V) = total Λ (omitOn V S + W) := by
  rw [←keep_total, total_add]
  have u : total Λ (keep V S) + total Λ (omitOn V S) = total Λ V := by
    rw [←total_add,cut_add]
  rw [←u]
  abel

lemma boundary_bracket (h : RangeOn Λ V R) (g : Incident Λ V J) (j : 0 ≤ J)
    (y : RangeOn Λ W R) (w : Incident Λ W ε) (e : 0 ≤ ε)
    (l : T ⊆ S) (i : S ⊆ Λ) (z : Z ⊆ Λ) (f : hood Λ T R ⊆ S) (k : hood Λ S R ⊆ Z)
    {A : Op (Bits S)} {P : Op (Bits T)} (p : ‖A‖ ≤ a) (q : ‖localOp l P-A‖ ≤ b) :
    let E := brack (total Λ V + total Λ W - localOp i (total S V)) (localOp i A)
    Supported Z E ∧ ‖E‖ ≤ 2 * Z.card * (ε*a+J*b) := by
  dsimp only
  obtain ⟨r,m⟩ := cut_bounds h g (fun X => (cut_support V S X).2)
  rw [difference_total]
  constructor
  · have d₁ := r.add y
    rw [max_self] at d₁
    rw [cut_brack d₁ i z k]
    exact Supported.of_local _ _
  have d₂ : ‖A - localOp l P‖ ≤ b := (norm_sub_rev _ _).le.trans q
  have v := (bracket_le r m j i z k (A-localOp l P)).trans
    (mul_le_mul_of_nonneg_left d₂ (by positivity))
  rw [map_sub,localOp_trans,map_sub,outside_zero h (l.trans i) i f,sub_zero] at v
  have u := (bracket_le y w e i z k A).trans (mul_le_mul_of_nonneg_left p (by positivity))
  rw [total_add,show ∀ M N A : Op (Bits Λ), brack (M+N) A = brack M A + brack N A from
    fun M N A => by rw [brack_apply,brack_apply,brack_apply,add_mul,mul_add]; abel]
  refine (norm_add_le _ _).trans ((add_le_add v u).trans_eq ?_)
  ring

end Gibbs.Cross
