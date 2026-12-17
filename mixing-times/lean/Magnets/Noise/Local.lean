import Magnets.Signal.Pack

/-!
# Local variance produced by a generator
The loss in Leibniz's rule is quadratic in the oscillations. This avoids
a summation over pairs of distant probes.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def defectSq (A : Op ι) (L : Generator ι) := L A * A + A * L A - L (A*A)

lemma defectSq_sub (A : Op ι) (L M : Generator ι) :
    defectSq A (L-M) = defectSq A L - defectSq A M := by
  simp only [defectSq,ContinuousLinearMap.sub_apply,Matrix.sub_mul,Matrix.mul_sub]
  abel

lemma defectSq_sum {α : Type*} (A : Op ι) (F : Finset α) (L : α → Generator ι) :
    defectSq A (∑ i ∈ F, L i) = ∑ i ∈ F, defectSq A (L i) := by
  simp only [defectSq,ContinuousLinearMap.sum_apply,Matrix.sum_mul,Matrix.mul_sum,
    sum_add_distrib,sum_sub_distrib]

lemma defectSq_bound (A : Op ι) (L : Generator ι) :
    ‖defectSq A L‖ ≤ 3 * ‖L‖ * ‖A‖^2 := by
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (L.le_opNorm _)).trans ?_)
  have h := L.le_opNorm A
  have e := (norm_mul_le (L A) A).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have f := (norm_mul_le A (L A)).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  have g := mul_le_mul_of_nonneg_left (norm_mul_le A A) (norm_nonneg L)
  linarith

lemma defectSq_shift (A B : Op ι) (L : Generator ι) (h : L B = 0)
    (l : ∀ X, L (B * X) = B * L X) (r : ∀ X, L (X * B) = L X * B) :
    defectSq (A-B) L = defectSq A L := by
  simp only [defectSq,Matrix.sub_mul,Matrix.mul_sub,map_sub,l A,l B,r A,h,
    sub_zero,mul_zero]
  abel

end

lemma open_shift (x : S.sites) (a : Axis) (n : ℕ) (A B : Op S.Space)
    (h : Central (hood S.sites {x.val} n) B) :
    defectSq (A-B) (S.openSeed x a n) = defectSq A (S.openSeed x a n) := by
  open CKG in
    let i := (hood_sub : hood S.sites {x.val} n ⊆ S.sites)
    let D := S.embeddedEnergy i
    have c : Commute B D.mat := by
      rw [show D.mat = _ from S.embeddedEnergy_mat i]
      exact h.commutes i _
    have hx : x.val ∈ hood S.sites {x.val} n :=
      sub_hood (point x) (mem_singleton_self _)
    have p : Commute B (onsite S.sites (x,a)) := by
      have b := h.commutes i (localOp (singleton_subset_iff.mpr hx)
        (renameOp (readBit x.val) (pauli a)))
      rw [localOp_trans] at b
      exact b
    have v := D.respects c p
    have w := D.respects_star c p (onsite_hermitian _ _)
    apply defectSq_shift A B _ ((S.openSeed_support x a n).kill B h)
    · intro X
      rw [Sample.openSeed, single_modes, single_modes]
      exact Modes.action_left v w X
    · intro X
      rw [Sample.openSeed, single_modes, single_modes]
      exact Modes.action_right v w X

lemma hood_residual {B : ℝ} {Λ : Region d} {A : Op (Bits Λ)}
    (x : Λ) (n : ℕ) (h : ∀ i ∈ Λ, ‖osc Λ i A‖ ≤ B) (p : 0 ≤ B) :
    ∃ Y, Central (hood Λ {x.val} n) Y ∧ ‖A-Y‖ ≤ vol d n * B := by
  obtain ⟨Y,e,q⟩ := central_approximation
    (hood_sub : hood Λ {x.val} n ⊆ Λ) A
  refine ⟨Y,e,q.trans ((sum_le_sum (fun i hi => h i (hood_sub hi))).trans ?_)⟩
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ p
  rw [← vol_cast,← ball_card x.val n]
  exact_mod_cast card_le_card (hood_ball Λ x.val n)

end Magnets
