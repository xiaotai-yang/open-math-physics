import Gibbs.Conditioning.Logarithm
import Gibbs.Conditioning.Propagation
import Gibbs.Quantum.Commutant

/-!
# Conditioning by a distant effect in the square-root pairing

A single exterior Gibbs state works for every test. The probability can
vanish, since the argument never divides by it.
-/
noncomputable section
open Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Gibbs
open CKG
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty ι] [Nonempty κ] {D X T : Energy κ} {E : Op κ}
  {f : Op ι →⋆ₐ[ℂ] Op κ} {K v s ε δ : ℝ}

theorem Distant.truncate (p : Distant D E f K v s) (he : 0 < ε) (hp : E.PosSemidef)
    (e : ‖E‖ ≤ 1) (hk : 0 ≤ K) (hv : 0 ≤ v) (hs : 0 ≤ s)
    (b : X.Sandwich D.reverse (E + (ε:ℂ) • (1:Op κ))) :
    ∃ T : Energy κ, (∀ F, Commute (T.mat-D.mat) (f F)) ∧
      ‖T.mat-X.reverse.mat‖ ≤ logCost * (ε⁻¹*K + ε⁻¹*2) * exp (-(Modes.reduced v)*s) := by
  have c (U : Op ι) (h : U ∈ unitary (Op ι)) :
      ‖(X.mat-D.reverse.mat)*f U - f U*(X.mat-D.reverse.mat)‖ ≤
        logCost * (ε⁻¹*K + ε⁻¹*2) * exp (-(Modes.reduced v)*s) := by
    have m := unitary_norm h
    have u := (embed_norm f _).trans m.le
    apply (b.locality he hp rfl hv hs hk (F := f U) (fun t => ?_)).trans
    · have w : 2*‖E‖*‖f U‖ ≤ 2 := by
        simpa using mul_le_mul (mul_le_mul_of_nonneg_left e zero_le_two) u
          (norm_nonneg _) (by norm_num)
      have := logCost_nonneg
      gcongr
    · simpa only [Energy.reverse_rotate, abs_neg, m, mul_one] using p U (-t)
  obtain ⟨B,bh,a,h⟩ := to_commutant f (X.hermitian.sub D.reverse.hermitian) c
  let T := Energy.ofHermitian (D.mat - B) (D.hermitian.sub bh)
  have t : T.mat = D.mat - B := Energy.ofHermitian_mat _ _
  refine ⟨T,fun F => ?_,?_⟩
  · rw [t,sub_right_comm,sub_self,zero_sub]
    exact (h F).neg_left
  · rw [t,Energy.reverse_mat,sub_neg_eq_add]
    rw [Energy.reverse_mat,sub_neg_eq_add] at a
    rwa [show D.mat - B + X.mat = X.mat + D.mat - B from by abel]

lemma Energy.Sandwich.compare (h : X.Sandwich D.reverse (E + (ε:ℂ) • (1:Op κ)))
    (he : 0 < ε) (e : ‖E‖ ≤ 1) (u : ‖T.mat-X.reverse.mat‖ ≤ δ) (O : Op κ) :
    ‖D.symmetric E O - D.gibbs.mean E * T.gibbs.mean O‖ ≤ (δ+2*ε)*‖O‖ := by
  have k := D.symmetric_eq h O
  rw [D.symmetric_reg,State.mean_add,State.mean_smul,State.mean_one,mul_one] at k
  have g : D.symmetric E O - D.gibbs.mean E * T.gibbs.mean O =
      D.gibbs.mean E * (X.reverse.gibbs.mean O - T.gibbs.mean O) +
      (ε:ℂ) * (X.reverse.gibbs.mean O - D.gibbs.mean O) := by
    rw [eq_sub_iff_add_eq.mpr k]
    ring
  rw [g]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg he.le,add_mul]
  apply add_le_add
  · exact (mul_le_of_le_one_left (norm_nonneg _) ((D.gibbs.mean_bound _).trans e)).trans
      ((X.reverse.test_lipschitz T O).trans (mul_le_mul_of_nonneg_right u (norm_nonneg _)))
  · rw [mul_comm 2,mul_assoc,two_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (X.reverse.gibbs.mean_bound _) (D.gibbs.mean_bound _))) he.le

def conditionError (K v s : ℝ) :=
  (logCost * (K+2) + 2) * exp (-(Modes.reduced v/2)*s)

theorem Distant.condition (p : Distant D E f K v s) (hp : E.PosSemidef) (e : ‖E‖ ≤ 1)
    (hk : 0 ≤ K) (hv : 0 ≤ v) (hs : 0 ≤ s) :
    ∃ T : Energy κ, (∀ F, Commute (T.mat-D.mat) (f F)) ∧
      ∀ O, ‖D.symmetric E O - D.gibbs.mean E * T.gibbs.mean O‖ ≤
        conditionError K v s * ‖O‖ := by
  let a := exp (-(Modes.reduced v/2)*s)
  have ha : 0 < a := exp_pos _
  obtain ⟨X,b⟩ := D.has_sandwich hp ha
  obtain ⟨T,t,u⟩ := p.truncate ha hp e hk hv hs b
  have g : exp (-(Modes.reduced v)*s) = a*a := by
    unfold a
    rw [← exp_add]; congr 1; ring
  refine ⟨T,t,fun O => (b.compare ha e u O).trans (le_of_eq ?_)⟩
  rw [conditionError,g]
  change (logCost * (a⁻¹ * K + a⁻¹*2) * (a*a) + 2*a) * ‖O‖ =
    (logCost*(K+2)+2)*a*‖O‖
  field_simp

end Gibbs
