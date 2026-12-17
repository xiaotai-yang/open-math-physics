import Magnets.Islands.Separate
import Magnets.Time.Decay

/-! # Uniform operator-norm decay on any finite component -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Islands
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}

open Gibbs.CKG
variable [DecidableEq μ] [DecidableEq ι] {D : Energy μ} {K : Energy ι}
  {P A : Op μ} {B C : Op ι} {f : Op μ →⋆ₐ[ℂ] Op ι}

variable {d : ℕ} {Λ I U : Region d} {H : Energy (Bits Λ)}
  {G : Energy (Bits I)} {J : Energy (Bits U)}
  {i : I ⊆ Λ} {j : U ⊆ Λ}

variable {S : Sample d} {r : I ⊆ S.sites} {γ C₀ m : ℝ}

lemma reversible (D : Energy (Bits I)) (A B : Op (Bits I)) :
    D.form A (dynamics D B) = D.form (dynamics D A) B := by
  rw [Energy.form,Energy.form,dynamics,CKG.balance _ _ (onsite_hermitian _)]

lemma stationary (D : Energy (Bits I)) : Stationary (dynamics D) D.gibbs :=
  CKG.stationary _ _ (onsite_hermitian _)

lemma trace_bound (g : GapAt (dynamics G) G.gibbs γ) (p : 0 ≤ t)
    (ρ : State (Bits I)) (B : Op (Bits I)) :
    ‖ρ.mean (flow (dynamics G) t B) - G.gibbs.mean B‖ ≤
    4 * exp (I.card * log 2 + 2*‖G.mat‖ - γ*t) * ‖B‖ := by
  have q := (g.estimates (stationary G) (reversible G) p).2 (G.center (test G ρ))
    (G.center B) (G.center_mean _) (G.center_mean _)
  have a := test_eval G ρ 1
  rw [Energy.form_right,State.mean_one] at a
  have h : dynamics G 1 = 0 := CKG.unital _ _
  rw [G.centered_time h (stationary G),test_eval,a,one_mul] at q
  have b := test_bound G ρ
  rw [card_bits,Nat.cast_pow,Nat.cast_ofNat,log_pow] at b
  have y := (G.center_bound _).trans (mul_le_mul_of_nonneg_left b zero_le_two)
  refine q.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul y (G.center_bound B) (norm_nonneg _) (by positivity)) (exp_nonneg _)).trans_eq ?_)
  rw [sub_eq_add_neg,exp_add _ (-(γ*t)),neg_mul]
  ring

def deviation (D : Energy (Bits I)) (B : Op (Bits I)) (t : ℝ) :=
  flow (dynamics D) t B - D.gibbs.mean B • (1 : Op (Bits I))

lemma bounded (g : GapAt (dynamics G) G.gibbs γ) (p : 0 ≤ t)
    (h : ‖G.mat‖ ≤ C₀ * I.card) {X : Op (Bits I)} (k : ‖X‖ ≤ 1) :
    ‖deviation G X t‖ ≤ 8*exp (I.card * log 2 + 2*(C₀ * I.card) - γ*t) := by
  rw [show (8:ℝ) = 2*4 by norm_num,mul_assoc]
  apply norm_of_tests (by positivity)
  intro ρ
  rw [deviation,←State.meanMap_apply,map_sub,State.meanMap_apply,
    State.meanMap_apply,State.mean_smul,State.mean_one,mul_one]
  exact (trace_bound g p ρ X).trans ((mul_le_of_le_one_right (by positivity) k).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)))

end Magnets.Islands
