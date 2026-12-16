import Gibbs.Reach.Location

/-! # Integrate errors in a quotient, without choosing measurable approximations -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Reach
open Alignment CkgGap Double CKG Parent Rows Register FinitePatch Direct Sandwich
variable {d R p q n : ℕ} {x y : Site d} {Λ : Region d} {H : Sample d} {F : Family d}
  {J K b c a r u v : ℝ} {G : Layout d}
  {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {E : Energy κ} {Q : Op κ} {f : Op μ →⋆ₐ[ℂ] Op κ}

lemma approximate_integral {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M]
    [FiniteDimensional ℂ M] {U : ℝ → M} {g : ℝ → ℝ} (S : Submodule ℂ M)
    (i : Integrable U) (j : Integrable g) (l : 0 < a) (s : (∫ u, g u) ≤ a)
    (k : ∀ u, ∃ A ∈ S, ‖A-U u‖ ≤ g u) :
    ∃ A ∈ S, ‖A-∫ u, U u‖ ≤ 2*a := by
  letI : IsClosed (S : Set M) := S.closed_of_finiteDimensional
  let L := S.mkQ.toContinuousLinearMap
  have p (u : ℝ) : ‖L (U u)‖ ≤ g u := by
    obtain ⟨A,h,t⟩ := k u
    have e : L A = 0 := (Submodule.Quotient.mk_eq_zero S).mpr h
    have v : ‖L (U u-A)‖ ≤ ‖U u-A‖ := Submodule.Quotient.norm_mk_le _ _
    rw [map_sub,e,sub_zero,norm_sub_rev] at v
    exact v.trans t
  have q : ‖L (∫ u, U u)‖ ≤ a := by
    rw [←L.integral_comp_comm i]
    exact (norm_integral_le_of_norm_le j (ae_of_all _ p)).trans s
  obtain ⟨B,b,c⟩ := Submodule.Quotient.norm_mk_lt (L (∫ u, U u)) l
  refine ⟨(∫ u, U u)-B,(Submodule.Quotient.eq S).mp b.symm,?_⟩
  rw [sub_right_comm,sub_self,zero_sub,norm_neg]
  linarith


end Gibbs.Reach
