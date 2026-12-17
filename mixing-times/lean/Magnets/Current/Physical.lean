import Magnets.Current.Shell

/-! # An expansion with uniform exponential tails on every exchange bond -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {D : Energy (Bits Λ)} {G : Interaction 2} {R : ℕ} {J : ℝ}
variable {F H : Axis → Op (Bits Λ)}
variable {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
variable {L α : ℝ}

theorem local_bonds (R : ℕ) (j₀ : 0 ≤ J) :
    ∃ L α : ℝ, 0 < L ∧ 0 < α ∧
      ∀ {Λ : Region 2} {D : Energy (Bits Λ)} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
      (p : Isotropic D R J E j) (e : E), Nonempty (Shell (p.filtered e) e.val.1 R L α) := by
  have w : 0 ≤ strength 2 R J := by unfold strength;positivity
  obtain ⟨C,hC,h⟩ := FiniteSpeed.tails R w
  let α := filterRate R (strength 2 R J)/2
  have ha : 0 < α := half_pos (filterRate_pos R w)
  let L := filterCost*(6*J) + C*2*(6*J)*exp α + 1
  have c := filterCost_nonneg
  have l : 0 < L := by unfold L;positivity
  refine ⟨L,α,l,ha,fun {Λ D E j} p e => ?_⟩
  have b := flux_norm (p.bound _ e.property)
  refine mk_shell ha l (fun a => ?_) (fun k => ?_)
  · apply (smear_norm D (localOp (p.inc e) (flux j e a))).trans
    rw [local_iso]
    apply (mul_le_mul_of_nonneg_left (b a) c).trans
    unfold L
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨H,q,g⟩ := (p.vector e).trim (Λ \ hood Λ (ends e.val) k) sdiff_subset
  refine ⟨H,q,fun a => ⟨?_,?_⟩⟩
  · apply Supported.weaken (X:=hood Λ (ends e.val) k) (g a).1
    intro x hx
    obtain ⟨_,y,hy,f⟩ := mem_hood.mp hx
    exact mem_ball.mpr ((p.short.small e _ (left_in _) _ hy).trans f)
  have d : ((ends e.val).card:ℝ) ≤ 2 := by exact_mod_cast
    (card_le_two (a:=e.val.1) (b:=e.val.2))
  apply (g a).2.2.trans
  apply (h p.speed (ends_nonempty _) (p.inc e) (flux j e a) k).trans
  change _ * exp (-α*k) ≤ _
  calc
    _ ≤ C * 2 * (6*J) * exp (-α*k) := by gcongr;exact b a
    _ = (C * 2 * (6*J) * exp α) * exp (-α*((k+1:ℕ):ℝ)) := by
      rw [mul_assoc (C * 2 * _),← exp_add];push_cast;congr 2;ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
      unfold L
      exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right zero_le_one)

end Magnets.Ward
