import Gibbs.Feedback.Uniqueness

/-! # Each finite system has some moment bound -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Feedback
open Direct Register Purity Alignment Double Remote Rotation Sandwich Weight
variable {d n m p q k s r : ℕ} {Λ : Region d} {x y z : Site d}
  {D : Layout d} {a b c u : ℝ}
  {B C : Kernel Λ (D.V Λ)}


lemma finite_entry (A : Op (D.V Λ)) (x : Site d) (p : ℕ) : ∃ a, Tiny D x p a A := by
  obtain ⟨n,h⟩ := hood_all Λ (singleton_nonempty x)
  refine ⟨_,tiny (p:=p) (n:=n+1) (by omega) le_rfl ?_⟩
  intro r l
  refine ⟨A,(LocalTest.full D A).up ?_ hood_sub,by rw [sub_self,norm_zero,zero_mul];positivity⟩
  exact (h (2*r) (by omega)).ge

lemma finite (C : Kernel Λ (D.V Λ)) (p q : ℕ) :
    ∃ b : ℝ, Control D Λ p q b C := by
  choose c hc using fun i j : Λ => finite_entry (C i j) i.val p
  let r : Λ × Λ → ℝ := fun ij => c ij.1 ij.2 / w q ij.1.val ij.2.val
  obtain ⟨b,u⟩ := (Set.finite_range r).bddAbove
  exact ⟨b, fun i j => Moment.mono (hc i j)
    ((div_le_iff₀ (w_pos _ _ _)).mp (u (Set.mem_range_self (f:=r) (i,j))))⟩

end Gibbs.Feedback
