import Magnets.Current.Budget

/-! # The localized vector current and the truncation error -/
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
variable {p : Isotropic D R J E j} {W : Finset E}
namespace Layers
variable (G : Layers p L α K) (i : S ⊆ Λ)

def assemble (W : Finset E) (s : ℕ) : Stream S := fun a => {
  toFun := fun f => ∑ t ∈ range s ×ˢ W, (G.item i t).part a f
  map_add' f g := by
    simp only [Term.part,Term.df,Pi.add_apply,add_sub_add_comm,add_smul,sum_add_distrib]
  map_smul' z f := by
    simp only [Term.part,Term.df,Pi.smul_apply,smul_eq_mul,← mul_sub,smul_smul,
      RingHom.id_apply,Finset.smul_sum] }

def expansion (W : Finset E) (s : ℕ) (m : 2*(R+s) ≤ r) :
    Expansion (G.assemble i W s) r K where
  index := ℕ × E
  all := range s ×ˢ W
  term := G.item i
  small t u := by
    have h := mem_range.mp (mem_product.mp u).1
    exact fun _ a _ b => (ball_diameter t.2.val.1 (R+t.1) _ a _ b).mono (by omega)
  budget := G.spend i W s
  formula _ _ := rfl

def Contained (S : Region 2) (W : Finset E) (s : ℕ) :=
  ∀ e ∈ W, Λ ∩ ball e.val.1 (R+s) ⊆ S

lemma formula (c : Contained (Λ:=Λ) (R:=R) S W s) (a : Axis) (f : Profile) :
    localOp i (G.assemble i W s a f) =
      ∑ e ∈ W, (f e.val.2-f e.val.1) • (G.series e).fig s a := by
  change localOp i (∑ t ∈ range s ×ˢ W, (G.item i t).part a f) = _
  rw [sum_product_right,map_sum]
  refine sum_congr rfl fun e m => ?_
  rw [map_sum,← (G.series e).sum,Finset.smul_sum]
  refine sum_congr rfl fun k t => ?_
  rw [Term.part,map_smul,item]
  have v : Λ ∩ ball e.val.1 (R+k) ⊆ S := by
    intro x hx
    obtain ⟨q,b⟩ := mem_inter.mp hx
    exact c e m (mem_inter.mpr ⟨q,mem_ball.mpr ((mem_ball.mp b).mono
      (Nat.add_le_add_left (mem_range.mp t).le R))⟩)
  rw [Shell.restore _ _ _ _ _ v]
  rfl

lemma error (c : Contained (Λ:=Λ) (R:=R) S W s)
    (m : ∀ e : E, e ∉ W → f e.val.2 = f e.val.1)
    (b : ∀ x, ‖f x‖ ≤ u) (a : Axis) :
    ‖induced D (spin Λ a f) - localOp i (G.assemble i W s a f)‖ ≤
      W.card*(2*u)*(L*exp (-α*s)) := by
  rw [p.current,G.formula i c,← sum_subset (subset_univ W) (f:=fun e =>
    (f e.val.2-f e.val.1) • p.filtered e a) (fun e _ he => by simp only [m e he,sub_self,zero_smul]),
    ← sum_sub_distrib]
  have l := G.pos
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g:=fun _ => 2*u*(L*exp (-α*s))) ?_).trans_eq
  · rw [sum_const,nsmul_eq_mul];ring
  intro e _
  rw [← smul_sub,norm_smul]
  exact mul_le_mul ((norm_sub_le _ _).trans ((add_le_add (b _) (b _)).trans_eq (two_mul _).symm))
    ((G.series e).error _ _) (norm_nonneg _) (by linarith [norm_nonneg (f 0),b 0])

end Layers
end Magnets.Ward
