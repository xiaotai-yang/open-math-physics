import Gibbs.LocalTest.Projection

/-! # The compressed test sees only a small error at the selected site -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LocalTest
open Recovery Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement
variable {d R n m s k : ℕ} {Λ X Y S T I W : Region d} {z : Site d}
  {a b c u v x y t r J K L δ ε : ℝ}
  {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  {D G : Layout d} {w : Vacuum D} {A B P Q U V : Op μ}
  {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} {g : Op ι →⋆ₐ[ℂ] Op μ}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {l : T ⊆ Λ}
variable {F : Op μ →L[ℂ] ℂ} {C : ℝ}

lemma subtract (p : Placed D f i A) (q : Placed D f i B) : Placed D f i (A-B) := by
  have v : Placed D f i (-B) := by
    induction q with
    | @term X Y j b =>
      rw [←neg_mul,←map_neg]
      obtain ⟨M,rfl⟩ := j
      exact .term ⟨-M,map_neg _ _⟩ b
    | add _ _ h k => rw [neg_add]; exact .add h k
  rw [sub_eq_add_neg]
  exact .add p v

lemma Removal.middle (h : Removal w f F δ K z S Q) (g : Estimate f F δ K) (b : 0 ≤ δ)
    (p : Placed D f i A) (q : Placed D f i B) (u : ‖B‖ ≤ ‖A‖)
    (v : f (pass w Λ {z}) * (A-B) * f (pass w Λ {z}) = 0) :
    ‖F (Q*A*Q) - F (Q*B*Q)‖ ≤ 8*(δ/64)*(K*cost δ I*‖A‖) := by
  have t := ((pass_proj w Λ {z}).embed f)
  have e := h.error
  rw [miss,map_sub,map_one] at e
  have y := sandwich t h.proj e v
  have l := y.trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add le_rfl u)) (by positivity))
  have k := h.localOp.up (subset_union_right (s₁ := I)) (union_subset i h.sub)
  have m := g.2 _ _ _ (times (times k ((subtract p q).up subset_union_left _)) k)
  rw [←map_sub,←Matrix.sub_mul,←Matrix.mul_sub]
  have j := g.1
  have a := cost_pos δ I
  apply m.trans
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (cost_union b h.small I) j)
    l (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Gibbs.LocalTest
