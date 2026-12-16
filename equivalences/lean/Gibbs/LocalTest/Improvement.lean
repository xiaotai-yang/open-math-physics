import Gibbs.LocalTest.Middle

/-! # A nonempty support admits a uniform strict improvement -/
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

def shrink (δ : ℝ) := exp (-δ) + 14*(δ/64)

lemma Removal.improve [Nonempty μ] (h : Removal w f F δ K z S Q)
    (g : Estimate f F δ K) (b : 0 ≤ δ) (p : Placed D f i A) (j : z ∈ I) :
    ‖F A‖ ≤ shrink δ * K * cost δ I * ‖A‖ := by
  obtain ⟨B,q,u,v⟩ := remove w p j
  have m := h.middle g b p (q.up (erase_subset _ _) i) u v
  have t := h.both g.1 b p
  have a := h.both g.1 b (q.up (erase_subset _ _) i)
  have k := g.1
  have e := cost_pos δ I
  have w₀ := a.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u
    (show 0 ≤ K*cost δ I by positivity)) (show 0 ≤ 3*(δ/64) by positivity))
  have y := g.2 _ _ _ q
  rw [cost_drop j] at y
  have y₀ := y.trans (mul_le_mul_of_nonneg_left u (by positivity))
  have step := (norm_sub_le_norm_sub_add_norm_sub (F A) (F (Q*A*Q)) (F B)).trans
    (add_le_add t ((norm_sub_le_norm_sub_add_norm_sub _ (F (Q*B*Q)) _).trans
      (add_le_add m ((norm_sub_rev _ _).le.trans w₀))))
  apply (norm_le_norm_sub_add (F A) (F B)).trans
  exact (add_le_add step y₀).trans_eq (by unfold shrink; ring)

end Gibbs.LocalTest
