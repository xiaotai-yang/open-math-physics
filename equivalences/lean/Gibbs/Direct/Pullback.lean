import Gibbs.Direct.Lift

/-! # A localized pullback for any approximate observable -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
namespace Direct

variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ} {f : Op μ →⋆ₐ[ℂ] Op κ}
variable {d m n r s : ℕ} {Λ I S T : Region d}
  {D G : Layout d} {v : Vacuum D} {i : I ⊆ Λ}
  {Z W L : Op (D.V Λ)} {ω : State (D.V Λ)}
open Remote
variable {τ : State κ} {X Y : Op (μ × κ)} {η : State (G.V Λ)}
  {P₀ Q₀ : Op (D.V Λ × G.V Λ)}
variable {w : Vacuum (D.pair G)} {C : ℝ} {z : Site d}

lemma lift_sub (u : X ∈ unitary _) (A B : Op μ) :
    ‖lift X A - lift X B‖ ≤ ‖A-B‖ := by
  have l := back_bound u (leftOp μ κ) (A-B)
  rwa [map_sub,back,Matrix.mul_sub,Matrix.sub_mul] at l

lemma Frame.pull (h : Frame w P₀ ω η C c) (l : Local D i W) (t : Small I n)
    (r : ℕ) (Z : Op (D.V Λ)) :
    ∃ B : Op (D.V Λ × G.V Λ), Local (D.pair G) (hood_sub : hood Λ I r ⊆ Λ) B ∧
      ‖B-lift P₀ Z‖ ≤ profile d C c r * (1+(n:ℝ))^d * ‖W‖ + ‖W-Z‖ := by
  obtain ⟨V,v,k⟩ := h.quasi r
  have b := l.left G
  refine ⟨lift (show Op (D.V Λ × G.V Λ) from V) W,v.pull i b,?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (lift P₀ W) _).trans
  refine add_le_add ?_ (lift_sub h.unit W Z)
  have e := (k (Parent.idOp _) (Refinement.placed (Parent.idOp _) b) t).2
  rw [dist_comm,dist_eq_norm] at e
  apply e.trans
  exact mul_le_mul_of_nonneg_left (embed_norm (leftOp _ (G.V Λ)) W) (by
    have p := h.coeff
    positivity)

lemma each_small (Λ : Region d) (z : Site d) (r : ℕ) :
    Small (each Λ r z) (2*r) := by
  rw [show 2*r=r+0+r by omega]
  exact small_hood (one_site _) _ _

end Direct
end Gibbs
