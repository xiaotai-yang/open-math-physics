import Gibbs.Direct.Reference

/-! # Removing the output auxiliaries preserves localization and the norm estimate -/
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

lemma slice_positive (p : Patch.Slice τ X A) (q : X.PosSemidef) : A.PosSemidef := by
  apply positive (p.herm q.isHermitian)
  intro ρ _
  rw [wt,p.mean]
  exact (Complex.nonneg_iff.mp (State.mean_nonneg _ q)).1

lemma slice_difference (p : Patch.Slice τ X A) (q : Patch.Slice τ Y B)
    (x : X.IsHermitian) (y : Y.IsHermitian) : ‖A-B‖ ≤ ‖X-Y‖ := by
  have z : Patch.Slice τ (X-Y) (A-B) := by
    intro M
    rw [Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,p M,q M]
  exact z.bound (x.sub y)

lemma read_product (ρ : State μ) (τ : State κ) {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (i : Op α →⋆ₐ[ℂ] Op μ) (j : Op β →⋆ₐ[ℂ] Op κ)
    (Y : Op (α × β)) :
    ((ρ.onAlgebra i).prod (τ.onAlgebra j)).mean Y = (ρ.prod τ).mean (tensorOp i j Y) := by
  induction Y using tensor_induction with
  | zero => simp
  | add X Y a b => rw [map_add,State.mean_add,State.mean_add,a,b]
  | tensor X Y => rw [tensor_test,State.prod_mean,State.prod_mean,
      State.onAlgebra_mean,State.onAlgebra_mean]

lemma slice_local (j : Local (D.pair G) i P₀) (p : Patch.Slice η P₀ Z) :
    Local D i Z := by
  obtain ⟨Y,h⟩ := j
  obtain ⟨A,u⟩ := Patch.take_slice (η.onAlgebra (G.incl i)) Y
  refine ⟨A,State.separates fun ρ => ?_⟩
  have a : tensorOp (D.incl i) (G.incl i) Y = P₀ := h
  rw [←State.onAlgebra_mean,u.mean,read_product,a,p.mean]

end Direct
end Gibbs
