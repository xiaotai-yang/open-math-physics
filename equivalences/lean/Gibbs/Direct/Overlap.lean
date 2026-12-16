import Gibbs.Direct.Boxes

/-! # Each jump contributes to at most the volume of one ball -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
namespace Direct

variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ} {f : Op μ →⋆ₐ[ℂ] Op κ}
open Recovery Remote
variable {d r s m n R : ℕ} {J : ℝ} {Λ I S T : Region d} {H : Sample d}
  {F : Family d} {K : Energy H.Space} {Z : Op H.Space}
  {ω : State (Block H)} {i : I ⊆ H.sites} {l : S ⊆ H.sites}
variable {η : ℝ} {L : Op (Block H)}
variable {G : Layout d} {w : Vacuum ((Layout.data d).pair G)}
  {U₀ : Op (Block H × G.V H.sites)} {τ : State (G.V H.sites)}
  {M : ℕ} {z : Site d} {C D₀ e : ℝ} {E : ℕ → ℝ}

lemma bounded_overlap (Λ : Region d) (z : Site d) (s : ℕ) (a : ℝ) (p : 0 ≤ a) :
    (∑ x : Λ, if z ∈ boxAt Λ x.val s then a else 0) ≤ vol d (7*s) * a := by
  rw [sum_coe_sort Λ (fun x => if z ∈ boxAt Λ x s then a else 0),←sum_filter,
    sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (each_vol Λ (7*s) z)) p
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨j,t⟩ := mem_filter.mp hx
  exact in_each.mpr ⟨j,(in_each.mp (box_sub Λ x s t)).2.symm⟩

lemma sum_patch (H : Sample d) (Z : Op H.Space) (s : ℕ) :
    ∑ x : H.sites, Rows.patch H.energy (boxAt H.sites x.val s) Z ≤
      vol d (7*s) * Rows.patch H.energy H.sites Z := by
  rw [Rows.patch_full]
  unfold Rows.patch
  rw [sum_comm,Finset.mul_sum]
  exact sum_le_sum fun k _ => bounded_overlap H.sites k.1.val s _ (Rows.energy_nonneg _ _ _)

end Direct
end Gibbs
