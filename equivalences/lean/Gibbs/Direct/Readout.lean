import Gibbs.Direct.Frame

/-! # Localization of one-site tests after compression -/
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

lemma Frame.near (h : Frame w P₀ ω η C c) (a : Readout w P₀ η z L)
    (j : z ∈ Λ) (r : ℕ) :
    ∃ B, Local D (hood_sub : each Λ r z ⊆ Λ) B ∧ ‖B‖ ≤ 1 ∧ ‖B-L‖ ≤ profile d C c r := by
  obtain ⟨V,v,k⟩ := h.quasi r
  have m := miss_local w (singleton_subset_iff.mpr j)
  have y := miss_proj w Λ {z}
  have p := act_project v.unit y
  obtain ⟨B,b⟩ := Patch.take_slice η (act V (miss w Λ {z}))
  refine ⟨B,slice_local (local_act v m) b,(b.bound p.pos.isHermitian).trans p.bound,?_⟩
  apply (slice_difference b a p.pos.isHermitian (act_project h.unit y).pos.isHermitian).trans
  have t := (k (Parent.idOp _) (Refinement.placed (Parent.idOp _) m) (one_site z)).1
  change dist (act P₀ (miss w Λ {z})) (act V (miss w Λ {z})) ≤
    profile d C c r * (1+((0:ℕ):ℝ))^d * ‖miss w Λ {z}‖ at t
  rw [dist_comm,dist_eq_norm,Nat.cast_zero,add_zero,one_pow,mul_one] at t
  exact t.trans (mul_le_of_le_one_right (mul_nonneg h.coeff.le (exp_pos _).le) y.bound)

end Direct
end Gibbs
