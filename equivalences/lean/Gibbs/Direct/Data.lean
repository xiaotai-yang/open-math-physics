import Gibbs.Direct.Boxes

/-! # Data estimates for a truncated box Hamiltonian -/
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

lemma local_box (p : Parent.Localized H (boxAt H.sites z s) D₀ e)
    (l : 0 < D₀) (m : 0 < e) (y : 7*s ≤ r) :
    ∃ W : Op (Block H), Local (Layout.data d)
      (hood_sub : each H.sites (2*r) z ⊆ H.sites) W ∧
      ‖W-Parent.region H.energy (boxAt H.sites z s)‖ ≤
        (countAt d s * D₀)*exp (-e*(r:ℝ)) ∧ ‖W‖ ≤ (countAt d s * D₀)*2 := by
  obtain ⟨W,u,t⟩ := p.2 r
  have h : (((boxAt H.sites z s).card):ℝ) ≤ countAt d s := by exact_mod_cast box_card _ _ _
  have q := mul_le_mul_of_nonneg_right h l.le
  rw [←mul_assoc] at t
  have b := t.trans (mul_le_mul_of_nonneg_right q (exp_pos _).le)
  refine ⟨W,u.up (box_near y _ _) hood_sub,b,?_⟩
  have c₀ : exp (-e*(r:ℝ)) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr m.le) (by positivity))
  rw [mul_two]
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add (b.trans (mul_le_of_le_one_right (by positivity) c₀)) (p.1.trans q))

end Direct
end Gibbs
