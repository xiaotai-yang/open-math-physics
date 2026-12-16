import Gibbs.Interior.Approximation

/-! # Moving local tests through the preparation -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Interior
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Remote Direct
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
  {a b c x y δ ε : ℝ} {A B P Q U : Op μ} {ρ σ : State μ}
variable {d M m n r s k R : ℕ} {Λ I S T : Region d}
  {D : Layout d} {v : Vacuum D} {ω : State (D.V Λ)}
  {e : ℕ → ℝ} {Z : Site d → Op (D.V Λ)} {z : Site d}
variable {G : Layout d} {C : ℝ} {i : I ⊆ Λ} {w : Vacuum (D.pair G)}
  {U₀ : Op (D.V Λ × G.V Λ)} {τ : State (G.V Λ)} {L : Op (D.V Λ)}

lemma reads (f : Frame w U₀ ω τ C c) (L : Op (D.V Λ)) :
    wt (w.state Λ) (lift U₀ L) = wt ω L := by
  refine Eq.trans ?_ (lift_wt f.unit ω τ L)
  rw [wt,wt,State.mean,State.mean,f.input_mat]
  rfl

lemma compare (f : Frame w U₀ ω τ C c) (ξ : State (D.V Λ)) (u : Local D i L)
    (j : Small I n) (p : ‖L‖ ≤ 1)
    (h : mass w (Λ := Λ) (input U₀ f.unit ξ τ) (hood Λ I r) ≤ (1/64)^2)
    (k : profile d C c r * (1+(n:ℝ))^d ≤ 1/32) : wt ξ L ≤ wt ω L + 1/4 := by
  obtain ⟨V,g,t⟩ := f.pull u j r L
  rw [sub_self,norm_zero,add_zero] at t
  have b : ‖lift U₀ L‖ ≤ 1 := (back_bound f.unit (leftOp _ _) _).trans p
  have e : ‖V - lift U₀ L‖ ≤ 1/32 :=
    t.trans ((mul_le_mul_of_nonneg_right k (norm_nonneg _)).trans
      (mul_le_of_le_one_right (by norm_num) p))
  have a := close_input w _ hood_sub h g e b
  exact le_trans (lift_wt f.unit ξ τ L).symm.le
    (a.trans (add_le_add (reads f L).le le_rfl))

end Gibbs.Interior
