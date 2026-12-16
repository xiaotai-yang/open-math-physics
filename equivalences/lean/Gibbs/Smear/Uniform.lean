import Gibbs.Smear.Amplitudes

/-! # Uniform comparison with the exact entropy production for arbitrary local directions -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Smear
open Detector CkgGap Direct Register Purity Alignment Double Remote Rotation Sandwich Weight Nearest
variable {d n m p q k s r : ℕ} {Λ I J : Region d} {x y z : Site d}
  {D : Layout d} {v : Vacuum D} {A B L : Op (D.V Λ)} {a b c C δ ε : ℝ}

  {ρ : State (D.V Λ)} {ι μ : Type} [Fintype μ] [DecidableEq μ]
open CompactChange FinitePatch Expense
variable {G : Layout d} {H : Sample d} {F : Family d}
  {U : Op (Block H × G.V H.sites)} {τ : State (G.V H.sites)} {σ : State (Block H)}
  {w₀ : Vacuum (plus G)} {M Q : H.sites → Op (Block H)} {V : Op H.Space}
  {u : ℝ}


variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem complete (t : Controls H Q b C c) (j : 0 ≤ b)
    (m : Contract.Good d q C c u) (l : step d ≤ q)
    (h : ∀ i : H.sites, Tiny (FinitePatch.base d) i.val q a (M i))
    (g : ∀ i, M i * (reference H).mat = 0)
    {T : State κ} (v : T.Faithful) {S : State (H.Space × κ)} (p : S.Faithful) :
    π * failures H (grams H M) (S.eval sqrt) ≤
      constant d q a u * b * Production.rate (amplify H.sampler κ) (H.target.prod T) S := by
  refine (mul_le_mul_of_nonneg_left (memory t m l h g _) pi_pos.le).trans ?_
  rw [mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (t.complete j v p) (sq_nonneg _)

theorem uniform (h : Qualitative F) (l : Regular F) :
    ∃ K > 0, ∀ H ∈ F, ∀ {M : H.sites → Op (Block H)} {a : ℝ},
      (∀ i : H.sites, Tiny (FinitePatch.base d) i.val (d+2) a (M i)) →
      (∀ i, M i * (reference H).mat = 0) →
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {T : State κ}, T.Faithful →
      ∀ {S : State (H.Space × κ)}, S.Faithful →
        π * failures H (grams H M) (S.eval sqrt) ≤
          K * a^2 * Production.rate (amplify H.sampler κ) (H.target.prod T) S := by
  obtain ⟨b,C,c,j,i,k,t⟩ := Expense.uniform h l
  obtain ⟨u,v,m⟩ := Contract.constant d (d+2) i k
  have f : 0 < constant d (d+2) 1 u := by
    unfold constant
    exact sq_pos_of_pos (mul_pos (mul_pos (Nearest.factor_pos _) (by positivity)) (budget_pos d))
  refine ⟨_,mul_pos f j,?_⟩
  intro H g M a n r κ _ _ T y S e
  obtain ⟨_,w⟩ := t H g
  rw [show constant d (d+2) 1 u*b*a^2 = constant d (d+2) a u*b by unfold constant; ring]
  exact complete w j.le m le_rfl n r y e

end Gibbs.Smear
