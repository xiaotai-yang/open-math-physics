import Gibbs.Expense.Preparation
import Gibbs.Production.Rows

/-! # The failure estimate is unchanged by adding a memory -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
namespace Expense
open Direct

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
variable {D : H.sites → Op (Block H)}

def failures (H : Sample d) (D : H.sites → Op (Block H)) (Y : Op (H.Space × κ)) :=
  ∑ i, ∑ j, count H D (blockMap i j Y)

omit [DecidableEq κ] in
lemma Controls.memory (h : Controls H D b C c) (Y : Op (H.Space × κ)) :
    failures H D Y ≤ b * Production.withMemory H Y := by
  simp only [failures,Production.withMemory,Finset.mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => h.bound _

lemma Controls.nonneg (h : Controls H D b C c) (Y : Op H.Space) :
    0 ≤ count H D Y := by
  apply sum_nonneg
  intro i _
  have a := (h.psd i).1.conjTranspose_mul_mul_same (Alignment.vec Y)
  rw [Matrix.mul_assoc] at a
  exact (Complex.nonneg_iff.mp a.trace_nonneg).1

omit [DecidableEq κ] in
lemma Controls.failures_nonneg (h : Controls H D b C c) (Y : Op (H.Space × κ)) :
    0 ≤ failures H D Y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => h.nonneg _

lemma Controls.physical (h : Controls H D b C c) (j : 0 ≤ b)
    {S : State H.Space} (q : S.Faithful) :
    π * count H D (S.eval sqrt) ≤ b * Production.rate H.sampler H.target S := by
  refine (mul_le_mul_of_nonneg_left (h.bound _) pi_pos.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Production.physical H q) j

theorem Controls.complete (h : Controls H D b C c) (j : 0 ≤ b)
    {T : State κ} (p : T.Faithful) {S : State (H.Space × κ)} (q : S.Faithful) :
    π * failures H D (S.eval sqrt) ≤
      b * Production.rate (amplify H.sampler κ) (H.target.prod T) S := by
  refine (mul_le_mul_of_nonneg_left (h.memory _) pi_pos.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Production.complete H p q) j

end Gibbs.Expense
