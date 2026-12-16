import Gibbs.Expense.Continuous
import Gibbs.Expense.Uniform

/-! # The total integrated failure count with unrestricted input rank -/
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

open Decay

theorem Controls.integrated (h : Controls H D b C c) (j : 0 < b)
    {ρ : State (H.Space × κ)} {T : State κ} (m : ρ.Marginal T) :
    ∃ R : ℝ → State (H.Space × κ), Run (amplify H.sampler κ) ρ R ∧
      ∀ t : ℝ, 0 ≤ t → (R t).Marginal T ∧
      π * (∫ s in (0:ℝ)..t, failures H D ((R s).eval sqrt)) ≤
        b * (ρ.entropy (H.target.prod T) - (R t).entropy (H.target.prod T)) := by
  obtain ⟨R,g,v⟩ := orbit H.energy (onsite H.sites) m
  let f := fun Y : Op (H.Space × κ) => (π/b)*failures H D Y
  have c : Continuous f := continuous_const.mul (failures_cont H D)
  have k (η : State κ) (S : State (H.Space × κ)) (p : η.Faithful) (q : S.Faithful) :
      f (S.eval sqrt) ≤ Production.rate (amplify H.sampler κ) (H.target.prod η) S := by
    unfold f
    rw [div_mul_eq_mul_div,div_le_iff₀' j]
    exact h.complete j.le p q
  refine ⟨R,g,fun t i => ⟨v t i,?_⟩⟩
  have l := integrate (D := H.energy) (L := H.sampler) g v H.stationary i c k
  unfold f at l
  rw [intervalIntegral.integral_const_mul,div_mul_eq_mul_div,div_le_iff₀' j] at l
  exact l

end Gibbs.Expense
