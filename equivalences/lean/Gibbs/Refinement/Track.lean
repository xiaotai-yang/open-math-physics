import Gibbs.Refinement.Sequence

/-! # Choosing compatible unitaries without increasing the on-site dimension -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
open Rotation Scale Iteration
namespace Refinement
open Contraction
variable {d z M n k r s t a R L : ℕ} {H : Sample d} {F : Family d}
  {Λ I S T : Region d} {D G : Layout d} {δ ε η J : ℝ}
  {Ω Z : Op (Block H × G.V H.sites)} {w : Vacuum ((Layout.data d).pair G)}


variable {K : ℝ}

structure Track (H : Sample d) (w : Vacuum ((Layout.data d).pair G))
    (s : ℕ) (K : ℝ) (U : ℕ → Op (Block H × G.V H.sites)) : Prop where
  start : 0 < s
  pos : 0 < K
  cap : K ≤ 1
  good : ∀ n : ℕ, Good H w (zoom d^n*s) (rate K n) (U n)
  step : ∀ n : ℕ, ∃ V : Op (Block H × G.V H.sites),
    Change ((Layout.data d).pair G) (Λ := H.sites) (zoom d^n*s) (rate K n) V ∧
    U (n+1) = U n * V

theorem Stages.track (t : Stages F s K) (p : 0 < s) (k : 0 < K)
    (l : K ≤ 1) (v : H ∈ F) : ∃ U, Track H (origin d) s K U := by
  classical
  let X (n : ℕ) := {A // Good H (origin d) (zoom d^n*s) (rate K n) A}
  obtain ⟨Ω,u⟩ := (t 0).start H v
  let x : X 0 := ⟨Ω,u.relax (rate_pos k 1).le (rate_down k 0)⟩
  have b (n : ℕ) (A : X n) : ∃ B : X (n+1), ∃ V : Op (Block H × (gear d).layout.V H.sites),
      Change ((Layout.data d).pair (gear d).layout) (Λ := H.sites)
        (zoom d^n*s) (rate K n) V ∧ B.val = A.val * V := by
    obtain ⟨V,m,e⟩ := (t n).refine H v A.val A.property
    have y : zoom d^(n+1)*s = zoom d*(zoom d^n*s) := by rw [pow_succ',mul_assoc]
    exact ⟨⟨A.val * V,by rw [y]; exact e⟩,V,m,rfl⟩
  let f : ∀ n, X n := Nat.rec (motive := X) x (fun n A => (b n A).choose)
  exact ⟨fun n => (f n).val,p,k,l,fun n => (f n).property,fun n => (b n (f n)).choose_spec⟩

end Refinement
end Gibbs
