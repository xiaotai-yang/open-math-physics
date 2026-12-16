import Gibbs.Upgrade.Squares
import Gibbs.Propagation.LocalRapid

/-! # Interpolate between consecutive square scales -/
noncomputable section
open Real Finset Matrix Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Upgrade
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Detector Interior
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {ρ σ : State μ} {A B : Op μ} {Y : Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ}
  {a b c C D L T δ ε η : ℝ}
  {d R r s n m α : ℕ} {Λ I W S : Region d} {Z : Sample d} {J : ℝ} {F : Family d}
  {i : I ⊆ Z.sites}

lemma between (n : ℕ) (k : 8*(n+1)^2 ≤ r) :
    ∃ m ≥ n, 8*m^2 ≤ r ∧ r ≤ 32*m^2 := by
  let m := Nat.sqrt (r/8)
  have b : n+1 ≤ m := Nat.le_sqrt.mpr (by rw [←sq];omega)
  have g : m*m ≤ r/8 := Nat.sqrt_le _
  have h : r/8 < (m+1)*(m+1) := Nat.lt_succ_sqrt _
  have a : (m+1)*(m+1) ≤ (2*m)*(2*m) := Nat.mul_le_mul (by omega) (by omega)
  rw [show 2*m*(2*m) = 4*(m*m) by ring] at a
  exact ⟨m,by omega,by rw [sq];omega,by rw [sq];omega⟩

theorem interpolate (p : 0 < C) (q : 0 < c) (g : Squares F (α*32) C c) :
    ∃ K k : ℝ, 0 < K ∧ 0 < k ∧ ∀ r, BoundaryAt F α r (K*exp (-k*r)) := by
  obtain ⟨n,y⟩ := eventually_atTop.1 g
  refine boundary_of_large_radii (N := 8*(n+1)^2) p (show 0 < c/32 by positivity) ?_
  intro r h Z x I i w v
  obtain ⟨m,b,u,z⟩ := between n h
  have l : α*r ≤ α*32*m^2 := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left α z
  apply (y m b Z x I i w fun X o Y t => (v X o Y t).mono l).relax u
  have k : (r:ℝ) ≤ 32*(↑(m^2:ℕ):ℝ) := by exact_mod_cast z
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left k q.le])) p.le

end Gibbs.Upgrade
