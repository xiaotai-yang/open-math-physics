import Gibbs.LocalTest.Inverse

/-! # A local energy criterion for removing a site from every test -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LocalTest
open Recovery Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement
variable {d R n m s k : ℕ} {Λ X Y S T I W : Region d} {z : Site d}
  {a b c u v x y t r J K L δ ε : ℝ}
  {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  {D G : Layout d} {w : Vacuum D} {A B P Q U V : Op μ}
  {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} {g : Op ι →⋆ₐ[ℂ] Op μ}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {l : T ⊆ Λ}
variable {F : Op μ →L[ℂ] ℂ} {C : ℝ}
variable {H N E : Op ι} {γ ρ : ℝ}

theorem from_energy (y : EnergyBound f F δ K ε (g H))
    (h : 0 < γ) (b : 0 ≤ δ) (k : 0 ≤ K) (e : 0 ≤ ε)
    (x : 2*ε ≤ γ*(δ/64)) (v : δ*S.card ≤ 1/2)
    (s : ∀ Y, Placed D f j (g Y)) (p : Projection Q) (q : Placed D f j Q)
    (m : ∀ Y, Commute (g Y) Q) (o : ∀ B, F (B*Q) = F B ∧ F (Q*B) = F B)
    (a : H.IsHermitian)
    (d₀ : ∀ P, Projection P → ‖P*H*P‖ ≤ γ →
      ‖f (miss w Λ {z}) * (g P*Q)‖ ≤ δ/64) :
    ∃ U, Removal w f F δ K z S U := by
  obtain ⟨P,B,l,u,r,t,h'⟩ := spectral a h
  exact ⟨g P * Q, j, v, times (s P) q, projection_mul (l.embed g) p (m P), d₀ P l u,
    fix_projection (y.change h b k e x v (s B) r t h') (m P) o⟩

end Gibbs.LocalTest
