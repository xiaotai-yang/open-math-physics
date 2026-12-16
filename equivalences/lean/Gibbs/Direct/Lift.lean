import Gibbs.Direct.Input

/-! # Lifting tests to the input space without changing their expectation -/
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

def lift (X : Op (μ × κ)) (A : Op μ) := back X (leftOp μ κ A)

lemma lift_herm (X : Op (μ × κ)) (a : A.IsHermitian) : (lift X A).IsHermitian := by
  apply back_herm
  rw [IsHermitian,←star_eq_conjTranspose,←map_star,star_eq_conjTranspose,a.eq]

lemma Cap.lift (h : Cap A a) (u : X ∈ unitary _) (q : A.IsHermitian) :
    Cap (Direct.lift X A) a := by
  apply cap (lift_herm X q)
  intro ρ _
  have e := h.mean ((ρ.conjBy u).onAlgebra (leftOp μ κ))
  rw [wt,State.onAlgebra_mean,Patch.state_mean] at e
  exact e

lemma lift_mean (u : X ∈ unitary _) (ρ : State μ) (τ : State κ) (A : Op μ) :
    wt (input X u ρ τ) (lift X A) = wt ρ A := by
  rw [wt,lift,input,returned u,left_test,State.prod_mean,State.mean_one,mul_one]
  rfl

lemma lift_zero {P : Op (μ × κ)} (u : X ∈ unitary _) (o : act X P = ρ.mat ⊗ₖ τ.mat)
    (h : A*ρ.mat = 0) : lift X A * P = 0 := by
  have m : X * P = (ρ.mat ⊗ₖ τ.mat) * X := by
    have l : Xᴴ * X = 1 := u.1
    rw [← o,act,Matrix.mul_assoc _ Xᴴ,l,mul_one]
  rw [lift,back,left_test,Matrix.mul_assoc,m,Matrix.mul_assoc,
    ←Matrix.mul_assoc (A ⊗ₖ _),← mul_kronecker_mul,h,zero_kronecker,zero_mul,mul_zero]

end Direct
end Gibbs
