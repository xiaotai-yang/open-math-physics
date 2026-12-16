import Gibbs.Equilibrium.Exterior

/-! # An explicit exterior Hamiltonian from approximate modular commutation -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery CkgGap Double
namespace Equilibrium

variable {μ κ α : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype α] {A B M L : Op μ} {ρ σ : State μ} {X : α → Op μ} {t δ : ℝ}
variable {γ : Type} [DecidableEq γ] {Λ S T : Finset γ}
  {P V : Op (Bits Λ)} {x : Λ}

/-- The Pauli estimate includes no dependence on the dimension of the exterior. -/
def ModularTest (D : Energy (Bits Λ)) (ρ : State (Bits Λ)) (S : Finset γ) (δ : ℝ) :=
  ∀ P : Op (Bits Λ), Product Λ S P →
    matHsNorm ((residual D ρ * P - P * residual D ρ) * ρ.eval sqrt) ≤ δ

theorem ModularTest.correct {D : Energy (Bits Λ)} {ρ : State (Bits Λ)}
    (q : ModularTest D ρ S δ) (i : S ⊆ Λ) (v : ρ.Faithful) (k : 0 < δ) :
    ∃ K : Energy (Bits Λ), Central S (K.mat-D.mat) ∧
      ρ.entropy K.gibbs + K.gibbs.entropy ρ ≤ 2*((2:ℝ)^S.card*δ) ∧
      Within ρ K.gibbs (2*sqrt ((2:ℝ)^S.card*δ)) := by
  obtain ⟨U,b,u,a⟩ := enumeration i
  letI : Nonempty (Fin (4^S.card)) := ⟨⟨0,by positivity⟩⟩
  refine orbit_control D ρ v (fun j => (b j).letter.word.unitary) (fun j => (b j).letter.herm)
    u a (fun j => q _ (b j)) (by positivity) ?_
  rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,mul_pow,←pow_mul,mul_comm S.card,
    pow_mul]
  norm_num

/-- A statement using the full patch algebra, for direct use in a boundary test. -/
theorem ModularTest.exterior {D : Energy (Bits Λ)} {ρ : State (Bits Λ)}
    (q : ModularTest D ρ S δ) (i : S ⊆ Λ) (v : ρ.Faithful) (k : 0 < δ) :
    ∃ K : Energy (Bits Λ),
      (∀ A : Op (Bits S), Commute (K.mat - D.mat) (localOp i A)) ∧
      Within ρ K.gibbs (2*sqrt ((2:ℝ)^S.card*δ)) := by
  obtain ⟨K,h,_,t⟩ := q.correct i v k
  exact ⟨K,h.commutes i,t⟩

end Equilibrium
end Gibbs
