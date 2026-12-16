import Gibbs.Transport.Exchange

/-! # A deterministic criterion on pieces, exceptions and information loss -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transport
open Feedback Pieces Remote Recovery Separation
variable {d R r : ℕ} {Λ I U W V F X Y Z J : Region d} {H : Sample d}
  {i : I ⊆ Λ} {u : U ⊆ Λ} {j : I ⊆ H.sites}
  {ρ σ τ ν : State H.Space} {α β : State (Bits I)}
  {T S : Generator (Bits I)} {a b c t δ ε : ℝ}
/-- A piece may protect several cells. Only nonexceptional endpoints of
crossings must be protected, and the same cell works for both states. -/
def Arranged (j : I ⊆ Λ) (ρ ν : State (Bits Λ)) (R : ℕ) (Z : Region d) (ε : ℝ) : Prop :=
  ∃ l : List (Region d),
    Plan (Marginals.sub ρ j) (Marginals.sub ν j) (fun _ => ε^2) l ∧
    Plan (Marginals.sub ν j) (Marginals.sub ν j) (fun _ => ε^2) l ∧
    ∀ x ∈ I, ∀ y ∈ Λ, y ∉ I → Near R x y → x ∉ Z →
      ∃ P ∈ l, ∃ A B : Region d, hood I {x} R ⊆ A ∧ A ⊆ B ∧ B ⊆ P ∧
        Marginals.missed ρ A B I ≤ ε^3 ∧ Marginals.missed ν A B I ≤ ε^3

lemma loss (j : I ⊆ Λ) (ρ : State (Bits Λ)) (w : W ⊆ I) (U : Region d) :
    Marginals.missed (Marginals.sub ρ j) U W I = Marginals.missed ρ U W I := by
  rw [Marginals.missed,Marginals.missed,Marginals.restrict ρ j w,
    Marginals.restrict ρ j (sdiff_subset.trans w),Marginals.restrict ρ j (Subset.refl I),
    Marginals.restrict ρ j sdiff_subset]

theorem prepare (z : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {d R : ℕ} {H : Sample d} {I Z : Region d} {j : I ⊆ H.sites}
      {ρ ν : State H.Space}, ρ.Faithful → ν.Faithful → Arranged j ρ ν R Z ε →
      Prepared (H := H) j ρ ν R Z δ := by
  obtain ⟨ε,b,u⟩ := Marginals.swap z
  refine ⟨ε,b,?_⟩
  rintro d R H I Z j ρ ν a v ⟨l,f,g,m⟩
  obtain ⟨T,S,h,t⟩ := u (State.onAlgebra_faithful a _) (State.onAlgebra_faithful v _) f g
  refine ⟨T,S,h,?_,?_⟩
  all_goals
    intro x i y k r s n
    obtain ⟨P,p,A,B,w,e,c,h₁,h₂⟩ := m x i y k r s n
    have o := c.trans ((subset_cover p).trans f.subset)
    have b₁ := t P p le_rfl le_rfl A B e c
      ((loss j ρ o A).le.trans h₁) ((loss j ν o A).le.trans h₂)
    refine ⟨A,w,?_⟩
    intro X q h g
    have h' := b₁ X q h g
    rw [Accurate,one_mul,one_mul] at h'
  · exact h'.1
  · exact h'.2

end Gibbs.Transport
