import Gibbs.Replica.Costs

/-! # Joint Hamiltonians with arbitrary interactions at both ends -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Replica
open Recovery

variable {ι κ μ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [Fintype τ] [DecidableEq τ]
  {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ}
  {a b : Spin τ j f}


lemma add_repr (q : Separate a b) {X Y : Op μ} (x : a.Represents X) (y : b.Represents Y) :
    (parallel q).Represents (X+Y) := by
  obtain ⟨A,hA,C,hC,u,r,s,t⟩ := x
  obtain ⟨B,hB,D,hD,v,r',s',t'⟩ := y
  refine ⟨A+B,hA.add hB,C+D,hC.add hD,fun T => (u T).add_left (v T),
    Sum.elim r r',Sum.rec s s',?_⟩
  rw [t,t',Fintype.sum_sum_type,map_add,map_add]
  simp only [parallel,Sum.elim_inl,Sum.elim_inr]
  abel

variable {d R : ℕ} {Λ I Q : Region d} {H : Interaction d}
  {u : I ⊆ Λ} {z : Q ⊆ Λ} {g₁ g₂ : Op (Bits Λ) →⋆ₐ[ℂ] Op μ}
  {a₁ : Frame u g₁ (f.comp j)} {a₂ : Frame u g₂ (f.comp j)}
  {b₁ : Frame z g₁ f} {b₂ : Frame z g₂ f}
open Expansion

lemma disjoint_spins {S : Finset (Region d)} (p : Expansion Λ H S R)
    (e : ∀ X Y, Commute (g₁ X) (g₂ Y)) :
    Separate (p.toSpin a₁ b₁) (p.toSpin a₂ b₂) := fun _ _ => e _ _

scoped instance labelDecidable {d : ℕ} (S : Finset (Region d)) : DecidableEq (Label S) :=
  fun a b => Sigma.instDecidableEqSigma a b

lemma assemble (p : Expansion Λ H (pieces Λ I H) R)
    (q : Separate (p.toSpin a₁ b₁) (p.toSpin a₂ b₂)) (h : HermitianOn Λ H)
    {A : Op ι} {V D : Op μ} (x : A.IsHermitian) (y : V.IsHermitian)
    (o : ∀ Y, Commute V (f Y))
    (v : D = (g₁ (total Λ H) + g₂ (total Λ H)) + f (j A) + V) :
    (parallel q).Represents D := by
  have k := p.from_energy a₁ b₁ h x y o rfl
  have l := p.from_energy a₂ b₂ h (A:=0) (V:=0) isHermitian_zero isHermitian_zero
    (fun _ => Commute.zero_left _) rfl
  rw [map_zero,map_zero,add_zero,add_zero] at l
  rw [v,show g₁ (total Λ H) + g₂ (total Λ H) + f (j A) + V =
    (g₁ (total Λ H) + f (j A) + V) + g₂ (total Λ H) by abel]
  exact add_repr q k l

end Gibbs.Replica
