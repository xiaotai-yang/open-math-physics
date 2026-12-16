import Gibbs.Replica.Band

/-! # Arbitrary local modification, common exterior and a clean separating band -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Replica
open Recovery

open Double Remote
variable {d R r s m n : ℕ} {Λ I Q T U : Region d} {J K c δ ε : ℝ}
  {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  {H : Sample d} {F : Family d}
variable {g b : Op H.Space →⋆ₐ[ℂ] Op μ} {D E : Energy μ}
  {v : Together g b} {i : I ⊆ H.sites}
variable {P O : Region d} {p : P ⊆ H.sites} {o : O ⊆ H.sites}

def Change (H : Sample d) {g b : Op H.Space →⋆ₐ[ℂ] Op μ} (v : Together g b)
    (p : P ⊆ H.sites) (o : O ⊆ H.sites) (D E : Energy μ) :=
  ∃ (A B : Op (Twin P)) (V : Op μ), A.IsHermitian ∧ B.IsHermitian ∧ V.IsHermitian ∧
    (∀ Y, Commute V (see v o Y)) ∧
    D.mat = (g H.energy.mat + b H.energy.mat) + see v p A + V ∧
    E.mat = (g H.energy.mat + b H.energy.mat) + see v p B + V

lemma Change.symm (w : Change H v p o D E) : Change H v p o E D := by
  obtain ⟨A,B,V,x,y,z,a,u,k⟩ := w
  exact ⟨B,A,V,y,x,z,a,k,u⟩

lemma see_smaller {V : Op μ} (t : I ⊆ O) (h : ∀ Y, Commute V (see v o Y)) (Y : Op (Twin I)) :
    Commute V (see v (t.trans o) Y) := by
  rw [← see_sub v t o]
  exact h _

lemma Change.clean (w : Change H v p o D E) (m : I ⊆ O) (h : Disjoint P I) :
    Clean H v (m.trans o) D := by
  obtain ⟨A,B,V,_,_,_,a,u,_⟩ := w
  have l (Y) := (see_disjoint v p (m.trans o) h A Y).add_left (see_smaller m a Y)
  rw [Sample.energy_mat] at u
  constructor
  · intro X
    have y := l (leftOp _ _ X)
    rw [see_left] at y
    rw [u,show ∀ L M N S : Op μ, L+M+N+S-L=M+(N+S) from fun _ _ _ _ => by abel]
    exact (v _ _).symm.add_left y
  · intro X
    have y := l (rightOp _ _ X)
    rw [see_right] at y
    rw [u,show ∀ L M N S : Op μ, L+M+N+S-M=L+(N+S) from fun _ _ _ _ => by abel]
    exact (v _ _).add_left y

lemma Change.common (w : Change H v p o D E) (a : P ⊆ I) (u : I ⊆ Q) (l : Q ⊆ O) :
    Common (inclusion u) (see v (l.trans o))
      (g (total H.sites H.D) + b (total H.sites H.D)) D E := by
  obtain ⟨A,B,V,x,y,z,c,d₀,e₀⟩ := w
  refine ⟨inclusion a A,inclusion a B,V,embed_hermitian _ x,embed_hermitian _ y,z,
    see_smaller l c,?_,?_⟩ <;>
    rw [← StarAlgHom.comp_apply (see v _),see_sub,← StarAlgHom.comp_apply (see v _),see_sub,
      ← H.energy_mat] <;> assumption

end Gibbs.Replica
