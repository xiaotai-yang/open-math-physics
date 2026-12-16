import Gibbs.Replica.Change

/-! # A change behind a paired annulus -/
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

variable [Nonempty μ] {X : Op μ}

lemma annular (w : Bounds F R J) (m : H ∈ F) (c : Change H v p o D E)
    (a : P ⊆ I) (u : I ⊆ Q) (l : Q ⊆ O) (h : I.Nonempty)
    (k : hood H.sites I (R+s+R) ⊆ Q)
    (z : Within (D.gibbs.onAlgebra (see v ((sdiff_subset : Q\I ⊆ Q).trans (l.trans o))))
      (E.gibbs.onAlgebra (see v ((sdiff_subset : Q\I ⊆ Q).trans (l.trans o)))) δ)
    (b₀ : ∀ Y, Commute X (see v (u.trans (l.trans o)) Y))
    (x : X.IsHermitian) (n : ‖X‖ ≤ 1) :
    ‖D.gibbs.mean X - E.gibbs.mean X‖ ≤ δ + penalty d R J I.card s := by
  have t := l.trans o
  exact transfer (by rw [see_sub]; exact see_first v _)
    (by rw [see_sub]; exact see_second v _) (see_first v t) (see_second v t) v h k
    H.herm (w.range H m) w.nonneg (w.incident H m) (c.common a u l) (shell v u t) z
    (fun W => by rw [← StarAlgHom.comp_apply (see v _),see_sub]; exact b₀ W) x n

lemma no_contact {T : Region d} (_p : P ⊆ Λ) (t : T ⊆ Λ) (n : Disjoint T (hood Λ P r)) :
    Disjoint P (hood Λ T r) := by
  apply disjoint_left.mpr
  intro x a b
  obtain ⟨_,y,h,m⟩ := mem_hood.mp b
  exact disjoint_left.mp n h (mem_hood.mpr ⟨t h,x,a,m.symm⟩)

end Gibbs.Replica
