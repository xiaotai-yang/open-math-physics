import Gibbs.Open3.Transfer

/-!
# Leading commutator at the maximal horizontal speed

A diagonal commutator can enlarge support, but cannot change any additional
bits. The following transverse commutator converts this dependence into
an off-diagonal entry, advancing the row by precisely two lattice steps.
-/
noncomputable section
open Matrix Finset
open scoped Classical Matrix.Norms.L2Operator
namespace Gibbs.Open3
variable {d n R : ℕ} {Λ E U : Region d} {x y : Λ} {s t : Bits Λ}
  {A B H M N : Op (Bits Λ)} {v : Bits Λ → ℂ} {u : ℂ}
namespace Propagation
variable {i : Fin d} {l : ℤ} {ε : ℝ}

def SameRight (i : Fin d) (l : ℤ) (s t : Bits Λ) := ∀ x : Λ, l < x.val i → s x = t x
def Limited (i : Fin d) (v : Bits Λ → ℂ) :=
  ∀ (l : ℤ) (x : Λ), l+2 < x.val i → ∀ s t, SameRight i l s t → change v x s = change v x t
def Coupled (i : Fin d) (v : Bits Λ → ℂ) (x y : Λ) :=
  ∀ s t, SameRight i (x.val i) s t → s x ≠ t x → change v y s ≠ change v y t
def Stops (i : Fin d) (l : ℤ) (A : Op (Bits Λ)) :=
  ∀ x : Λ, l < x.val i → CentralAt x A

structure TransverseForm (H : Op (Bits Λ)) (E : Region d) (i : Fin d)
    (v : Bits Λ → ℂ) (ε : ℝ) : Prop where
  eq : H = diagonal v + total Λ (transverse E ε)
  sub : E ⊆ Λ
  pos : 0 < ε
  short : Limited i v

lemma start (i : Fin d) (x : Λ) : Stops i (x.val i) (X x) := by
  intro y a
  have p : x.val ≠ y.val := fun h => (ne_of_lt a) (congrFun h i)
  exact ⟨onsite_commute p 0 0,onsite_commute p 0 2⟩

lemma seed (x : Λ) : ¬Commute (X x) (Z x) := by
  intro h
  have a : X x (down Λ) (flipBit x (down Λ)) ≠ 0 := by rw [X,onsite_x,if_pos rfl];exact one_ne_zero
  have k := z_iff.mp h _ _ a
  simp at k

lemma matching (h : ∀ x : Λ, l < x.val i → Commute A (Z x))
    (a : A s t ≠ 0) : SameRight i l s t := fun _ k => z_iff.mp (h _ k) _ _ a

namespace TransverseForm
variable (p : TransverseForm H E i v ε)
include p

lemma advance_z (u : Stops i l A) (j : l < x.val i) :
    Commute (bracket H A) (Z x) :=
  (step_z p.eq p.sub (u x j).2 p.pos).mpr fun _ => (u x j).1

lemma advance_x (u : Stops i l A) (j : l+2 < x.val i) :
    Commute (bracket H A) (X x) :=
  (step_x p.eq p.sub (u x (by omega)).1).mpr fun s t e =>
    p.short _ _ j s t (matching (fun _ k => (u _ k).2) e)

lemma pair (u : Stops i l A) : Stops i (l+2) (bracket H (bracket H A)) := by
  intro x j
  exact ⟨(step_x p.eq p.sub (p.advance_x u j)).mpr fun s t e =>
    p.short _ _ j s t (matching (fun _ k => p.advance_z u k) e),
    (step_z p.eq p.sub (p.advance_z u (by omega : l < x.val i)) p.pos).mpr
      fun _ => p.advance_x u j⟩

lemma reach (u : Stops i (x.val i) A) (j : x.val i < y.val i) (k : Coupled i v x y)
    (b : ¬Commute A (Z x)) : ¬ Commute (bracket H A) (X y) := by
  intro h
  apply b
  refine z_iff.mpr fun s t e => Classical.byContradiction fun f => ?_
  exact k s t (matching (fun _ l => (u _ l).2) e) f ((step_x p.eq p.sub (u _ j).1).mp h _ _ e)

lemma pass (u : Stops i (x.val i) A) (j : x.val i < y.val i) (k : Coupled i v x y)
    (b : ¬Commute A (Z x)) (m : y.val ∈ E) :
    ¬ Commute (bracket H (bracket H A)) (Z y) :=
  fun h => p.reach u j k b ((step_z p.eq p.sub (p.advance_z u j) p.pos).mp h m)

theorem row (f : ℕ → Λ)
    (h : ∀ j ≤ n, (f (j+1)).val i = (f j).val i + 2 ∧
      (f (j+1)).val ∈ E ∧ Coupled i v (f j) (f (j+1))) :
    ¬ Commute (nested H (X (f 0)) (2*n+1)) (X (f (n+1))) := by
  have g : ∀ j ≤ n, Stops i ((f j).val i) (nested H (X (f 0)) (2*j)) ∧
      ¬Commute (nested H (X (f 0)) (2*j)) (Z (f j)) := by
    intro j l
    induction j with
    | zero => exact ⟨start _ _,seed _⟩
    | succ j ih =>
      obtain ⟨u,b⟩ := ih (by omega)
      obtain ⟨y,m,k⟩ := h j (by omega)
      rw [show 2*(j+1) = 2*j+1+1 by omega,nested,nested]
      exact ⟨y.symm ▸ p.pair u,p.pass u (by omega) k b m⟩
  obtain ⟨u,b⟩ := g n le_rfl
  obtain ⟨y,_,k⟩ := h n le_rfl
  rw [nested]
  exact p.reach u (by omega) k b

end TransverseForm
end Propagation
end Gibbs.Open3
