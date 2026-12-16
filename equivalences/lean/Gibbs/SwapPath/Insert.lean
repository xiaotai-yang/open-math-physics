import Gibbs.SwapPath.Circuit

/-! # Adding one disjoint edge to the circuit -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.SwapPath
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement Stack Pairs
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {P : Op μ → Prop} {A : Op μ} {F : Family d}
variable {R : Op μ} {t : ℝ} {B : Network H m} {u v : H.sites} {E : Finset H.sites}
  {L : Op (Block H)} {O : Op (D.V Λ)} {g : ℝ → Op (Block H)}

lemma grow (c : Circuit B E g) (h : u ∉ E) :
    Circuit B (insert u E) (path (B.gate u) * g) := by
  have p := projection (B.unit u) (B.herm u)
  refine ⟨by rw [Pi.mul_apply,start,c.initial,mul_one],
    fun t => mul_mem (unitary_path p t) (c.unit t),?_,?_,?_,?_⟩
  · intro t
    rw [Pi.mul_apply,Matrix.mul_assoc,c.fixes,still (B.fixed u)]
  · intro t
    have a := (derivative p t).mul (c.deriv t)
    have m : velocity B (insert u E) = kick (B.gate u) + velocity B E :=
      sum_insert h
    rw [Pi.mul_apply,m,Matrix.add_mul,←Matrix.mul_assoc,←Matrix.mul_assoc (velocity B E),
      ← (commute h B t).eq,Matrix.mul_assoc (path _ t)]
    exact a
  · intro t v b Y y
    rw [Pi.mul_apply,back_mul]
    rcases mem_insert.mp b with rfl|e
    · exact c.idle t ((path_local (B.localize _) t).back y)
        (fun _ j => B.disjoint (ne_of_mem_of_not_mem j h))
    rw [back_fixed (unitary_path p t) ((path_local (B.localize u) t).commutes y
      (B.disjoint (ne_of_mem_of_not_mem e h).symm))]
    exact c.active t v e y
  intro t I i Y y v
  rw [Pi.mul_apply,back_mul,back_fixed (unitary_path p t)
    ((path_local (B.localize u) t).commutes y (v _ (mem_insert_self _ _)))]
  exact c.idle t y (fun _ j => v _ (mem_insert_of_mem j))

lemma circuit (B : Network H m) (E : Finset H.sites) : ∃ g, Circuit B E g := by
  induction E using Finset.induction_on with
  | empty => exact ⟨_,empty B⟩
  | insert u E h ih =>
    obtain ⟨g,c⟩ := ih
    exact ⟨_,grow c h⟩

end Gibbs.SwapPath
