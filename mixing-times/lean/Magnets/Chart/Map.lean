import Magnets.Chart.Paths

/-! # Moving a finite routing certificate to another graph -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

namespace Chiral
variable {ι : Type} [DecidableEq ι] {G G' : ι → ι → Prop} {S T U : Finset ι} {i j k : ι}
  {n : ℕ}

variable {κ : Type} [DecidableEq κ] {H : κ → κ → Prop} {f : ι → κ}

omit [DecidableEq ι] in
lemma Rooted.map (p : Rooted G i S) (h : ∀ x ∈ S, ∀ y ∈ S, G x y → H (f x) (f y)) :
    Rooted H (f i) (S.image f) := by
  intro r v t x k
  obtain ⟨y,q,rfl⟩ := mem_image.mp k
  exact p (fun i => r (f i)) v
    (fun _ g _ u a b => t _ (mem_image_of_mem _ g) _ (mem_image_of_mem _ u) a (h _ g _ u b)) y q

lemma Tract.odd (p : Tract G i S) : Odd S.card := by
  induction p with
  | single => simp
  | pair _ t u _ _ h =>
    rw [card_insert_of_notMem u,card_insert_of_notMem t]
    obtain ⟨m,v⟩ := h
    exact ⟨m+1,by omega⟩

lemma Tract.map (p : Tract G i S) (u : Set.InjOn f S)
    (h : ∀ x ∈ S, ∀ y ∈ S, G x y → H (f x) (f y)) :
    Tract H (f i) (S.image f) :=
  (p.connected.map h).tract (by rw [card_image_of_injOn u];exact p.odd)
    (mem_image_of_mem _ p.root)

end Chiral
end Magnets
