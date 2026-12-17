import Magnets.Block.Cone
import Magnets.Barrier.Cells

/-! # Locality operations for physical gadgets -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a p q : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}


lemma local_zero (X : Region d) : Supported X (0 : Op (Bits Λ)) :=
  fun _ _ => ⟨Commute.zero_left _,Commute.zero_left _⟩

lemma _root_.Gibbs.Supported.scale (h : Supported X A) (z : ℂ) :
    Supported X (z • A) := fun i t =>
  ⟨(h i t).1.smul_left z,(h i t).2.smul_left z⟩

lemma _root_.Gibbs.Supported.add (h : Supported X A) (k : Supported X B) :
    Supported X (A+B) := fun i t =>
  ⟨(h i t).1.add_left (k i t).1,(h i t).2.add_left (k i t).2⟩

lemma local_sum {ι : Type*} {s : Finset ι} {f : ι → Op (Bits Λ)}
    (h : ∀ i ∈ s, Supported X (f i)) : Supported X (∑ i ∈ s, f i) :=
  fun _ t => ⟨Commute.sum_left _ _ _ fun _ k => (h _ k _ t).1,
    Commute.sum_left _ _ _ fun _ k => (h _ k _ t).2⟩

lemma local_commute (h : Supported X A) (k : Supported Y B) (i : Disjoint X Y) :
    Commute A B := by
  have m : Supported (X ∩ Λ) A := fun x t =>
    h.off x (fun p => (mem_sdiff.mp t).2 (mem_inter.mpr ⟨p,x.property⟩))
  obtain ⟨C,rfl⟩ := Central.support m inter_subset_right
  exact (Central.commutes (Z:=X ∩ Λ) (A:=B) (fun x t =>
    k.off x (disjoint_left.mp i (mem_inter.mp t).1)) inter_subset_right C).symm

lemma fixed_of_commute (h : Commute u.val A) : turn u A = A := by
  rw [turn_eq,h.eq,Matrix.mul_assoc,←star_eq_conjTranspose,u.property.2,Matrix.mul_one]

lemma turn_away (h : Supported X u.val) (k : Supported Y A) (i : Disjoint X Y) :
    turn u A = A := fixed_of_commute (local_commute h k i)

lemma fixed_inv (h : turn u A = A) : turn u⁻¹ A = A :=
  (congrArg (turn u⁻¹) h.symm).trans (undo_turn u A)

lemma turn_local {i : Λ} (h : Commute A (turn u⁻¹ (onsite Λ (i,0))))
    (k : Commute A (turn u⁻¹ (onsite Λ (i,2)))) : CentralAt i (turn u A) := by
  exact ⟨by simpa only [turn_undo] using h.map (turn u),
    by simpa only [turn_undo] using k.map (turn u)⟩

lemma turn_far (h : Supported X u.val) {i : Λ} (k : i.val ∉ X) (p : CentralAt i A) :
    CentralAt i (turn u A) := by
  have t (a : Axis) : turn u⁻¹ (onsite Λ (i,a)) = onsite Λ (i,a) :=
    fixed_inv (turn_away h (Supported.onsite _ (mem_singleton_self _) _)
      (disjoint_singleton_right.mpr k))
  exact turn_local (by rw [t];exact p.1) (by rw [t];exact p.2)

end Chiral
end Magnets
