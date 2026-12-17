import Magnets.Core.Prepare

/-! # Transporting bond identities to a physical register pair -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

open Purity Remote Tiny ArrayModel
open scoped Kronecker
namespace Core
variable {F₀ F₁ : Site d → Embed Λ Four} {i j₀ : Λ}
  {a₁ : Op Four} {A₀ : Op Eight} {δ m : ℝ}


def jointOf (F : Site d → Embed Λ Four) (A : Op Eight) (e : Edge d) : Op (Bits Λ) := by
  classical
  exact if t : Together (F e.1) (F e.2) then t.joint A else 0

lemma joint_eq (t : Together (F₀ e.1) (F₀ e.2)) (A : Op Eight) :
    jointOf F₀ A e = t.joint A := by
  classical
  rw [jointOf,dif_pos t]

lemma moved_together (u : Gate (Bits Λ)) (t : Together (F₀ e.1) (F₀ e.2)) :
    Together (rotated u F₀ e.1) (rotated u F₀ e.2) :=
  fun A B => (t A B).map (turn u)

lemma moved_joint (u : Gate (Bits Λ)) (t : Together (F₀ e.1) (F₀ e.2))
    (A : Op Eight) : turn u (jointOf F₀ A e) = jointOf (rotated u F₀) A e := by
  rw [joint_eq t,joint_eq (moved_together u t)]
  induction A using tensor_induction with
  | zero => simp
  | add _ _ h k => rw [map_add,map_add,map_add,h,k]
  | tensor B C => rw [t.test,(moved_together u t).test,map_mul];rfl

def atCore (F : Site d → Embed Λ Four) (D : Op Four) (x : Site d) := F x D

lemma together (p : ∀ x ∈ Q, Register (pinsIn c X x) (F₀ x)) (k : e ∈ axial Q) :
    Together (F₀ e.1) (F₀ e.2) := by
  obtain ⟨i,j⟩ := (mem_axial.mp k).1
  exact (p _ i).same (p _ j) (ap _ _ _ i _ j (axial_ne k))

lemma pair_eq (t : Together (F₀ e.1) (F₀ e.2)) :
    pair (atCore F₀ coreP) e = t.joint blockP := by
  rw [blockP,t.test];rfl

def cubeSource (Q : Region d) (F : Site d → Embed Λ Four) (δ a : ℝ) :=
  source Q (atCore F coreD) (jointOf F first) (jointOf F second) δ a

lemma cube_move (p : ∀ x ∈ Q, Register (pinsIn c X x) (F₀ x))
    (δ a : ℝ) (u : Gate (Bits Λ)) :
    turn u (cubeSource Q F₀ δ a) = cubeSource Q (rotated u F₀) δ a := by
  have m (A : Op Eight) : turn u (∑ e ∈ axial Q, jointOf F₀ A e) =
      ∑ e ∈ axial Q, jointOf (rotated u F₀) A e :=
    (map_sum _ _ _).trans (sum_congr rfl fun _ k => moved_joint u (together p k) A)
  rw [cubeSource,source,Dress.series,map_smul,map_add,map_add,map_smul,map_smul,m,m,onsite_turn]
  rfl

end Core
end Chiral
end Magnets
