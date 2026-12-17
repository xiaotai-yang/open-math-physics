import Magnets.Core.Registers

/-! # Installing the spare-qubit decoder at one cell -/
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


lemma intertwines (u : Gate (Bits Λ)) (h : u.val * A = B * u.val) : turn u A = B := by
  rw [turn_eq,h,Matrix.mul_assoc,←star_eq_conjTranspose,u.property.2,Matrix.mul_one]

variable [Nonempty Λ]
namespace Physical
variable (p : Physical c X F₀)
include p

lemma key_reg (i : x ∈ Q) :
    Register (pinsIn c X x) (atSite (key c x)) :=
  Register.single _ (mem_inter.mpr ⟨key_local _ i,p.pins (key_pin _ i)⟩)

omit [Nonempty Λ] in
lemma main (i : x ∈ Q) : Register (pinsIn c X x) (F₀ x) :=
  (p.reg x i).grow (part_subset _ _ _)

lemma pair (i : x ∈ Q) : Together (F₀ x) (atSite (key c x)) :=
  (p.reg x i).same (Register.single _ (key_pin c i))
    (disjoint_left.mpr fun _ m => (mem_sdiff.mp (mem_inter.mp m).2).2)

lemma decoder_reg (i : x ∈ Q) :
    Register (pinsIn c X x) (p.pair i).joint :=
  (p.main i).together (p.key_reg i) _

def gate (p : Physical c X F₀) (x : Site d) : Gate (Bits Λ) :=
  if h : x ∈ Q then ⟨(p.pair h).joint decoder,embed_unitary _ decoder_unitary⟩ else 1

lemma gate_eq (i : x ∈ Q) : (p.gate x).val = (p.pair i).joint decoder := by
  rw [gate,dif_pos i]

lemma effective (i : x ∈ Q) (D E : Op Five) (h : decoder * D = E * decoder) :
    turn (p.gate x) ((p.pair i).joint D) = (p.pair i).joint E := by
  apply intertwines
  rw [p.gate_eq i,←map_mul,←map_mul,h]

lemma unchanged (i : x ∈ Q) :
    turn (p.gate x) (F₀ x coreP) = F₀ x coreP ∧
    turn (p.gate x) (F₀ x coreD) = F₀ x coreD := by
  have a := p.effective i _ _ decoder_on_vacuum
  change turn _ ((p.pair i).joint (leftOp _ _ _)) = (p.pair i).joint (leftOp _ _ _) at a
  have b := p.effective i _ _ decoder_on_penalty
  rw [(p.pair i).left] at a b
  exact ⟨a,b⟩

lemma sign (i : x ∈ Q) :
    turn (p.gate x) (F₀ x orient) = F₀ x coreP * (Complex.I • bar c x) := by
  have h := p.effective i _ _ decode_intertwine
  rw [input,output,(p.pair i).test,(p.pair i).test,map_one,Matrix.mul_one,pin_slot] at h
  exact h

end Physical
end Core
end Chiral
end Magnets
