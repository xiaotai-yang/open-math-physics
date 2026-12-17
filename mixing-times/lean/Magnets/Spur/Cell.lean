import Magnets.Stock.Placement
import Magnets.Spur.Response

/-! # Replacing a vertex by an exchange chain with three physical ports -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

variable {G G₀ G₁ : Λ → Λ → Prop} {i j k₀ : Λ} {w m δ : ℝ}

open Remote Double Tiny
variable {S T₀ J₀' : Finset Λ} {p₀ : Site d → Two → Λ}
  {F₀ : Site d → Embed Λ Four}

open Purity
variable {P D₀ L₀ : Op (Bits Λ)} {m₀ : Bool}

def rod (i j k : Λ) (m : Bool) : Op (Bits Λ) :=
  (4:ℂ) • 1 + (Lee.dot i j + Lee.dot (if m then i else j) k)

def Sprout (i : Λ) (S : Finset Λ) (L : Op (Bits Λ)) :=
  (S = {i} ∧ L = 0) ∨
    ∃ j k : Λ, ∃ m : Bool, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ S = {i,j,k} ∧ L = rod i j k m

lemma Sprout.root (h : Sprout i S L₀) : i ∈ S := by
  rcases h with ⟨rfl,_⟩|⟨_,_,_,_,_,_,rfl,_⟩ <;> simp

structure Decoder (i : Λ) (S : Finset Λ) (L : Op (Bits Λ))
    (v : Gate (Bits Λ)) (D P : Op (Bits Λ)) : Prop where
  support : Supported (names S) v.val
  real : Lee.Plain v.val
  decoded : turn v L = D
  fresh : Supported (names S \ {i.val}) D
  loc : Supported (names S) P
  gap : Gap D P 1
  ground : ∃ ρ : State (Bits Λ), avg ρ D = 0
  read : ∀ k ∈ S, ∃ w : ℝ, |w| ≤ 3 ∧ ∀ a : Axis,
    P * ((w:ℂ) • turn v (onsite Λ (k,a))) * P = P * onsite Λ (i,a) * P

lemma Decoder.one (i : Λ) : Decoder i {i} 0 1 0 1 := by
  refine ⟨Supported.one _,Lee.Plain.one,map_zero _,local_zero _,Supported.one _,
    Gap.vacant zero_lt_one,⟨(CKG.flat _).gibbs,avg_zero _⟩,?_⟩
  intro k h
  rw [mem_singleton.mp h]
  exact ⟨1,by norm_num,by simp⟩

lemma rod_local (u : i.val ∈ X) (v : j.val ∈ X) (t : k₀.val ∈ X) (m : Bool) :
    Supported X (rod i j k₀ m) := by
  apply ((Supported.one _).scale _).add
  exact (dot_local u v).add (dot_local (by split <;> assumption) t)

lemma rod_bonds (u : i.val ∈ X) (v : j.val ∈ X) (t : k₀.val ∈ X) (e : G i j)
    (f : G (if m₀ then i else j) k₀) : Bonds G X 2 (rod i j k₀ m₀) := by
  have h := (Bonds.constant (G:=G) (I:=X) 4).add ((Bonds.contact i j e u v).add
    (Bonds.contact _ _ f (by split <;> assumption) t))
  norm_num at h
  exact h

end Chiral
end Magnets
