import Magnets.Spur.Cell

/-! # Embedding the three-spin gadget in an arbitrary lattice -/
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

open Tiny.Spur
variable {e₃ : Embed Λ Three}

def points (i j k : Λ) : Option Bool → Λ
  | none => i
  | some false => j
  | some true => k

structure Trio (i j k : Λ) (e : Embed Λ Three) : Prop where
  reg : Register (names {i,j,k}) e
  tip : ∀ l A, e (socket l A) = atSite (points i j k l) A
  fresh : ∀ A, Supported (names {i,j,k} \ {i.val}) (e (aux A))

lemma make_trio (a : i ≠ j) (b : i ≠ k₀) (p : j ≠ k₀) :
    ∃ e, Trio i j k₀ e := by
  let y := fun s : Bool => if s then k₀ else j
  have l : Function.Injective y := by
    rintro (_|_) (_|_) <;> simp [y,p,Ne.symm p]
  obtain ⟨F,u,v⟩ := double_port y l
  have t := Register.single i (mem_singleton_self _)
  have d : Disjoint ({i.val} : Region d) {(y false).val,(y true).val} := by simp [y,a,b]
  have h := t.same u d
  refine ⟨h.joint,(t.joint u h).grow (by simp [names,y,insert_subset_iff]),?_,?_⟩
  · rintro (_|(_|_)) A
    · exact h.left _
    · exact (h.rgt _).trans (v false A)
    exact (h.rgt _).trans (v true A)
  intro A
  rw [aux,h.rgt]
  exact (u.localize _).weaken (subset_sdiff.mpr ⟨by simp [names,y],d.symm⟩)

namespace Trio
variable (p : Trio i j k₀ e₃)
include p

lemma coupling (l l' : Option Bool) :
    e₃ (couple (socket l) (socket l')) = Lee.dot (points i j k₀ l) (points i j k₀ l') := by
  simp only [couple,map_sum,map_mul,p.tip]
  rfl

lemma rod_eq (m : Bool) : e₃ (mat (chain m)) = rod i j k₀ m := by
  rw [hamiltonian,map_add,map_add,map_smul,map_one,p.coupling,p.coupling]
  cases m <;> rfl

end Trio
end Chiral
end Magnets
