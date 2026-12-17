import Magnets.Core.System

/-! # Uniform chiral simulation before reducing the graph degree -/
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


lemma Step.input_shift {z : ℂ} (p : Step c X Y (z • 1 + A) B r ε) :
    Step c X Y A B r ε := by
  obtain ⟨u,h,R,w,t,g,k,e⟩ := p.data
  refine ⟨p.grow,p.nn,u,h,R,w+z,t,g,k,?_⟩
  rw [e,add_smul]
  abel

lemma Step.output_shift (p : Step c X Y A B r ε) (z : ℂ) :
    Step c X Y A (z • 1 + B) r ε := by
  obtain ⟨u,h,R,w,t,g,k,e⟩ := p.data
  refine ⟨p.grow,p.nn,u,h,R,z+w,t,g,k,?_⟩
  rw [map_add,map_smul,map_one,e,add_smul]
  abel

namespace Core
variable {F₀ : Site d → Embed Λ Four} {δ : ℝ}

def Tuned (d : ℕ) (K ε δ a : ℝ) :=
  0 ≤ δ ∧ δ ≤ 1 ∧ 0 < a ∧ a^2*δ^3 = 4*K/3 ∧
    Dress.budget (System.common d limit) δ a ≤ ε

lemma tune (d : ℕ) (k : 0 < K) (e : 0 < ε) : ∃ δ a, Tuned d K ε δ a :=
  choose_cubic d limit k e

theorem Physical.step [Nonempty Λ] (p : Physical c X F₀) (t : Tuned d K ε δ a) :
    Step c c.pins X (model c K) (cubeSource Q F₀ δ a) (rangeCap d) ε := by
  obtain ⟨o,l,w,i,b⟩ := t
  have j := (p.prepared.system.step o l w).loosen le_rfl b
  rw [value _ i] at j
  apply keep_step (g:=p.circuit)
  rw [cube_move (fun _ t => p.main t)]
  exact j.input_shift

end Core
end Chiral
end Magnets
