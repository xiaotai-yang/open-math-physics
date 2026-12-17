import Magnets.Core.Tile

/-! # Parallel, real decoding, with no increase in cell radius -/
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


def rotated (u : Gate (Bits Λ)) (f : Site d → Embed Λ Four) (x : Site d) : Embed Λ Four :=
  (turn u : Embed Λ (Bits Λ)).comp (f x)

lemma rotated_apply (u : Gate (Bits Λ)) (f : Site d → Embed Λ Four) (x : Site d)
    (A : Op Four) : rotated u f x A = turn u (f x A) := rfl

variable [Nonempty Λ]
namespace Physical
variable (p : Physical c X F₀)
include p

lemma parallel : Layer Q (pinsIn c X) p.gate := by
  refine ⟨ap _ _,fun x i => ?_,fun x i => ?_⟩
  · rw [p.gate_eq i]
    exact (p.decoder_reg i).localize _
  rw [p.gate_eq i]
  exact (p.decoder_reg i).real decoder_real

lemma circuit : Circuit c X 0 p.parallel.gate := by
  apply p.parallel.circuit p.sub (fun _ _ => inter_subset_right)
  intro x i y m h
  have e : x = y := c.owner i m fun a => h (a.mono_left inter_subset_left)
  subst y
  exact inter_subset_left.trans (c.of_mem (center i))

lemma here (i : x ∈ Q) (B : Op Four) :
    rotated p.parallel.gate F₀ x B = turn (p.gate x) (F₀ x B) :=
  p.parallel.single x i ((p.main i).localize _)

theorem prepared : Prepared c X (rotated p.parallel.gate F₀) := by
  refine ⟨p.pins,p.sub,fun x i => ?_,fun x i => ?_,fun x i => ?_⟩
  · constructor
    · intro B
      rw [p.here i B]
      exact turn_support (p.parallel.supp x i) ((p.main i).localize _)
    intro B h
    rw [p.here i]
    exact ((p.main i).real h).turn (p.parallel.real x i)
  · rw [p.here i,(p.unchanged i).2]
    exact (p.reg x i).localize _
  rw [p.here i,p.here i,p.sign i,(p.unchanged i).1]

end Physical
end Core
end Chiral
end Magnets
