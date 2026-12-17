import Magnets.Core.Bond
import Magnets.Core.Insertion

/-! # Interaction data in an arbitrary physical placement -/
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

variable [Nonempty Λ]
namespace Prepared
variable (g₀ : Prepared c X F₀)
include g₀


lemma bond (i : e ∈ axial Q) : Together (F₀ e.1) (F₀ e.2) := together g₀.reg i

lemma combined (i : e ∈ axial Q) : Register (region c X e) (g₀.bond i).joint := by
  obtain ⟨a,b⟩ := (mem_axial.mp i).1
  exact ((g₀.reg _ a).grow (inter_subset_inter (c.of_mem (left_in e)) (Subset.refl _))).together
    ((g₀.reg _ b).grow (inter_subset_inter (c.of_mem (right_in e)) (Subset.refl _))) _

lemma insertion (p : Moves A₀) (n : ‖A₀‖ ≤ m) :
    Insertion c X (atCore F₀ coreP) (jointOf F₀ A₀) m := by
  constructor
  · intro e i
    rw [joint_eq (g₀.bond i)]
    exact (g₀.combined i).real p.real
  · intro e i
    rw [joint_eq (g₀.bond i)]
    exact embed_hermitian _ p.herm
  · intro e i
    rw [joint_eq (g₀.bond i)]
    exact (embed_norm _ _).trans n
  · intro e i
    rw [joint_eq (g₀.bond i)]
    exact (g₀.combined i).localize _
  intro e i x t
  have b := g₀.bond i
  rw [joint_eq b,atCore]
  rcases mem_ends.mp t with rfl|rfl
  · rw [←b.left,←map_mul,←map_mul,p.left,map_zero]
  rw [←b.rgt,←map_mul,←map_mul,p.right,map_zero]

lemma raise (p : Moves A₀) (i : e ∈ axial Q) (t : x ∈ ends e) :
    atCore F₀ coreD x * jointOf F₀ A₀ e * pair (atCore F₀ coreP) e =
      jointOf F₀ A₀ e * pair (atCore F₀ coreP) e := by
  have b := g₀.bond i
  rw [joint_eq b,pair_eq b,atCore]
  rcases mem_ends.mp t with rfl|rfl
  · rw [←b.left,←map_mul,←map_mul,p.first,map_mul]
  rw [←b.rgt,←map_mul,←map_mul,p.second,map_mul]

lemma penalties : Supply c (X \ c.pins) (atCore F₀ coreD) := by
  have p (i : Site d) : Gap (F₀ i coreD) (F₀ i coreP) 1 := core_gap.embed _
  refine ⟨fun _ _ => (p _).nn,g₀.aux,?_⟩
  apply join_grounds c.sub c.disjoint (fun _ k => (g₀.aux _ k).weaken inter_subset_left)
  intro i _
  exact ground_from (H:=F₀ i coreD) (p i).proj (embed_ne _ core_ne)
    (by rw [←map_mul,kill,map_zero])

lemma square (i : e ∈ axial Q) :
    pair (atCore F₀ coreP) e * (jointOf F₀ first e * jointOf F₀ first e) *
      pair (atCore F₀ coreP) e = pair (atCore F₀ coreP) e * ((3:ℂ) • (1:Op (Bits Λ))) *
      pair (atCore F₀ coreP) e := by
  have b := g₀.bond i
  rw [joint_eq b,pair_eq b]
  simpa only [map_mul,map_smul,map_one] using congrArg b.joint quadratic

end Prepared
end Core
end Chiral
end Magnets
