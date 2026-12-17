import Gibbs.Open3.Potential
import Gibbs.Open3.Quantum

/-! # The physical samples and their affine two-field family -/
noncomputable section
open Finset Matrix Gibbs.Dilute Gibbs.Bicolor Gibbs.Mask Gibbs.Marked
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Gibbs.Open3
variable {d k n : ℕ} {Λ X Y A B : Region d} {s t : Bits Λ}
  {V D : Interaction d} {p q b J : ℝ} {w : ℂ} {M N : Op (Bits Λ)}
  {F G : Region d → Op (Bits Λ)} {v : Bits Λ → ℂ} {box : Region d → Region d}

variable {r : ℕ} {E : Region d} {ε ρ : ℝ}
variable {S U : Slab d} {T : ℕ} {P C : Region d} {c : Scales d} {β : ℂ}

lemma Paths.shift (P : Paths d) (i : P.edges ⊆ Λ) (t m : ℝ) (z β : ℂ) :
    total Λ (P.W t m z β) =
      diagonal fun s => β * moment P.layer s -
        (strength t (z/m) - strength t 0) * moment P.paths s := by
  rw [W,cut_z,inter_eq_left.mpr i]
  congr 1
  funext s
  have h : ∀ x, P.change t m z β x * phase s x =
      (if x ∈ P.layer then β * phase s x else 0) -
      (if x ∈ P.paths then (strength t (z/m) - strength t 0) * phase s x else 0) := by
    intro x
    by_cases u : x ∈ P.layer
    · simp [change,u,disjoint_left.mp P.disjoint u]
    by_cases v : x ∈ P.paths <;> simp [change,u,v]
    ring
  have a : P.edges.filter (· ∈ P.layer) = P.layer :=
    Finset.ext fun x => mem_filter.trans (and_iff_right_of_imp (fun h => P.layer_sub h))
  have b : P.edges.filter (· ∈ P.paths) = P.paths :=
    Finset.ext fun x => mem_filter.trans (and_iff_right_of_imp (fun h => P.paths_sub h))
  simp_rw [h]
  rw [sum_sub_distrib,← sum_filter,← sum_filter,a,b,moment,moment,mul_sum,mul_sum]

namespace Slab

def system (S : Slab d) (C : Region d) (c : Scales d) (ε : ℝ) :=
  S.potential (S.family C) c 0 0 + transverse S.edges ε

def sample (S : Slab d) (C : Region d) (c : Scales d) (ε : ℝ) : Sample d :=
  ⟨S.sites,⟨S.y,S.w,rfl⟩,S.system C c ε,(herm rfl).add (transverse_herm _ _)⟩

lemma edges_inside (S : Slab d) : S.edges ⊆ S.sites := filter_subset _ _

namespace Layout
variable (l : Layout S T n C)

def paths (l : Layout S T n C) : Paths d :=
  ⟨S.edges,S.family C,S.side S.edges,l.subset,l.boundary,l.disjoint⟩

include l
lemma path_sites : S.family C ⊆ S.sites := l.subset.trans S.edges_inside

lemma trans (e : 0 < ε) : Transverse (S.sample C c ε) l.paths.edges := by
  refine ⟨S.edges_inside,S.value S.edges (S.family C) (S.side S.edges) c 0 0,fun _ => -(ε:ℂ),fun _ _ =>
    neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr e.ne'),?_⟩
  rw [Sample.energy_mat]
  exact (total_add S.sites _ _).trans (congrArg (· + total S.sites (transverse S.edges ε))
    l.potential_eq)

lemma physical (c : Scales d) (ε : ℝ) (z β : ℂ) :
    l.paths.Z (S.sample C c ε) c.t S.m z β =
      partition (total S.sites (S.potential (S.family C) c (z/S.m) β) +
        total S.sites (transverse S.edges ε)) := by
  rw [Paths.Z,Sample.energy_mat]
  change partition (total S.sites (S.system C c ε) + total S.sites (l.paths.W _ _ _ _)) = _
  rw [system,total_add,l.potential_eq,l.potential_eq,l.paths.shift S.edges_inside,add_right_comm,
    diagonal_add]
  congr 2
  congr 1
  funext s
  simp only [paths,value,Scales.coupling,Complex.ofReal_natCast]
  ring

end Layout
end Slab
end Gibbs.Open3
