import Gibbs.Recovery.Scale
import Gibbs.Static.Cut

/-!
# Charge the source to the original cut

Terms entirely inside the first system become part of its unrestricted
Hamiltonian. No assumption is made on the size or shape of this system.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Recovery
variable {d R : ℕ} {Λ I Q X : Region d} {J : ℝ} {H : Interaction d}
  {S : Finset (Region d)}

def cutMass (Λ I : Region d) (H : Interaction d) :=
  ∑ X ∈ crossing Λ I, ‖H X‖

lemma cut_nonneg : 0 ≤ cutMass Λ I H := sum_nonneg fun _ _ => norm_nonneg _

lemma cut_budget (u : I ⊆ Λ) (t : Incident Λ H J) :
    cutMass Λ I H ≤ J * I.card := by
  refine t.budget u _ sdiff_subset ?_
  intro X hx m
  obtain ⟨k,q⟩ := mem_sdiff.mp hx
  have a := mem_supports.mp k
  exact q (mem_union_right _ (mem_supports.mpr ⟨a.1,subset_sdiff.mpr ⟨a.2,m⟩⟩))

namespace Expansion

open scoped Classical in
def pieces (Λ I : Region d) (H : Interaction d) :=
  (supports Λ \ supports I).filter fun X => H X ≠ 0

lemma mem_pieces : X ∈ pieces Λ I H ↔ (X ∈ supports Λ ∧ X ∉ supports I) ∧ H X ≠ 0 := by
  classical
  simp only [pieces,mem_filter,mem_sdiff]

lemma split_energy (u : I ⊆ Λ) :
    total Λ H = localOp u (total I H) + ∑ X ∈ pieces Λ I H, term Λ H X := by
  classical
  rw [total_restrict,add_comm, total,← sum_sdiff (supports_mono u)]
  congr 1
  refine (sum_subset (filter_subset (fun X => H X ≠ 0) _) ?_).symm
  intro X hx he
  have v : H X = 0 := not_not.mp fun q => he (mem_filter.mpr ⟨hx,q⟩)
  rw [term_eq (mem_supports.mp (mem_sdiff.mp hx).1).2,v,map_zero]

lemma outside (t : HermitianOn Λ H) (r : RangeOn Λ H R) (I : Region d) :
    Nonempty (Expansion Λ H (pieces Λ I H) R) :=
  expand t (fun _ hx => (mem_pieces.mp hx).1.1)
    (fun _ hx => r _ (mem_pieces.mp hx).1.1 (mem_pieces.mp hx).2)

theorem cut_source (p : Expansion Λ H (pieces Λ I H) R) :
    sourceMass H I (pieces Λ I H) ≤ piecesPerTerm d R * cutMass Λ I H := by
  refine (p.mass_bound _ (fun _ hx => mem_source.mp hx)).trans
    (mul_le_mul_of_nonneg_left ?_ (pieces_pos d R).le)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
  intro X hx
  obtain ⟨a,m⟩ := mem_filter.mp hx
  obtain ⟨⟨k,h⟩,_⟩ := mem_pieces.mp a
  refine mem_sdiff.mpr ⟨k,fun l => ?_⟩
  exact m (subset_sdiff.mp (mem_supports.mp ((mem_union.mp l).resolve_left h)).2).2

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ}
  {g : Op (Bits Λ) →⋆ₐ[ℂ] Op μ}
  {u : I ⊆ Λ} {z : Q ⊆ Λ} (a : Frame u g (f.comp j)) (b : Frame z g f)

lemma from_energy (p : Expansion Λ H (pieces Λ I H) R)
    (t : HermitianOn Λ H) {A : Op ι} {V D : Op μ}
    (e : A.IsHermitian) (k : V.IsHermitian) (o : ∀ Y, Commute V (f Y))
    (v : D = g (total Λ H) + f (j A) + V) : (p.toSpin a b).Represents D := by
  obtain ⟨l,r⟩ := a.inside
  apply p.represents a b ((embed_hermitian l (t.restrict u).total).add e) k o
  rw [v,split_energy u,map_add,r,StarAlgHom.comp_apply,map_add,map_add]
  abel

end Expansion
end Gibbs.Recovery
