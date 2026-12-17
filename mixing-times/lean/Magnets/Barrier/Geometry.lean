import Magnets.Barrier.Cells
import Magnets.Contour.Routes
import Magnets.AxisOrder.Contacts

/-! # A cut can only affect blocks near its crossing edges -/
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


lemma patch_cube (g : IsCube Q) (u : x ∈ Q) (v : y ∈ patch Q r x) :
    ∃ a m, cube a m ⊆ Q ∧ m ≤ r ∧ x ∈ cube a m ∧ y ∈ cube a m := by
  obtain ⟨a,n,rfl⟩ := g
  let m := min n r
  let z : Site d := fun i => min (min (x i) (y i)) (a i + n - m)
  obtain ⟨b,h⟩ := mem_patch.mp v
  have e (i : Fin d) : a i ≤ z i ∧ z i+m ≤ a i+n ∧ z i ≤ x i ∧ x i ≤ z i + m ∧
      z i ≤ y i ∧ y i ≤ z i + m := by
    have f := mem_cube.mp u i
    have l := mem_cube.mp b i
    have t := h i
    dsimp [z,m]
    omega
  refine ⟨z,m,?_,min_le_right _ _,mem_cube.mpr (fun i => ⟨(e i).2.2.1,(e i).2.2.2.1⟩),
    mem_cube.mpr (fun i => (e i).2.2.2.2)⟩
  exact fun _ t => mem_cube.mpr fun i =>
    ⟨(e i).1.trans (mem_cube.mp t i).1,(mem_cube.mp t i).2.trans (e i).2.1⟩

lemma constant_off (g : IsCube Q) (u : x ∈ Q)
    (f : x ∉ zone Q (Contour.walls Q τ₀) r) (v : y ∈ patch Q r x) : τ₀ x = τ₀ y := by
  by_contra t
  obtain ⟨a,m,s,l,h,k⟩ := patch_cube g u v
  obtain ⟨_,e,i,_⟩ := Contour.route h k t
  obtain ⟨p,b⟩ := Contour.mem_walls.mp i
  have z := (mem_axial.mp p).1.1
  exact disjoint_left.mp (misses_zone f u (Contour.mem_walls.mpr ⟨axial_mono s p,b⟩))
    (mem_patch.mpr ⟨s z,(cube_small a m _ h _ z).mono l⟩) (left_in _)

def crossEdges (W : Finset (Edge d)) (I : Region d) :=
  W.filter fun e => ¬Disjoint I (ends e)

lemma cross_count (h : Short 1 W) (I : Region d) :
    (crossEdges W I).card ≤ I.card * AxisOrder.degreeBound d := by
  have g : crossEdges W I ⊆ I.biUnion fun x => W.filter fun e => x ∈ ends e := by
    intro e t
    obtain ⟨p,b⟩ := mem_filter.mp t
    obtain ⟨x,m,n⟩ := not_disjoint_iff.mp b
    exact mem_biUnion.mpr ⟨x,m,mem_filter.mpr ⟨p,n⟩⟩
  exact (card_le_card g).trans
    (card_biUnion_le_card_mul _ _ _ fun x _ => (AxisOrder.edge_light h).2 x)

structure Metrics (d r M : ℕ) : Prop where
  one : 1 ≤ M
  degree : AxisOrder.degreeBound d ≤ M
  wide : (2*r+1)^d ≤ M
  tube : 2*(2*r+1)^d ≤ M

lemma metrics (d r m : ℕ) : ∃ M, m ≤ M ∧ Metrics d r M :=
  ⟨m+1+AxisOrder.degreeBound d+2*(2*r+1)^d,by omega,by constructor <;> omega⟩

namespace Metrics
variable (m : Metrics d r M)
include m

lemma bound (Q I : Region d) : (hood Q I r).card ≤ I.card*M :=
  (hood_card _ _ _).trans (Nat.mul_le_mul_left _ m.wide)

lemma at_site (Q : Region d) (x : Site d) : (patch Q r x).card ≤ M := by
  simpa only [card_singleton,one_mul] using m.bound Q {x}

lemma edges (h : Short 1 W) (I : Region d) : (crossEdges W I).card ≤ I.card*M :=
  (cross_count h I).trans (Nat.mul_le_mul_left _ m.degree)

lemma area (Q : Region d) (W : Finset (Edge d)) :
    (zone Q W r).card ≤ W.card*M := by
  have k := card_biUnion_le_card_mul W ends 2 (fun i _ => AxisOrder.ends_card _)
  refine (hood_card Q _ r).trans ((Nat.mul_le_mul_right _ k).trans ?_)
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ m.tube

end Metrics
end Chiral
end Magnets
