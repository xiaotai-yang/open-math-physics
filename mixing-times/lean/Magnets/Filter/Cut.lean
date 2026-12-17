import Magnets.Filter.Mean
import Magnets.Barrier.Cooling
import Gibbs.SpatialGradient.Orbit

/-! # Product of the marginals across a cut -/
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

variable [Nonempty Λ] {c : Cells Λ Q} {K ε : ℝ} {h R : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {s₀ t₀ : Bits Λ}


def shore (Q : Region d) (τ : Site d → Bool) := Q.filter (fun x => τ x = true)

lemma shore_sub : shore Q τ₀ ⊆ Q := filter_subset _ _

lemma polarize (k : X ⊆ Q) (s : ∀ x ∈ X, τ₀ x = τ₀ y) :
    X ⊆ shore Q τ₀ ∨ Disjoint X (shore Q τ₀) := by
  cases e : τ₀ y
  · exact Or.inr (disjoint_left.mpr fun x i j => Bool.false_ne_true
      ((e.symm.trans (s x i).symm).trans (mem_filter.mp j).2))
  exact Or.inl (fun _ b => mem_filter.mpr ⟨k b,(s _ b).trans e⟩)

omit [Nonempty Λ] in
lemma same_side (j : Joined (c.blocks (shore Q τ₀)) ω ω σ)
    (k : X ⊆ Q) (s : ∀ x ∈ X, τ₀ x = τ₀ y) (b : Supported (c.blocks X) B) :
    avg σ B = avg ω B := by
  rcases polarize k s with i|i
  · rw [avg,avg,j.inside (b.weaken (c.mono i))]
  exact c.unaltered shore_sub i k j b

lemma cut_zero (j : Joined (c.blocks (shore Q τ₀)) ω ω σ)
    (k : e ∈ Contour.walls Q τ₀) (p : EvenLaw ω) :
    avg σ (c.pair e) = 0 := by
  obtain ⟨m,u⟩ := Contour.mem_walls.mp k
  obtain ⟨l,r⟩ := (mem_axial.mp m).1
  have a := c.marker_support l
  have b := c.marker_support r
  have v : Commute (c.marker e.1) (c.marker e.2) :=
    SpatialGradient.commute (c.sub _ l) (c.sub _ r) a b (c.disjoint _ l _ r (axial_ne m))
  unfold avg Cells.pair
  by_cases t : τ₀ e.1 = true
  · have w : e.2 ∉ shore Q τ₀ := fun h => u (t.trans (mem_filter.mp h).2.symm)
    rw [j (a.weaken (c.of_mem (mem_filter.mpr ⟨l,t⟩))) (b.weaken (c.away shore_sub r w)),
      p.sign,zero_mul,Complex.zero_re]
  have w : e.1 ∉ shore Q τ₀ := fun h => t (mem_filter.mp h).2
  have z : τ₀ e.2 = true := by cases e₁ : τ₀ e.1 <;> cases e₂ : τ₀ e.2 <;> simp_all
  rw [v.eq,j (b.weaken (c.of_mem (mem_filter.mpr ⟨r,z⟩))) (a.weaken (c.away shore_sub l w)),
    p.sign,zero_mul,Complex.zero_re]

lemma cut_gain (j : Joined (c.blocks (shore Q τ₀)) ω ω σ) (p : EvenLaw ω) (K : ℝ) :
    avg ω (reference c K) - avg σ (reference c K) =
      K * ((Contour.walls Q τ₀).card-2*satisfied ω c (Contour.walls Q τ₀)) := by
  have y (e) (m : e ∈ axial Q) (v : e ∉ Contour.walls Q τ₀) :
      avg ω (c.pair e)-avg σ (c.pair e) = 0 := by
    apply sub_eq_zero.mpr
    symm
    apply same_side (y:=e.1) j (axial_internal _ _ m) _ (c.pair_support m)
    intro x h
    rcases mem_ends.mp h with rfl|rfl
    · rfl
    exact by_contra fun a => v (Contour.mem_walls.mpr ⟨m,Ne.symm a⟩)
  rw [Normal.avg_reference,Normal.avg_reference,←mul_sub,←sum_sub_distrib,
    ←sum_subset Contour.wall_sub y,sum_sub_distrib,sum_eq_zero (f:=fun e => avg σ (c.pair e))
      (fun _ h => cut_zero j h p),pairs_avg]
  ring

end Chiral
end Magnets
