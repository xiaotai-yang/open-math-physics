import Magnets.Decode.Step
import Magnets.Decode.Size
import Magnets.Decode.Parity

/-! # A real simulation of the YY model implies the island estimate -/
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


variable [Nonempty Λ]

def bar (c : Cells Λ Q) (x : Site d) := AxisOrder.Y (AxisOrder.pt Λ (c.key x))

def model (c : Cells Λ Q) (K : ℝ) :=
  (-K:ℂ) • (∑ e ∈ axial Q, bar c e.1 * bar c e.2)

lemma sight_model (c : Cells Λ Q) (K : ℝ) :
    turn (sight Λ) (model c K) = reference c K := by
  simp only [model,bar,reference,Cells.pair,Cells.marker,map_smul,map_sum,map_mul,sight_Y]

omit [Nonempty Λ] in
lemma Step.small (i : X ⊆ c.blocks Q) (o : 0 ≤ ε)
    (l : ∀ x ∈ Q, Supported (c.blocks (patch Q r x)) (R x))
    (m : ∀ x ∈ Q, ‖R x‖ ≤ ε) : Step c X X A (A + onsiteSum R Q) r ε := by
  refine ⟨Subset.refl _,o,1,0,R,0,(Circuit.one i).up (Subset.refl _) i (Nat.zero_le _),
    Supply.zero _ _,⟨l,fun _ j => relative_norm
      (onsite_pos patch_sub (Supply.zero c X).pos) (m _ j)⟩,?_⟩
  simp [onsiteSum]

omit [Nonempty Λ] in
lemma Step.identity (i : X ⊆ c.blocks Q) (A : Op (Bits Λ)) : Step c X X A A 0 0 := by
  have e : A + onsiteSum (0 : Site d → Op (Bits Λ)) Q = A := by simp [onsiteSum]
  simpa only [e] using Step.small (A:=A) (r:=0) (R:=0) i le_rfl (fun _ _ => local_zero _)
    (fun _ _ => le_of_eq (norm_zero))

lemma Step.ordered {c : Cells Λ (cube (0:Site d) n)}
    (p : Step c c.pins X (model c K) A r ε)
    (g : ∀ x ∈ cube (0:Site d) n, (c.part x).card ≤ k)
    (m : k ≤ M) (t : expansion d r k ≤ M) (w : Metrics d r M)
    (o : 0 ≤ K) (y : Normal.strength d ≤ K) (a : Normal.Accurate K ε M)
    (e : D.mat = A + V₀) (f : Supported (Λ \ c.blocks (cube 0 n)) V₀)
    (b : Lee.Plain D.mat) (l : 2 ≤ d) :
    OrderedIsland D n M := by
  let Q := cube (0 : Site d) n
  obtain ⟨u,h,R,z,v,s,j,i⟩ := p.data
  have k₀ : Expands (sight Λ * u) M :=
    ((sight_expands Λ).mul (v.expands g)).up (by rw [one_mul];exact t)
  let q := sight Λ
  have h₀ : Disjoint X (Λ \ c.blocks Q) :=
    disjoint_left.mpr fun _ m r => (mem_sdiff.mp r).2 (v.inside m)
  refine of_normal (c:=c) (r:=r) (A:=turn q (z • 1 + V₀))
    (h:=turn q ∘ h) (R:=turn q ∘ R) l k₀ ((sight_preserves _).mul v.preserves)
    (even_of_real b v.real) ?_ a y
  refine ⟨⟨0,n,rfl⟩,w,fun x t => (g x t).trans m,o,p.nn,
    fun x t => turn_positive q (s.pos x t),?_,?_,fun x t => sight_support (j.loc _ t),?_,
    sight_support (((Supported.one _).scale _).add f),?_⟩
  · obtain ⟨ρ,y⟩ := s.ground
    exact ⟨ρ.conjBy q.property,fun x t => (turn_state q ρ _).trans (y x t)⟩
  · intro x t
    apply sight_support
    exact (s.supp _ t).weaken fun _ m =>
      mem_sdiff.mpr ⟨(mem_inter.mp m).1,(mem_sdiff.mp (mem_inter.mp m).2).2⟩
  · intro x t
    rw [←onsite_turn]
    exact (j.rel x t).turn _
  · rw [frame_mat,turn_mul,e,map_add,turn_away v.supp f h₀,i,map_add,map_add,map_add,
      map_add,map_add,sight_model,onsite_turn,onsite_turn]
    unfold q;abel

end Chiral
end Magnets
