import ThermalSeparability.Information.Cross
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Compactness in the matrix space

The compactness and convexity arguments take place in the space of
density matrices, independently of the chosen spectral frames.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def blends (s : Set E) (n : ℕ) :=
  (fun p : (Fin n → ℝ) × (Fin n → E) => ∑ i, p.1 i • p.2 i) ''
    ((stdSimplex ℝ (Fin n)) ×ˢ {x | ∀ i, x i ∈ s})

omit [FiniteDimensional ℝ E] in
theorem compact_blends {s : Set E} (hs : IsCompact s) (n : ℕ) : IsCompact (blends s n) := by
  apply ((isCompact_stdSimplex ℝ _).prod (isCompact_pi_infinite (fun _ => hs))).image
  fun_prop

omit [FiniteDimensional ℝ E] in
theorem blends_subset (s : Set E) (n : ℕ) : blends s n ⊆ convexHull ℝ s := by
  rintro _ ⟨⟨w,x⟩,⟨⟨h0,h1⟩,hx⟩,rfl⟩
  exact (convex_convexHull ℝ s).sum_mem (fun i _ => h0 i) h1
    (fun i _ => subset_convexHull ℝ _ (hx i))

theorem compact_hull {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  let N := Module.finrank ℝ E + 1
  have he : convexHull ℝ s = ⋃ n ∈ Set.Iic N, blends s n := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨I,fi,z,w,hz,hind,hp,hw,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin I).symm
      have hn : Fintype.card I ≤ N := hind.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) _)
      refine Set.mem_iUnion₂.mpr ⟨Fintype.card I,hn,⟨fun i => w (e i),fun i => z (e i)⟩,
        ⟨⟨fun i => (hp _).le, (e.sum_comp w).trans hw⟩,fun i => hz ⟨_,rfl⟩⟩,?_⟩
      exact (e.sum_comp (fun i => w i • z i)).trans he
    · exact Set.iUnion₂_subset fun n _ => blends_subset s n
  rw [he]
  exact (Set.finite_Iic N).isCompact_biUnion fun n _ => compact_blends hs n

end

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def densities (A : Type) [Fintype A] [DecidableEq A] := Set.range (@State.mat A _ _)

theorem compact_densities (A : Type) [Fintype A] [DecidableEq A] :
    IsCompact (densities A) := by
  let s := Metric.closedBall (0 : Op A) 1 ∩ {X | (gram X).trace = 1}
  have he : densities A = gram '' s := by
    apply Set.Subset.antisymm
    · rintro _ ⟨ρ,rfl⟩
      have hr : gram (ρ.eval sqrt) = ρ.mat := by rw [gram,root_star,root_sq]
      refine ⟨ρ.eval sqrt, ⟨?_,(congrArg trace hr).trans ρ.trace_mat⟩,hr⟩
      rw [Metric.mem_closedBall,dist_zero_right,←cp_half]
      exact (cp_ball _ (by norm_num : 0 ≤ (1/2:ℂ).re)).op (by norm_num)
    · rintro _ ⟨X,⟨_,ht⟩,rfl⟩
      exact ⟨State.ofMatrix _ (posSemidef_mul_conjTranspose_self X) ht,
        State.ofMatrix_mat _ _ _⟩
  rw [he]
  have g : Continuous (gram (α := A) (β := A)) := by unfold gram; fun_prop
  exact ((isCompact_closedBall _ _).inter_right
    (isClosed_eq g.matrix_trace continuous_const)).image g

theorem convex_densities (A : Type) [Fintype A] [DecidableEq A] :
    Convex ℝ (densities A) := by
  rintro _ ⟨ρ,rfl⟩ _ ⟨σ,rfl⟩ a b ha hb hab
  have h := (posSemidef_smul_nonneg ρ.psd ha).add (posSemidef_smul_nonneg σ.psd hb)
  have ht : ((a:ℂ) • ρ.mat + (b:ℂ) • σ.mat).trace = 1 := by
    rw [trace_add, trace_smul,trace_smul,State.trace_mat,State.trace_mat,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one,← Complex.ofReal_add,hab,Complex.ofReal_one]
  refine ⟨State.ofMatrix _ h ht,?_⟩
  exact (State.ofMatrix_mat _ _ _).trans (congrArg₂ (·+·)
    (Complex.coe_smul _ _) (Complex.coe_smul _ _))

def products (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :=
  {Y | ∃ (σ : State A) (τ : State B), Y = (σ.prod τ).mat}

theorem compact_products (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    IsCompact (products A B) := by
  let f := fun p : Op A × Op B => p.1 ⊗ₖ p.2
  have he : products A B = f '' ((densities A) ×ˢ (densities B)) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨ρ,σ,rfl⟩
      exact ⟨(ρ.mat,σ.mat),⟨⟨ρ,rfl⟩,⟨σ,rfl⟩⟩,(ρ.prod_mat σ).symm⟩
    · rintro _ ⟨⟨_,_⟩,⟨⟨ρ,rfl⟩,⟨σ,rfl⟩⟩,rfl⟩
      exact ⟨ρ,σ,(ρ.prod_mat σ).symm⟩
  rw [he]
  apply ((compact_densities A).prod (compact_densities B)).image
  apply continuous_matrix
  intro i j
  simp only [f,kroneckerMap_apply]
  fun_prop

theorem compact_sep (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    IsCompact {X : Op (A × B) | Separable X} :=
  compact_hull (compact_products _ _)

theorem Separable.state {X : Op (A × B)} (h : Separable X) : ∃ ρ : State (A × B), ρ.mat = X := by
  have he : products A B ⊆ densities (A × B) := by
    rintro _ ⟨ρ,τ,rfl⟩
    exact ⟨ρ.prod τ,rfl⟩
  exact convexHull_min he (convex_densities _) h

end ThermalSeparability
